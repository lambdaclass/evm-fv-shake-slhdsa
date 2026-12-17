import EvmShakeSlhDsa.Shake256.Proofs.Rev64

/-!
Absorb the full input blocks and one padded block, as in FIPS 202 Algorithm 8 and Appendix B.2.

The permutation contract specifies the call that follows each block.
-/

namespace EvmShakeSlhDsa.Shake256.Proofs

open EthLib.Base (Fork U256)
open EthLib.Execution.Evm EthLib.Execution.Evm.Logic

variable {fork : Fork} {code mem rd : ByteArray} {msg : Message fork}
  {st : EthLib.Execution.State.TransactionState} {ss : Substate}
  {o gas : Nat} {rest : List U256}

open EthLib.Cryptography.Hash.Keccak
open EthLib.Base (byteAtOrZero)

structure ByteOp (c : ByteArray) (p : Nat) (b : UInt8) : Prop where
  lt : p < c.size
  byte : c[p] = b

abbrev W := BitVec.ofNat 256

structure Imm (c : ByteArray) (p n v : Nat) : Prop where
  width : n < 33
  op : ByteOp c p (0x5f + UInt8.ofNat n)
  data : pushData c p n = W v

def fee (n : Nat) := if n = 0 then 2 else 3

theorem Imm.run {n v : Nat} (h : Imm code o n v) (hf : .dencun ≤ fork)
    (hr : rest.length < STACK_LIMIT) (hg : fee n ≤ gas) :
    Hoare fork (At code msg o rest mem gas st ss rd)
      (At code msg (o + (1 + n)) (W v :: rest) mem (gas - fee n) st ss rd) := by
  by_cases hn : n = 0
  · subst n
    have hz : W v = 0 := h.data.symm.trans (by rw [pushData, bufferRead_eq]; rfl)
    rw [hz]
    exact push0 (Nat.le_trans (by decide : Fork.shapella.ctorIdx ≤ Fork.dencun.ctorIdx) hf)
      h.op.lt h.op.byte hg hr
  · simp only [fee, ite_eq_right hn] at hg ⊢
    exact Logic.push (n := ⟨n, h.width⟩) hn h.op.lt h.op.byte (decode_push _ hn) h.data hg hr

def width (a : Nat) := if a = 0 then 0 else if a < 256 then 1 else 2
def nextWord (p a : Nat) := p + (1 + width a) + 1
def wordFee (a : Nat) := fee (width a) + 3

structure Access (c : ByteArray) (p a : Nat) (b : UInt8) : Prop where
  arg : Imm c p (width a) a
  op : ByteOp c (p + (1 + width a)) b

theorem Access.load {a : Nat} (h : Access code o a 0x51) (hf : .dencun ≤ fork)
    (ha : a < 2 ^ 256) (hm : a + 32 ≤ mem.size)
    (hr : rest.length < STACK_LIMIT) (hg : wordFee a ≤ gas) :
    Hoare fork (At code msg o rest mem gas st ss rd)
      (At code msg (nextWord o a) (read32 mem a :: rest) mem (gas - wordFee a) st ss rd) := by
  have he : (W a).toNat = a := Nat.mod_eq_of_lt ha
  have hx := extendMemory_of_le (start := W a) (length := 32) (size := mem.size)
    (by rw [he]; exact hm)
  unfold wordFee at *
  refine Triple.seq (h.arg.run hf hr (by omega)) ?_
  have step := mload (message := msg) (memory := mem) (gas := gas - fee (width a))
    (start := W a) (rest := rest) (state := st) (substate := ss) (returnData := rd)
    h.op.lt h.op.byte (by rw [hx]; dsimp; omega)
  rw [hx, he, Nat.sub_sub] at step
  exact step

theorem Access.store {a : Nat} {x : U256} (h : Access code o a 0x52)
    (hf : .dencun ≤ fork) (ha : a < 2 ^ 256) (hm : a + 32 ≤ mem.size)
    (hr : rest.length + 1 < STACK_LIMIT) (hg : wordFee a ≤ gas) :
    Hoare fork (At code msg o (x :: rest) mem gas st ss rd)
      (At code msg (nextWord o a) rest (memoryWrite mem a (wordBytes x))
        (gas - wordFee a) st ss rd) := by
  have he : (W a).toNat = a := Nat.mod_eq_of_lt ha
  have hx := extendMemory_of_le (start := W a) (length := 32) (size := mem.size)
    (by rw [he]; exact hm)
  unfold wordFee at *
  refine Triple.seq (h.arg.run hf hr (by omega)) ?_
  have step := mstore (message := msg) (memory := mem) (gas := gas - fee (width a))
    (start := W a) (value := x) (rest := rest) (state := st) (substate := ss) (returnData := rd)
    h.op.lt h.op.byte (by rw [hx]; dsimp; omega)
  rw [hx, he, Nat.sub_sub] at step
  exact step

/-- The state occupies 25 consecutive words from byte 0. -/
def Bank (m : ByteArray) (A : State) : Prop :=
  ∀ i : Fin 25, Holds m (0 + 32 * i.val) (wordBytes (wide (A.get i)))

def Frame (a : Nat) (m m' : ByteArray) : Prop :=
  ∀ s b, a ≤ s → Holds m s b → Holds m' s b

/-- A zero-length range needs no memory, even when its offset is past the end. -/
def Placed (m : ByteArray) (d : Nat) (bs : ByteArray) := bs.size ≠ 0 → Holds m d bs

theorem read_size {s n : Nat} (h : n = 0 ∨ s+n ≤ mem.size) :
    (memoryReadBytes mem s n).size = n := by
  rcases h with rfl | fit
  · rfl
  · exact size_memoryReadBytes fit

def mixPC (p i : Nat) := p + 81 * i +
  2 * (if i = 0 then 0 else if i ≤ 8 then 3 * i - 1 else 4 * i - 9)

-- The first lane uses PUSH0 twice.
def mixFee (i : Nat) := 126 * i - 2

structure MixAt (c : ByteArray) (p i : Nat) : Prop where
  rate : Access c p (1632 + 8*i) 0x51
  push : Imm c (p + 4) 1 192
  shift : ByteOp c (p + 6) 0x1c
  rev : Holds c (p + 7) revBytes
  load : Access c (p + 80) (32*i) 0x51
  xorOp : ByteOp c (nextWord (p + 80) (32*i)) 0x18
  store : Access c (nextWord (p + 80) (32*i) + 1) (32*i) 0x52

theorem mix_one (hf : .dencun ≤ fork) {i : Nat} (hi : i < 17)
    (h : MixAt code (mixPC o i) i) {a b : UInt64}
    (ha : Holds mem (32*i) (wordBytes (wide a))) (hb : Internal.laneAt mem (1632 + 8*i) = b)
    (hm : 1920 ≤ mem.size) (hr : rest.length + 3 ≤ STACK_LIMIT)
    (hg : 2140 ≤ gas) :
    Hoare fork (At code msg (mixPC o i) rest mem (gas - mixFee i) st ss rd)
      (At code msg (mixPC o (i+1)) rest
        (memoryWrite mem (32*i) (wordBytes (wide (a ^^^ b))))
        (gas - mixFee (i+1)) st ss rd) := by
  have hc : .constantinople ≤ fork :=
    Nat.le_trans (by decide : Fork.constantinople.ctorIdx ≤ Fork.dencun.ctorIdx) hf
  have bw : width (1632 + 8 * i) = 2 := by unfold width; split_ifs <;> omega
  have stepGas : mixFee (i+1) =
      mixFee i + 6 + 3 + 3 + 99 + wordFee (32*i) + 3 + wordFee (32*i) := by
    have f : ∀ j : Fin 17, mixFee (j.val+1) = mixFee j.val + 6 + 3 + 3 + 99 +
        wordFee (32*j.val) + 3 + wordFee (32*j.val) := by decide +kernel
    exact f ⟨i, hi⟩
  have stepPc : mixPC o (i+1) =
      nextWord (nextWord (mixPC o i + 80) (32*i) + 1) (32*i) := by
    have f : ∀ j : Fin 17, mixPC 0 (j.val+1) =
        nextWord (nextWord (mixPC 0 j.val + 80) (32*j.val) + 1) (32*j.val) := by
      decide +kernel
    have e := f ⟨i, hi⟩
    simp only [nextWord, mixPC, Nat.zero_add, Nat.add_assoc] at e ⊢
    rw [e]
  have bound : mixFee (i+1) ≤ 2140 := by unfold mixFee; omega
  have fixed : wordFee (1632 + 8 * i) = 6 := by rw [wordFee, bw]; rfl
  refine Triple.seq (h.rate.load hf (by omega) (by omega) (by omega) (by omega)) ?_
  rw [fixed, nextWord, bw]
  refine Triple.seq (h.push.run hf (by simp; omega) (by change 3 ≤ _; omega)) ?_
  rw [show fee 1 = 3 from rfl]
  refine Triple.seq (shr_rule hc h.shift.lt h.shift.byte (by omega)) ?_
  refine Triple.seq (rev64_spec hc h.rev hr (by omega)) ?_
  rw [show W 192 = (192 : U256) from rfl, read_lane (by omega), hb]
  refine Triple.seq (h.load.load hf (by omega) (by omega) (by simp; omega) (by omega)) ?_
  rw [show read32 mem (32*i) = wide a from ha.loadWord]
  refine Triple.seq (xor_rule h.xorOp.lt h.xorOp.byte (by omega)) ?_
  refine Triple.seq (h.store.store hf (by omega) (by omega) (by omega) (by omega)) ?_
  rw [stepPc, stepGas, show bitwiseXor (wide a) (wide b) = wide (a ^^^ b) by
    simp only [wide, bitwiseXor, UInt64.toBitVec_xor, BitVec.setWidth_xor]]
  simp only [Nat.sub_sub]
  exact Triple.of_imp fun _ he => he

theorem Frame.lane {m m' : ByteArray} {p a : Nat} (h : Frame p m m')
    (lo : p ≤ a) (hi : a + 8 ≤ m.size) : Internal.laneAt m' a = Internal.laneAt m a := by
  have hh := h a _ lo (show Holds m a (memoryReadBytes m a 8) from by
    simpa using (holds_self m).read hi)
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi'
  have e := hh.byteAtOrZero_eq (i := i/8) (by rw [size_memoryReadBytes hi]; omega)
  rw [byteAtOrZero_memoryReadBytes hi, ite_eq_left (by omega)] at e
  rw [Internal.laneAt_testBit _ _ _ hi', Internal.laneAt_testBit _ _ _ hi', e]

private theorem absorbed_get (A : State) (f : Nat → UInt64) (j : Fin 25) :
    (Internal.absorbBlock 136 A f 1632).get j =
      if j.val < 17 then A.get j ^^^ f (1632 + 8*j.val) else A.get j := by
  have eq : (Internal.absorbBlock 136 A f 1632).get j =
      A.get j ^^^ Internal.blockLane 136 f 1632 j.val := by
    fin_cases j <;> rfl
  rw [eq, Internal.blockLane]
  split_ifs <;> first | rfl | omega | exact UInt64.xor_zero

theorem mix_lanes_spec (hf : .dencun ≤ fork)
    (h : ∀ i < 17, MixAt code (mixPC o i) i) {A : State} (hA : Bank mem A)
    (hm : 1920 ≤ mem.size) (hr : rest.length + 3 ≤ STACK_LIMIT) (hg : 2140 ≤ gas) :
    Hoare fork (At code msg o rest mem gas st ss rd) (fun e => ∃ m,
      At code msg (o + 1495) rest m (gas - 2140) st ss rd e ∧ m.size = mem.size ∧
      Bank m (Internal.absorbBlock 136 A (Internal.laneAt mem) 1632) ∧ Frame 1632 mem m) := by
  let I := fun i e => ∃ m,
    At code msg (mixPC o i) rest m (gas - mixFee i) st ss rd e ∧
    m.size = mem.size ∧ Frame 1632 mem m ∧ ∀ j : Fin 25,
      Holds m (32*j.val) (wordBytes (wide (if j.val < i then
        A.get j ^^^ Internal.laneAt mem (1632 + 8*j.val) else A.get j)))
  have chain : Hoare fork (I 0) (I 17) := by
    refine Triple.chain (F := I) ?_
    rintro i hi e ⟨m, he, hs, hp, ha⟩
    have old := ha ⟨i, by omega⟩
    simp only [Nat.lt_irrefl, ↓reduceIte] at old
    have read := hp.lane (a := 1632 + 8*i) (by omega) (by omega)
    obtain ⟨z, reach, hz⟩ := mix_one hf hi (h i hi) old read (by omega) hr hg e he
    have fit : 32*i + (wordBytes (wide
        (A.get ⟨i, by omega⟩ ^^^ Internal.laneAt mem (1632 + 8*i)))).size ≤ m.size := by
      rw [size_wordBytes]; omega
    refine ⟨z, reach, _, hz, (size_memoryWrite fit).trans hs, ?_, ?_⟩
    · intro s b hb hsb
      exact (hp s b hb hsb).memoryWrite_of_disjoint fit (Or.inr (by rw [size_wordBytes]; omega))
    · intro j
      by_cases hj : j.val = i
      · subst i
        rw [ite_eq_left (by omega)]
        exact holds_memoryWrite fit
      · simp only [show j.val < i + 1 ↔ j.val < i by omega]
        exact (ha j).memoryWrite_of_disjoint fit (by simp only [size_wordBytes]; omega)
  apply chain.consequence
  · intro e he
    refine ⟨mem, he, rfl, fun _ _ _ a => a, ?_⟩
    intro j
    simpa using hA j
  · rintro e ⟨m, he, hs, hp, ha⟩
    refine ⟨m, he, hs, ?_, hp⟩
    intro j
    rw [Nat.zero_add, absorbed_get]
    exact ha j

abbrev Dest (c : ByteArray) (p : Nat) :=
  isValidJumpDest (validJumpDestinations c) p = true

/-- The contract supplied by the permutation proof, specialized to this frame. -/
def PermAt (c : ByteArray) (p : Nat) (msg : Message fork)
    (st : EthLib.Execution.State.TransactionState) (ss : Substate) (rd : ByteArray) : Prop :=
  ∀ {m : ByteArray} {g : Nat} {A : State} {ret : U256} {xs : List U256},
    Dest c ret.toNat → Bank m A → 1632 ≤ m.size → xs.length + 20 ≤ STACK_LIMIT →
    52285 ≤ g → Hoare fork (At c msg p (ret :: xs) m g st ss rd) (fun e => ∃ m',
      At c msg ret.toNat xs m' (g - 52285) st ss rd e ∧ m'.size = m.size ∧
      Bank m' (keccakF A) ∧ Frame 1632 m m')

structure PermCall (c : ByteArray) (p entry : Nat) : Prop where
  ret : Imm c p 2 (p + 7)
  toPerm : Imm c (p + 3) 2 entry
  jump : ByteOp c (p + 6) 0x56
  validEntry : Dest c entry
  validRet : Dest c (p + 7)
  entryFits : entry < 65536
  retFits : p + 7 < 65536
  label : ByteOp c (p + 7) 0x5b

theorem PermCall.run {p : Nat} (h : PermCall code o p) (hf : .dencun ≤ fork)
    (hp : PermAt code p msg st ss rd) {A : State} (hA : Bank mem A)
    (hm : 1632 ≤ mem.size) (hr : rest.length + 20 ≤ STACK_LIMIT) (hg : 52300 ≤ gas) :
    Hoare fork (At code msg o rest mem gas st ss rd) (fun e => ∃ m,
      At code msg (o + 8) rest m (gas - 52300) st ss rd e ∧ m.size = mem.size ∧
      Bank m (keccakF A) ∧ Frame 1632 mem m) := by
  have ep : (W p).toNat = p := Nat.mod_eq_of_lt (by have := h.entryFits; omega)
  have er : (W (o + 7)).toNat = o + 7 := Nat.mod_eq_of_lt (by have := h.retFits; omega)
  have fc : fee 2 = 3 := rfl
  refine Triple.seq (h.ret.run hf (by omega) (by omega)) ?_
  refine Triple.seq (h.toPerm.run hf (by simp; omega) (by omega)) ?_
  refine Triple.seq (Logic.jump h.jump.lt h.jump.byte (by omega)
    (by rw [ep]; exact h.validEntry)) ?_
  rw [ep]
  refine Triple.seq (hp (by rw [er]; exact h.validRet) hA hm hr (by omega)) ?_
  rintro e ⟨m, he, hs, ha, hx⟩
  rw [er] at he
  obtain ⟨z, r, hz⟩ := jumpdest h.label.lt h.label.byte (by omega) e he
  simp only [Nat.sub_sub, fc] at hz
  exact ⟨z, r, m, hz, hs, ha, hx⟩

theorem mix_spec {p : Nat} (hf : .dencun ≤ fork)
    (label : ByteOp code o 0x5b) (h : ∀ i < 17, MixAt code (mixPC (o+1) i) i)
    (call : PermCall code (o + 1496) p) (hp : PermAt code p msg st ss rd)
    {A : State} (hA : Bank mem A) (hm : 1920 ≤ mem.size)
    (hr : rest.length + 20 ≤ STACK_LIMIT) (hg : 54441 ≤ gas) :
    Hoare fork (At code msg o rest mem gas st ss rd) (fun e => ∃ m,
      At code msg (o + 1504) rest m (gas - 54441) st ss rd e ∧ m.size = mem.size ∧
      Bank m (keccakF (Internal.absorbBlock 136 A (Internal.laneAt mem) 1632)) ∧
      Frame 1632 mem m) := by
  refine Triple.seq (jumpdest label.lt label.byte (by omega)) ?_
  refine Triple.seq (mix_lanes_spec hf h hA hm (by omega) (by omega)) ?_
  rintro e ⟨m, he, hs, ha, hx⟩
  obtain ⟨z, r, b, hz, ht, hb, hy⟩ := call.run hf hp ha (by omega) hr (by omega) e he
  simp only [Nat.sub_sub] at hz
  exact ⟨z, r, b, hz, ht.trans hs, hb, fun s a l h0 => hy s a l (hx s a l h0)⟩

def zeros (n : Nat) : ByteArray := ⟨(List.replicate n 0).toArray⟩

theorem clear_copy {a n : Nat} (op : ByteOp code o 0x37)
    (hd : msg.data.size < 2 ^ 256) (ha : a < 2 ^ 256) (hn : n < 2 ^ 256)
    (hm : a + n ≤ mem.size) (hg : 3 + 3 * wordCount n ≤ gas) :
    Hoare fork (At code msg o (W a :: W msg.data.size :: W n :: rest) mem gas st ss rd)
      (At code msg (o+1) rest (memoryWrite mem a (zeros n))
        (gas - (3 + 3 * wordCount n)) st ss rd) := by
  have ea : (W a).toNat = a := Nat.mod_eq_of_lt ha
  have en : (W n).toNat = n := Nat.mod_eq_of_lt hn
  have ed : (W msg.data.size).toNat = msg.data.size := Nat.mod_eq_of_lt hd
  have hx := extendMemory_of_le (start := W a) (length := W n) (size := mem.size)
    (by rw [ea, en]; exact hm)
  have step := calldatacopy (message := msg) (memory := mem) (gas := gas) (rest := rest)
    (state := st) (substate := ss) (returnData := rd) (start := W a)
    (offset := W msg.data.size) (size := W n) op.lt op.byte (by rw [hx, en]; exact hg)
  rw [hx, ea, en, ed, bufferRead_of_size_le _ (Nat.le_refl _)] at step
  exact step

theorem copy_inside {a b n : Nat} (hf : .dencun ≤ fork) (op : ByteOp code o 0x5e)
    (ha : a < 2 ^ 256) (hb : b < 2 ^ 256) (hn : n < 2 ^ 256)
    (hs : n = 0 ∨ b + n ≤ mem.size) (ht : a + n ≤ mem.size)
    (hg : 3 + 3 * wordCount n ≤ gas) :
    Hoare fork (At code msg o (W a :: W b :: W n :: rest) mem gas st ss rd)
      (At code msg (o+1) rest (memoryWrite mem a (memoryReadBytes mem b n))
        (gas - (3 + 3 * wordCount n)) st ss rd) := by
  have ea : (W a).toNat = a := Nat.mod_eq_of_lt ha
  have eb : (W b).toNat = b := Nat.mod_eq_of_lt hb
  have en : (W n).toNat = n := Nat.mod_eq_of_lt hn
  have hx : extendMemory mem.size [(W b, W n), (W a, W n)] = ⟨0, 0⟩ := by
    apply extendMemory_eq_zero
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · rcases hs with rfl | le
      · exact Or.inl rfl
      · right; apply ceil32_mono; simpa only [eb, en] using le
    · right; apply ceil32_mono; simpa only [ea, en] using ht
  have step := mcopy hf (message := msg) (memory := mem) (gas := gas) (rest := rest)
    (state := st) (substate := ss) (returnData := rd) (destination := W a)
    (source := W b) (length := W n) op.lt op.byte (by rw [hx, en]; exact hg)
  rw [hx, ea, eb, en] at step
  exact step

structure TailAt (c : ByteArray) (p : Nat) : Prop where
  lab : ByteOp c p 0x5b
  len : Imm c (p+1) 1 136
  size : ByteOp c (p+3) 0x36
  buf : Imm c (p+4) 2 1632
  clr : ByteOp c (p+7) 0x37
  left : Access c (p+8) 1824 0x51
  src : Access c (p+12) 1792 0x51
  dst : Imm c (p+16) 2 1632
  copy : ByteOp c (p+19) 0x5e
  suffix : Imm c (p+20) 1 31
  index : Access c (p+22) 1824 0x51
  base : Imm c (p+26) 2 1632
  addOp : ByteOp c (p+29) 1
  byteStore : ByteOp c (p+30) 0x53
  last : Access c (p+31) 1736 0x51
  bit : Imm c (p+35) 1 128
  setBit : ByteOp c (p+37) 0x17
  store : Access c (p+38) 1736 0x52

def cleared (m : ByteArray) := memoryWrite m 1632 (zeros 136)

def copied (m : ByteArray) (s n : Nat) :=
  memoryWrite (cleared m) 1632 (memoryReadBytes (cleared m) s n)

def marked (m : ByteArray) (s n : Nat) :=
  memoryWrite (copied m s n) (1632+n) ⟨#[31]⟩

def padded (m : ByteArray) (s n : Nat) :=
  memoryWrite (marked m s n) 1736 (wordBytes (128 ||| read32 (marked m s n) 1736))

theorem zeros_size (n : Nat) : (zeros n).size = n := by simp [zeros, ByteArray.size]

theorem cleared_size (hm : 1920 ≤ mem.size) : (cleared mem).size = mem.size :=
  size_memoryWrite (by rw [zeros_size]; omega)

theorem tail_spec (hf : .dencun ≤ fork) (h : TailAt code o) {s n : Nat}
    (hd : msg.data.size < 2 ^ 256) (_hs : 1920 ≤ s) (hn : n < 136)
    (hu : s + n < 2 ^ 256) (hm : n = 0 ∨ s+n ≤ mem.size) (big : 1920 ≤ mem.size)
    (src : Holds mem 1792 (wordBytes (W s))) (left : Holds mem 1824 (wordBytes (W n)))
    (hr : rest.length + 3 ≤ STACK_LIMIT) (hg : 81 + 3 * wordCount n ≤ gas) :
    Hoare fork (At code msg o rest mem gas st ss rd)
      (At code msg (o+42) rest (padded mem s n) (gas - (81 + 3 * wordCount n)) st ss rd) := by
  have hc := cleared_size (mem := mem) (by omega)
  have fit : 1632 + (zeros 136).size ≤ mem.size := by rw [zeros_size]; omega
  have rs : read32 (cleared mem) 1792 = W s :=
    (src.memoryWrite_of_disjoint fit (Or.inr (by rw [zeros_size]; decide))).loadWord
  have rn := left.memoryWrite_of_disjoint fit (Or.inr (by rw [zeros_size]; decide))
  have rl : read32 (cleared mem) 1824 = W n := rn.loadWord
  have sz := read_size (mem := cleared mem) (s := s) (n := n) (by omega)
  have fit' : 1632 + (memoryReadBytes (cleared mem) s n).size ≤ (cleared mem).size := by omega
  have rl' : read32 (copied mem s n) 1824 = W n :=
    (rn.memoryWrite_of_disjoint fit' (Or.inr (by omega))).loadWord
  have cc : (copied mem s n).size = mem.size := (size_memoryWrite fit').trans hc
  have cm : (marked mem s n).size = mem.size :=
    (size_memoryWrite (by change 1632+n+1 ≤ (copied mem s n).size; omega)).trans cc
  have e : (add (W 1632) (W n)).toNat = 1632 + n := by
    unfold add W
    rw [← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have ex := extendMemory_of_le (start := add (W 1632) (W n)) (length := 1)
    (size := (copied mem s n).size) (by rw [e]; change 1632+n+1 ≤ _; omega)
  have f1 : fee 1 = 3 := rfl
  have f2 : fee 2 = 3 := rfl
  have f3 : wordFee 1824 = 6 := rfl
  have f4 : wordFee 1792 = 6 := rfl
  have f5 : wordFee 1736 = 6 := rfl
  have f6 : wordCount 136 = 5 := rfl
  refine Triple.seq (jumpdest h.lab.lt h.lab.byte (by omega)) ?_
  refine Triple.seq (h.len.run hf (by omega) (by omega)) ?_
  refine Triple.seq (calldatasize h.size.lt h.size.byte (by omega) (by simp; omega)) ?_
  refine Triple.seq (h.buf.run hf (by simp; omega) (by omega)) ?_
  refine Triple.seq (clear_copy h.clr hd (by decide) (by decide) (by omega) (by omega)) ?_
  refine Triple.seq (h.left.load hf (by decide) (by change 1824+32 ≤ (cleared mem).size; omega)
    (by omega) (by omega)) ?_
  refine Triple.seq (h.src.load hf (by decide) (by change 1792+32 ≤ (cleared mem).size; omega)
    (by simp; omega) (by omega)) ?_
  refine Triple.seq (h.dst.run hf (by simp; omega) (by omega)) ?_
  change Triple _ (At _ _ _ (W 1632 :: read32 (cleared mem) 1792 ::
    read32 (cleared mem) 1824 :: rest) (cleared mem) _ _ _ _) _
  rw [rs, rl]
  refine Triple.seq (copy_inside hf h.copy (by decide) (by omega) (by omega)
    (by omega) (by omega) (by omega)) ?_
  refine Triple.seq (h.suffix.run hf (by omega) (by omega)) ?_
  refine Triple.seq (h.index.load hf (by decide) (by change 1824+32 ≤ (copied mem s n).size; omega)
    (by simp; omega) (by omega)) ?_
  change Triple _ (At _ _ _ (read32 (copied mem s n) 1824 :: _) (copied mem s n) _ _ _ _) _
  rw [rl']
  refine Triple.seq (h.base.run hf (by simp; omega) (by omega)) ?_
  refine Triple.seq (add_rule h.addOp.lt h.addOp.byte (by omega)) ?_
  refine Triple.seq (mstore8 h.byteStore.lt h.byteStore.byte (by rw [ex]; dsimp; omega)) ?_
  rw [ex, e]
  change Triple _ (At _ _ _ rest (marked mem s n) _ _ _ _) _
  simp only [f1, f2, f3, f4, f6, Nat.add_zero]
  refine Triple.seq (h.last.load hf (by decide) (by omega) (by omega) (by omega)) ?_
  refine Triple.seq (h.bit.run hf (by simp; omega) (by omega)) ?_
  refine Triple.seq (or_rule h.setBit.lt h.setBit.byte (by omega)) ?_
  refine Triple.seq (h.store.store hf (by decide) (by omega) (by omega) (by omega)) ?_
  simp only [f1, f5, Nat.sub_sub]
  exact Triple.of_imp fun _ he => by convert he using 2 <;> first | rfl | omega

theorem or_last_byte (x : U256) (j : Nat) (hj : j < 32) :
    byteAtOrZero (wordBytes (128 ||| x)) j =
      (if j = 31 then 128 else 0) ||| byteAtOrZero (wordBytes x) j := by
  apply UInt8.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro t ht
  rw [UInt8.toBitVec_or, BitVec.getLsbD_or]
  have b (v : U256) : (byteAtOrZero (wordBytes v) j).toBitVec.getLsbD t =
      v.getLsbD (8 * (31 - j) + t) := word_bit v j t hj ht
  rw [b, b, BitVec.getLsbD_or]
  by_cases h : j = 31
  · subst j
    rw [ite_eq_left rfl, Nat.sub_self, Nat.mul_zero, Nat.zero_add]
    rfl
  · rw [ite_eq_right h]
    have z : (128 : U256).getLsbD (8 * (31 - j) + t) = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 128 < 2 ^ 8)
        (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [z]
    simp

theorem zeros_get (n j : Nat) (hj : j < n) : byteAtOrZero (zeros n) j = 0 := by
  rw [EthLib.Base.byteAtOrZero_eq_getD, Array.getD_eq_getD_getElem?,
    Array.getElem?_eq_getElem (show j < (zeros n).data.size by
      change j < (zeros n).size; rwa [zeros_size])]
  simp [zeros]

theorem pad_bytes {s n : Nat} (hs : 1920 ≤ s) (hn : n < 136) (hm : n = 0 ∨ s+n ≤ mem.size)
    (big : 1920 ≤ mem.size)
    (j : Nat) (hj : j < 136) :
    byteAtOrZero (padded mem s n) (1632 + j) =
      (if j = 135 then 128 else 0) |||
        (if j < n then byteAtOrZero mem (s + j) else if j = n then 31 else 0) := by
  have hc := cleared_size (mem := mem) (by omega)
  have f0 : 1632 + (zeros 136).size ≤ mem.size := by rw [zeros_size]; omega
  have f1 : n = 0 ∨ s+n ≤ (cleared mem).size := by omega
  have sz := read_size f1
  have f2 : 1632 + (memoryReadBytes (cleared mem) s n).size ≤ (cleared mem).size := by omega
  have cs : (copied mem s n).size = mem.size := (size_memoryWrite f2).trans hc
  have single : (⟨#[31]⟩ : ByteArray).size = 1 := rfl
  have f3 : 1632+n+(⟨#[31]⟩ : ByteArray).size ≤ (copied mem s n).size := by omega
  have ms : (marked mem s n).size = mem.size := (size_memoryWrite f3).trans cs
  have below : byteAtOrZero (marked mem s n) (1632+j) =
      if j < n then byteAtOrZero mem (s+j) else if j = n then 31 else 0 := by
    rw [marked, byteAtOrZero_memoryWrite f3, single]
    by_cases h : j = n
    · subst j
      rw [ite_eq_left (by omega), Nat.sub_self, ite_eq_right (by omega), ite_eq_left rfl]
      rfl
    rw [ite_eq_right (by omega), copied, byteAtOrZero_memoryWrite f2, sz]
    by_cases l : j < n
    · rw [ite_eq_left (by omega), Nat.add_sub_cancel_left,
        byteAtOrZero_memoryReadBytes (show s+n ≤ (cleared mem).size by omega),
        ite_eq_left l, cleared, byteAtOrZero_memoryWrite f0, zeros_size, ite_eq_right (by omega),
        ite_eq_left l]
    · rw [ite_eq_right (by omega), cleared, byteAtOrZero_memoryWrite f0, zeros_size,
        ite_eq_left (by omega), ite_eq_right l, ite_eq_right h]
      rw [Nat.add_sub_cancel_left, zeros_get _ _ hj]
  have fit : 1736 + 32 ≤ (marked mem s n).size := by omega
  unfold padded
  rw [byteAtOrZero_memoryWrite (by rw [size_wordBytes]; exact fit), size_wordBytes]
  split
  · rw [or_last_byte _ _ (by omega), read32_bytes fit, byteAtOrZero_memoryReadBytes fit,
      ite_eq_left (show 1632+j-1736 < 32 by omega),
      show 1736 + (1632 + j - 1736) = 1632 + j by omega, below]
    simp only [show 1632 + j - 1736 = 31 ↔ j = 135 by omega]
  · rw [below, ite_eq_right (show j ≠ 135 by omega), UInt8.zero_or]

theorem tail_input {m : ByteArray} {s n k : Nat} (hs : 1920 ≤ s)
    (hn : n < 136) (hk : k+n = m.size) (hm : Placed mem s (memoryReadBytes m k n))
    (big : 1920 ≤ mem.size)
    (j : Nat) (hj : j < 136) :
    byteAtOrZero (padded mem s n) (1632+j) =
      byteAtOrZero m (k+j) ^^^ (if j = n then 31 else 0) ^^^ (if j = 135 then 128 else 0) := by
  have sz := size_memoryReadBytes hk.le
  have fit : n = 0 ∨ s+n ≤ mem.size := by
    by_cases h : n = 0
    · exact Or.inl h
    · have f := (hm (by omega)).1
      omega
  rw [pad_bytes hs hn fit big j hj]
  by_cases h : j < n
  · have eq := (hm (by omega)).byteAtOrZero_eq (i := j) (by omega)
    rw [byteAtOrZero_memoryReadBytes hk.le, ite_eq_left h] at eq
    rw [ite_eq_left h, eq, ite_eq_right (show j ≠ 135 by omega), ite_eq_right (show j ≠ n by omega)]
    simp
  · rw [ite_eq_right h, EthLib.Base.byteAtOrZero_of_size_le (by omega)]
    split_ifs <;> decide

private def spread (v : UInt8) (p : Nat) : UInt64 :=
  v.toUInt64 <<< (8 * (p%8)).toUInt64

private theorem spread_bit (v : UInt8) (p z : Nat) (hz : z < 64) :
    (spread v p).toBitVec.getLsbD z =
      (decide (z / 8 = p % 8) && v.toNat.testBit (z % 8)) := by
  have e : (8 * (p%8)).toUInt64.toBitVec.toNat % 64 = 8 * (p%8) := by simp; omega
  rw [spread, UInt64.toBitVec_shiftLeft, BitVec.shiftLeft_eq', BitVec.toNat_umod,
    show (64 : BitVec 64).toNat = 64 from rfl, e, BitVec.getLsbD_shiftLeft,
    UInt8.toBitVec_toUInt64, BitVec.getLsbD_setWidth]
  by_cases h : z / 8 = p % 8
  · simp only [decide_eq_true hz, decide_eq_true h, decide_eq_false (show ¬z < 8*(p%8) by omega),
      show z - 8*(p%8) = z%8 by omega, decide_eq_true (show z%8 < 64 by omega),
      Bool.not_false, Bool.true_and]
    rfl
  · by_cases lo : z < 8*(p%8)
    · simp [lo, h]
    · rw [BitVec.getLsbD_of_ge v.toBitVec _ (by omega)]
      simp [h]

private theorem injected_bit (v : UInt8) (p i z : Nat) (hz : z < 64) :
    (if i = p / 8 then spread v p else 0).toBitVec.getLsbD z =
      (if 8*i + z/8 = p then v else 0).toBitVec.getLsbD (z%8) := by
  by_cases a : i = p/8
  · rw [ite_eq_left a, spread_bit _ _ _ hz]
    by_cases b : z/8 = p%8
    · rw [ite_eq_left (by omega), decide_eq_true b, Bool.true_and]
      rfl
    · rw [ite_eq_right (by omega), decide_eq_false b]
      simp
  · rw [ite_eq_right a, ite_eq_right (by omega)]
    simp

theorem absorb_tail {m : ByteArray} {s n k : Nat} (hs : 1920 ≤ s)
    (hn : n < 136) (hk : k+n = m.size) (hm : Placed mem s (memoryReadBytes m k n))
    (big : 1920 ≤ mem.size)
    (A : State) :
    Internal.absorbBlock 136 A (Internal.laneAt (padded mem s n)) 1632 =
      Internal.xorBlockByte 136
        (Internal.xorBlockByte 136 (Internal.absorbBlock 136 A (Internal.laneAt m) k)
          n 31) 135 128 := by
  have lane (i : Fin 25) :
      Internal.blockLane 136 (Internal.laneAt (padded mem s n)) 1632 i.val =
      Internal.blockLane 136 (Internal.laneAt m) k i.val ^^^
        (if i.val = n/8 then spread 31 n else 0) ^^^
        (if i.val = 135/8 then spread 128 135 else 0) := by
    unfold Internal.blockLane
    by_cases hi : 8*i.val + 8 ≤ 136
    · rw [ite_eq_left hi, ite_eq_left hi]
      apply UInt64.toBitVec_inj.mp
      apply BitVec.eq_of_getLsbD_eq
      intro z hz
      simp only [UInt64.toBitVec_xor, BitVec.getLsbD_xor, injected_bit _ _ _ _ hz,
        Internal.laneAt_testBit _ _ _ hz, Nat.add_assoc]
      rw [tail_input hs hn hk hm big _ (by omega)]
      simp only [← UInt8.toNat_toBitVec, UInt8.toBitVec_xor,
        BitVec.testBit_toNat, BitVec.getLsbD_xor]
    · rw [ite_eq_right hi, ite_eq_right hi, ite_eq_right (by omega), ite_eq_right (by omega)]
      simp
  have get (b : ByteArray) (start : Nat) (i : Fin 25) :
      (Internal.absorbBlock 136 A (Internal.laneAt b) start).get i =
        A.get i ^^^ Internal.blockLane 136 (Internal.laneAt b) start i.val := by
    fin_cases i <;> rfl
  apply State.ext_get
  intro i
  simp only [Internal.xorBlockByte, ite_eq_left (show 8*(n/8)+8 ≤ 136 by omega),
    ite_eq_left (show 8*(135/8)+8 ≤ 136 by decide), State.get_xorLane, get, lane, spread]
  split_ifs <;> simp only [UInt64.xor_zero, UInt64.xor_assoc]

abbrev Slot (m : ByteArray) (a x : Nat) := Holds m a (wordBytes (W x))

structure GoAt (c : ByteArray) (p d : Nat) (b : UInt8) : Prop where
  arg : Imm c p 2 d
  op : ByteOp c (p+3) b
  valid : Dest c d
  fit : d < 65536

theorem GoAt.run {d : Nat} (h : GoAt code o d 0x56) (hf : .dencun ≤ fork)
    (hr : rest.length < STACK_LIMIT) (hg : 11 ≤ gas) :
    Hoare fork (At code msg o rest mem gas st ss rd)
      (At code msg d rest mem (gas-11) st ss rd) := by
  have ed : (W d).toNat = d := Nat.mod_eq_of_lt (by have := h.fit; omega)
  refine Triple.seq (h.arg.run hf hr (by change 3 ≤ _; omega)) ?_
  rw [show fee 2 = 3 from rfl]
  refine Triple.seq (Logic.jump h.op.lt h.op.byte (by omega) (by rw [ed]; exact h.valid)) ?_
  rw [ed, Nat.sub_sub]
  exact Triple.of_imp fun _ a => a

theorem GoAt.branch {d : Nat} (h : GoAt code o d 0x57) (hf : .dencun ≤ fork)
    (hr : rest.length + 2 ≤ STACK_LIMIT) (hg : 13 ≤ gas) {x : U256}
    {P : Prop} [Decidable P] (hx : x = if P then 1 else 0) :
    Hoare fork (At code msg o (x :: rest) mem gas st ss rd)
      (At code msg (if P then d else o+4) rest mem (gas-13) st ss rd) := by
  have ed : (W d).toNat = d := Nat.mod_eq_of_lt (by have := h.fit; omega)
  refine Triple.seq (h.arg.run hf (by simp; omega) (by change 3 ≤ _; omega)) ?_
  rw [show fee 2 = 3 from rfl, hx]
  by_cases hp : P
  · rw [ite_eq_left hp, ite_eq_left hp]
    refine Triple.seq (jumpi_taken h.op.lt h.op.byte (by omega) (by decide)
      (by rw [ed]; exact h.valid)) ?_
    rw [ed, Nat.sub_sub]
    exact Triple.of_imp fun _ a => a
  · rw [ite_eq_right hp, ite_eq_right hp]
    refine Triple.seq (jumpi_zero h.op.lt h.op.byte (by omega)) ?_
    rw [Nat.sub_sub]
    exact Triple.of_imp fun _ a => a

structure ShortAt (c : ByteArray) (p a d : Nat) : Prop where
  len : Imm c p 1 136
  load : Access c (p+2) a 0x51
  ltOp : ByteOp c (p+6) 0x10
  jump : GoAt c (p+7) d 0x57

theorem ShortAt.run {a n d : Nat} (h : ShortAt code o a d) (hf : .dencun ≤ fork)
    (ha : 256 ≤ a) (hu : a ≤ 1888) (hn : n < 2 ^ 256)
    (slot : Slot mem a n) (hr : rest.length + 2 ≤ STACK_LIMIT) (hg : 25 ≤ gas) :
    Hoare fork (At code msg o rest mem gas st ss rd)
      (At code msg (if n < 136 then d else o+11) rest mem (gas-25) st ss rd) := by
  have bw : width a = 2 := by unfold width; split_ifs <;> omega
  have fit := slot.1
  rw [size_wordBytes] at fit
  refine Triple.seq (h.len.run hf (by omega) (by change 3 ≤ _; omega)) ?_
  rw [show fee 1 = 3 from rfl]
  refine Triple.seq (h.load.load hf (by omega) fit (by simp; omega)
    (by rw [wordFee, bw]; change 6 ≤ _; omega)) ?_
  rw [show read32 mem a = W n from slot.loadWord, nextWord, wordFee, bw, show fee 2 = 3 from rfl]
  refine Triple.seq (lt_rule h.ltOp.lt h.ltOp.byte (by omega)) ?_
  refine Triple.seq (h.jump.branch hf hr (by omega) (P := n < 136) ?_) ?_
  · rw [lessThan, show (W n).toNat = n from Nat.mod_eq_of_lt hn]; rfl
  · simp only [Nat.sub_sub]
    exact Triple.of_imp fun _ e => e

def put (m : ByteArray) (a x : Nat) := memoryWrite m a (wordBytes (W x))

structure AdvanceAt (c : ByteArray) (p a : Nat) (inc : Bool) : Prop where
  len : Imm c (if inc then p+4 else p) 1 136
  load : Access c (if inc then p else p+2) a 0x51
  op : ByteOp c (p+6) (if inc then 1 else 3)
  store : Access c (p+7) a 0x52

theorem AdvanceAt.run {a n : Nat} {inc : Bool} (h : AdvanceAt code o a inc)
    (hf : .dencun ≤ fork) (ha : 256 ≤ a) (hu : a ≤ 1888)
    (hn : n < 2 ^ 256) (hd : inc = false → 136 ≤ n)
    (slot : Slot mem a n) (hr : rest.length + 2 ≤ STACK_LIMIT) (hg : 18 ≤ gas) :
    Hoare fork (At code msg o rest mem gas st ss rd)
      (At code msg (o+11) rest (put mem a (if inc then n+136 else n-136))
        (gas-18) st ss rd) := by
  have bw : width a = 2 := by unfold width; split_ifs <;> omega
  have ft : wordFee a = 6 := by rw [wordFee, bw]; rfl
  have ft' : fee 1 = 3 := rfl
  have fit := slot.1
  rw [size_wordBytes] at fit
  have eq : read32 mem a = W n := slot.loadWord
  cases inc
  · refine Triple.seq (h.len.run hf (by omega) (by omega)) ?_
    refine Triple.seq (h.load.load hf (by omega) fit (by simp; omega) (by omega)) ?_
    rw [eq, nextWord, bw]
    refine Triple.seq (sub_rule h.op.lt h.op.byte (by omega)) ?_
    have es : sub (W n) (W 136) = W (n - 136) := by
      have l := hd rfl
      have en : (W n).toNat = n := Nat.mod_eq_of_lt hn
      apply BitVec.eq_of_toNat_eq
      rw [sub, BitVec.toNat_sub_of_le (by rw [BitVec.le_def, en]; exact l), en,
        show (W (n-136)).toNat = n-136 from Nat.mod_eq_of_lt (by omega)]
      rfl
    rw [es]
    refine Triple.seq (h.store.store hf (by omega) fit (by omega) (by omega)) ?_
    simp only [Nat.sub_sub, ft, ft', nextWord, bw]
    exact Triple.of_imp fun _ e => e
  · refine Triple.seq (h.load.load hf (by omega) fit (by omega) (by omega)) ?_
    rw [eq, nextWord, bw]
    refine Triple.seq (h.len.run hf (by simp; omega) (by omega)) ?_
    refine Triple.seq (add_rule h.op.lt h.op.byte (by omega)) ?_
    rw [show add (W 136) (W n) = W (n+136) by unfold add W; rw [BitVec.add_comm, BitVec.ofNat_add]]
    refine Triple.seq (h.store.store hf (by omega) fit (by omega) (by omega)) ?_
    simp only [Nat.sub_sub, ft, ft', nextWord, bw]
    exact Triple.of_imp fun _ e => e

structure Outside (m b : ByteArray) : Prop where
  size : b.size = m.size
  bank : ∀ A, Bank m A → Bank b A
  frame : Frame 1792 m b

theorem Outside.write {m b v : ByteArray} {a : Nat} (h : Outside m b)
    (lo : 800 ≤ a) (hi : a + v.size ≤ 1792) (hm : 1920 ≤ m.size) :
    Outside m (memoryWrite b a v) := by
  have fit : a + v.size ≤ b.size := by rw [h.size]; omega
  refine ⟨(size_memoryWrite fit).trans h.size, ?_, ?_⟩
  · intro A ha i
    exact (h.bank A ha i).memoryWrite_of_disjoint fit (Or.inl (by rw [size_wordBytes]; omega))
  · intro s bs hs hb
    exact (h.frame s bs hs hb).memoryWrite_of_disjoint fit (Or.inr (by omega))

theorem outside_self (m : ByteArray) : Outside m m :=
  ⟨rfl, fun _ h => h, fun _ _ _ h => h⟩

theorem padded_outside {s n : Nat} (_hs : 1920 ≤ s) (hn : n < 136) (hm : n = 0 ∨ s+n ≤ mem.size)
    (big : 1920 ≤ mem.size) :
    Outside mem (padded mem s n) := by
  have hc := cleared_size (mem := mem) (by omega)
  apply Outside.write _ (by decide) (by rw [size_wordBytes]; decide) (by omega)
  apply Outside.write _ (by omega) (by change 1632+n+1 ≤ 1792; omega) (by omega)
  apply Outside.write _ (by decide) (by rw [read_size (by omega)]; omega) (by omega)
  exact (outside_self _).write (by decide) (by rw [zeros_size]; decide) (by omega)

theorem Bank.put {a x : Nat} {A : State} (h : Bank mem A)
    (lo : 800 ≤ a) (hi : a+32 ≤ mem.size) : Bank (put mem a x) A :=
  fun i => (h i).memoryWrite_of_disjoint (by rw [size_wordBytes]; exact hi)
    (Or.inl (by rw [size_wordBytes]; omega))

theorem put_size {a x : Nat} (hi : a+32 ≤ mem.size) : (put mem a x).size = mem.size :=
  size_memoryWrite (by rw [size_wordBytes]; exact hi)

theorem put_slot {a x : Nat} (hi : a+32 ≤ mem.size) : Slot (put mem a x) a x :=
  holds_memoryWrite (by rw [size_wordBytes]; exact hi)

theorem put_frame {a x b : Nat} (hi : a+32 ≤ mem.size) (le : a+32 ≤ b) :
    Frame b mem (put mem a x) :=
  fun s _ hs h => h.memoryWrite_of_disjoint (by rw [size_wordBytes]; exact hi)
    (Or.inr (by rw [size_wordBytes]; omega))

structure AbsorbAt (c : ByteArray) (p entry : Nat) : Prop where
  lab : ByteOp c p 0x5b
  test : ShortAt c (p+1) 1824 (p+26)
  len : Imm c (p+12) 1 136
  src : Access c (p+14) 1792 0x51
  dst : Imm c (p+18) 2 1632
  copy : ByteOp c (p+21) 0x5e
  goMix : GoAt c (p+22) (p+68) 0x56
  tail : TailAt c (p+26)
  mix : ByteOp c (p+68) 0x5b
  lanes : ∀ i < 17, MixAt c (mixPC (p+69) i) i
  call : PermCall c (p+1564) entry
  stop : ShortAt c (p+1572) 1824 (p+1609)
  inc : AdvanceAt c (p+1583) 1792 true
  dec : AdvanceAt c (p+1594) 1824 false
  back : GoAt c (p+1605) p 0x56

def fill (m : ByteArray) (s : Nat) := memoryWrite m 1632 (memoryReadBytes m s 136)

theorem AbsorbAt.full {p s : Nat} (h : AbsorbAt code o p) (hf : .dencun ≤ fork)
    (hs : Slot mem 1792 s) (hm : 1920 ≤ mem.size) (hu : s < 2 ^ 256)
    (fit : s+136 ≤ mem.size) (hr : rest.length+3 ≤ STACK_LIMIT) (hg : 41 ≤ gas) :
    Hoare fork (At code msg (o+12) rest mem gas st ss rd)
      (At code msg (o+68) rest (fill mem s) (gas-41) st ss rd) := by
  have a : fee 1 = 3 := rfl
  have b : fee 2 = 3 := rfl
  have c : wordFee 1792 = 6 := rfl
  have d : wordCount 136 = 5 := rfl
  refine Triple.seq (h.len.run hf (by omega) (by omega)) ?_
  refine Triple.seq (h.src.load hf (by decide) (by omega) (by simp; omega) (by omega)) ?_
  rw [show read32 mem 1792 = W s from hs.loadWord]
  refine Triple.seq (h.dst.run hf (by simp; omega) (by omega)) ?_
  refine Triple.seq (copy_inside hf h.copy (by decide) hu (by decide)
    (Or.inr fit) (by omega) (by omega)) ?_
  refine Triple.seq (h.goMix.run hf (by omega) (by omega)) ?_
  simp only [Nat.sub_sub, a, b, c, d]
  exact Triple.of_imp fun _ e => e

theorem fill_eq {m : ByteArray} {s k : Nat} (hs : 1920 ≤ s) (hm : Holds mem s m)
    (hk : k+136 ≤ m.size) (A : State) :
    Internal.absorbBlock 136 A (Internal.laneAt (fill mem (s+k))) 1632 =
      Internal.absorbBlock 136 A (Internal.laneAt m) k := by
  have fit := hm.1
  have win := hm.read hk
  have sz := size_memoryReadBytes hk
  have copied' : Holds (fill mem (s+k)) 1632 (memoryReadBytes m k 136) := by
    have e := win.2
    rw [sz] at e
    unfold fill
    rw [e]
    exact holds_memoryWrite (by omega)
  apply absorbBlock_congr_read
  intro i hi
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro z hz
  have b := copied'.byteAtOrZero_eq (i := 8*i+z/8) (by omega)
  rw [byteAtOrZero_memoryReadBytes hk, ite_eq_left (by omega)] at b
  rw [Internal.laneAt_testBit _ _ _ hz, Internal.laneAt_testBit _ _ _ hz, Nat.add_assoc,
    Nat.add_assoc k, b]

def initShake (m : ByteArray) : State :=
  Id.run (Internal.spongeAbsorb (fun A => pure (keccakF A)) RATE_256 31 m.size
    (Internal.laneAt m))

/-- Finish the remaining full blocks from offset k, then apply both padding bytes. -/
def remaining (m : ByteArray) (k j : Nat) (A : State) : State :=
  let B := Id.run (Internal.absorbBlocks (fun S => pure (keccakF S)) 136
    (Internal.laneAt m) j k A)
  let C := Internal.absorbBlock 136 B (Internal.laneAt m) (136 * (m.size / 136))
  keccakF (Internal.xorBlockByte 136 (Internal.xorBlockByte 136 C (m.size % 136) 31) 135 128)

def absorbCost (n : Nat) := 54580 * (n/136) + 54573 + 3 * wordCount (n%136)

set_option maxHeartbeats 1400000 in
theorem absorb_loop_spec {p s : Nat} {m : ByteArray} (hf : .dencun ≤ fork)
    (h : AbsorbAt code o p) (hp : PermAt code p msg st ss rd) (hd : msg.data.size < 2 ^ 256)
    (hs : 1920 ≤ s) (hu : s + m.size < 2 ^ 256) (data : Placed mem s m)
    (big : 1920 ≤ mem.size)
    (zero : Bank mem State.zero) (src : Slot mem 1792 s) (left : Slot mem 1824 m.size)
    (hr : rest.length+20 ≤ STACK_LIMIT) (hg : absorbCost m.size ≤ gas) :
    Hoare fork (At code msg o rest mem gas st ss rd) (fun e => ∃ b,
      At code msg (o+1609) rest b (gas-absorbCost m.size) st ss rd e ∧
      b.size = mem.size ∧ Bank b (initShake m) ∧ Frame 1856 mem b) := by
  let r := m.size % 136
  let g := gas - absorbCost m.size
  let fuel := fun j => g + 54580*j + 54573 + 3*wordCount r
  let I := fun j e => ∃ b k A,
    At code msg o rest b (fuel j) st ss rd e ∧
    b.size = mem.size ∧ Frame 1856 mem b ∧ Bank b A ∧
    Slot b 1792 (s+k) ∧ Slot b 1824 (m.size-k) ∧
    k + 136*j + r = m.size ∧ remaining m k j A = initShake m
  have fit : m.size = 0 ∨ s + m.size ≤ mem.size := by
    by_cases z : m.size = 0
    · exact Or.inl z
    · exact Or.inr (data z).1
  have rlt : r < 136 := Nat.mod_lt _ (by decide)
  have body : ∀ j, Hoare fork (I (j+1)) (I j) := by
    rintro j e ⟨b, k, A, he, bs, fr, ba, src', left', hk, goal⟩
    have old := fr s m (by omega) (data (by omega))
    have cover : s+k+136 ≤ b.size := by omega
    have out : Outside b (fill b (s+k)) :=
      (outside_self _).write (by decide) (by rw [size_memoryReadBytes cover]; decide) (by omega)
    have enough : 54580 ≤ fuel (j+1) := by unfold fuel; omega
    have cb : 1920 ≤ (fill b (s+k)).size := by rw [out.size]; omega
    have long : ¬m.size-k < 136 := by omega
    obtain ⟨e1, t1, a1⟩ := jumpdest h.lab.lt h.lab.byte (by omega) e he
    obtain ⟨e2, t2, a2⟩ := h.test.run hf (by decide) (by decide) (by omega)
      left' (by omega) (by omega) e1 a1
    rw [ite_eq_right long] at a2
    obtain ⟨e3, t3, a3⟩ := h.full hf src' (by omega) (by omega) cover (by omega) (by omega) e2 a2
    obtain ⟨e4, t4, b4, a4, sz, bank, keep⟩ := mix_spec hf h.mix h.lanes h.call hp
      (out.bank A ba) cb hr (by omega) e3 a3
    rw [fill_eq hs old (by omega)] at bank
    rw [out.size] at sz
    have kept : Frame 1792 b b4 := fun u y l a => keep u y (by omega) (out.frame u y l a)
    have l4 := kept _ _ (by decide) left'
    obtain ⟨e5, t5, a5⟩ := h.stop.run hf (by decide) (by decide) (by omega)
      l4 (by omega) (by omega) e4 a4
    rw [ite_eq_right long] at a5
    obtain ⟨e6, t6, a6⟩ := h.inc.run hf (by decide) (by decide) (by omega) (by simp)
      (kept _ _ (by decide) src') (by omega) (by omega) e5 a5
    let b6 := put b4 1792 (s+k+136)
    have sz6 : b6.size = b4.size := put_size (by omega)
    have l6 : Slot b6 1824 (m.size-k) :=
      put_frame (b := 1824) (by omega) (by decide) _ _ (by decide) l4
    obtain ⟨e7, t7, a7⟩ := h.dec.run hf (by decide) (by decide) (by omega) (by omega)
      l6 (by omega) (by omega) e6 a6
    obtain ⟨z, t8, az⟩ := h.back.run hf (by omega) (by omega) e7 a7
    have eq : fuel (j+1)-1-25-41-54441-25-18-18-11 = fuel j := by unfold fuel; omega
    rw [eq] at az
    have sz7 : (put b6 1824 (m.size-k-136)).size = b6.size := put_size (by omega)
    refine ⟨z, ((((((t1.trans t2).trans t3).trans t4).trans t5).trans t6).trans t7).trans t8,
      put b6 1824 (m.size-k-136), k+136, _, az, by omega, ?_,
      (bank.put (by decide) (by omega)).put (by decide) (by change 1824+32 ≤ b6.size; omega),
      ?_, ?_, by omega, ?_⟩
    · intro u y l a
      apply put_frame (by omega) (b := 1856) (by decide) _ _ l
      apply put_frame (by omega) (b := 1856) (by decide) _ _ l
      exact kept u y (by omega) (fr u y l a)
    · rw [← Nat.add_assoc]
      have ins : Slot b6 1792 (s+k+136) := put_slot (by omega)
      exact ins.memoryWrite_of_disjoint (by rw [size_wordBytes]; omega)
        (Or.inl (by rw [size_wordBytes]))
    · rw [← Nat.sub_sub]
      exact put_slot (by omega)
    · exact goal
  have first : ∀ e, At code msg o rest mem gas st ss rd e → I (m.size/136) e := by
    intro e he
    have eq : fuel (m.size/136) = gas := by unfold fuel g r; unfold absorbCost at *; omega
    refine ⟨mem, 0, State.zero, eq.symm ▸ he, rfl, fun _ _ _ a => a, zero, src, left, ?_, ?_⟩
    · unfold r; omega
    · rfl
  refine Triple.seq (Triple.of_imp first) (Triple.loop (I := I) body ?_ _)
  rintro e ⟨b, k, A, he, bs, fr, ba, src', left', hk, goal⟩
  have short : m.size-k < 136 := by omega
  have enough : 54573 + 3*wordCount (m.size-k) ≤ fuel 0 := by
    rw [show m.size-k = r by omega]; unfold fuel; omega
  have out := padded_outside (mem := b) (s := s+k) (n := m.size-k)
    (by omega) short (by omega) (by omega)
  obtain ⟨e1, t1, a1⟩ := jumpdest h.lab.lt h.lab.byte (by omega) e he
  obtain ⟨e2, t2, a2⟩ := h.test.run hf (by decide) (by decide) (by omega)
    left' (by omega) (by omega) e1 a1
  rw [ite_eq_left short] at a2
  obtain ⟨e3, t3, a3⟩ := tail_spec hf h.tail hd (by omega) short (by omega)
    (by omega) (by omega) src' left' (by omega) (by omega) e2 a2
  obtain ⟨e4, t4, b4, a4, sz, bank, keep⟩ := mix_spec hf h.mix h.lanes h.call hp
    (out.bank A ba) (by rw [out.size]; omega) hr (by omega) e3 a3
  have win : Placed b (s+k) (memoryReadBytes m k (m.size-k)) := by
    intro ne
    rw [size_memoryReadBytes (by omega)] at ne
    exact (fr s m (by omega) (data (by omega))).read (by omega)
  rw [absorb_tail (by omega) short (by omega) win (by omega)] at bank
  rw [out.size] at sz
  have kept : Frame 1792 b b4 := fun u y l a => keep u y (by omega) (out.frame u y l a)
  obtain ⟨z, t5, az⟩ := h.stop.run hf (by decide) (by decide) (by omega)
    (kept _ _ (by decide) left') (by omega) (by omega) e4 a4
  have eq : fuel 0-1-25-(81+3*wordCount (m.size-k))-54441-25 = g := by
    rw [show m.size-k = r by omega]; unfold fuel; omega
  rw [ite_eq_left short, eq] at az
  refine ⟨z, (((t1.trans t2).trans t3).trans t4).trans t5, b4, az, sz.trans bs, ?_,
    fun u y l a => kept u y (by omega) (fr u y l a)⟩
  rw [← goal]
  have atEnd : k = 136*(m.size/136) := by unfold r at hk; omega
  rw [show m.size-k = m.size%136 by omega, atEnd] at bank
  exact bank

end EvmShakeSlhDsa.Shake256.Proofs
