import EvmShakeSlhDsa.Shake256.Proofs.Absorb

/-!
Squeeze the requested bytes under FIPS 202 Algorithm 8, steps 7 to 10.

Each MCOPY pays for its words and any additional memory, as in EIP-5656.
-/

namespace EvmShakeSlhDsa.Shake256.Proofs

open EthLib.Base (Fork U256)
open EthLib.Execution.Evm EthLib.Execution.Evm.Logic

variable {fork : Fork} {code mem rd : ByteArray} {msg : Message fork}
  {st : EthLib.Execution.State.TransactionState} {ss : Substate}
  {o gas : Nat} {rest : List U256}

open EthLib.Cryptography.Hash.Keccak
open EthLib.Base (byteAtOrZero)

def extractPC (p i : Nat) : Nat :=
  p + 80 * i + (if i = 0 then 0 else if i ≤ 8 then 3 * i - 1 else 4 * i - 9)

-- Only the first lane uses PUSH0.
def extractFee (i : Nat) := 117 * i - 1

structure ExtractAt (c : ByteArray) (p i : Nat) : Prop where
  load : Access c p (32 * i) 0x51
  rev : Holds c (nextWord p (32 * i)) revBytes
  push : Imm c (nextWord p (32 * i) + 73) 1 192
  shift : ByteOp c (nextWord p (32 * i) + 75) 0x1b
  store : Access c (nextWord p (32 * i) + 76) (1632 + 8 * i) 0x52

def outWord (v : UInt64) := wordBytes (bitwiseShl 192 (reverseLane (wide v)))

theorem extract_one (hf : .dencun ≤ fork) {i : Nat} (hi : i < 17)
    (h : ExtractAt code (extractPC o i) i) {A : State} (hA : Bank mem A)
    (hm : 1920 ≤ mem.size) (hr : rest.length + 3 ≤ STACK_LIMIT)
    (hg : 1988 ≤ gas) :
    Hoare fork (At code msg (extractPC o i) rest mem (gas - extractFee i) st ss rd)
      (At code msg (extractPC o (i+1)) rest
        (memoryWrite mem (1632 + 8*i) (outWord (A.get ⟨i, by omega⟩)))
        (gas - extractFee (i+1)) st ss rd) := by
  have hc : .constantinople ≤ fork :=
    Nat.le_trans (by decide : Fork.constantinople.ctorIdx ≤ Fork.dencun.ctorIdx) hf
  have load : read32 mem (32 * i) = wide (A.get ⟨i, by omega⟩) := by
    have hh := hA ⟨i, by omega⟩
    rw [Nat.zero_add] at hh
    exact hh.loadWord
  have bw : width (1632 + 8 * i) = 2 := by unfold width; split_ifs <;> omega
  have stepGas : extractFee (i+1) = extractFee i + wordFee (32*i) + 99 + 3 + 3 + 6 := by
    have f : ∀ j : Fin 17, extractFee (j.val+1) =
        extractFee j.val + wordFee (32*j.val) + 99 + 3 + 3 + 6 := by decide +kernel
    exact f ⟨i, hi⟩
  have stepPc : extractPC o (i+1) =
      nextWord (nextWord (extractPC o i) (32*i) + 76) (1632 + 8*i) := by
    have f : ∀ j : Fin 17, extractPC 0 (j.val+1) =
        nextWord (nextWord (extractPC 0 j.val) (32*j.val) + 76) (1632 + 8*j.val) := by
      decide +kernel
    have e := f ⟨i, hi⟩
    simp only [nextWord, extractPC, Nat.zero_add, Nat.add_assoc] at e ⊢
    rw [e]
  have bound : extractFee (i+1) ≤ 1988 := by unfold extractFee; omega
  have fixed : wordFee (1632 + 8 * i) = 6 := by rw [wordFee, bw]; rfl
  refine Triple.seq (h.load.load hf (by omega) (by omega) (by omega) (by omega)) ?_
  rw [load]
  refine Triple.seq (rev64_spec hc h.rev hr (by omega)) ?_
  refine Triple.seq (h.push.run hf (by simp; omega) (by change 3 ≤ _; omega)) ?_
  rw [show fee 1 = 3 from rfl]
  refine Triple.seq (shl_rule hc h.shift.lt h.shift.byte (by omega)) ?_
  refine Triple.seq (h.store.store hf (by omega) (by omega) (by omega) (by omega)) ?_
  rw [stepPc, stepGas]
  simp only [Nat.sub_sub, fixed]
  exact Triple.of_imp fun _ he => he

def Produced (A : State) (m : ByteArray) (i : Nat) : Prop :=
  ∀ j < 8 * i, byteAtOrZero m (1632 + j) = A.byte j

theorem squeeze_extract_spec (hf : .dencun ≤ fork)
    (h : ∀ i < 17, ExtractAt code (extractPC o i) i) {A : State} (hA : Bank mem A)
    (hm : 1920 ≤ mem.size) (hr : rest.length + 3 ≤ STACK_LIMIT) (hg : 1988 ≤ gas) :
    Hoare fork (At code msg o rest mem gas st ss rd) (fun e => ∃ m,
      At code msg (o + 1419) rest m (gas - 1988) st ss rd e ∧ m.size = mem.size ∧
      Bank m A ∧ Frame 1792 mem m ∧ Produced A m 17) := by
  let I := fun i e => ∃ m,
    At code msg (extractPC o i) rest m (gas - extractFee i) st ss rd e ∧
    m.size = mem.size ∧ Bank m A ∧ Frame 1792 mem m ∧ Produced A m i
  have chain : Hoare fork (I 0) (I 17) := by
    refine Triple.chain (F := I) ?_
    rintro i hi e ⟨m, he, hs, ha, hp, hb⟩
    obtain ⟨z, reach, hz⟩ := extract_one hf hi (h i hi) ha (by omega) hr hg e he
    let v := A.get ⟨i, by omega⟩
    have sz : (outWord v).size = 32 := size_wordBytes _
    have fit : 1632 + 8*i + (outWord v).size ≤ m.size := by omega
    refine ⟨z, reach, _, hz, (size_memoryWrite fit).trans hs, ?_, ?_, ?_⟩
    · intro j
      exact (ha j).memoryWrite_of_disjoint fit (Or.inl (by rw [size_wordBytes]; omega))
    · intro s b hb' hsb
      exact (hp s b hb' hsb).memoryWrite_of_disjoint fit
        (Or.inr (by rw [outWord, size_wordBytes]; omega))
    · intro j hj
      rw [byteAtOrZero_memoryWrite fit]
      by_cases hj' : j < 8 * i
      · rw [ite_eq_right (by omega)]
        exact hb j hj'
      · rw [ite_eq_left (by omega), outWord, store_lane v _ (by omega), State.byte,
          show j / 8 = i by omega, show 1632 + j - (1632 + 8*i) = j % 8 by omega]
        rfl
  exact chain.consequence (fun e he =>
    ⟨mem, he, rfl, hA, fun _ _ _ a => a, fun j hj => by omega⟩) (fun _ hz => hz)

theorem slice_eq (m : ByteArray) (p n : Nat) :
    memoryReadBytes m p n = m.extract p (p+n) := by
  unfold memoryReadBytes
  split
  · subst n; simp
  · rfl

theorem take_byte (b m : ByteArray) {p n : Nat} (hs : p+n+1 ≤ m.size) :
    b ++ memoryReadBytes m p (n+1) =
      (b.push (byteAtOrZero m p)) ++ memoryReadBytes m (p+1) n := by
  have ep : b.push (byteAtOrZero m p) = b ++ m.extract p (p+1) := by
    rw [ByteArray.extract_add_one (by omega), EthLib.Base.byteAtOrZero, dite_eq_left (by omega)]
    rw [ByteArray.append_toByteArray_singleton]
  rw [ep, ByteArray.append_assoc, slice_eq, slice_eq, ByteArray.extract_append_extract,
    Nat.min_eq_left (by omega), Nat.max_eq_right (by omega), show p+1+n = p+(n+1) by omega]

theorem squeeze_part {m out : ByteArray} {A : State} (hb : Produced A m 17)
    (hm : 1920 ≤ m.size) (j n r : Nat) (hj : j < 136) (hn : j+n ≤ 136) (hr : 0 < r → j+n = 136) :
    Internal.squeezeBytes keccakF 136 (n+r) A j out =
      Internal.squeezeBytes keccakF 136 r (keccakF A) 0
        (out ++ memoryReadBytes m (1632+j) n) := by
  induction n generalizing j out with
  | zero =>
    simp only [Nat.zero_add, memoryReadBytes, ite_true, ByteArray.append_empty]
    by_cases h : r = 0
    · subst r; rfl
    · have e := hr (by omega)
      omega
  | succ n ih =>
    rw [show n+1+r = n+r+1 by omega, Internal.squeezeBytes, take_byte _ _ (by omega),
      hb j (by omega)]
    by_cases h : j+1 < 136
    · rw [ite_eq_left h]
      exact ih (j+1) h (by omega) (by omega)
    · have hn' : n = 0 := by omega
      subst n
      simp only [ite_eq_right h, Nat.zero_add, memoryReadBytes, ite_true, ByteArray.append_empty]
      split
      · subst r; rfl
      · rfl

def high (old d n : Nat) := if n = 0 then old else max old (ceil32 (d+n))

def growth (old d n : Nat) := memoryGasCost (high old d n) - memoryGasCost old

def grow (m : ByteArray) (d n : Nat) := memoryExtend m (high m.size d n - m.size)

theorem high_ge (old d n : Nat) : old ≤ high old d n := by unfold high; split <;> omega

theorem grow_size (m : ByteArray) (d n : Nat) : (grow m d n).size = high m.size d n := by
  rw [grow, size_memoryExtend]; have := high_ge m.size d n; omega

theorem high_aligned {old : Nat} (ha : old%32 = 0) (d n : Nat) :
    high old d n % 32 = 0 := by
  unfold high
  have := ceil32_mod (d+n)
  split <;> omega

theorem expand_one {d n : Nat} (hd : d < 2 ^ 256) (hn : n < 2 ^ 256)
    {sz : Nat} (ha : sz%32 = 0) :
    extendMemory sz [(W d, W n)] = ⟨growth sz d n, high sz d n - sz⟩ := by
  have ed : (W d).toNat = d := Nat.mod_eq_of_lt hd
  have en : (W n).toNat = n := Nat.mod_eq_of_lt hn
  by_cases z : n = 0
  · subst n
    rw [show W 0 = 0 from rfl, extendMemory_of_length_eq_zero]
    simp [growth, high]
  unfold growth high
  rw [ite_eq_right z]
  by_cases l : d+n ≤ sz
  · rw [extendMemory_of_le (by rw [ed,en]; exact l), Nat.max_eq_left (ceil32_le ha l)]
    simp
  · have nz : W n ≠ 0 := fun e => z (en.symm.trans (congrArg BitVec.toNat e))
    rw [extendMemory_of_lt ha nz (by rw [ed,en]; omega), ed, en,
      Nat.max_eq_right (by have := le_ceil32 (d+n); omega)]

def emitBytes (m : ByteArray) (d n : Nat) :=
  memoryWrite (grow m d n) d (memoryReadBytes m 1632 n)

theorem emit_copy {d n : Nat} (hf : .dencun ≤ fork) (op : ByteOp code o 0x5e)
    (hd : 1920 ≤ d) (hu : d+n < 2 ^ 256) (hn : 0 < n) (hl : n ≤ 136)
    (hm : 1920 ≤ mem.size) (ha : mem.size%32 = 0)
    (hg : 3 + 3*wordCount n + growth mem.size d n ≤ gas) :
    Hoare fork (At code msg o (W d :: W 1632 :: W n :: rest) mem gas st ss rd)
      (At code msg (o+1) rest (emitBytes mem d n)
        (gas - (3 + 3*wordCount n + growth mem.size d n)) st ss rd) := by
  have ed : (W d).toNat = d := Nat.mod_eq_of_lt (by omega)
  have en : (W n).toNat = n := Nat.mod_eq_of_lt (by omega)
  have nz : W n ≠ 0 := by intro e; rw [e] at en; change 0 = n at en; omega
  have hx : extendMemory mem.size [(W 1632, W n), (W d, W n)] =
      ⟨growth mem.size d n, high mem.size d n - mem.size⟩ := by
    rw [extendMemory_eq_largest (r := (W d, W n)) (by simp) nz]
    · exact expand_one (by omega) (by omega) ha
    · intro q hq _
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · change 1632 + (W n).toNat ≤ (W d).toNat + (W n).toNat
        rw [ed]; omega
      · exact Nat.le_refl _
  have fit : 1632+n ≤ mem.size := by omega
  have held : Holds mem 1632 (memoryReadBytes mem 1632 n) := by
    simpa using (holds_self mem).read fit
  have keep := (held.memoryExtend (high mem.size d n - mem.size)).2
  rw [size_memoryReadBytes fit] at keep
  have step := mcopy hf (message := msg) (memory := mem) (gas := gas) (rest := rest)
    (state := st) (substate := ss) (returnData := rd) (destination := W d)
    (source := W 1632) (length := W n) op.lt op.byte (by rw [hx, en]; exact hg)
  rw [hx, ed, en, show (W 1632).toNat = 1632 from rfl] at step
  dsimp only at step
  rw [keep] at step
  exact step

def Preserved (m b : ByteArray) (d n : Nat) : Prop :=
  ∀ s (v : ByteArray), 1920 ≤ s → (s + v.size ≤ d ∨ d+n ≤ s) → Holds m s v → Holds b s v

theorem emit_facts {d n : Nat} {out : ByteArray} {A : State}
    (hd : 1920 ≤ d) (hn : 0 < n) (hl : n ≤ 136) (hm : 1920 ≤ mem.size)
    (ha : Bank mem A) (ho : Placed mem d out) :
    let a := d+out.size
    let b := emitBytes mem a n
    b.size = high mem.size a n ∧ Bank b A ∧
    Holds b d (out ++ memoryReadBytes mem 1632 n) ∧
    Preserved mem b a n ∧
    (∀ p x, p+32 ≤ 1920 → Slot mem p x → Slot b p x) := by
  intro a b
  have sz := size_memoryReadBytes (show 1632+n ≤ mem.size by omega)
  have fit : a + (memoryReadBytes mem 1632 n).size ≤ (grow mem a n).size := by
    rw [grow_size, sz, high, ite_eq_right (by omega)]
    have := le_ceil32 (a+n); omega
  have pre (s : Nat) (v : ByteArray) (lo : s+v.size ≤ a) (h : Holds mem s v) :
      Holds b s v := (h.memoryExtend _).memoryWrite_of_disjoint fit (Or.inl lo)
  refine ⟨(size_memoryWrite fit).trans (grow_size _ _ _), ?_, ?_, ?_, ?_⟩
  · intro i
    exact pre _ _ (by rw [size_wordBytes]; unfold a; omega) (ha i)
  · apply Holds.append _ (holds_memoryWrite fit)
    by_cases hz : out.size = 0
    · change Holds b d out
      rw [ByteArray.size_eq_zero_iff.mp hz]
      apply holds_empty
      rw [show b.size = high mem.size a n from (size_memoryWrite fit).trans (grow_size _ _ _)]
      rw [grow_size] at fit
      unfold a at *
      omega
    · exact pre _ _ (by exact Nat.le_refl _) (ho hz)
  · intro s v _ hs hv
    exact (hv.memoryExtend _).memoryWrite_of_disjoint fit (by rw [sz]; exact hs)
  · intro p x hp hx
    exact pre _ _ (by rw [size_wordBytes]; unfold a; omega) hx

theorem high_split {m d n k : Nat} (h : k ≤ n) :
    high (high m d k) (d+k) (n-k) = high m d n := by
  by_cases z : k = 0
  · subst k; simp [high]
  by_cases eq : k = n
  · subst k; simp [high]
  have up := ceil32_mono (show d+k ≤ d+n by omega)
  simp only [high, ite_eq_right z, ite_eq_right (show n ≠ 0 by omega),
    ite_eq_right (show n-k ≠ 0 by omega), show d+k+(n-k) = d+n by omega]
  omega

theorem growth_split {m d n k : Nat} (h : k ≤ n) :
    growth m d n = growth m d k + growth (high m d k) (d+k) (n-k) := by
  unfold growth
  rw [high_split h]
  have a := memoryGasCost_mono (high_ge m d k)
  have b := memoryGasCost_mono (high_ge (high m d k) (d+k) (n-k))
  rw [high_split h] at b
  omega

structure EmptyAt (c : ByteArray) (p d : Nat) : Prop where
  load : Access c p 1888 0x51
  zero : ByteOp c (p+4) 0x15
  jump : GoAt c (p+5) d 0x57

theorem EmptyAt.run {d n : Nat} (h : EmptyAt code o d) (hf : .dencun ≤ fork)
    (hu : n < 2 ^ 256) (want : Slot mem 1888 n)
    (hr : rest.length+2 ≤ STACK_LIMIT) (hg : 22 ≤ gas) :
    Hoare fork (At code msg o rest mem gas st ss rd)
      (At code msg (if n = 0 then d else o+9) rest mem (gas-22) st ss rd) := by
  have fit := want.1
  rw [size_wordBytes] at fit
  refine Triple.seq (h.load.load hf (by decide) fit (by omega) (by change 6 ≤ _; omega)) ?_
  rw [show read32 mem 1888 = W n from want.loadWord, show wordFee 1888 = 6 from rfl]
  refine Triple.seq (iszero_rule h.zero.lt h.zero.byte (by omega)) ?_
  refine Triple.seq (h.jump.branch hf hr (by omega) (P := n = 0) ?_) ?_
  · have eq : W n = 0 ↔ n = 0 := by
      constructor
      · intro e
        exact (show (W n).toNat = n from Nat.mod_eq_of_lt hu).symm.trans (congrArg BitVec.toNat e)
      · intro e; subst n; rfl
    simp only [isZero, eq]
  · simp only [Nat.sub_sub]
    exact Triple.of_imp fun _ e => e

structure SqueezeAt (c : ByteArray) (p entry : Nat) : Prop where
  lab : ByteOp c p 0x5b
  empty : EmptyAt c (p+1) (p+1506)
  lanes : ∀ i < 17, ExtractAt c (extractPC (p+10) i) i
  short : ShortAt c (p+1429) 1888 (p+1493)
  len : Imm c (p+1440) 1 136
  src : Imm c (p+1442) 2 1632
  dst : Access c (p+1445) 1856 0x51
  copy : ByteOp c (p+1449) 0x5e
  dec : AdvanceAt c (p+1450) 1888 false
  inc : AdvanceAt c (p+1461) 1856 true
  stop : EmptyAt c (p+1472) (p+1506)
  call : PermCall c (p+1481) entry
  back : GoAt c (p+1489) p 0x56
  last : ByteOp c (p+1493) 0x5b
  want : Access c (p+1494) 1888 0x51
  buf : Imm c (p+1498) 2 1632
  dest : Access c (p+1501) 1856 0x51
  finalCopy : ByteOp c (p+1505) 0x5e

def takeCost (n : Nat) := if n < 136 then 19 + 3*wordCount n else 30

theorem SqueezeAt.copyOut {p d n : Nat} (h : SqueezeAt code o p) (hf : .dencun ≤ fork)
    (hd : 1920 ≤ d) (hu : d+n < 2 ^ 256) (hn : 0 < n)
    (ha : mem.size%32 = 0) (dst : Slot mem 1856 d) (want : Slot mem 1888 n)
    (hr : rest.length+3 ≤ STACK_LIMIT)
    (hg : takeCost n + growth mem.size d (min n 136) ≤ gas) :
    Hoare fork (At code msg (if n < 136 then o+1493 else o+1440) rest mem gas st ss rd)
      (At code msg (if n < 136 then o+1506 else o+1450) rest
        (emitBytes mem d (min n 136)) (gas-(takeCost n + growth mem.size d (min n 136)))
        st ss rd) := by
  have hm := want.1
  rw [size_wordBytes] at hm
  have a : fee 1 = 3 := rfl
  have b : fee 2 = 3 := rfl
  have c : wordFee 1856 = 6 := rfl
  have f : wordFee 1888 = 6 := rfl
  unfold takeCost at *
  by_cases hs : n < 136
  · simp only [ite_eq_left hs, Nat.min_eq_left hs.le] at hg ⊢
    refine Triple.seq (jumpdest h.last.lt h.last.byte (by omega)) ?_
    refine Triple.seq (h.want.load hf (by decide) hm (by omega) (by omega)) ?_
    rw [show read32 mem 1888 = W n from want.loadWord]
    refine Triple.seq (h.buf.run hf (by simp; omega) (by omega)) ?_
    refine Triple.seq (h.dest.load hf (by decide) (by omega) (by simp; omega) (by omega)) ?_
    rw [show read32 mem 1856 = W d from dst.loadWord]
    refine Triple.seq (emit_copy hf h.finalCopy hd hu hn hs.le hm ha (by omega)) ?_
    simp only [Nat.sub_sub, f, b, c]
    exact Triple.of_imp fun _ e => by
      simp only [nextWord, show width 1856 = 2 from rfl, Nat.add_assoc] at e ⊢
      convert e using 1; omega
  · simp only [ite_eq_right hs, Nat.min_eq_right (Nat.le_of_not_lt hs)] at hg ⊢
    have w : wordCount 136 = 5 := rfl
    refine Triple.seq (h.len.run hf (by omega) (by omega)) ?_
    refine Triple.seq (h.src.run hf (by simp; omega) (by omega)) ?_
    refine Triple.seq (h.dst.load hf (by decide) (by omega) (by simp; omega) (by omega)) ?_
    rw [show read32 mem 1856 = W d from dst.loadWord]
    refine Triple.seq (emit_copy hf h.copy hd (by omega) (by decide) (by decide) hm ha
      (by omega)) ?_
    simp only [Nat.sub_sub, a, b, c, w]
    exact Triple.of_imp fun _ e => by
      simp only [nextWord, show width 1856 = 2 from rfl, Nat.add_assoc] at e ⊢
      convert e using 1; omega

def moreCost (n : Nat) := if n < 136 then 0 else if n = 136 then 58 else 52369

def NextBlock (b : ByteArray) (A : State) (d n : Nat) :=
  136 < n → Bank b (keccakF A) ∧ Slot b 1856 (d+136) ∧ Slot b 1888 (n-136)

theorem SqueezeAt.afterCopy {p d n : Nat} {A : State} (h : SqueezeAt code o p)
    (hf : .dencun ≤ fork) (hp : PermAt code p msg st ss rd) (hu : d+n < 2 ^ 256)
    (ha : Bank mem A) (dst : Slot mem 1856 d) (want : Slot mem 1888 n)
    (hr : rest.length+20 ≤ STACK_LIMIT) (hg : moreCost n ≤ gas) :
    Hoare fork (At code msg (if n < 136 then o+1506 else o+1450) rest mem gas st ss rd)
      (fun e => ∃ b, At code msg (if 136 < n then o else o+1506) rest b
        (gas-moreCost n) st ss rd e ∧ b.size = mem.size ∧ Frame 1920 mem b ∧
        NextBlock b A d n) := by
  unfold moreCost at *
  by_cases sm : n < 136
  · rw [ite_eq_left sm, ite_eq_right (show ¬136 < n by omega), ite_eq_left sm]
    exact Triple.of_imp fun _ e => ⟨mem, e, rfl, fun _ _ _ a => a, fun j => by omega⟩
  simp only [ite_eq_right sm] at hg ⊢
  have fit := want.1
  rw [size_wordBytes] at fit
  have ge : 58 ≤ gas := by split at hg <;> omega
  let m1 := put mem 1888 (n-136)
  let m2 := put m1 1856 (d+136)
  have s1 : m1.size = mem.size := put_size fit
  have s2 : m2.size = m1.size := put_size (by omega)
  have l1 : Slot m1 1888 (n-136) := put_slot fit
  have l2 : Slot m2 1888 (n-136) := put_frame (b := 1888) (by omega) (by decide)
    _ _ (by decide) l1
  have d1 : Slot m1 1856 d := dst.memoryWrite_of_disjoint (by rw [size_wordBytes]; exact fit)
    (Or.inl (by rw [size_wordBytes]))
  have d2 : Slot m2 1856 (d+136) := put_slot (by omega)
  have a2 : Bank m2 A :=
    (ha.put (by decide) fit).put (by decide) (by change 1856+32 ≤ m1.size; omega)
  have f2 : Frame 1920 mem m2 := fun s b l a =>
    put_frame (mem := m1) (b := 1920) (by omega) (by decide) s b l
      (put_frame (b := 1920) fit (by decide) s b l a)
  refine Triple.seq (h.dec.run hf (by decide) (by decide) (by omega) (by omega)
    want (by omega) (by omega)) ?_
  refine Triple.seq (h.inc.run hf (by decide) (by decide) (by omega) (by simp)
    d1 (by omega) (by omega)) ?_
  refine Triple.seq (h.stop.run hf (by omega) l2 (by omega) (by omega)) ?_
  change Triple _ (At _ _ _ _ m2 _ _ _ _) _
  by_cases eq : n = 136
  · rw [ite_eq_left (show n-136 = 0 by omega), ite_eq_right (show ¬136 < n by omega),
      ite_eq_left eq]
    simp only [Nat.sub_sub]
    exact Triple.of_imp fun _ e => ⟨m2, e, s2.trans s1, f2, fun j => by omega⟩
  rw [ite_eq_right eq] at hg
  rw [ite_eq_right (show n-136 ≠ 0 by omega), ite_eq_left (show 136 < n by omega),
    ite_eq_right eq]
  refine Triple.seq (h.call.run hf hp a2 (by omega) hr (by omega)) ?_
  rintro e ⟨m, he, sz, bank, keep⟩
  obtain ⟨z, r, hz⟩ := h.back.run hf (by omega) (by omega) e he
  simp only [Nat.sub_sub] at hz
  exact ⟨z, r, m, hz, sz.trans (s2.trans s1), fun u b l a =>
    keep u b (by omega) (f2 u b l a), fun _ =>
    ⟨bank, keep _ _ (by decide) d2, keep _ _ (by decide) l2⟩⟩

def drain (n : Nat) (A : State) (out : ByteArray) :=
  Internal.squeezeBytes keccakF 136 n A 0 out

-- The tests and extraction before the copy cost 23 + 1988 + 25.
def passCost (n : Nat) := 2036 + takeCost n + moreCost n

set_option maxHeartbeats 600000 in
theorem SqueezeAt.pass {p d n : Nat} {out : ByteArray} {A : State}
    (h : SqueezeAt code o p) (hf : .dencun ≤ fork) (hp : PermAt code p msg st ss rd)
    (hd : 1920 ≤ d) (hu : d+out.size+n < 2 ^ 256) (hn : 0 < n)
    (ha : mem.size%32 = 0) (bank : Bank mem A) (ho : Placed mem d out)
    (dst : Slot mem 1856 (d+out.size)) (want : Slot mem 1888 n)
    (hr : rest.length+20 ≤ STACK_LIMIT)
    (hg : passCost n + growth mem.size (d+out.size) (min n 136) ≤ gas) :
    Hoare fork (At code msg o rest mem gas st ss rd)
      (fun e => ∃ b bs : ByteArray,
        At code msg (if 136 < n then o else o+1506) rest b
          (gas-(passCost n + growth mem.size (d+out.size) (min n 136))) st ss rd e ∧
        b.size = high mem.size (d+out.size) (min n 136) ∧
        bs.size = out.size + min n 136 ∧ Holds b d bs ∧
        drain n A out = drain (n-136) (keccakF A) bs ∧
        Preserved mem b (d+out.size) (min n 136) ∧ NextBlock b A (d+out.size) n) := by
  have hm := want.1
  rw [size_wordBytes] at hm
  unfold passCost at *
  refine Triple.seq (jumpdest h.lab.lt h.lab.byte (by omega)) ?_
  refine Triple.seq (h.empty.run hf (by omega) want (by omega) (by omega)) ?_
  rw [ite_eq_right (show n ≠ 0 by omega)]
  refine Triple.seq (squeeze_extract_spec hf h.lanes bank hm (by omega) (by omega)) ?_
  rintro e ⟨m, he, ms, a, frame, hb⟩
  have w := frame _ _ (by decide) want
  have dest := frame _ _ (by decide) dst
  obtain ⟨e1, t1, a1⟩ := h.short.run hf (by decide) (by decide) (by omega)
    w (by omega) (by omega) e he
  obtain ⟨e2, t2, a2⟩ := h.copyOut hf (by omega) hu hn (by omega) dest w (by omega) (by
    rw [ms]; omega) e1 a1
  have small : 0 < min n 136 := by omega
  have bound : min n 136 ≤ 136 := by omega
  have prev : Placed m d out := fun ne => frame d out (by omega) (ho ne)
  obtain ⟨sz, ab, written, keep, slots⟩ :=
    emit_facts hd small bound (by omega) a prev
  obtain ⟨z, t3, b, hz, bs, fr, next⟩ := h.afterCopy hf hp hu ab
    (slots _ _ (by decide) dest) (slots _ _ (by decide) w) hr (by rw [ms]; omega) e2 a2
  rw [ms] at sz
  have gc : gas-1-22-1988-25-(takeCost n + growth m.size (d+out.size) (min n 136))-moreCost n =
      gas-(2036+takeCost n+moreCost n + growth mem.size (d+out.size) (min n 136)) := by
    rw [ms]; omega
  rw [gc] at hz
  refine ⟨z, (t1.trans t2).trans t3, b, _, hz, bs.trans sz, ?_, fr d _ hd written, ?_, ?_, next⟩
  · rw [ByteArray.size_append, size_memoryReadBytes (by omega)]
  · have eq := squeeze_part (out := out) hb (by omega) 0 (min n 136) (n-136)
      (by decide) (by omega) (by omega)
    rw [show min n 136 + (n-136) = n by omega] at eq
    exact eq
  · intro s y l dis v
    exact fr s y l (keep s y l dis (frame s y (by omega) v))

/-- Count the full blocks followed by another permutation separately from the last block. -/
def squeezeCost (n : Nat) :=
  if n = 0 then 23 else
    let j := (n-1)/136
    54435*j + passCost (n - 136*j)

theorem squeeze_more {n : Nat} (h : 136 < n) :
    squeezeCost n = passCost n + squeezeCost (n-136) := by
  have v : passCost n = 54435 := by
    simp only [passCost, takeCost, moreCost, ite_eq_right (show ¬n < 136 by omega),
      ite_eq_right (show n ≠ 136 by omega)]
  unfold squeezeCost
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  dsimp only
  rw [v, show n-136-136*((n-136-1)/136) = n-136*((n-1)/136) by omega]
  omega

theorem squeeze_final {n : Nat} (h : 0 < n) (l : n ≤ 136) : squeezeCost n = passCost n := by
  unfold squeezeCost
  rw [ite_eq_right (by omega)]
  simp [show (n-1)/136 = 0 by omega]

set_option maxHeartbeats 1300000 in
theorem squeeze_loop_spec {p d n : Nat} {m : ByteArray} (hf : .dencun ≤ fork)
    (h : SqueezeAt code o p) (hp : PermAt code p msg st ss rd)
    (hd : 1920 ≤ d) (hu : d+n < 2 ^ 256)
    (ha : mem.size%32 = 0) (bank : Bank mem (initShake m))
    (dst : Slot mem 1856 d) (want : Slot mem 1888 n)
    (hr : rest.length+20 ≤ STACK_LIMIT) (hg : squeezeCost n + growth mem.size d n ≤ gas) :
    Hoare fork (At code msg o rest mem gas st ss rd)
      (fun e => ∃ b, At code msg (o+1506) rest b (gas-(squeezeCost n + growth mem.size d n))
        st ss rd e ∧ b.size = high mem.size d n ∧ Placed b d (shake256 m n) ∧
        Preserved mem b d n) := by
  by_cases empty : n = 0
  · subst n
    have zero : growth mem.size d 0 = 0 := by simp [growth, high]
    rw [zero, show squeezeCost 0 = 23 from rfl] at hg ⊢
    refine Triple.seq (jumpdest h.lab.lt h.lab.byte (by omega)) ?_
    refine Triple.seq (h.empty.run hf (by decide) want (by omega) (by omega)) ?_
    rw [ite_eq_left rfl, Nat.sub_sub]
    exact Triple.of_imp fun _ e =>
      ⟨mem, e, rfl, fun hn => False.elim (hn (shake256_size _ _)), fun _ _ _ _ a => a⟩
  let g := gas-(squeezeCost n + growth mem.size d n)
  let fuel := fun (b bs : ByteArray) r => g + squeezeCost r + growth b.size (d+bs.size) r
  let I := fun j e => ∃ (b bs : ByteArray) (A : State) (r : Nat),
    At code msg o rest b (fuel b bs r) st ss rd e ∧
    b.size = high mem.size d bs.size ∧ Placed b d bs ∧ Preserved mem b d bs.size ∧
    Bank b A ∧ Slot b 1856 (d+bs.size) ∧ Slot b 1888 r ∧
    bs.size + r = n ∧ 0 < r ∧ (r-1)/136 = j ∧ drain r A bs = shake256 m n
  have body : ∀ j, Hoare fork (I (j+1)) (I j) := by
    rintro j e ⟨b, bs, A, r, he, sz, ho, keep, ba, dd, w, hn, pos, cnt, goal⟩
    have more : 136 < r := by omega
    have a : b.size%32 = 0 := sz.symm ▸ high_aligned ha d bs.size
    have cost : fuel b bs r = passCost r + growth b.size (d+bs.size) (min r 136) +
        (g + squeezeCost (r-136) + growth (high b.size (d+bs.size) 136) (d+bs.size+136)
          (r-136)) := by
      unfold fuel
      rw [squeeze_more more, Nat.min_eq_right more.le,
        growth_split (m := b.size) (d := d+bs.size) more.le]
      omega
    obtain ⟨z, reach, b', bs', hz, sz', num, out, eq, pr, next⟩ :=
      h.pass hf hp hd (by omega) pos a ba ho dd w hr (by omega) e he
    rw [ite_eq_left more] at hz
    rw [Nat.min_eq_right more.le] at sz' num pr
    obtain ⟨ba', dd', w'⟩ := next more
    rw [Nat.add_assoc, ← num] at dd'
    have gc : fuel b bs r - (passCost r + growth b.size (d+bs.size) (min r 136)) =
        fuel b' bs' (r-136) := by
      rw [cost]; unfold fuel; rw [sz', num, ← Nat.add_assoc d bs.size]; omega
    rw [gc] at hz
    refine ⟨z, reach, b', bs', keccakF A, r-136, hz, ?_, fun _ => out, ?_,
      ba', dd', w', by omega, by omega, by omega, eq.symm.trans goal⟩
    · rw [sz', sz, num]
      simpa only [Nat.add_sub_cancel_left] using
        (high_split (m := mem.size) (d := d) (n := bs.size+136) (k := bs.size) (by omega))
    · intro s v l dis hv
      exact pr s v l (by omega) (keep s v l (by omega) hv)
  have first : ∀ e, At code msg o rest mem gas st ss rd e → I ((n-1)/136) e := by
    intro e he
    let bs := ByteArray.emptyWithCapacity n
    have sz : bs.size = 0 := rfl
    have eq : fuel mem bs n = gas := by unfold fuel g; rw [sz, Nat.add_zero]; omega
    refine ⟨mem, bs, initShake m, n, eq.symm ▸ he, rfl, fun h => False.elim (h sz),
      fun _ _ _ _ a => a, bank, dst, want, by omega, by omega, rfl, rfl⟩
  refine Triple.seq (Triple.of_imp first) (Triple.loop (I := I) body ?_ _)
  rintro e ⟨b, bs, A, r, he, sz, ho, keep, ba, dd, w, hn, pos, cnt, goal⟩
  have last : r ≤ 136 := by omega
  have a : b.size%32 = 0 := sz.symm ▸ high_aligned ha d bs.size
  have cost : fuel b bs r = g + (passCost r + growth b.size (d+bs.size) (min r 136)) := by
    unfold fuel
    rw [squeeze_final pos last, Nat.min_eq_left last, Nat.add_assoc]
  obtain ⟨z, reach, b', bs', hz, sz', num, out, eq, pr, _⟩ :=
    h.pass hf hp hd (by omega) pos a ba ho dd w hr (by omega) e he
  rw [ite_eq_right (show ¬136 < r by omega), cost, Nat.add_sub_cancel] at hz
  rw [Nat.min_eq_left last] at sz' num pr
  rw [show r-136 = 0 by omega] at eq
  have done : bs' = shake256 m n := eq.symm.trans goal
  refine ⟨z, reach, b', hz, ?_, fun _ => done ▸ out, ?_⟩
  · rw [sz', sz]
    simpa only [show n-bs.size = r by omega] using
      (high_split (m := mem.size) (d := d) (n := n) (k := bs.size) (by omega))
  · intro s v l dis hv
    exact pr s v l (by omega) (keep s v l (by omega) hv)

end EvmShakeSlhDsa.Shake256.Proofs
