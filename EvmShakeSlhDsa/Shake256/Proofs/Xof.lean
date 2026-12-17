import EvmShakeSlhDsa.Shake256.Proofs.Squeeze

/-!
Verify the SHAKE256 calling convention and the standalone calldata wrapper.

The wrapper reads a 32-byte output length followed by the message.
-/

namespace EvmShakeSlhDsa.Shake256.Proofs

open EthLib.Base (Fork U256)
open EthLib.Execution.Evm EthLib.Execution.Evm.Logic

variable {fork : Fork} {code mem rd : ByteArray} {msg : Message fork}
  {st : EthLib.Execution.State.TransactionState} {ss : Substate}
  {o gas : Nat} {rest : List U256}

open EthLib.Cryptography.Hash.Keccak
open EthLib.Base (byteAtOrZero)

def boot (old : Nat) := max old 1920

def bootCost (old : Nat) := 110 + (memoryGasCost (boot old) - memoryGasCost old)

structure EntryAt (c : ByteArray) (p : Nat) : Prop where
  lab : ByteOp c p 0x5b
  src : Access c (p+1) 1792 0x52
  left : Access c (p+5) 1824 0x52
  dst : Access c (p+9) 1856 0x52
  want : Access c (p+13) 1888 0x52
  len : Imm c (p+17) 2 800
  size : ByteOp c (p+20) 0x36
  zero : ByteOp c (p+21) 0x5f
  clr : ByteOp c (p+22) 0x37

def save (m : ByteArray) (a x : Nat) := put (grow m a 32) a x

set_option maxHeartbeats 600000 in
theorem saved {a x : Nat} (ha : a+32 ≤ 1920) :
    let b := save mem a x
    b.size = high mem.size a 32 ∧ Slot b a x ∧ Frame 1920 mem b ∧
    ∀ p y, p+32 ≤ a → Slot mem p y → Slot b p y := by
  intro b
  have fit : a+32 ≤ (grow mem a 32).size := by
    rw [grow_size, high, ite_eq_right (by decide)]
    have := le_ceil32 (a+32); omega
  refine ⟨(put_size (x := x) fit).trans (grow_size _ _ _), put_slot (x := x) fit, ?_, ?_⟩
  · intro s bs hs hb
    exact put_frame (x := x) fit ha s bs hs (hb.memoryExtend _)
  intro p y hp h
  exact (h.memoryExtend (high mem.size a 32 - mem.size)).memoryWrite_of_disjoint
    (value := wordBytes (W x)) (s := a) (by rw [size_wordBytes]; exact fit)
    (Or.inl (by rw [size_wordBytes]; exact hp))

theorem save_step {a x : Nat} (h : Access code o a 0x52) (hf : .dencun ≤ fork)
    (ha : 256 ≤ a) (hu : a ≤ 1888) (align : mem.size%32 = 0)
    (hr : rest.length+2 ≤ STACK_LIMIT) (hg : 6+growth mem.size a 32 ≤ gas) :
    Hoare fork (At code msg o (W x :: rest) mem gas st ss rd)
      (At code msg (o+4) rest (save mem a x) (gas-(6+growth mem.size a 32)) st ss rd) := by
  have bw : width a = 2 := by unfold width; split_ifs <;> omega
  have hx := expand_one (d := a) (n := 32) (by omega) (by decide) align
  refine Triple.seq (h.arg.run hf (by simp; omega) (by rw [bw]; change 3 ≤ _; omega)) ?_
  rw [bw, show fee 2 = 3 from rfl]
  have step := mstore (message := msg) (memory := mem) (gas := gas-3)
    (start := W a) (value := W x) (rest := rest) (state := st) (substate := ss) (returnData := rd)
    h.op.lt h.op.byte (by rw [show (32 : U256) = W 32 from rfl, hx]; dsimp; omega)
  rw [show (32 : U256) = W 32 from rfl, hx, show (W a).toNat = a from Nat.mod_eq_of_lt (by omega),
    Nat.sub_sub, ← Nat.add_assoc 3 3, bw] at step
  exact step

theorem clear_bank (hm : 1920 ≤ mem.size) :
    Bank (memoryWrite mem 0 (zeros 800)) State.zero := by
  intro i
  rw [State.get_zero]
  have fit : 0+(zeros 800).size ≤ mem.size := by rw [zeros_size]; omega
  apply Holds.of_byteAtOrZero
  · rw [size_memoryWrite fit, size_wordBytes]; omega
  · intro j hj
    rw [size_wordBytes] at hj
    rw [byteAtOrZero_memoryWrite fit, zeros_size, ite_eq_left (by omega),
      zeros_get _ _ (by omega), byteAtOrZero_wordBytes _ hj, show (wide 0).toNat = 0 from rfl,
      Nat.zero_div]
    rfl

set_option maxHeartbeats 1000000 in
theorem EntryAt.run {s l d n : Nat} (h : EntryAt code o) (hf : .dencun ≤ fork)
    (hd : msg.data.size < 2 ^ 256) (align : mem.size%32 = 0)
    (hr : rest.length+5 ≤ STACK_LIMIT) (hg : bootCost mem.size ≤ gas) :
    Hoare fork (At code msg o (W s :: W l :: W d :: W n :: rest) mem gas st ss rd)
      (fun e => ∃ b, At code msg (o+23) rest b (gas-bootCost mem.size) st ss rd e ∧
        b.size = boot mem.size ∧ Frame 1920 mem b ∧ Bank b State.zero ∧
        Slot b 1792 s ∧ Slot b 1824 l ∧ Slot b 1856 d ∧ Slot b 1888 n) := by
  let m1 := save mem 1792 s
  let m2 := save m1 1824 l
  let m3 := save m2 1856 d
  let m4 := save m3 1888 n
  obtain ⟨z1, a1, f1, _⟩ := saved (mem := mem) (a := 1792) (x := s) (by decide)
  obtain ⟨z2, a2, f2, k2⟩ := saved (mem := m1) (a := 1824) (x := l) (by decide)
  obtain ⟨z3, a3, f3, k3⟩ := saved (mem := m2) (a := 1856) (x := d) (by decide)
  obtain ⟨z4, a4, f4, k4⟩ := saved (mem := m3) (a := 1888) (x := n) (by decide)
  change m1.size = _ at z1
  change m2.size = _ at z2
  change m3.size = _ at z3
  change m4.size = _ at z4
  have al1 : m1.size%32 = 0 := by rw [z1]; exact high_aligned align _ _
  have al2 : m2.size%32 = 0 := by rw [z2]; exact high_aligned al1 _ _
  have al3 : m3.size%32 = 0 := by rw [z3]; exact high_aligned al2 _ _
  have done : m4.size = boot mem.size := by
    simp only [high, ite_eq_right (show 32 ≠ 0 by decide),
      show ceil32 (1792+32) = 1824 from rfl, show ceil32 (1824+32) = 1856 from rfl,
      show ceil32 (1856+32) = 1888 from rfl, show ceil32 (1888+32) = 1920 from rfl] at z1 z2 z3 z4
    unfold boot; omega
  have hm : 1920 ≤ m4.size := by rw [done]; exact Nat.le_max_right _ _
  have cost : bootCost mem.size = 1 + (6+growth mem.size 1792 32) +
      (6+growth m1.size 1824 32) + (6+growth m2.size 1856 32) + (6+growth m3.size 1888 32) +
      3 + 2 + 2 + (3+3*wordCount 800) := by
    have le (u v a : Nat) (e : v = high u a 32) : memoryGasCost u ≤ memoryGasCost v :=
      memoryGasCost_mono (e.symm ▸ high_ge u a 32)
    have h1 := le _ _ _ z1
    have h2 := le _ _ _ z2
    have h3 := le _ _ _ z3
    have h4 := le _ _ _ z4
    unfold bootCost growth
    rw [← z1, ← z2, ← z3, ← z4, ← done, show wordCount 800 = 25 from rfl]
    omega
  have hp : .shapella ≤ fork :=
    Nat.le_trans (by decide : Fork.shapella.ctorIdx ≤ Fork.dencun.ctorIdx) hf
  have two : fee 2 = 3 := rfl
  refine Triple.seq (jumpdest h.lab.lt h.lab.byte (by omega)) ?_
  refine Triple.seq (save_step h.src hf (by decide) (by decide) align
    (by simp; omega) (by omega)) ?_
  change Triple _ (At _ _ _ _ m1 _ _ _ _) _
  refine Triple.seq (save_step h.left hf (by decide) (by decide) al1 (by simp; omega) (by omega)) ?_
  change Triple _ (At _ _ _ _ m2 _ _ _ _) _
  refine Triple.seq (save_step h.dst hf (by decide) (by decide) al2 (by simp; omega) (by omega)) ?_
  change Triple _ (At _ _ _ _ m3 _ _ _ _) _
  refine Triple.seq (save_step h.want hf (by decide) (by decide) al3 (by omega) (by omega)) ?_
  change Triple _ (At _ _ _ _ m4 _ _ _ _) _
  refine Triple.seq (h.len.run hf (by omega) (by omega)) ?_
  refine Triple.seq (calldatasize h.size.lt h.size.byte (by omega) (by simp; omega)) ?_
  refine Triple.seq (push0 hp h.zero.lt h.zero.byte (by omega) (by simp; omega)) ?_
  refine Triple.seq (clear_copy (a := 0) h.clr hd (by decide) (by decide) (by omega) (by omega)) ?_
  simp only [Nat.sub_sub, two, ← cost]
  have fit : 0+(zeros 800).size ≤ m4.size := by rw [zeros_size]; omega
  have keep : Frame 800 m4 (memoryWrite m4 0 (zeros 800)) := fun u y lo hy =>
    hy.memoryWrite_of_disjoint fit (Or.inr (by rw [zeros_size]; omega))
  refine Triple.of_imp fun e he => ⟨_, he, (size_memoryWrite fit).trans done,
    fun u y lo hy => keep u y (by omega) (f4 u y lo (f3 u y lo (f2 u y lo (f1 u y lo hy)))),
    clear_bank hm, ?_, ?_, ?_, keep _ _ (by decide) a4⟩
  · exact keep _ _ (by decide) (k4 _ _ (by decide) (k3 _ _ (by decide) (k2 _ _ (by decide) a1)))
  · exact keep _ _ (by decide) (k4 _ _ (by decide) (k3 _ _ (by decide) a2))
  · exact keep _ _ (by decide) (k4 _ _ (by decide) a3)

structure ShakeAt (c : ByteArray) (p : Nat) : Prop where
  start : EntryAt c p
  absorb : AbsorbAt c (p+23) (p+3140)
  squeeze : SqueezeAt c (p+1632) (p+3140)
  done : ByteOp c (p+3138) 0x5b
  ret : ByteOp c (p+3139) 0x56

def shakeCost (old l d n : Nat) :=
  bootCost old + absorbCost l + (squeezeCost n + growth (boot old) d n) + 9

/-- Allow the scratch words and the output to grow memory, including at the first write. -/
theorem shake_growing_spec {m : ByteArray} {s d n : Nat} {ret : U256}
    (hf : .dencun ≤ fork) (h : ShakeAt code o) (hp : PermAt code (o+3140) msg st ss rd)
    (hd : msg.data.size < 2 ^ 256) (valid : Dest code ret.toNat)
    (src : 1920 ≤ s) (dst : 1920 ≤ d)
    (si : s+m.size < 2 ^ 256) (di : d+n < 2 ^ 256)
    (data : Placed mem s m) (align : mem.size%32 = 0)
    (hr : rest.length+21 ≤ STACK_LIMIT) (hg : shakeCost mem.size m.size d n ≤ gas) :
    Hoare fork (At code msg o (W s :: W m.size :: W d :: W n :: ret :: rest) mem gas st ss rd)
      (fun e => ∃ b, At code msg ret.toNat rest b (gas-shakeCost mem.size m.size d n)
        st ss rd e ∧ b.size = high (boot mem.size) d n ∧ Placed b d (shake256 m n) ∧
        Preserved mem b d n) := by
  unfold shakeCost at *
  refine Triple.seq (h.start.run hf hd align (by simp; omega) (by omega)) ?_
  rintro e ⟨b, he, bs, fr, bank, sa, la, da, wa⟩
  have large : 1920 ≤ b.size := by rw [bs]; exact Nat.le_max_right _ _
  have input : Placed b s m := fun nz => fr _ _ src (data nz)
  obtain ⟨u, t, c, hu, cs, state, keep⟩ := absorb_loop_spec hf h.absorb hp hd src si input
    large bank sa la (by simp; omega) (by omega) e he
  have size := cs.trans bs
  have al : c.size%32 = 0 := by rw [size]; unfold boot; omega
  obtain ⟨v, t', z, hv, zs, out, kept⟩ := squeeze_loop_spec hf h.squeeze hp dst di al state
    (keep _ _ (by decide) da) (keep _ _ (by decide) wa) (by simp; omega)
    (by rw [size]; omega) u hu
  rw [size] at hv zs
  obtain ⟨w, t1, hw⟩ := jumpdest h.done.lt h.done.byte (by omega) v hv
  obtain ⟨a, t2, ha⟩ := Logic.jump h.ret.lt h.ret.byte (by omega) valid w hw
  simp only [Nat.sub_sub] at ha
  exact ⟨a, ((t.trans t').trans t1).trans t2, z, ha, zs, out, fun x y l dis H =>
    kept x y l dis (keep x y (by omega) (fr x y l H))⟩

/-- Input and output may overlap because absorption finishes before the first output copy. -/
theorem shake_subroutine_spec {m : ByteArray} {s d n : Nat} {ret : U256}
    (hf : .dencun ≤ fork) (h : ShakeAt code o) (hp : PermAt code (o+3140) msg st ss rd)
    (hd : msg.data.size < 2 ^ 256) (valid : Dest code ret.toNat)
    (src : 1920 ≤ s) (dst : 1920 ≤ d)
    (si : s+m.size < 2 ^ 256) (di : d+n < 2 ^ 256)
    (data : Holds mem s m) (space : d+n ≤ mem.size) (align : mem.size%32 = 0)
    (hr : rest.length+21 ≤ STACK_LIMIT) (hg : 110 + absorbCost m.size + squeezeCost n + 9 ≤ gas) :
    Hoare fork (At code msg o (W s :: W m.size :: W d :: W n :: ret :: rest) mem gas st ss rd)
      (fun e => ∃ b, At code msg ret.toNat rest b (gas-(110+absorbCost m.size+squeezeCost n+9))
        st ss rd e ∧ b.size = mem.size ∧ Holds b d (shake256 m n) ∧ Preserved mem b d n) := by
  have a : boot mem.size = mem.size := Nat.max_eq_left (by omega)
  have f : high (boot mem.size) d n = mem.size := by
    rw [a, high, Nat.max_eq_left (ceil32_le align space)]
    split <;> rfl
  have cost : shakeCost mem.size m.size d n = 110+absorbCost m.size+squeezeCost n+9 := by
    unfold shakeCost bootCost growth
    rw [f, a]; simp
  have r := shake_growing_spec (mem := mem) (gas := gas) hf h hp hd valid src dst si di
    (fun _ => data) align hr (by rw [cost]; exact hg)
  rw [cost, f] at r
  apply r.consequence (fun _ x => x)
  rintro e ⟨b, he, size, out, rest'⟩
  refine ⟨b, he, size, ?_, rest'⟩
  by_cases z : (shake256 m n).size = 0
  · rw [ByteArray.size_eq_zero_iff.mp z]
    exact holds_empty (by omega)
  · exact out z

def xofHead : ByteArray :=
  ⟨#[0x60, 32, 0x36, 0x10, 0x61, 0, 44, 0x57,
    0x60, 32, 0x36, 3, 0x60, 32, 0x61, 32, 0, 0x37,
    0x61, 0, 37, 0x5f, 0x35, 0x61, 32, 0, 0x60, 32, 0x36, 3, 0x61, 32, 0,
    0x61, 0, 48, 0x56, 0x5b, 0x5f, 0x35, 0x61, 32, 0, 0xf3, 0x5b, 0x5f, 0x5f, 0xfd]⟩

private theorem xof_guard (h : Holds code 0 xofHead) (hg : 21 ≤ gas) :
    Hoare fork (At code msg 0 [] mem gas st ss rd)
      (At code msg 7 [44, lessThan (BitVec.ofNat 256 msg.data.size) 32]
        mem (gas - 11) st ss rd) := by
  refine Triple.seq (Logic.push1 (h.lt (i := 1) (by decide)) (h.getElem (i := 0) (by decide))
    (h.getElem (i := 1) (by decide)) (by omega) (by decide)) ?_
  refine Triple.seq (calldatasize (h.lt (i := 2) (by decide))
    (h.getElem (i := 2) (by decide)) (by omega) (by decide)) ?_
  refine Triple.seq (lt_rule (h.lt (i := 3) (by decide))
    (h.getElem (i := 3) (by decide)) (by omega)) ?_
  refine Triple.seq (Logic.push (n := 2) (word := 44) (by decide)
    (h.lt (i := 4) (by decide)) (h.getElem (i := 4) (by decide)) rfl
    (h.pushData (i := 4) (k := 2) (by decide)) (by omega) (by change 1 < STACK_LIMIT; decide)) ?_
  simp only [Nat.sub_sub]
  exact fun e he => ⟨e, .refl _, he⟩

theorem xof_revert (hf : .dencun ≤ fork) (h : Holds code 0 xofHead)
    (hv : isValidJumpDest (validJumpDestinations code) 44 = true)
    (hs : msg.data.size < 32) (hg : 26 ≤ gas) :
    Spec fork (At code msg 0 [] mem gas st ss rd)
      (Halted true .empty (gas - 26) st ss) := by
  have hp : .shapella ≤ fork := Nat.le_trans (by decide : Fork.shapella.ctorIdx ≤
    Fork.dencun.ctorIdx) hf
  have hb : .byzantium ≤ fork := Nat.le_trans (by decide : Fork.byzantium.ctorIdx ≤
    Fork.dencun.ctorIdx) hf
  have hn : lessThan (BitVec.ofNat 256 msg.data.size) 32 ≠ 0 := by
    unfold lessThan
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      show (32 : U256).toNat = 32 from rfl, ite_eq_left hs]
    decide
  refine Spec.seq (xof_guard h (by omega)) ?_
  refine Spec.seq (jumpi_taken (h.lt (i := 7) (by decide))
    (h.getElem (i := 7) (by decide)) (by omega) hn hv) ?_
  refine Spec.seq (jumpdest (h.lt (i := 44) (by decide))
    (h.getElem (i := 44) (by decide)) (by omega)) ?_
  refine Spec.seq (push0 hp (h.lt (i := 45) (by decide))
    (h.getElem (i := 45) (by decide)) (by omega) (by decide)) ?_
  refine Spec.seq (push0 hp (h.lt (i := 46) (by decide))
    (h.getElem (i := 46) (by decide)) (by omega) (by decide)) ?_
  simp only [Nat.sub_sub]
  exact Logic.revert hb (h.lt (i := 47) (by decide))
    (h.getElem (i := 47) (by decide)) (Nat.zero_le _)

def payload (data : ByteArray) := memoryReadBytes data 32 (data.size-32)
def requested (data : ByteArray) := (loadWord data 0 32).toNat
def headCost (l : Nat) := 71 + 3*wordCount l + growth 0 8192 l
def loaded (data : ByteArray) :=
  memoryWrite (grow .empty 8192 (data.size-32)) 8192 (payload data)

theorem load_input (op : ByteOp code o 0x37) (hs : 32 ≤ msg.data.size)
    (hu : msg.data.size < 2 ^ 256)
    (hg : 3 + 3*wordCount (msg.data.size-32) + growth 0 8192 (msg.data.size-32) ≤ gas) :
    Hoare fork (At code msg o [8192, 32, W (msg.data.size-32)] .empty gas st ss rd)
      (At code msg (o+1) [] (loaded msg.data)
        (gas-(3 + 3*wordCount (msg.data.size-32) + growth 0 8192 (msg.data.size-32)))
        st ss rd) := by
  let l := msg.data.size-32
  have en : (W l).toNat = l := Nat.mod_eq_of_lt (by unfold l; omega)
  have ex := expand_one (sz := ByteArray.empty.size) (n := l) (d := 8192)
    (by decide) (by unfold l; omega) (by decide)
  have step := calldatacopy (message := msg) (memory := .empty) (gas := gas) (rest := [])
    (state := st) (substate := ss) (returnData := rd) (start := W 8192) (offset := W 32)
    (size := W l) op.lt op.byte (by rw [ex, en]; exact hg)
  rw [ex, en, show (W 32).toNat = 32 from rfl, ← memoryReadBytes_eq_bufferRead msg.data
    (show 32+l ≤ msg.data.size by unfold l; omega)] at step
  exact step

local macro "headPush " h:ident i:num n:num w:num : tactic =>
  `(tactic| refine Triple.seq (Logic.push (n := $n) (word := $w)
    (by decide) (($h).lt (i := $i) (by decide)) (($h).getElem (i := $i) (by decide))
    (by rfl) (($h).pushData (i := $i) (k := $n) (by decide))
    (by omega) (by simp [STACK_LIMIT])) ?_)

theorem xof_enter (hf : .dencun ≤ fork) (h : Holds code 0 xofHead)
    (hv : Dest code 48) (hs : 32 ≤ msg.data.size) (hu : msg.data.size < 2 ^ 256)
    (hg : headCost (msg.data.size-32) ≤ gas) :
    Hoare fork (At code msg 0 [] .empty gas st ss rd)
      (At code msg 48 [8192, W (msg.data.size-32), 8192, W (requested msg.data), 37]
        (loaded msg.data) (gas-headCost (msg.data.size-32)) st ss rd) := by
  have hp : .shapella ≤ fork :=
    Nat.le_trans (by decide : Fork.shapella.ctorIdx ≤ Fork.dencun.ctorIdx) hf
  have es : (W msg.data.size).toNat = msg.data.size := Nat.mod_eq_of_lt hu
  have zero : lessThan (W msg.data.size) 32 = 0 := by
    rw [lessThan, es, ite_eq_right (show ¬msg.data.size < (32 : U256).toNat from Nat.not_lt.mpr hs)]
  have l : sub (W msg.data.size) 32 = W (msg.data.size-32) := by
    apply BitVec.eq_of_toNat_eq
    rw [sub, BitVec.toNat_sub_of_le (by rw [BitVec.le_def, es]; exact hs), es,
      show (W (msg.data.size-32)).toNat = msg.data.size-32 from Nat.mod_eq_of_lt (by omega)]
    rfl
  unfold headCost at *
  refine Triple.seq (xof_guard h (by omega)) ?_
  refine Triple.seq (jumpi_of_eq_zero (h.lt (i := 7) (by decide))
    (h.getElem (i := 7) (by decide)) (by omega) zero) ?_
  headPush h 8 1 32
  refine Triple.seq (calldatasize (h.lt (i := 10) (by decide))
    (h.getElem (i := 10) (by decide)) (by omega) (by decide)) ?_
  refine Triple.seq (sub_rule (h.lt (i := 11) (by decide))
    (h.getElem (i := 11) (by decide)) (by omega)) ?_
  unfold W at l
  rw [l]
  headPush h 12 1 32
  headPush h 14 2 8192
  refine Triple.seq (load_input ⟨h.lt (i := 17) (by decide), h.getElem (i := 17) (by decide)⟩
    hs hu (by omega)) ?_
  headPush h 18 2 37
  refine Triple.seq (push0 hp (h.lt (i := 21) (by decide))
    (h.getElem (i := 21) (by decide)) (by omega) (by decide)) ?_
  refine Triple.seq (calldataload (h.lt (i := 22) (by decide))
    (h.getElem (i := 22) (by decide)) (by omega)) ?_
  headPush h 23 2 8192
  headPush h 26 1 32
  refine Triple.seq (calldatasize (h.lt (i := 28) (by decide))
    (h.getElem (i := 28) (by decide)) (by omega) (by simp [STACK_LIMIT])) ?_
  refine Triple.seq (sub_rule (h.lt (i := 29) (by decide))
    (h.getElem (i := 29) (by decide)) (by omega)) ?_
  rw [l]
  headPush h 30 2 8192
  headPush h 33 2 48
  refine Triple.seq (Logic.jump (h.lt (i := 36) (by decide))
    (h.getElem (i := 36) (by decide)) (by omega) hv) ?_
  simp only [Nat.sub_sub]
  rw [show (48 : U256).toNat = 48 from rfl, show (0 : U256).toNat = 0 from rfl,
    show W (requested msg.data) = loadWord msg.data 0 32 by simp [W, requested]]
  exact Triple.of_imp fun _ e => by convert e using 1; omega

theorem xof_leave (hf : .dencun ≤ fork) (h : Holds code 0 xofHead)
    {out : ByteArray} (size : out.size = requested msg.data)
    (bytes : Placed mem 8192 out) (hg : 9 ≤ gas) :
    Spec fork (At code msg 37 [] mem gas st ss rd) (Halted false out (gas-9) st ss) := by
  have hp : .shapella ≤ fork :=
    Nat.le_trans (by decide : Fork.shapella.ctorIdx ≤ Fork.dencun.ctorIdx) hf
  let n := loadWord msg.data 0 32
  have ex : extendMemory mem.size [(8192, n)] = ⟨0, 0⟩ := by
    by_cases hz : out.size = 0
    · have eq : n = 0 := BitVec.eq_of_toNat_eq (size.symm.trans hz)
      rw [eq, extendMemory_of_length_eq_zero]
    · apply extendMemory_of_le
      change 8192 + requested msg.data ≤ _
      rw [← size]; exact (bytes hz).1
  have result : memoryReadBytes mem 8192 n.toNat = out := by
    change memoryReadBytes mem 8192 (requested msg.data) = out
    rw [← size]
    by_cases hz : out.size = 0
    · rw [ByteArray.size_eq_zero_iff.mp hz]; rfl
    · exact (bytes hz).2
  refine Spec.seq (jumpdest (h.lt (i := 37) (by decide))
    (h.getElem (i := 37) (by decide)) (by omega)) ?_
  refine Spec.seq (push0 hp (h.lt (i := 38) (by decide))
    (h.getElem (i := 38) (by decide)) (by omega) (by decide)) ?_
  refine Spec.seq (calldataload (h.lt (i := 39) (by decide))
    (h.getElem (i := 39) (by decide)) (by omega)) ?_
  refine Spec.seq (Logic.push (n := 2) (word := 8192) (by decide)
    (h.lt (i := 40) (by decide)) (h.getElem (i := 40) (by decide)) rfl
    (h.pushData (i := 40) (k := 2) (by decide)) (by omega) (by simp [STACK_LIMIT])) ?_
  have step := Logic.«return» (message := msg) (memory := mem) (gas := gas-9) (rest := [])
    (state := st) (substate := ss) (returnData := rd) (start := 8192) (size := n)
    (h.lt (i := 43) (by decide)) (h.getElem (i := 43) (by decide)) (by rw [ex]; exact Nat.zero_le _)
  rw [ex, show (8192 : U256).toNat = 8192 from rfl] at step
  dsimp only at step
  rw [memoryExtend_zero, result] at step
  simp only [Nat.sub_sub]
  exact step

structure XofAt (c : ByteArray) : Prop where
  size : c.size = 4562
  head : Holds c 0 xofHead
  good : Dest c 37
  bad : Dest c 44
  start : Dest c 48
  body : ShakeAt c 48

def xofCost (l n : Nat) :=
  headCost l + shakeCost (high 0 8192 l) l 8192 n + 9

theorem xof_spec (hf : .dencun ≤ fork) (h : XofAt code)
    (hp : PermAt code 3188 msg st ss rd) (hs : 32 ≤ msg.data.size)
    (hu : 8192 + max (msg.data.size-32) (requested msg.data) < 2 ^ 256)
    (hg : xofCost (msg.data.size-32) (requested msg.data) ≤ gas) :
    Spec fork (At code msg 0 [] .empty gas st ss rd)
      (Halted false (shake256 (payload msg.data) (requested msg.data))
        (gas-xofCost (msg.data.size-32) (requested msg.data)) st ss) := by
  let l := msg.data.size-32
  have sm : (payload msg.data).size = l := size_memoryReadBytes (by omega)
  have fit (nz : l ≠ 0) : 8192 + (payload msg.data).size ≤
      (grow .empty 8192 l).size := by
    rw [sm, grow_size, high, ite_eq_right nz]
    exact Nat.le_trans (le_ceil32 _) (Nat.le_max_right _ _)
  have len : (loaded msg.data).size = high 0 8192 l := by
    by_cases hz : l = 0
    · have eq := sm.trans hz
      unfold loaded
      rw [memoryWrite, ite_eq_left eq, grow_size]
      rfl
    · exact (size_memoryWrite (fit hz)).trans (grow_size _ _ _)
  have data : Placed (loaded msg.data) 8192 (payload msg.data) :=
    fun ne => holds_memoryWrite (fit (by omega))
  have ok : (loaded msg.data).size % 32 = 0 := by
    rw [len]; exact high_aligned (by decide) _ _
  have bound : msg.data.size < 2 ^ 256 := by omega
  unfold xofCost at *
  refine Spec.seq (xof_enter hf h.head h.start hs bound (by omega)) ?_
  have call := shake_growing_spec (gas := gas-headCost l) (rest := []) (ret := 37)
    (n := requested msg.data) (d := 8192) hf h.body hp bound h.good (by decide) (by decide)
    (by unfold l at sm; omega) (by omega) data ok (by decide)
    (by rw [sm, len]; unfold l; omega)
  rw [sm, len] at call
  refine Spec.seq call ?_
  rintro e ⟨b, he, _, out, _⟩
  have done := xof_leave (msg := msg) hf h.head (shake256_size _ _) out (gas :=
    gas-headCost l-shakeCost (high 0 8192 l) l 8192 (requested msg.data))
    (by unfold l; omega) e he
  simp only [Nat.sub_sub] at done
  exact done

theorem xof_runsOk (hf : .dencun ≤ fork) (h : XofAt code)
    (hp : PermAt code 3188 msg st ss rd) (hs : 32 ≤ msg.data.size)
    (hu : 8192 + max (msg.data.size-32) (requested msg.data) < 2 ^ 256)
    (hg : xofCost (msg.data.size-32) (requested msg.data) ≤ gas)
    {bound : Nat} {runChild : MessageRunner fork Nat bound} {e : Evm fork Nat}
    (start : At code msg 0 [] .empty gas st ss rd e) (within : e.gas ≤ bound) :
    RunsOk bound runChild e within :=
  (xof_spec hf h hp hs hu hg).runsOk (fun _ q => q.2.1) start within

theorem xof_runFrame (hf : .dencun ≤ fork) (h : XofAt code)
    (hp : PermAt code 3188 msg st ss rd) (hs : 32 ≤ msg.data.size)
    (hu : 8192 + max (msg.data.size-32) (requested msg.data) < 2 ^ 256)
    (hg : xofCost (msg.data.size-32) (requested msg.data) ≤ gas)
    {bound : Nat} {runChild : MessageRunner fork Nat bound} {e : Evm fork Nat}
    (start : At code msg 0 [] .empty gas st ss rd e) (within : e.gas ≤ bound) :
    ∃ z, runFrame (step fork) (step_decreases fork) bound runChild e within = .ok z ∧
      z.running = false ∧ z.error = none ∧ z.output = shake256 (payload msg.data)
        (requested msg.data) ∧ z.gas = gas-xofCost (msg.data.size-32) (requested msg.data) ∧
      z.state = st ∧ z.substate = ss :=
  (xof_spec hf h hp hs hu hg).runFrame start within

/-- Bytes 0 through 3188, including the entry JUMPDEST of the permutation. -/
def prefixNumber := NatCode.ofWords [
  0x00000000000000000000006020361061002c5760203603602061200037610025,
  0x5f3561200060203603612000610030565b5f35612000f35b5f5ffd5b61070052,
  0x610720526107405261076052610320365f375b60886107205110610061576088,
  0x610700516106605e61008b565b6088366106603761072051610700516106605e,
  0x601f6107205161066001536106c8516080176106c8525b6106605160c01c8066,
  0xff00ff00ff00ff1660081b9060081c66ff00ff00ff00ff16178065ffff0000ff,
  0xff1660101b9060101c65ffff0000ffff16178063ffffffff1660201b9060201c,
  0x63ffffffff16175f51185f526106685160c01c8066ff00ff00ff00ff1660081b,
  0x9060081c66ff00ff00ff00ff16178065ffff0000ffff1660101b9060101c65ff,
  0xff0000ffff16178063ffffffff1660201b9060201c63ffffffff161760205118,
  0x6020526106705160c01c8066ff00ff00ff00ff1660081b9060081c66ff00ff00,
  0xff00ff16178065ffff0000ffff1660101b9060101c65ffff0000ffff16178063,
  0xffffffff1660201b9060201c63ffffffff1617604051186040526106785160c0,
  0x1c8066ff00ff00ff00ff1660081b9060081c66ff00ff00ff00ff16178065ffff,
  0x0000ffff1660101b9060101c65ffff0000ffff16178063ffffffff1660201b90,
  0x60201c63ffffffff1617606051186060526106805160c01c8066ff00ff00ff00,
  0xff1660081b9060081c66ff00ff00ff00ff16178065ffff0000ffff1660101b90,
  0x60101c65ffff0000ffff16178063ffffffff1660201b9060201c63ffffffff16,
  0x17608051186080526106885160c01c8066ff00ff00ff00ff1660081b9060081c,
  0x66ff00ff00ff00ff16178065ffff0000ffff1660101b9060101c65ffff0000ff,
  0xff16178063ffffffff1660201b9060201c63ffffffff161760a0511860a05261,
  0x06905160c01c8066ff00ff00ff00ff1660081b9060081c66ff00ff00ff00ff16,
  0x178065ffff0000ffff1660101b9060101c65ffff0000ffff16178063ffffffff,
  0x1660201b9060201c63ffffffff161760c0511860c0526106985160c01c8066ff,
  0x00ff00ff00ff1660081b9060081c66ff00ff00ff00ff16178065ffff0000ffff,
  0x1660101b9060101c65ffff0000ffff16178063ffffffff1660201b9060201c63,
  0xffffffff161760e0511860e0526106a05160c01c8066ff00ff00ff00ff166008,
  0x1b9060081c66ff00ff00ff00ff16178065ffff0000ffff1660101b9060101c65,
  0xffff0000ffff16178063ffffffff1660201b9060201c63ffffffff1617610100,
  0x5118610100526106a85160c01c8066ff00ff00ff00ff1660081b9060081c66ff,
  0x00ff00ff00ff16178065ffff0000ffff1660101b9060101c65ffff0000ffff16,
  0x178063ffffffff1660201b9060201c63ffffffff161761012051186101205261,
  0x06b05160c01c8066ff00ff00ff00ff1660081b9060081c66ff00ff00ff00ff16,
  0x178065ffff0000ffff1660101b9060101c65ffff0000ffff16178063ffffffff,
  0x1660201b9060201c63ffffffff16176101405118610140526106b85160c01c80,
  0x66ff00ff00ff00ff1660081b9060081c66ff00ff00ff00ff16178065ffff0000,
  0xffff1660101b9060101c65ffff0000ffff16178063ffffffff1660201b906020,
  0x1c63ffffffff16176101605118610160526106c05160c01c8066ff00ff00ff00,
  0xff1660081b9060081c66ff00ff00ff00ff16178065ffff0000ffff1660101b90,
  0x60101c65ffff0000ffff16178063ffffffff1660201b9060201c63ffffffff16,
  0x176101805118610180526106c85160c01c8066ff00ff00ff00ff1660081b9060,
  0x081c66ff00ff00ff00ff16178065ffff0000ffff1660101b9060101c65ffff00,
  0x00ffff16178063ffffffff1660201b9060201c63ffffffff16176101a0511861,
  0x01a0526106d05160c01c8066ff00ff00ff00ff1660081b9060081c66ff00ff00,
  0xff00ff16178065ffff0000ffff1660101b9060101c65ffff0000ffff16178063,
  0xffffffff1660201b9060201c63ffffffff16176101c051186101c0526106d851,
  0x60c01c8066ff00ff00ff00ff1660081b9060081c66ff00ff00ff00ff16178065,
  0xffff0000ffff1660101b9060101c65ffff0000ffff16178063ffffffff166020,
  0x1b9060201c63ffffffff16176101e051186101e0526106e05160c01c8066ff00,
  0xff00ff00ff1660081b9060081c66ff00ff00ff00ff16178065ffff0000ffff16,
  0x60101b9060101c65ffff0000ffff16178063ffffffff1660201b9060201c63ff,
  0xffffff161761020051186102005261066a610c74565b60886107205110610690,
  0x5761070051608801610700526088610720510361072052610047565b61076051,
  0x15610c72575f518066ff00ff00ff00ff1660081b9060081c66ff00ff00ff00ff,
  0x16178065ffff0000ffff1660101b9060101c65ffff0000ffff16178063ffffff,
  0xff1660201b9060201c63ffffffff161760c01b610660526020518066ff00ff00,
  0xff00ff1660081b9060081c66ff00ff00ff00ff16178065ffff0000ffff166010,
  0x1b9060101c65ffff0000ffff16178063ffffffff1660201b9060201c63ffffff,
  0xff161760c01b610668526040518066ff00ff00ff00ff1660081b9060081c66ff,
  0x00ff00ff00ff16178065ffff0000ffff1660101b9060101c65ffff0000ffff16,
  0x178063ffffffff1660201b9060201c63ffffffff161760c01b61067052606051,
  0x8066ff00ff00ff00ff1660081b9060081c66ff00ff00ff00ff16178065ffff00,
  0x00ffff1660101b9060101c65ffff0000ffff16178063ffffffff1660201b9060,
  0x201c63ffffffff161760c01b610678526080518066ff00ff00ff00ff1660081b,
  0x9060081c66ff00ff00ff00ff16178065ffff0000ffff1660101b9060101c65ff,
  0xff0000ffff16178063ffffffff1660201b9060201c63ffffffff161760c01b61,
  0x06805260a0518066ff00ff00ff00ff1660081b9060081c66ff00ff00ff00ff16,
  0x178065ffff0000ffff1660101b9060101c65ffff0000ffff16178063ffffffff,
  0x1660201b9060201c63ffffffff161760c01b6106885260c0518066ff00ff00ff,
  0x00ff1660081b9060081c66ff00ff00ff00ff16178065ffff0000ffff1660101b,
  0x9060101c65ffff0000ffff16178063ffffffff1660201b9060201c63ffffffff,
  0x161760c01b6106905260e0518066ff00ff00ff00ff1660081b9060081c66ff00,
  0xff00ff00ff16178065ffff0000ffff1660101b9060101c65ffff0000ffff1617,
  0x8063ffffffff1660201b9060201c63ffffffff161760c01b6106985261010051,
  0x8066ff00ff00ff00ff1660081b9060081c66ff00ff00ff00ff16178065ffff00,
  0x00ffff1660101b9060101c65ffff0000ffff16178063ffffffff1660201b9060,
  0x201c63ffffffff161760c01b6106a052610120518066ff00ff00ff00ff166008,
  0x1b9060081c66ff00ff00ff00ff16178065ffff0000ffff1660101b9060101c65,
  0xffff0000ffff16178063ffffffff1660201b9060201c63ffffffff161760c01b,
  0x6106a852610140518066ff00ff00ff00ff1660081b9060081c66ff00ff00ff00,
  0xff16178065ffff0000ffff1660101b9060101c65ffff0000ffff16178063ffff,
  0xffff1660201b9060201c63ffffffff161760c01b6106b052610160518066ff00,
  0xff00ff00ff1660081b9060081c66ff00ff00ff00ff16178065ffff0000ffff16,
  0x60101b9060101c65ffff0000ffff16178063ffffffff1660201b9060201c63ff,
  0xffffff161760c01b6106b852610180518066ff00ff00ff00ff1660081b906008,
  0x1c66ff00ff00ff00ff16178065ffff0000ffff1660101b9060101c65ffff0000,
  0xffff16178063ffffffff1660201b9060201c63ffffffff161760c01b6106c052,
  0x6101a0518066ff00ff00ff00ff1660081b9060081c66ff00ff00ff00ff161780,
  0x65ffff0000ffff1660101b9060101c65ffff0000ffff16178063ffffffff1660,
  0x201b9060201c63ffffffff161760c01b6106c8526101c0518066ff00ff00ff00,
  0xff1660081b9060081c66ff00ff00ff00ff16178065ffff0000ffff1660101b90,
  0x60101c65ffff0000ffff16178063ffffffff1660201b9060201c63ffffffff16,
  0x1760c01b6106d0526101e0518066ff00ff00ff00ff1660081b9060081c66ff00,
  0xff00ff00ff16178065ffff0000ffff1660101b9060101c65ffff0000ffff1617,
  0x8063ffffffff1660201b9060201c63ffffffff161760c01b6106d85261020051,
  0x8066ff00ff00ff00ff1660081b9060081c66ff00ff00ff00ff16178065ffff00,
  0x00ffff1660101b9060101c65ffff0000ffff16178063ffffffff1660201b9060,
  0x201c63ffffffff161760c01b6106e05260886107605110610c65576088610660,
  0x610740515e608861076051036107605261074051608801610740526107605115,
  0x610c7257610c60610c74565b610690565b61076051610660610740515e5b565b]

def runtimePrefix := NatCode.ofNat prefixNumber 3189

private theorem prefix_byte (h : Holds code 0 runtimePrefix) {i : Nat} {b : UInt8}
    (hi : i < 3189) (he : NatCode.natByte prefixNumber 3189 i = b) : ByteOp code i b := by
  have fit : i < runtimePrefix.size := by rw [runtimePrefix, NatCode.size_ofNat]; exact hi
  have bound : i < code.size := by simpa using h.lt fit
  refine ⟨bound, ?_⟩
  have e := h.getElem fit
  simp only [Nat.zero_add] at e
  exact e.trans ((NatCode.getElem_ofNat _ _ _ fit).trans he)

private theorem prefix_imm (h : Holds code 0 runtimePrefix) {i n v : Nat}
    (hn : n < 33) (hi : i+n < 3189)
    (byte : NatCode.natByte prefixNumber 3189 i = 0x5f + UInt8.ofNat n)
    (val : W (prefixNumber >>> (8 * (3189 - 1 - (i + n))) % 256 ^ n) = W v) :
    Imm code i n v := by
  refine ⟨hn, prefix_byte h (by omega) byte, ?_⟩
  have eq : pushData code i n = pushData runtimePrefix i n := by
    unfold pushData
    rw [bufferRead_eq, bufferRead_eq]
    apply congrArg (BitVec.ofNat 256)
    apply congrArg EthLib.Base.ByteOrder.ofBE
    refine List.map_congr_left fun j hj => ?_
    have lt := List.mem_range.mp hj
    have e := h.byteAtOrZero_eq (i := i+1+j)
      (by rw [runtimePrefix, NatCode.size_ofNat]; omega)
    rw [Nat.zero_add] at e
    exact e
  exact eq.trans ((NatCode.pushData_ofNat prefixNumber 3189 i n hi).trans val)

private theorem prefix_holds (h : Holds code 0 runtimePrefix) {i : Nat} {b : ByteArray}
    (hc : holdsNat prefixNumber 3189 i b = true) : Holds code i b := by
  have a : Holds runtimePrefix i b := holds_ofNat hc
  have bound := a.1
  have big := h.1
  apply Holds.of_byteAtOrZero (by omega)
  intro j hj
  have e := h.byteAtOrZero_eq (i := i+j) (by omega)
  rw [Nat.zero_add] at e
  exact e.trans (a.byteAtOrZero_eq hj)

private theorem prefix_dest (h : Holds code 0 runtimePrefix) {i : Nat}
    (hw : NatCode.walk prefixNumber 3189 3189 0 i = true)
    (hb : NatCode.natByte prefixNumber 3189 i = 0x5b) : Dest code i := by
  have liftB : ∀ {s d}, BoundaryFrom runtimePrefix s d → BoundaryFrom code s d := by
    intro s d bd
    have fit := h.1
    induction bd with
    | here l => exact .here (by omega)
    | @step s d l _ ih =>
      have e := h.byteAtOrZero_eq l
      rw [Nat.zero_add] at e
      refine .step (by omega) ?_
      rwa [nextOpcode_eq, e, ← nextOpcode_eq]
  have ok : Dest runtimePrefix i := NatCode.valid_of_walk hw hb
  obtain ⟨bd, eq⟩ := isValidJumpDest_iff_boundaryFrom.mp ok
  have e := h.byteAtOrZero_eq bd.bounds.2
  rw [Nat.zero_add] at e
  exact isValidJumpDest_iff_boundaryFrom.mpr ⟨liftB bd, e.trans eq⟩

local macro "layoutFacts " h:ident : tactic =>
  `(tactic| repeat' first
    | exact prefix_imm $h (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel)
    | exact prefix_byte $h (by decide +kernel) (by decide +kernel)
    | exact prefix_holds $h (by decide +kernel)
    | exact prefix_dest $h (by decide +kernel) (by decide +kernel)
    | decide +kernel
    | constructor)

private theorem prefix_entry (h : Holds code 0 runtimePrefix) : EntryAt code 48 := by
  layoutFacts h

private theorem prefix_mix (h : Holds code 0 runtimePrefix) :
    ∀ i < 17, MixAt code (mixPC 140 i) i := by
  suffices ∀ i : Fin 17, MixAt code (mixPC 140 i.val) i.val from fun i hi => this ⟨i, hi⟩
  intro i
  fin_cases i <;> layoutFacts h

private theorem prefix_extract (h : Holds code 0 runtimePrefix) :
    ∀ i < 17, ExtractAt code (extractPC 1690 i) i := by
  suffices ∀ i : Fin 17, ExtractAt code (extractPC 1690 i.val) i.val from fun i hi => this ⟨i, hi⟩
  intro i
  fin_cases i <;> layoutFacts h

private theorem prefix_absorb (h : Holds code 0 runtimePrefix) : AbsorbAt code 71 3188 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, prefix_mix h, ?_, ?_, ?_, ?_, ?_⟩
  all_goals layoutFacts h

private theorem prefix_squeeze (h : Holds code 0 runtimePrefix) : SqueezeAt code 1680 3188 := by
  refine ⟨?_, ?_, prefix_extract h, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals layoutFacts h

theorem xof_layout (size : code.size = 4562) (h : Holds code 0 runtimePrefix) : XofAt code := by
  refine ⟨size, ?_, ?_, ?_, ?_, prefix_entry h, prefix_absorb h, prefix_squeeze h, ?_, ?_⟩
  all_goals layoutFacts h

/-- Only the permutation depends on the bytes after the checked prefix. -/
theorem xof_runtime_spec (hf : .dencun ≤ fork) (len : code.size = 4562)
    (bytes : Holds code 0 runtimePrefix) (hp : PermAt code 3188 msg st ss rd)
    (hs : 32 ≤ msg.data.size)
    (hu : 8192 + max (msg.data.size-32) (requested msg.data) < 2 ^ 256)
    (hg : xofCost (msg.data.size-32) (requested msg.data) ≤ gas) :
    Spec fork (At code msg 0 [] .empty gas st ss rd)
      (Halted false (shake256 (payload msg.data) (requested msg.data))
        (gas-xofCost (msg.data.size-32) (requested msg.data)) st ss) :=
  xof_spec hf (xof_layout len bytes) hp hs hu hg

theorem xof_runtime_revert (hf : .dencun ≤ fork) (len : code.size = 4562)
    (bytes : Holds code 0 runtimePrefix) (hs : msg.data.size < 32) (hg : 26 ≤ gas) :
    Spec fork (At code msg 0 [] .empty gas st ss rd)
      (Halted true .empty (gas-26) st ss) :=
  let layout := xof_layout len bytes
  xof_revert hf layout.head layout.bad hs hg

/-- All memory charges telescope, even if neither input nor output touches address 8192. -/
theorem xof_cost_eq (l n : Nat) :
    xofCost l n = 199 + 3 * wordCount l + absorbCost l + squeezeCost n +
      memoryGasCost (high (boot (high 0 8192 l)) 8192 n) := by
  have a := memoryGasCost_mono (Nat.le_max_left (high 0 8192 l) 1920)
  change memoryGasCost (high 0 8192 l) ≤ memoryGasCost (boot (high 0 8192 l)) at a
  have b := memoryGasCost_mono (high_ge (boot (high 0 8192 l)) 8192 n)
  unfold xofCost headCost shakeCost bootCost growth
  rw [show memoryGasCost 0 = 0 from rfl]
  omega

end EvmShakeSlhDsa.Shake256.Proofs
