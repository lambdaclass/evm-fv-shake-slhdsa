import EvmShakeSlhDsa.Shake256.Proofs.Round

/-!
# End-to-End Formal Verification of the EVM `keccak_f1600` (`perm`) Subroutine

Proves `perm_spec`: for any contract bytecode holding the 1,374-byte relocated `perm` block
at offset `o` (Dencun+ fork), calling `perm` with `StateMem mem 0 A` and `1632 ≤ mem.size`:
- terminates cleanly at `ret.toNat` with stack `rest`,
- consumes **exact** `52,285` gas,
- transforms bank 0 (`0..799`) into `StateMem mem' 0 (keccakF A)`,
- preserves `mem'.size = mem.size` and every memory region `s ≥ 1632` (`rateBuf`, pointers, I/O).

Zero `sorry`, zero custom axioms, zero `native_decide`/`bv_decide`.
-/

namespace EvmShakeSlhDsa.Shake256.Proofs

open EthLib.Base (Fork U256 byteAtOrZero)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Cryptography.Hash.Keccak
open EvmShakeSlhDsa.Asm

/-! ## Relocated `perm` image predicate -/

/-- The 216-byte round-constant table: 24 entries of `PUSH8 || be 8 RC[i]`. -/
def rcTableList : List UInt8 :=
  RC.toList.flatMap fun c => 0x67 :: be 8 c.toNat

def rcTableBytes : ByteArray :=
  rcTableList.toByteArray

/-- The exact 52-byte tail of one round (from `o + 1106` to `o + 1158`):
    `iota + copy` (38 bytes) + `loop step` (12 bytes) + `exit` (2 bytes) = 52 bytes. -/
def iotaCopyCode (o : Nat) : Code :=
  Asm.push 8 ++ Asm.dup 2 ++ raw (0x61 :: be 2 (o + 1158)) ++ raw [0x01] ++
  Asm.add 1 ++ Asm.push 1600 ++ raw [0x39] ++
  Asm.rd 1600 ++ Asm.shr 192 ++ Asm.rd 800 ++ raw [0x18] ++ Asm.wr 800 ++
  Asm.copy 0 800 800

def loopStepCode (o : Nat) : Code :=
  Asm.add 9 ++ Asm.dup 1 ++ Asm.push 216 ++ raw [0x14, 0x15] ++
  raw (0x61 :: be 2 (o + 2)) ++ raw [0x57]

/-- Complete 1,374-byte assembled image of `Shake256.perm` relocated at offset `o`. -/
def permBytesAt (o : Nat) : ByteArray :=
  flatBytes (
    raw [0x5b, 0x5f, 0x5b] ++
    many 5 parity ++
    many 5 delta ++
    many 5 row ++
    raw (List.replicate 10 0x50) ++
    iotaCopyCode o ++
    loopStepCode o ++
    raw [0x50, 0x56]) ++
  rcTableBytes

/-- Certificate that `code` contains `Shake256.perm` relocated at offset `o`,
    with `o` and `o + 2` valid `JUMPDEST`s. -/
structure HasPerm (code : ByteArray) (o : Nat) : Prop where
  lt_u16 : o + 1158 < 65536
  holds : Holds code o (permBytesAt o)
  valid_perm : isValidJumpDest (validJumpDestinations code) o = true
  valid_round : isValidJumpDest (validJumpDestinations code) (o + 2) = true

/-! ## Helper lemmas for `CODECOPY` + `MLOAD 1600` + `SHR 192` -/

theorem lane_eq_ofNat (c : UInt64) : lane c = BitVec.ofNat 256 c.toNat := by
  apply BitVec.eq_of_toNat_eq
  simp only [lane, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rfl

theorem ofBE_lt_pow (bs : List UInt8) :
    EthLib.Base.ByteOrder.ofBE bs < 256 ^ bs.length := by
  induction bs with
  | nil => simp
  | cons b tl ih =>
    have hsplit : b :: tl = [b] ++ tl := rfl
    rw [hsplit, EthLib.Base.ByteOrder.ofBE_append, ofBE_singleton]
    simp only [List.length_append, List.length_singleton, Nat.add_comm 1]
    rw [Nat.pow_succ]
    have hb : b.toNat ≤ 255 := by have := b.toNat_lt; omega
    have hmul : b.toNat * 256 ^ tl.length ≤ 255 * 256 ^ tl.length := Nat.mul_le_mul_right _ hb
    omega

/-- Reading 32 bytes from `memoryWrite mem 1600 (be 8 c.toNat)` and shifting right by 192
    recovers `lane c` regardless of the trailing 24 bytes in `mem[1608..1631]`. -/
theorem shr192_loadWord_be8 (mem : ByteArray) (c : UInt64) (hfit : 1632 ≤ mem.size) :
    bitwiseShr (BitVec.ofNat 256 192)
      (loadWord (memoryReadBytes (memoryWrite mem 1600 (be 8 c.toNat).toByteArray) 1600 32) 0 32) =
    lane c := by
  let w8 : ByteArray := (be 8 c.toNat).toByteArray
  have hw8_sz : w8.size = 8 := by simp [w8, size_be]
  let m' := memoryWrite mem 1600 w8
  have hm'_sz : m'.size = mem.size := size_memoryWrite (by rw [hw8_sz]; omega)
  let rd32 := memoryReadBytes m' 1600 32
  have hrd32_sz : rd32.size = 32 := size_memoryReadBytes (by omega)
  have hbuf_eq : bufferRead rd32 0 32 = be 8 c.toNat ++ (bufferRead rd32 0 32).drop 8 := by
    have hlen : (bufferRead rd32 0 32).length = 32 := bufferRead_length rd32 0 32
    have htake : (bufferRead rd32 0 32).take 8 = be 8 c.toNat := by
      apply List.ext_getElem
      · simp [hlen, size_be]
      · intro i hi1 hi2
        have hi8 : i < 8 := by simp [size_be] at hi2; exact hi2
        have h1 : (bufferRead rd32 0 32)[i]'(by omega) = byteAtOrZero rd32 i := by
          have hb := byteAtOrZero_bufferRead rd32 0 32 i
          simp only [Nat.zero_add, show i < 32 by omega, ↓reduceIte] at hb
          rw [← hb]
          simp [byteAtOrZero, hlen, show i < 32 by omega]
        have h2 : byteAtOrZero rd32 i = byteAtOrZero m' (1600 + i) := by
          have := byteAtOrZero_memoryReadBytes (memory := m') (start := 1600) (size := 32)
            (by omega) i
          simpa [rd32, show i < 32 by omega] using this
        have h3 : byteAtOrZero m' (1600 + i) = byteAtOrZero w8 i := by
          have hholds : Holds m' 1600 w8 := holds_memoryWrite (by rw [hw8_sz]; omega)
          exact hholds.byteAtOrZero_eq (by rw [hw8_sz]; exact hi8)
        have h4 : byteAtOrZero w8 i = (be 8 c.toNat)[i]'hi2 := by
          have hwdata : w8.data.toList = be 8 c.toNat := toByteArray_data_toList (be 8 c.toNat)
          simp only [byteAtOrZero, hw8_sz, hi8, ↓reduceDIte]
          have hget : w8[i]'(by rw [hw8_sz]; exact hi8) = w8.data.toList[i]'(by rw [hwdata]; exact hi2) := by
            rfl
          rw [hget]
          simp only [hwdata]
        rw [List.getElem_take, h1, h2, h3, h4]
    rw [← htake, List.take_append_drop]
  let tail24 := (bufferRead rd32 0 32).drop 8
  have hdrop_len : tail24.length = 24 := by
    simp [tail24, bufferRead_length]
  have hrest_lt : EthLib.Base.ByteOrder.ofBE tail24 < 2 ^ 192 := by
    have h := ofBE_lt_pow tail24
    rw [hdrop_len] at h
    have hpow : (256 : Nat) ^ 24 = 2 ^ 192 := by decide
    omega
  have hc_lt : c.toNat < 256 ^ 8 := by
    have := c.toNat_lt
    have : (256 : Nat) ^ 8 = 2 ^ 64 := by decide
    omega
  have hofbe : EthLib.Base.ByteOrder.ofBE (bufferRead rd32 0 32) =
      c.toNat * 2 ^ 192 + EthLib.Base.ByteOrder.ofBE tail24 := by
    have hbuf' : bufferRead rd32 0 32 = be 8 c.toNat ++ tail24 := hbuf_eq
    rw [hbuf', EthLib.Base.ByteOrder.ofBE_append, ofBE_be 8 c.toNat hc_lt, hdrop_len]
    have hpow : (256 : Nat) ^ 24 = 2 ^ 192 := by decide
    rw [hpow]
  have hlt256 : c.toNat * 2 ^ 192 + EthLib.Base.ByteOrder.ofBE tail24 < 2 ^ 256 := by
    have := c.toNat_lt
    have h256 : (2 : Nat) ^ 256 = 2 ^ 64 * 2 ^ 192 := by decide
    omega
  unfold loadWord bitwiseShr
  rw [hofbe]
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 192 < 2 ^ 256 by decide),
    show 192 < 256 by decide, ↓reduceIte]
  rw [lane_eq_ofNat]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt256,
    Nat.mod_eq_of_lt (show c.toNat < 2 ^ 256 by have := c.toNat_lt; omega)]
  rw [Nat.shiftRight_eq_div_pow, Nat.mul_comm c.toNat (2 ^ 192)]
  have hpos : 0 < (2 : Nat) ^ 192 := by positivity
  rw [Nat.mul_add_div hpos, Nat.div_eq_of_lt hrest_lt, Nat.add_zero]

theorem flatMap_rc_len (xs : List UInt64) :
    (xs.flatMap fun c => 0x67 :: be 8 c.toNat).length = 9 * xs.length := by
  induction xs with
  | nil => simp
  | cons x tl ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, size_be, ih]
    omega

theorem size_rcTableList : rcTableList.length = 216 := by
  rw [rcTableList, flatMap_rc_len]
  have hrc : RC.toList.length = 24 := by rw [Vector.length_toList]; rfl
  omega

theorem size_rcTableBytes : rcTableBytes.size = 216 := by
  rw [rcTableBytes, List.size_toByteArray, size_rcTableList]

theorem flatMap_rc_getElem (xs : List UInt64) (i : Nat) (hi : i < xs.length) (j : Fin 8) :
    (xs.flatMap fun c => 0x67 :: be 8 c.toNat)[9 * i + 1 + j.val]'(by rw [flatMap_rc_len]; omega) =
      (be 8 (xs[i]'hi).toNat)[j.val]'(by rw [size_be]; exact j.isLt) := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x tl ih =>
    cases i with
    | zero =>
      simp only [List.flatMap_cons, Nat.mul_zero, Nat.zero_add, List.getElem_cons_zero]
      have hlen : (0x67 :: be 8 x.toNat).length = 9 := by simp [size_be]
      rw [List.getElem_append_left (by omega)]
      simp only [Nat.add_comm 1 j.val, List.getElem_cons_succ]
    | succ k =>
      simp only [List.flatMap_cons, List.getElem_cons_succ]
      have hlen : (0x67 :: be 8 x.toNat).length = 9 := by simp [size_be]
      rw [List.getElem_append_right (by omega)]
      have idx_eq : 9 * (k + 1) + 1 + j.val - (0x67 :: be 8 x.toNat).length = 9 * k + 1 + j.val := by
        rw [hlen]; omega
      simp only [idx_eq]
      exact ih k (by simp at hi; omega)

theorem rcTable_byte (ir : Fin ROUNDS) (j : Fin 8) :
    rcTableList[9 * ir.val + 1 + j.val]'(by rw [size_rcTableList]; have := ir.isLt; simp only [ROUNDS] at this; omega) =
      (be 8 (RC[ir]).toNat)[j.val]'(by rw [size_be]; exact j.isLt) := by
  have hlen : RC.toList.length = 24 := by rw [Vector.length_toList]; rfl
  have hi : ir.val < RC.toList.length := by rw [hlen]; exact ir.isLt
  have h := flatMap_rc_getElem RC.toList ir.val hi j
  have hget : RC.toList[ir.val]'hi = RC[ir] := Vector.getElem_toList (xs := RC) (i := ir.val) hi
  rw [hget] at h
  exact h

private theorem toByteArray_getElem (l : List UInt8) (i : Nat) (hi : i < l.toByteArray.size) :
    l.toByteArray[i]'hi = l[i]'(by rw [List.size_toByteArray] at hi; exact hi) := by
  have hd : l.toByteArray.data.toList = l := toByteArray_data_toList l
  change l.toByteArray.data.toList[i]'_ = _
  simp only [hd]

/-- Entry `ir` of `rcTableBytes` holds `be 8 RC[ir].toNat` at offset `9 * ir + 1`. -/
theorem rcTable_entry (ir : Fin ROUNDS) :
    Holds rcTableBytes (9 * ir.val + 1) (be 8 (RC[ir]).toNat).toByteArray := by
  have hsz8 : ((be 8 (RC[ir]).toNat).toByteArray).size = 8 := by simp [size_be]
  refine Holds.of_byteAtOrZero (by rw [size_rcTableBytes, hsz8]; have := ir.isLt; simp only [ROUNDS] at this; omega) ?_
  intro j hj
  rw [hsz8] at hj
  have hlt1 : 9 * ir.val + 1 + j < rcTableBytes.size := by
    rw [size_rcTableBytes]; have := ir.isLt; simp only [ROUNDS] at this; omega
  have hlt2 : j < ((be 8 (RC[ir]).toNat).toByteArray).size := by rw [hsz8]; exact hj
  simp only [byteAtOrZero, hlt1, hlt2, ↓reduceDIte]
  have hg1 := toByteArray_getElem rcTableList (9 * ir.val + 1 + j) hlt1
  have hg2 := toByteArray_getElem (be 8 (RC[ir]).toNat) j hlt2
  exact (hg1.trans (rcTable_byte ir ⟨j, hj⟩)).trans hg2.symm

theorem size_iotaCopyCode (o : Nat) : (flatBytes (iotaCopyCode o)).size = 38 := by
  have h8 : pushLen 8 = 2 := by decide
  have h1 : pushLen 1 = 2 := by decide
  have h1600 : pushLen 1600 = 3 := by decide
  have h192 : pushLen 192 = 2 := by decide
  have h800 : pushLen 800 = 3 := by decide
  have h0 : pushLen 0 = 1 := by decide
  have hbe2 : (0x61 :: be 2 (o + 1158)).toByteArray.size = 3 := by simp [size_be]
  simp only [iotaCopyCode, Asm.dup, Asm.add, Asm.rd, Asm.shr, Asm.wr, Asm.copy,
    flatBytes_append, flatBytes_raw, ByteArray.size_append, size_flatBytes_push,
    size_single_byte, h8, h1, h1600, h192, h800, h0, hbe2]

theorem size_loopStepCode (o : Nat) : (flatBytes (loopStepCode o)).size = 12 := by
  have h9 : pushLen 9 = 2 := by decide
  have h216 : pushLen 216 = 2 := by decide
  have h2b : ([0x14, 0x15] : List UInt8).toByteArray.size = 2 := rfl
  have hbe2 : (0x61 :: be 2 (o + 2)).toByteArray.size = 3 := by simp [size_be]
  simp only [loopStepCode, Asm.add, Asm.dup, flatBytes_append, flatBytes_raw,
    ByteArray.size_append, size_flatBytes_push, size_single_byte, h9, h216, h2b, hbe2]

/-- Helper for `PUSH2` of a 16-bit value `v < 65536`. -/
theorem push2_spec {fork : Fork} {code mem rd : ByteArray} {msg : Message fork}
    {st : EthLib.Execution.State.TransactionState} {ss : Substate}
    {pc gas v : Nat} {stack : List U256}
    (hv : v < 65536)
    (hcode : Holds code pc (0x61 :: be 2 v).toByteArray)
    (hroom : stack.length < STACK_LIMIT)
    (hgas : 3 ≤ gas) :
    Hoare fork (At code msg pc stack mem gas st ss rd)
      (At code msg (pc + 3) (BitVec.ofNat 256 v :: stack) mem (gas - 3) st ss rd) := by
  have hsz : ((0x61 :: be 2 v).toByteArray).size = 3 := by simp [size_be]
  have hlt : pc < code.size := hcode.lt (i := 0) (by rw [hsz]; omega)
  have hb : code[pc]'hlt = 0x5f + UInt8.ofNat 2 := by
    have := hcode.getElem (i := 0) (by rw [hsz]; omega)
    simpa using this
  have hpd : pushData code pc 2 = BitVec.ofNat 256 v := by
    have h := hcode.pushData (i := 0) (k := 2) (by rw [hsz]; omega)
    simp only [Nat.add_zero] at h
    rw [h]
    have hdata := toByteArray_data_toList (0x61 :: be 2 v)
    rw [hdata, List.drop_succ_cons, List.drop_zero,
      List.take_of_length_le (by rw [size_be]), ofBE_be 2 v (by omega)]
  exact Logic.push (fork := fork) (code := code) (message := msg) (pc := pc)
    (stack := stack) (memory := mem) (gas := gas) (state := st) (substate := ss)
    (returnData := rd) (n := ⟨2, by decide⟩) (word := BitVec.ofNat 256 v)
    (by decide) hlt hb (by decide) hpd hgas hroom

private theorem iota_update_eq (ir : Fin ROUNDS) (B : State) :
    (State.ofFn fun j : Fin 25 => if j = 0 then B.get 0 ^^^ RC[ir] else B.get j) = iota ir B := by
  apply State.ext_get
  intro j
  rw [State.get_ofFn, iota_eq_iotaWith, get_iotaWith]
  by_cases hj : j = 0
  · subst hj; simp [RC]
  · simp [hj]

/-- `iota + copy` (38 bytes, 140 gas): XORs `RC[ir]` into bank 1 lane 0,
    copies bank 1 (`800..1599`) to bank 0 (`0..799`), preserves `s ≥ 1632`. -/
theorem iota_copy_spec {fork : Fork} (hfork : .dencun ≤ fork)
    {code mem rd : ByteArray} {msg : Message fork}
    {st : EthLib.Execution.State.TransactionState} {ss : Substate}
    {o gas : Nat} (ir : Fin ROUNDS) {B : State} {tail : List U256}
    (ho : o + 1158 < 65536)
    (hcode : Holds code (o + 1106) (flatBytes (iotaCopyCode o)))
    (hrc : Holds code (o + 1158) rcTableBytes)
    (hB : StateMem mem 800 B)
    (hmem_sz : 1632 ≤ mem.size)
    (hroom : tail.length + 7 < STACK_LIMIT)
    (hgas : 140 ≤ gas) :
    Hoare fork
      (At code msg (o + 1106) (BitVec.ofNat 256 (9 * ir.val) :: tail) mem gas st ss rd)
      (fun evm => ∃ mem',
        (mem'.size = mem.size ∧
         StateMem mem' 0 (iota ir B) ∧
         (∀ s bs, 1632 ≤ s → Holds mem s bs → Holds mem' s bs)) ∧
        At code msg (o + 1144) (BitVec.ofNat 256 (9 * ir.val) :: tail) mem' (gas - 140)
          st ss rd evm) := by
  have hshap : .shapella ≤ fork := Nat.le_trans (by decide) hfork
  have hconst : .constantinople ≤ fork := Nat.le_trans (by decide) hfork
  simp only [iotaCopyCode, Asm.dup, Asm.add, Asm.shr, Asm.copy,
    List.append_assoc, flatBytes_append] at hcode
  -- Peel off each piece from the right-associated Holds
  have c_p8    := hcode.left;  have h1 := hcode.right
  have c_dup2  := h1.left;     have h2 := h1.right
  have c_rc    := h2.left;     have h3 := h2.right
  have c_add1  := h3.left;     have h4 := h3.right
  have c_p1    := h4.left;     have h5 := h4.right
  have c_add2  := h5.left;     have h6 := h5.right
  have c_p1600 := h6.left;     have h7 := h6.right
  have c_ccopy := h7.left;     have h8 := h7.right
  have c_rd16  := h8.left;     have h9 := h8.right
  have c_p192  := h9.left;     have h10 := h9.right
  have c_shr   := h10.left;    have h11 := h10.right
  have c_rd800 := h11.left;    have h12 := h11.right
  have c_xor   := h12.left;    have h13 := h12.right
  have c_wr800 := h13.left;    have h14 := h13.right
  have c_p800a := h14.left;    have h15 := h14.right
  have c_p800b := h15.left;    have h16 := h15.right
  have c_p0    := h16.left;    have c_mcopy := h16.right
  have hbe2 : (0x61 :: be 2 (o + 1158)).toByteArray.size = 3 := by simp [size_be]
  have hp8    : pushLen 8 = 2 ∧ pushCost 8 = 3 := by decide
  have hp1    : pushLen 1 = 2 ∧ pushCost 1 = 3 := by decide
  have hp1600 : pushLen 1600 = 3 ∧ pushCost 1600 = 3 := by decide
  have hp192  : pushLen 192 = 2 ∧ pushCost 192 = 3 := by decide
  have hp800  : pushLen 800 = 3 ∧ pushCost 800 = 3 := by decide
  have hp0    : pushLen 0 = 1 ∧ pushCost 0 = 2 := by decide
  simp only [flatBytes_raw, size_flatBytes_push, size_flatBytes_rd, size_flatBytes_wr,
    size_single_byte, hbe2, hp8.1, hp1.1, hp1600.1, hp192.1, hp800.1, hp0.1, Nat.add_assoc]
    at c_p8 c_dup2 c_rc c_add1 c_p1 c_add2 c_p1600 c_ccopy c_rd16 c_p192 c_shr c_rd800 c_xor
      c_wr800 c_p800a c_p800b c_p0 c_mcopy
  let cnt : U256 := BitVec.ofNat 256 (9 * ir.val)
  let s0 := cnt :: tail
  -- 1. PUSH 8 (o+1106 -> o+1108, -3)
  have t1 := push_spec hshap (mem := mem) (rd := rd) (msg := msg) (st := st) (ss := ss)
    (pc := o + 1106) (gas := gas) (x := 8) (stack := s0) (by decide) c_p8
    (by simp [s0]; omega) (by rw [hp8.2]; omega)
  rw [hp8.1, hp8.2] at t1
  -- 2. DUP2 (o+1108 -> o+1109, -3)
  have t2 := Logic.dup (fork := fork) (code := code) (message := msg) (pc := o + 1108)
    (stack := BitVec.ofNat 256 8 :: s0)
    (memory := mem) (gas := gas - 3) (state := st) (substate := ss) (returnData := rd)
    ⟨1, by decide⟩ (c_dup2.lt (i := 0) (by decide)) (c_dup2.getElem (i := 0) (by decide))
    (x := cnt) rfl (by omega) (by simp [s0]; omega)
  -- 3. PUSH2 (o + 1158) (o+1109 -> o+1112, -3)
  have t3 := push2_spec (fork := fork) (mem := mem) (rd := rd) (msg := msg) (st := st) (ss := ss)
    (pc := o + 1109) (gas := gas - 3 - 3) (v := o + 1158) (stack := cnt :: BitVec.ofNat 256 8 :: s0)
    ho c_rc (by simp [s0]; omega) (by omega)
  -- 4. ADD (o+1112 -> o+1113, -3)
  have t4 := add_rule (fork := fork) (code := code) (message := msg) (pc := o + 1112)
    (x := BitVec.ofNat 256 (o + 1158)) (y := cnt) (rest := BitVec.ofNat 256 8 :: s0)
    (memory := mem) (gas := gas - 3 - 3 - 3) (state := st) (substate := ss) (returnData := rd)
    (c_add1.lt (i := 0) (by decide)) (c_add1.getElem (i := 0) (by decide)) (by omega)
  -- 5. PUSH 1 (o+1113 -> o+1115, -3)
  have hadd1 : EthLib.Execution.Evm.add (BitVec.ofNat 256 (o + 1158)) cnt = BitVec.ofNat 256 (o + 1158 + 9 * ir.val) := by
    apply BitVec.eq_of_toNat_eq; simp [EthLib.Execution.Evm.add, cnt]
  have t5 := push_spec hshap (mem := mem) (rd := rd) (msg := msg) (st := st) (ss := ss)
    (pc := o + 1113) (gas := gas - 3 - 3 - 3 - 3) (x := 1)
    (stack := BitVec.ofNat 256 (o + 1158 + 9 * ir.val) :: BitVec.ofNat 256 8 :: s0)
    (by decide) c_p1 (by simp [s0]; omega) (by rw [hp1.2]; omega)
  rw [hp1.1, hp1.2] at t5
  -- 6. ADD (o+1115 -> o+1116, -3)
  have t6 := add_rule (fork := fork) (code := code) (message := msg) (pc := o + 1115)
    (x := BitVec.ofNat 256 1) (y := BitVec.ofNat 256 (o + 1158 + 9 * ir.val))
    (rest := BitVec.ofNat 256 8 :: s0) (memory := mem) (gas := gas - 3 - 3 - 3 - 3 - 3)
    (state := st) (substate := ss) (returnData := rd)
    (c_add2.lt (i := 0) (by decide)) (c_add2.getElem (i := 0) (by decide)) (by omega)
  have hadd2 : EthLib.Execution.Evm.add (BitVec.ofNat 256 1) (BitVec.ofNat 256 (o + 1158 + 9 * ir.val)) =
      BitVec.ofNat 256 (o + 1158 + (9 * ir.val + 1)) := by
    apply BitVec.eq_of_toNat_eq; simp [EthLib.Execution.Evm.add]; omega
  -- 7. PUSH 1600 (o+1116 -> o+1119, -3)
  have t7 := push_spec hshap (mem := mem) (rd := rd) (msg := msg) (st := st) (ss := ss)
    (pc := o + 1116) (gas := gas - 3 - 3 - 3 - 3 - 3 - 3) (x := 1600)
    (stack := BitVec.ofNat 256 (o + 1158 + (9 * ir.val + 1)) :: BitVec.ofNat 256 8 :: s0)
    (by decide) c_p1600 (by simp [s0]; omega) (by rw [hp1600.2]; omega)
  rw [hp1600.1, hp1600.2] at t7
  -- 8. CODECOPY (o+1119 -> o+1120, -6)
  have hir24 : ir.val < 24 := ir.isLt
  have hsz8 : ((be 8 (RC[ir]).toNat).toByteArray).size = 8 := by simp [size_be]
  have hrc_entry : Holds code (o + 1158 + (9 * ir.val + 1)) (be 8 (RC[ir]).toNat).toByteArray := by
    have hsub := rcTable_entry ir
    have hread := hrc.read (offset := 9 * ir.val + 1) (length := 8) (by rw [size_rcTableBytes]; omega)
    have heq : memoryReadBytes rcTableBytes (9 * ir.val + 1) 8 = (be 8 (RC[ir]).toNat).toByteArray := by
      have h2 := hsub.2
      rw [List.size_toByteArray, size_be] at h2
      exact h2
    rw [heq] at hread
    exact hread
  have hbuf_rc : ⟨(bufferRead code (o + 1158 + (9 * ir.val + 1)) 8).toArray⟩ =
      (be 8 (RC[ir]).toNat).toByteArray := by
    have h2 := hrc_entry.2
    rw [hsz8] at h2
    rw [← h2]
    have h1 := memoryReadBytes_eq_bufferBytes (memory := code) (start := o + 1158 + (9 * ir.val + 1))
      (size := 8) (by have := hrc_entry.1; rw [hsz8] at this; omega)
    rw [h1, bufferBytes_eq]
  let m1 := memoryWrite mem 1600 (be 8 (RC[ir]).toNat).toByteArray
  have hm1_sz : m1.size = mem.size := size_memoryWrite (by rw [hsz8]; omega)
  have h8_nat : (BitVec.ofNat 256 8).toNat = 8 := by decide
  have h1600_nat : (BitVec.ofNat 256 1600).toNat = 1600 := by decide
  have h0_nat : (BitVec.ofNat 256 0).toNat = 0 := by decide
  have h800_nat : (BitVec.ofNat 256 800).toNat = 800 := by decide
  have hwc8 : 3 + 3 * wordCount (BitVec.ofNat 256 8).toNat = 6 := by decide
  have hoff_nat : (BitVec.ofNat 256 (o + 1158 + (9 * ir.val + 1))).toNat =
      o + 1158 + (9 * ir.val + 1) := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have t8 := codecopy_within (fork := fork) (code := code) (mem := mem) (rd := rd) (msg := msg)
    (st := st) (ss := ss) (pc := o + 1119) (gas := gas - 21)
    (dst := BitVec.ofNat 256 1600) (off := BitVec.ofNat 256 (o + 1158 + (9 * ir.val + 1)))
    (len := BitVec.ofNat 256 8) (rest := s0)
    (c_ccopy.lt (i := 0) (by decide)) (c_ccopy.getElem (i := 0) (by decide))
    (by simp; omega) (by rw [hwc8]; omega)
  rw [hwc8, hoff_nat, h8_nat, h1600_nat, hbuf_rc] at t8
  -- 9. rd 1600 (o+1120 -> o+1124, -6): push 1600 + MLOAD
  rw [Asm.rd, flatBytes_append, flatBytes_raw] at c_rd16
  have c_rd16_p := c_rd16.left
  have c_rd16_l := c_rd16.right
  rw [size_flatBytes_push, hp1600.1] at c_rd16_l
  have t9a := push_spec hshap (mem := m1) (rd := rd) (msg := msg) (st := st) (ss := ss)
    (pc := o + 1120) (gas := gas - 27) (x := 1600) (stack := s0)
    (by decide) c_rd16_p (by simp [s0]; omega) (by rw [hp1600.2]; omega)
  rw [hp1600.1, hp1600.2] at t9a
  let w1600 := loadWord (memoryReadBytes m1 1600 32) 0 32
  have hex16 : extendMemory m1.size [(BitVec.ofNat 256 1600, 32)] = ⟨0, 0⟩ :=
    extendMemory_of_le (by simp [hm1_sz]; omega)
  have t9b := mload (fork := fork) (code := code) (message := msg) (pc := o + 1123)
    (start := BitVec.ofNat 256 1600) (rest := s0) (memory := m1) (gas := gas - 30)
    (state := st) (substate := ss) (returnData := rd)
    (c_rd16_l.lt (i := 0) (by decide)) (c_rd16_l.getElem (i := 0) (by decide))
    (by rw [hex16]; dsimp; omega)
  rw [hex16] at t9b; dsimp only at t9b; rw [memoryExtend_zero, Nat.add_zero, h1600_nat] at t9b
  -- 10. PUSH 192 + SHR (o+1124 -> o+1127, -6)
  have t10a := push_spec hshap (mem := m1) (rd := rd) (msg := msg) (st := st) (ss := ss)
    (pc := o + 1124) (gas := gas - 33) (x := 192) (stack := w1600 :: s0)
    (by decide) c_p192 (by simp [s0]; omega) (by rw [hp192.2]; omega)
  rw [hp192.1, hp192.2] at t10a
  have t10b := shr_rule (fork := fork) hconst (code := code) (message := msg) (pc := o + 1126)
    (x := BitVec.ofNat 256 192) (y := w1600) (rest := s0) (memory := m1) (gas := gas - 36)
    (state := st) (substate := ss) (returnData := rd)
    (c_shr.lt (i := 0) (by decide)) (c_shr.getElem (i := 0) (by decide)) (by omega)
  have hshr_rc : bitwiseShr (BitVec.ofNat 256 192) w1600 = lane RC[ir] :=
    shr192_loadWord_be8 mem RC[ir] hmem_sz
  rw [hshr_rc] at t10b
  -- 11. rd 800 + XOR + wr 800 (o+1127 -> o+1136, -15)
  have hB1 : StateMem m1 800 B :=
    stateMem_write_disjoint hB (by rw [hsz8]; omega) (.inl (by omega))
  have hB1_0 : Holds m1 800 (wordBytes (lane (B.get 0))) := by simpa using hB1 0
  have t11 := rd_spec hshap (mem := m1) (rd := rd) (msg := msg) (st := st) (ss := ss)
    (pc := o + 1127) (gas := gas - 39) (a := 800) (w := lane (B.get 0))
    (stack := lane RC[ir] :: s0) (by decide) c_rd800 hB1_0 (by simp [s0]; omega)
    (by rw [hp800.2]; omega)
  rw [hp800.1, hp800.2] at t11
  have t12 := xor_rule (fork := fork) (code := code) (message := msg) (pc := o + 1131)
    (x := lane (B.get 0)) (y := lane RC[ir]) (rest := s0) (memory := m1) (gas := gas - 45)
    (state := st) (substate := ss) (returnData := rd)
    (c_xor.lt (i := 0) (by decide)) (c_xor.getElem (i := 0) (by decide)) (by omega)
  rw [xor_lane] at t12
  let m2 := memoryWrite m1 800 (wordBytes (lane (B.get 0 ^^^ RC[ir])))
  have hm2_sz : m2.size = mem.size := (size_memoryWrite (by rw [size_wordBytes]; omega)).trans hm1_sz
  have t13 := wr_spec hshap (mem := m1) (rd := rd) (msg := msg) (st := st) (ss := ss)
    (pc := o + 1132) (gas := gas - 48) (a := 800) (v := lane (B.get 0 ^^^ RC[ir])) (stack := s0)
    (by decide) c_wr800 (by omega) (by simp [s0]; omega) (by rw [hp800.2]; omega)
  rw [hp800.1, hp800.2] at t13
  -- 12. copy 0 800 800 (o+1136 -> o+1144, -86)
  have t14a := push_spec hshap (mem := m2) (rd := rd) (msg := msg) (st := st) (ss := ss)
    (pc := o + 1136) (gas := gas - 54) (x := 800) (stack := s0)
    (by decide) c_p800a (by simp [s0]; omega) (by rw [hp800.2]; omega)
  rw [hp800.1, hp800.2] at t14a
  have t14b := push_spec hshap (mem := m2) (rd := rd) (msg := msg) (st := st) (ss := ss)
    (pc := o + 1139) (gas := gas - 57) (x := 800) (stack := BitVec.ofNat 256 800 :: s0)
    (by decide) c_p800b (by simp [s0]; omega) (by rw [hp800.2]; omega)
  rw [hp800.1, hp800.2] at t14b
  have t14c := push_spec hshap (mem := m2) (rd := rd) (msg := msg) (st := st) (ss := ss)
    (pc := o + 1142) (gas := gas - 60) (x := 0)
    (stack := BitVec.ofNat 256 800 :: BitVec.ofNat 256 800 :: s0)
    (by decide) c_p0 (by simp [s0]; omega) (by rw [hp0.2]; omega)
  rw [hp0.1, hp0.2] at t14c
  have hwc800 : 3 + 3 * wordCount (BitVec.ofNat 256 800).toNat = 78 := by decide
  have t14d := mcopy_within hfork (code := code) (mem := m2) (rd := rd) (msg := msg)
    (st := st) (ss := ss) (pc := o + 1143) (gas := gas - 62)
    (dst := BitVec.ofNat 256 0) (src := BitVec.ofNat 256 800) (len := BitVec.ofNat 256 800)
    (rest := s0) (c_mcopy.lt (i := 0) (by decide)) (c_mcopy.getElem (i := 0) (by decide))
    (by simp [hm2_sz]; omega) (by simp [hm2_sz]; omega) (by rw [hwc800]; omega)
  rw [hwc800, h0_nat, h800_nat] at t14d
  let m3 := memoryWrite m2 0 (memoryReadBytes m2 800 800)
  have hm3_sz : m3.size = mem.size :=
    (size_memoryWrite (by rw [size_memoryReadBytes (by omega)]; omega)).trans hm2_sz
  -- Flat linear composition (O(N) elaboration)
  rw [show o + 1106 + 2 = o + 1108 by omega] at t1
  rw [show o + 1108 + 1 = o + 1109 by omega] at t2
  rw [show o + 1109 + 3 = o + 1112 by omega] at t3
  rw [show o + 1112 + 1 = o + 1113 by omega, hadd1] at t4
  rw [show o + 1113 + 2 = o + 1115 by omega] at t5
  rw [show o + 1115 + 1 = o + 1116 by omega, hadd2] at t6
  rw [show o + 1116 + 3 = o + 1119 by omega, show gas - 3 - 3 - 3 - 3 - 3 - 3 - 3 = gas - 21 by omega] at t7
  rw [show o + 1119 + 1 = o + 1120 by omega, show gas - 21 - 6 = gas - 27 by omega] at t8
  rw [show o + 1120 + 3 = o + 1123 by omega, show gas - 27 - 3 = gas - 30 by omega] at t9a
  rw [show o + 1123 + 1 = o + 1124 by omega, show gas - 30 - 3 = gas - 33 by omega] at t9b
  rw [show o + 1124 + 2 = o + 1126 by omega, show gas - 33 - 3 = gas - 36 by omega] at t10a
  rw [show o + 1126 + 1 = o + 1127 by omega, show gas - 36 - 3 = gas - 39 by omega] at t10b
  rw [show o + 1127 + (3 + 1) = o + 1131 by omega, show gas - 39 - (3 + 3) = gas - 45 by omega] at t11
  rw [show o + 1131 + 1 = o + 1132 by omega, show gas - 45 - 3 = gas - 48 by omega] at t12
  rw [show o + 1132 + (3 + 1) = o + 1136 by omega, show gas - 48 - (3 + 3) = gas - 54 by omega] at t13
  rw [show o + 1136 + 3 = o + 1139 by omega, show gas - 54 - 3 = gas - 57 by omega] at t14a
  rw [show o + 1139 + 3 = o + 1142 by omega, show gas - 57 - 3 = gas - 60 by omega] at t14b
  rw [show o + 1142 + 1 = o + 1143 by omega, show gas - 60 - 2 = gas - 62 by omega] at t14c
  rw [show o + 1143 + 1 = o + 1144 by omega, show gas - 62 - 78 = gas - 140 by omega] at t14d
  have q1 := t1.seq t2
  have q2 := q1.seq t3
  have q3 := q2.seq t4
  have q4 := q3.seq t5
  have q5 := q4.seq t6
  have q6 := q5.seq t7
  have q7 := q6.seq t8
  have q8 := q7.seq t9a
  have q9 := q8.seq t9b
  have q10 := q9.seq t10a
  have q11 := q10.seq t10b
  have q12 := q11.seq t11
  have q13 := q12.seq t12
  have q14 := q13.seq t13
  have q15 := q14.seq t14a
  have q16 := q15.seq t14b
  have q17 := q16.seq t14c
  have hseq2 := q17.seq t14d
  -- Show StateMem m3 0 (iota ir B)
  have hB2 : StateMem m2 800 (iota ir B) := by
    have hupd := stateMem_write_lane (k := 0) (v := B.get 0 ^^^ RC[ir]) hB1
    have heq : (State.ofFn fun j : Fin 25 => if j = 0 then B.get 0 ^^^ RC[ir] else B.get j) =
        iota ir B := iota_update_eq ir B
    rw [heq] at hupd
    exact hupd
  have hB3 : StateMem m3 0 (iota ir B) := stateMem_mcopy_bank hB2
  have hframe : ∀ s bs, 1632 ≤ s → Holds mem s bs → Holds m3 s bs := by
    intro s bs hs hsb
    have f1 := hsb.memoryWrite_of_disjoint (value := (be 8 (RC[ir]).toNat).toByteArray) (s := 1600)
      (by simp [size_be]; omega) (.inr (by simp [size_be]; omega))
    have f2 := f1.memoryWrite_of_disjoint (value := wordBytes (lane (B.get 0 ^^^ RC[ir]))) (s := 800)
      (by rw [size_wordBytes, hm1_sz]; omega) (.inr (by rw [size_wordBytes]; omega))
    exact f2.memoryWrite_of_disjoint (value := memoryReadBytes m2 800 800) (s := 0)
      (by rw [size_memoryReadBytes (by omega), hm2_sz]; omega)
      (.inr (by rw [size_memoryReadBytes (by omega)]; omega))
  refine hseq2.consequence (fun _ h => h) ?_
  intro evm hat
  exact ⟨m3, ⟨hm3_sz, hB3, hframe⟩, hat⟩

/-- `loopStep` (12 bytes, 31 gas): increments counter by 9, jumps back to `o + 2` if `ir + 1 < 24`,
    otherwise falls through to `o + 1156` with `216` on top of stack. -/
theorem loop_step_spec {fork : Fork} (hfork : .shapella ≤ fork)
    {code mem rd : ByteArray} {msg : Message fork}
    {st : EthLib.Execution.State.TransactionState} {ss : Substate}
    {o gas : Nat} (ir : Fin ROUNDS) {tail : List U256}
    (ho : o + 1158 < 65536)
    (hcode : Holds code (o + 1144) (flatBytes (loopStepCode o)))
    (vround : isValidJumpDest (validJumpDestinations code) (o + 2) = true)
    (hroom : tail.length + 4 < STACK_LIMIT)
    (hgas : 31 ≤ gas) :
    Hoare fork
      (At code msg (o + 1144) (BitVec.ofNat 256 (9 * ir.val) :: tail) mem gas st ss rd)
      (At code msg (if ir.val + 1 < ROUNDS then o + 2 else o + 1156)
        (BitVec.ofNat 256 (9 * (ir.val + 1)) :: tail) mem (gas - 31) st ss rd) := by
  simp only [loopStepCode, Asm.add, Asm.dup, List.append_assoc, flatBytes_append] at hcode
  have c_p9    := hcode.left;  have h1 := hcode.right
  have c_add   := h1.left;     have h2 := h1.right
  have c_dup1  := h2.left;     have h3 := h2.right
  have c_p216  := h3.left;     have h4 := h3.right
  have c_eqiz  := h4.left;     have h5 := h4.right
  have c_br    := h5.left;     have c_jumpi := h5.right
  have hp9   : pushLen 9 = 2 ∧ pushCost 9 = 3 := by decide
  have hp216 : pushLen 216 = 2 ∧ pushCost 216 = 3 := by decide
  have h2b   : ([0x14, 0x15] : List UInt8).toByteArray.size = 2 := rfl
  have hbe2  : (0x61 :: be 2 (o + 2)).toByteArray.size = 3 := by simp [size_be]
  simp only [flatBytes_raw, size_flatBytes_push, size_single_byte, hp9.1, hp216.1, h2b, hbe2,
    Nat.add_assoc] at c_p9 c_add c_dup1 c_p216 c_eqiz c_br c_jumpi
  let cnt := BitVec.ofNat 256 (9 * ir.val)
  let nxt := BitVec.ofNat 256 (9 * (ir.val + 1))
  have hir24 : ir.val < 24 := ir.isLt
  -- 1. PUSH 9
  have s1 := push_spec hfork (mem := mem) (rd := rd) (msg := msg) (st := st) (ss := ss)
    (pc := o + 1144) (gas := gas) (x := 9) (stack := cnt :: tail) (by decide) c_p9
    (by simp; omega) (by rw [hp9.2]; omega)
  rw [hp9.1, hp9.2, show o + 1144 + 2 = o + 1146 by omega] at s1
  -- 2. ADD
  have s2 := add_rule (fork := fork) (code := code) (message := msg) (pc := o + 1146)
    (x := BitVec.ofNat 256 9) (y := cnt) (rest := tail) (memory := mem) (gas := gas - 3)
    (state := st) (substate := ss) (returnData := rd)
    (c_add.lt (i := 0) (by decide)) (c_add.getElem (i := 0) (by decide)) (by omega)
  have hadd : EthLib.Execution.Evm.add (BitVec.ofNat 256 9) cnt = nxt := by
    apply BitVec.eq_of_toNat_eq; simp [EthLib.Execution.Evm.add, cnt, nxt]; omega
  rw [hadd, show o + 1146 + 1 = o + 1147 by omega, show gas - 3 - 3 = gas - 6 by omega] at s2
  -- 3. DUP1
  have s3 := dup1 (fork := fork) (code := code) (message := msg) (pc := o + 1147)
    (x := nxt) (rest := tail) (memory := mem) (gas := gas - 6) (state := st) (substate := ss)
    (returnData := rd) (c_dup1.lt (i := 0) (by decide)) (c_dup1.getElem (i := 0) (by decide))
    (by omega) (by simp; omega)
  rw [show o + 1147 + 1 = o + 1148 by omega, show gas - 6 - 3 = gas - 9 by omega] at s3
  -- 4. PUSH 216
  have s4 := push_spec hfork (mem := mem) (rd := rd) (msg := msg) (st := st) (ss := ss)
    (pc := o + 1148) (gas := gas - 9) (x := 216) (stack := nxt :: nxt :: tail)
    (by decide) c_p216 (by simp; omega) (by rw [hp216.2]; omega)
  rw [hp216.1, hp216.2, show o + 1148 + 2 = o + 1150 by omega, show gas - 9 - 3 = gas - 12 by omega] at s4
  -- 5. EQ
  have s5 := eq_rule (fork := fork) (code := code) (message := msg) (pc := o + 1150)
    (x := BitVec.ofNat 256 216) (y := nxt) (rest := nxt :: tail) (memory := mem)
    (gas := gas - 12) (state := st) (substate := ss) (returnData := rd)
    (c_eqiz.lt (i := 0) (by decide)) (c_eqiz.getElem (i := 0) (by decide)) (by omega)
  rw [show o + 1150 + 1 = o + 1151 by omega, show gas - 12 - 3 = gas - 15 by omega] at s5
  -- 6. ISZERO
  have s6 := iszero_rule (fork := fork) (code := code) (message := msg) (pc := o + 1151)
    (x := EthLib.Execution.Evm.equal (BitVec.ofNat 256 216) nxt) (rest := nxt :: tail) (memory := mem)
    (gas := gas - 15) (state := st) (substate := ss) (returnData := rd)
    (c_eqiz.lt (i := 1) (by decide)) (c_eqiz.getElem (i := 1) (by decide)) (by omega)
  rw [show o + 1151 + 1 = o + 1152 by omega, show gas - 15 - 3 = gas - 18 by omega] at s6
  -- 7. PUSH2 (o + 2)
  have s7 := push2_spec (fork := fork) (mem := mem) (rd := rd) (msg := msg) (st := st) (ss := ss)
    (pc := o + 1152) (gas := gas - 18) (v := o + 2)
    (stack := EthLib.Execution.Evm.isZero (EthLib.Execution.Evm.equal (BitVec.ofNat 256 216) nxt) :: nxt :: tail)
    (by omega) c_br (by simp; omega) (by omega)
  rw [show o + 1152 + 3 = o + 1155 by omega, show gas - 18 - 3 = gas - 21 by omega] at s7
  have p1 := s1.seq s2
  have p2 := p1.seq s3
  have p3 := p2.seq s4
  have p4 := p3.seq s5
  have p5 := p4.seq s6
  have hprefix := p5.seq s7
  -- 8. JUMPI (branch if ir + 1 < 24, fall through if ir + 1 = 24)
  have ho2_nat : (BitVec.ofNat 256 (o + 2)).toNat = o + 2 := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  by_cases hlt : ir.val + 1 < ROUNDS
  · have hcond : EthLib.Execution.Evm.isZero (EthLib.Execution.Evm.equal (BitVec.ofNat 256 216) nxt) ≠ 0 := by
      have hne : BitVec.ofNat 256 216 ≠ nxt := by
        intro h
        have := congrArg BitVec.toNat h
        simp only [nxt, BitVec.toNat_ofNat] at this
        simp only [ROUNDS] at hlt
        omega
      simp [EthLib.Execution.Evm.equal, EthLib.Execution.Evm.isZero, hne]
    have s8 := jumpi_taken (fork := fork) (code := code) (message := msg) (pc := o + 1155)
      (destination := BitVec.ofNat 256 (o + 2))
      (condition := EthLib.Execution.Evm.isZero (EthLib.Execution.Evm.equal (BitVec.ofNat 256 216) nxt))
      (rest := nxt :: tail) (memory := mem) (gas := gas - 21)
      (state := st) (substate := ss) (returnData := rd)
      (c_jumpi.lt (i := 0) (by decide)) (c_jumpi.getElem (i := 0) (by decide))
      (by omega) hcond (by rw [ho2_nat]; exact vround)
    have hall := hprefix.seq s8
    simpa [hlt, ho2_nat, show gas - 21 - 10 = gas - 31 by omega] using hall
  · have h24 : ir.val + 1 = ROUNDS := by have := ir.isLt; omega
    have hcond : EthLib.Execution.Evm.isZero (EthLib.Execution.Evm.equal (BitVec.ofNat 256 216) nxt) = 0 := by
      have heq : BitVec.ofNat 256 216 = nxt := by
        apply BitVec.eq_of_toNat_eq
        simp [nxt, h24, ROUNDS]
      simp [EthLib.Execution.Evm.equal, EthLib.Execution.Evm.isZero, heq]
    have s8 := jumpi_of_eq_zero (fork := fork) (code := code) (message := msg) (pc := o + 1155)
      (destination := BitVec.ofNat 256 (o + 2))
      (condition := EthLib.Execution.Evm.isZero (EthLib.Execution.Evm.equal (BitVec.ofNat 256 216) nxt))
      (rest := nxt :: tail) (memory := mem) (gas := gas - 21)
      (state := st) (substate := ss) (returnData := rd)
      (c_jumpi.lt (i := 0) (by decide)) (c_jumpi.getElem (i := 0) (by decide))
      (by omega) hcond
    have hall := hprefix.seq s8
    simpa [hlt, show o + 1155 + 1 = o + 1156 by omega, show gas - 21 - 10 = gas - 31 by omega] using hall

/-! ## Complete 24-Round `perm_spec` -/

/-- End-to-end formally verified specification of the 1,374-byte EVM `keccak_f1600` (`perm`)
    subroutine: exact `EthLib.Cryptography.Hash.Keccak.keccakF`, exact `52,285` gas,
    exact frame preservation for all memory `s ≥ 1632`. -/
theorem perm_spec {fork : Fork} (hfork : .dencun ≤ fork)
    {code mem rd : ByteArray} {msg : Message fork}
    {st : EthLib.Execution.State.TransactionState} {ss : Substate}
    {o gas : Nat} {A : State} {ret : U256} {rest : List U256}
    (hperm : HasPerm code o)
    (vret : isValidJumpDest (validJumpDestinations code) ret.toNat = true)
    (hA : StateMem mem 0 A)
    (hmem : 1632 ≤ mem.size)
    (hroom : rest.length + 20 ≤ STACK_LIMIT)
    (hgas : 52285 ≤ gas) :
    Hoare fork (At code msg o (ret :: rest) mem gas st ss rd)
      (fun evm => ∃ mem',
        (mem'.size = mem.size ∧
         StateMem mem' 0 (keccakF A) ∧
         (∀ s bs, 1632 ≤ s → Holds mem s bs → Holds mem' s bs)) ∧
        At code msg ret.toNat rest mem' (gas - 52285) st ss rd evm) := by
  have hshap : .shapella ≤ fork := Nat.le_trans (by decide) hfork
  -- Decompose hperm.holds into its 9 pieces
  have hfull := hperm.holds
  unfold permBytesAt at hfull
  have c_body := hfull.left
  have c_rc   := hfull.right
  simp only [List.append_assoc, flatBytes_append] at c_body
  have c_hdr    := c_body.left;  have b1 := c_body.right
  have c_parity := b1.left;      have b2 := b1.right
  have c_delta  := b2.left;      have b3 := b2.right
  have c_rows   := b3.left;      have b4 := b3.right
  have c_pop10  := b4.left;      have b5 := b4.right
  have c_iota   := b5.left;      have b6 := b5.right
  have c_loop   := b6.left;      have c_exit := b6.right
  have hsz_hdr : (flatBytes (raw [0x5b, 0x5f, 0x5b])).size = 3 := rfl
  have hsz_pop10 : (flatBytes (raw (List.replicate 10 (0x50 : UInt8)))).size = 10 := rfl
  have hsz_exit : (flatBytes (raw [0x50, 0x56])).size = 2 := rfl
  have hsz_body : (flatBytes (raw [0x5b, 0x5f, 0x5b] ++ many 5 parity ++ many 5 delta ++
      many 5 row ++ raw (List.replicate 10 0x50) ++ iotaCopyCode o ++ loopStepCode o ++
      raw [0x50, 0x56])).size = 1158 := by
    simp only [flatBytes_append, ByteArray.size_append, hsz_hdr, size_flatBytes_many5_parity,
      size_flatBytes_many5_delta, size_flatBytes_many5_row, hsz_pop10, size_iotaCopyCode,
      size_loopStepCode, hsz_exit]
  rw [hsz_body] at c_rc
  simp only [hsz_hdr, size_flatBytes_many5_parity, size_flatBytes_many5_delta,
    size_flatBytes_many5_row, hsz_pop10, size_iotaCopyCode, size_loopStepCode, Nat.add_assoc]
    at c_parity c_delta c_rows c_pop10 c_iota c_loop c_exit
  -- Define loop invariant H i S g
  let H : Nat → State → Nat → Evm fork Nat → Prop := fun i S g evm =>
    ∃ mem',
      (mem'.size = mem.size ∧
       StateMem mem' 0 S ∧
       (∀ s bs, 1632 ≤ s → Holds mem s bs → Holds mem' s bs)) ∧
      At code msg (if i < ROUNDS then o + 2 else o + 1156)
        (BitVec.ofNat 256 (9 * i) :: ret :: rest) mem' g st ss rd evm
  -- 1. Entry: JUMPDEST at o (1 gas), PUSH0 at o + 1 (2 gas)
  have hentry : ∀ S g, 3 ≤ g →
      Hoare fork
        (fun evm => ∃ mem',
          (mem'.size = mem.size ∧ StateMem mem' 0 S ∧
           (∀ s bs, 1632 ≤ s → Holds mem s bs → Holds mem' s bs)) ∧
          At code msg o (ret :: rest) mem' g st ss rd evm)
        (H 0 S (g - 3)) := by
    intro S g hg
    apply Triple.exists_pre; intro m0
    apply Triple.pure_pre; rintro ⟨hsz0, hS0, hfr0⟩
    have e1 := jumpdest (fork := fork) (code := code) (message := msg) (pc := o)
      (stack := ret :: rest) (memory := m0) (gas := g) (state := st) (substate := ss)
      (returnData := rd) (c_hdr.lt (i := 0) (by decide)) (c_hdr.getElem (i := 0) (by decide))
      (by omega)
    have e2 := push0 (fork := fork) hshap (code := code) (message := msg) (pc := o + 1)
      (stack := ret :: rest) (memory := m0) (gas := g - 1) (state := st) (substate := ss)
      (returnData := rd) (c_hdr.lt (i := 1) (by decide)) (c_hdr.getElem (i := 1) (by decide))
      (by omega) (by simp only [List.length_cons]; omega)
    refine (e1.seq e2).consequence (fun _ h => h) ?_
    intro evm hat
    exact ⟨m0, ⟨hsz0, hS0, hfr0⟩, by simpa [ROUNDS, show g - 1 - 2 = g - 3 by omega] using hat⟩
  -- 2. Body: 1 round (2,178 gas)
  have hbody : ∀ (ir : Fin ROUNDS) S g, 2178 ≤ g →
      Hoare fork (H ir.val S g) (H (ir.val + 1) (round ir S) (g - 2178)) := by
    intro ir S g hg
    apply Triple.exists_pre; intro m0
    apply Triple.pure_pre; rintro ⟨hsz0, hS0, hfr0⟩
    have hir_lt : ir.val < ROUNDS := ir.isLt
    let tail := BitVec.ofNat 256 (9 * ir.val) :: ret :: rest
    -- 2a. JUMPDEST at o + 2 (1 gas)
    have b_jd := jumpdest (fork := fork) (code := code) (message := msg) (pc := o + 2)
      (stack := tail) (memory := m0) (gas := g) (state := st) (substate := ss) (returnData := rd)
      (c_hdr.lt (i := 2) (by decide)) (c_hdr.getElem (i := 2) (by decide)) (by omega)
    -- 2b. parity_all (209 gas)
    have b_par := parity_all_spec hshap (mem := m0) (rd := rd) (msg := msg) (st := st) (ss := ss)
      (pc := o + 3) (gas := g - 1) (A := S) (rest := tail) c_parity hS0
      (by simp only [tail, List.length_cons]; omega) (by omega)
    -- 2c. delta_all (180 gas)
    have b_del := delta_all_spec hshap (mem := m0) (rd := rd) (msg := msg) (st := st) (ss := ss)
      (pc := o + 114) (gas := g - 1 - 209) (A := S) (rest := tail) c_delta
      (by simp only [tail, List.length_cons]; omega) (by omega)
    -- 2d. rows_all (1597 gas)
    have b_rows := rows_all_spec hshap (mem := m0) (rd := rd) (msg := msg) (st := st) (ss := ss)
      (pc := o + 224) (gas := g - 1 - 209 - 180) (A := S) (rest := tail) c_rows hS0
      (by omega) (by simp only [tail, List.length_cons]; omega) (by omega)
    have h1 := ((b_jd.seq (by simpa [Nat.add_assoc] using b_par)).seq
      (by simpa [Nat.add_assoc] using b_del)).seq (by simpa [Nat.add_assoc] using b_rows)
    refine Triple.seq (Triple.of_imp (fun _ h => by simpa [hir_lt] using h)) ?_
    refine Triple.seq h1 ?_
    apply Triple.exists_pre; intro m1
    apply Triple.pure_pre; rintro ⟨hsz1, hB1, hfr1⟩
    -- 2e. pop10 (20 gas)
    have b_pop10 := popN_spec (fork := fork) (code := code) (mem := m1) (rd := rd) (msg := msg)
      (st := st) (ss := ss) 10 (o + 1096) (g - 1 - 209 - 180 - 1597)
      [lane (thetaD S 4), lane (thetaD S 3), lane (thetaD S 2), lane (thetaD S 1), lane (thetaD S 0),
       lane (S.column 4), lane (S.column 3), lane (S.column 2), lane (S.column 1), lane (S.column 0)]
      tail rfl (by simpa [flatBytes_raw] using c_pop10) (by omega)
    -- 2f. iota_copy (140 gas)
    have b_iota := iota_copy_spec hfork (mem := m1) (rd := rd) (msg := msg) (st := st) (ss := ss)
      (o := o) (gas := g - 1 - 209 - 180 - 1597 - 20) ir (B := chi (lambda S))
      (tail := ret :: rest) hperm.lt_u16 c_iota c_rc hB1 (by omega)
      (by simp only [List.length_cons]; omega) (by omega)
    refine Triple.seq (by simpa [Nat.add_assoc] using b_pop10) ?_
    refine Triple.seq (by simpa [Nat.add_assoc, tail] using b_iota) ?_
    apply Triple.exists_pre; intro m2
    apply Triple.pure_pre; rintro ⟨hsz2, hS2, hfr2⟩
    -- 2g. loop_step (31 gas)
    have b_loop := loop_step_spec hshap (mem := m2) (rd := rd) (msg := msg) (st := st) (ss := ss)
      (o := o) (gas := g - 1 - 209 - 180 - 1597 - 20 - 140) ir (tail := ret :: rest)
      hperm.lt_u16 c_loop hperm.valid_round (by simp only [List.length_cons]; omega) (by omega)
    refine b_loop.consequence (fun _ h => h) ?_
    intro evm hat
    refine ⟨m2, ⟨by omega, ?_, fun s bs hs hsb =>
      hfr2 s bs hs (hfr1 s bs (by omega) (hfr0 s bs hs hsb))⟩, ?_⟩
    · rw [round_eq_lambda]; exact hS2
    · simpa [show g - 1 - 209 - 180 - 1597 - 20 - 140 - 31 = g - 2178 by omega] using hat
  -- 3. Exit: POP (2 gas) + JUMP (8 gas) = 10 gas
  have hexit : ∀ S g, 10 ≤ g →
      Hoare fork (H ROUNDS S g)
        (fun evm => ∃ mem',
          (mem'.size = mem.size ∧ StateMem mem' 0 S ∧
           (∀ s bs, 1632 ≤ s → Holds mem s bs → Holds mem' s bs)) ∧
          At code msg ret.toNat rest mem' (g - 10) st ss rd evm) := by
    intro S g hg
    apply Triple.exists_pre; intro m0
    apply Triple.pure_pre; rintro ⟨hsz0, hS0, hfr0⟩
    have x1 := pop (fork := fork) (code := code) (message := msg) (pc := o + 1156)
      (x := BitVec.ofNat 256 (9 * ROUNDS)) (rest := ret :: rest) (memory := m0) (gas := g)
      (state := st) (substate := ss) (returnData := rd)
      (c_exit.lt (i := 0) (by decide)) (c_exit.getElem (i := 0) (by decide)) (by omega)
    have x2 := jump (fork := fork) (code := code) (message := msg) (pc := o + 1157)
      (destination := ret) (rest := rest) (memory := m0) (gas := g - 2)
      (state := st) (substate := ss) (returnData := rd)
      (c_exit.lt (i := 1) (by decide)) (c_exit.getElem (i := 1) (by decide)) (by omega) vret
    refine Triple.seq (Triple.of_imp (fun _ h => by simpa [ROUNDS] using h)) ?_
    refine (x1.seq (by simpa [Nat.add_assoc] using x2)).consequence (fun _ h => h) ?_
    intro evm hat
    exact ⟨m0, ⟨hsz0, hS0, hfr0⟩, by simpa [show g - 2 - 8 = g - 10 by omega] using hat⟩
  -- 4. Compose 24 rounds via `permutation_of_round`!
  have hmain := permutation_of_round
    (P := fun S g evm => ∃ mem',
      (mem'.size = mem.size ∧ StateMem mem' 0 S ∧
       (∀ s bs, 1632 ≤ s → Holds mem s bs → Holds mem' s bs)) ∧
      At code msg o (ret :: rest) mem' g st ss rd evm)
    (Q := fun S g evm => ∃ mem',
      (mem'.size = mem.size ∧ StateMem mem' 0 S ∧
       (∀ s bs, 1632 ≤ s → Holds mem s bs → Holds mem' s bs)) ∧
      At code msg ret.toNat rest mem' g st ss rd evm)
    (H := H) hentry hbody hexit A gas hgas
  exact hmain.consequence (fun evm hat => ⟨mem, ⟨rfl, hA, fun _ _ _ h => h⟩, hat⟩) (fun _ h => h)

end EvmShakeSlhDsa.Shake256.Proofs
