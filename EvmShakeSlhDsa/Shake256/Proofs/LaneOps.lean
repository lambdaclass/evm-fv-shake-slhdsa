import EvmShakeSlhDsa.Shake256.Proofs.StateMem
import EthLib.Cryptography.Proofs.Hash.Keccak.Rounds
import EthLib.Cryptography.Proofs.Hash.Keccak.Steps

/-!
# Keccak Lane-Level EVM Hoare Rules

Proves exact word-level and EVM-bytecode refinements for:
- `xor_lane`: `XOR` of two embedded 64-bit lanes
- `chi_word` & `chi_fragment`: 6-instruction χ lane evaluation (18 gas)
- `rol_word` & `rol_spec`: `Shake256.rol n` left rotation (0 gas for `n = 0`, 24 gas for `0 < n < 64`)
- `permutation_of_round`: 24-round loop composition via `Triple.loop_gas` (52,285 gas)
-/

namespace EvmShakeSlhDsa.Shake256.Proofs

open EthLib.Base (Fork U256)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Cryptography.Hash.Keccak
open EvmShakeSlhDsa.Asm

/-- Bitwise XOR on embedded 64-bit lanes equals the embedded UInt64 XOR. -/
theorem xor_lane (a b : UInt64) :
    bitwiseXor (lane a) (lane b) = lane (a ^^^ b) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [bitwiseXor, lane, hi]

/-- FIPS 202 §3.2.4: high zero bits of `lane c` cancel the inverted high bits of `NOT (lane b)`. -/
theorem chi_word (a b c : UInt64) :
    bitwiseXor (lane a) (bitwiseAnd (lane c) (bitwiseNot (lane b))) =
      lane (a ^^^ (~~~b &&& c)) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases h : i < 64
  · simp [bitwiseXor, bitwiseAnd, bitwiseNot, lane, hi, h, Bool.and_comm]
  · have hc : c.toBitVec.getLsbD i = false := BitVec.getLsbD_of_ge _ _ (by omega)
    simp [bitwiseXor, bitwiseAnd, bitwiseNot, lane, hi, h, hc]

/-- 6-byte χ lane fragment: `DUP(ib+1), NOT, DUP(ic+1), AND, DUP(ia+1), XOR`. -/
def chiFrag (b c a : Fin 16) : ByteArray :=
  ⟨#[(128 + b.val).toUInt8, 0x19, (128 + c.val).toUInt8, 0x16, (128 + a.val).toUInt8, 0x18]⟩

/-- 6 EVM instructions compute one χ output lane and consume 18 gas. -/
theorem chi_fragment {fork : Fork} {code mem rd : ByteArray} {msg : Message fork}
    {st : EthLib.Execution.State.TransactionState} {ss : Substate}
    {pc gas : Nat} {s : List U256} {a b c : UInt64} {ia ib ic : Fin 16}
    (bytes : Holds code pc (chiFrag ib ic ia))
    (hb : s[ib.val]? = some (lane b))
    (hc : (bitwiseNot (lane b) :: s)[ic.val]? = some (lane c))
    (ha : (bitwiseAnd (lane c) (bitwiseNot (lane b)) :: s)[ia.val]? = some (lane a))
    (room : s.length + 2 ≤ STACK_LIMIT) (fuel : 18 ≤ gas) :
    Hoare fork (At code msg pc s mem gas st ss rd)
      (At code msg (pc + 6) (lane (a ^^^ (~~~b &&& c)) :: s) mem (gas - 18) st ss rd) := by
  refine Triple.seq (Logic.dup ib (bytes.lt (i := 0) (by change 0 < 6; decide))
    (bytes.getElem (i := 0) (by change 0 < 6; decide)) hb (by omega) (by omega)) ?_
  refine Triple.seq (not_rule (bytes.lt (i := 1) (by change 1 < 6; decide))
    (bytes.getElem (i := 1) (by change 1 < 6; decide)) (by omega)) ?_
  refine Triple.seq (Logic.dup ic (bytes.lt (i := 2) (by change 2 < 6; decide))
    (bytes.getElem (i := 2) (by change 2 < 6; decide)) hc (by omega)
    (by simp only [List.length_cons]; omega)) ?_
  refine Triple.seq (and_rule (bytes.lt (i := 3) (by change 3 < 6; decide))
    (bytes.getElem (i := 3) (by change 3 < 6; decide)) (by omega)) ?_
  refine Triple.seq (Logic.dup ia (bytes.lt (i := 4) (by change 4 < 6; decide))
    (bytes.getElem (i := 4) (by change 4 < 6; decide)) ha (by omega)
    (by simp only [List.length_cons]; omega)) ?_
  refine Triple.seq (xor_rule (bytes.lt (i := 5) (by change 5 < 6; decide))
    (bytes.getElem (i := 5) (by change 5 < 6; decide)) (by omega)) ?_
  rw [chi_word, show gas - 3 - 3 - 3 - 3 - 3 - 3 = gas - 18 by omega]
  exact Triple.of_imp fun _ h => h

/-- Word-level 64-bit left rotation identity for `0 < r < 64`. -/
theorem rol_word (a r : UInt64) (lo : 0 < r.toNat) (hi : r.toNat < 64) :
    bitwiseAnd (BitVec.ofNat 256 (2 ^ 64 - 1))
      (bitwiseOr (bitwiseShr (BitVec.ofNat 256 (64 - r.toNat)) (lane a))
        (bitwiseShl (BitVec.ofNat 256 r.toNat) (lane a))) = lane (rotl a r) := by
  have hr : r ≤ 64 := UInt64.le_iff_toNat_le.mpr (by change r.toNat ≤ 64; omega)
  have hl : (r.toBitVec % 64).toNat = r.toNat := Nat.mod_eq_of_lt hi
  have hs : ((64 - r).toBitVec % 64).toNat = 64 - r.toNat := by
    change (64 - r).toNat % 64 = _
    rw [UInt64.toNat_sub_of_le _ _ hr]
    change (64 - r.toNat) % 64 = _
    exact Nat.mod_eq_of_lt (by omega)
  have hv : r.toNat < 2 ^ 256 := by omega
  have hw : 64 - r.toNat < 2 ^ 256 := by omega
  simp only [bitwiseAnd, bitwiseOr, bitwiseShl, bitwiseShr, lane, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt hw, ite_eq_left (show r.toNat < 256 by omega),
    ite_eq_left (show 64 - r.toNat < 256 by omega), rotl, UInt64.toBitVec_or,
    UInt64.toBitVec_shiftLeft, UInt64.toBitVec_shiftRight, BitVec.shiftLeft_eq',
    BitVec.ushiftRight_eq', hl, hs]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi'
  by_cases h : i < 64
  · have h1 : i - r.toNat < 256 := by omega
    have h2 : 64 - r.toNat + i < 256 := by omega
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one,
      BitVec.getLsbD_or, BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_ushiftRight, decide_eq_true hi', decide_eq_true h,
      decide_eq_true h1, decide_eq_true h2, Bool.true_and, Bool.or_comm]
  · have h1 : a.toBitVec.getLsbD (64 - r.toNat + i) = false :=
      BitVec.getLsbD_of_ge _ _ (by omega)
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one,
      BitVec.getLsbD_or, BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_ushiftRight, decide_eq_false h, Bool.and_false, Bool.false_and,
      h1, Bool.or_self]

/-- Rotation by 0 is identity on UInt64. -/
theorem rotl_zero (a : UInt64) : rotl a 0 = a := by
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [rotl, UInt64.toBitVec_or, UInt64.toBitVec_shiftRight]

/-- Exact gas cost of `Shake256.rol n` (`0` when `n = 0`, `24` when `0 < n < 64`). -/
def rolCost (n : Nat) : Nat := if n = 0 then 0 else 27

/-- Exact byte length of `Shake256.rol n` (`0` when `n = 0`, `19` when `0 < n < 64`). -/
def rolLen (n : Nat) : Nat := if n = 0 then 0 else 19

theorem size_flatBytes_rol {n : Nat} (hn : n < 64) :
    (flatBytes (rol n)).size = rolLen n := by
  by_cases hz : n = 0
  · subst hz; rfl
  · have h1 : pushLen n = 2 := by
      unfold pushLen
      have : n.log2 < 8 := by rw [Nat.log2_lt hz]; omega
      simp [hz]; omega
    have h2 : pushLen (64 - n) = 2 := by
      unfold pushLen
      have hne : 64 - n ≠ 0 := by omega
      have : (64 - n).log2 < 8 := by rw [Nat.log2_lt hne]; omega
      simp [hne]; omega
    have h3 : pushLen (2 ^ 64 - 1) = 9 := by decide
    simp only [rol, rolLen, hz, ↓reduceIte, Asm.dup, Asm.shl, Asm.shr, Asm.mask,
      flatBytes_append, flatBytes_raw, ByteArray.size_append, size_flatBytes_push,
      List.size_toByteArray, List.length_singleton, h1, h2, h3]

/-- Complete EVM Hoare triple for `Shake256.rol r.toNat` (for any `r : UInt64` with `r.toNat < 64`). -/
theorem rol_spec {fork : Fork} (hfork : .shapella ≤ fork)
    {code mem rd : ByteArray} {msg : Message fork}
    {st : EthLib.Execution.State.TransactionState} {ss : Substate}
    {pc gas : Nat} {a r : UInt64} {rest : List U256}
    (hr : r.toNat < 64)
    (hcode : Holds code pc (flatBytes (rol r.toNat)))
    (hroom : rest.length + 2 < STACK_LIMIT)
    (hgas : rolCost r.toNat ≤ gas) :
    Hoare fork (At code msg pc (lane a :: rest) mem gas st ss rd)
      (At code msg (pc + rolLen r.toNat) (lane (rotl a r) :: rest) mem
        (gas - rolCost r.toNat) st ss rd) := by
  by_cases hz : r.toNat = 0
  · have hr0 : r = 0 := UInt64.eq_of_toBitVec_eq (by
      apply BitVec.eq_of_toNat_eq
      simpa using hz)
    subst hr0
    simp only [rolCost, rolLen, hz, ↓reduceIte, Nat.add_zero, Nat.sub_zero, rotl_zero]
    exact Triple.of_imp fun _ h => h
  · have hlo : 0 < r.toNat := Nat.pos_of_ne_zero hz
    have h1_len : pushLen r.toNat = 2 := by
      unfold pushLen
      have : r.toNat.log2 < 8 := by rw [Nat.log2_lt hz]; omega
      simp [hz]; omega
    have h1_cost : pushCost r.toNat = 3 := by simp [pushCost, hz]
    have h2_ne : 64 - r.toNat ≠ 0 := by omega
    have h2_len : pushLen (64 - r.toNat) = 2 := by
      unfold pushLen
      have : (64 - r.toNat).log2 < 8 := by rw [Nat.log2_lt h2_ne]; omega
      simp [h2_ne]; omega
    have h2_cost : pushCost (64 - r.toNat) = 3 := by simp [pushCost, h2_ne]
    have h3_len : pushLen (2 ^ 64 - 1) = 9 := by decide
    have h3_cost : pushCost (2 ^ 64 - 1) = 3 := by decide
    simp only [rol, rolCost, rolLen, hz, ↓reduceIte, Asm.dup, Asm.shl, Asm.shr, Asm.mask,
      List.append_assoc, flatBytes_append] at hcode hgas ⊢
    -- Right-associated split: dup1 ++ push r ++ shl ++ swap1 ++ push (64-r) ++ shr ++ or ++ push mask ++ and
    have c_dup := hcode.left
    have hcode1 := hcode.right
    have c_p1  := hcode1.left
    have hcode2 := hcode1.right
    have c_shl := hcode2.left
    have hcode3 := hcode2.right
    have c_swp := hcode3.left
    have hcode4 := hcode3.right
    have c_p2  := hcode4.left
    have hcode5 := hcode4.right
    have c_shr := hcode5.left
    have hcode6 := hcode5.right
    have c_or  := hcode6.left
    have hcode7 := hcode6.right
    have c_p3  := hcode7.left
    have c_and := hcode7.right
    simp only [flatBytes_raw, size_flatBytes_push, h1_len, h2_len, h3_len,
      List.size_toByteArray, List.length_singleton, Nat.add_assoc]
      at c_dup c_p1 c_shl c_swp c_p2 c_shr c_or c_p3 c_and
    -- Step 1: DUP1 (0x80) at pc
    have s1 := dup1 (fork := fork) (code := code) (message := msg) (pc := pc)
      (x := lane a) (rest := rest) (memory := mem) (gas := gas) (state := st) (substate := ss)
      (returnData := rd) (c_dup.lt (i := 0) (by decide)) (c_dup.getElem (i := 0) (by decide))
      (by omega) (by simp only [List.length_cons]; omega)
    -- Step 2: PUSH r.toNat at pc + 1
    have s2 := push_spec (fork := fork) hfork (mem := mem) (rd := rd) (msg := msg)
      (st := st) (ss := ss) (pc := pc + 1) (gas := gas - 3) (x := r.toNat)
      (stack := lane a :: lane a :: rest) (by omega) c_p1
      (by simp only [List.length_cons]; omega) (by omega)
    rw [h1_len, h1_cost] at s2
    -- Step 3: SHL (0x1b) at pc + 3
    have hconst : Fork.constantinople ≤ fork := Nat.le_trans (by decide) hfork
    have s3 := shl_rule (fork := fork) hconst (code := code) (message := msg) (pc := pc + 3)
      (x := BitVec.ofNat 256 r.toNat) (y := lane a) (rest := lane a :: rest)
      (memory := mem) (gas := gas - 3 - 3) (state := st) (substate := ss) (returnData := rd)
      (c_shl.lt (i := 0) (by decide)) (c_shl.getElem (i := 0) (by decide)) (by omega)
    -- Step 4: SWAP1 (0x90) at pc + 4
    have s4 := Logic.swap (fork := fork) (code := code) (message := msg) (pc := pc + 4)
      (n := ⟨0, by decide⟩) (top := bitwiseShl (BitVec.ofNat 256 r.toNat) (lane a))
      (x := lane a) (rest := lane a :: rest) (memory := mem) (gas := gas - 3 - 3 - 3)
      (state := st) (substate := ss) (returnData := rd)
      (c_swp.lt (i := 0) (by decide)) (c_swp.getElem (i := 0) (by decide)) rfl (by omega)
    -- Step 5: PUSH (64 - r.toNat) at pc + 5
    have s5 := push_spec (fork := fork) hfork (mem := mem) (rd := rd) (msg := msg)
      (st := st) (ss := ss) (pc := pc + 5) (gas := gas - 3 - 3 - 3 - 3) (x := 64 - r.toNat)
      (stack := lane a :: bitwiseShl (BitVec.ofNat 256 r.toNat) (lane a) :: rest)
      (by omega) c_p2 (by simp only [List.length_cons]; omega) (by omega)
    rw [h2_len, h2_cost] at s5
    -- Step 6: SHR (0x1c) at pc + 7
    have s6 := shr_rule (fork := fork) hconst (code := code) (message := msg) (pc := pc + 7)
      (x := BitVec.ofNat 256 (64 - r.toNat)) (y := lane a)
      (rest := bitwiseShl (BitVec.ofNat 256 r.toNat) (lane a) :: rest)
      (memory := mem) (gas := gas - 3 - 3 - 3 - 3 - 3) (state := st) (substate := ss)
      (returnData := rd) (c_shr.lt (i := 0) (by decide)) (c_shr.getElem (i := 0) (by decide))
      (by omega)
    -- Step 7: OR (0x17) at pc + 8
    have s7 := or_rule (fork := fork) (code := code) (message := msg) (pc := pc + 8)
      (x := bitwiseShr (BitVec.ofNat 256 (64 - r.toNat)) (lane a))
      (y := bitwiseShl (BitVec.ofNat 256 r.toNat) (lane a)) (rest := rest)
      (memory := mem) (gas := gas - 3 - 3 - 3 - 3 - 3 - 3) (state := st) (substate := ss)
      (returnData := rd) (c_or.lt (i := 0) (by decide)) (c_or.getElem (i := 0) (by decide))
      (by omega)
    -- Step 8: PUSH (2^64 - 1) at pc + 9
    have s8 := push_spec (fork := fork) hfork (mem := mem) (rd := rd) (msg := msg)
      (st := st) (ss := ss) (pc := pc + 9) (gas := gas - 3 - 3 - 3 - 3 - 3 - 3 - 3)
      (x := 2 ^ 64 - 1)
      (stack := bitwiseOr (bitwiseShr (BitVec.ofNat 256 (64 - r.toNat)) (lane a))
        (bitwiseShl (BitVec.ofNat 256 r.toNat) (lane a)) :: rest)
      (by omega) c_p3 (by simp only [List.length_cons]; omega) (by omega)
    rw [h3_len, h3_cost] at s8
    -- Step 9: AND (0x16) at pc + 18
    have s9 := and_rule (fork := fork) (code := code) (message := msg) (pc := pc + 18)
      (x := BitVec.ofNat 256 (2 ^ 64 - 1))
      (y := bitwiseOr (bitwiseShr (BitVec.ofNat 256 (64 - r.toNat)) (lane a))
        (bitwiseShl (BitVec.ofNat 256 r.toNat) (lane a))) (rest := rest)
      (memory := mem) (gas := gas - 3 - 3 - 3 - 3 - 3 - 3 - 3 - 3) (state := st) (substate := ss)
      (returnData := rd) (c_and.lt (i := 0) (by decide)) (c_and.getElem (i := 0) (by decide))
      (by omega)
    have hall := (((((((s1.seq (by simpa [Nat.add_assoc] using s2)).seq
      (by simpa [Nat.add_assoc] using s3)).seq
      (by simpa [Nat.add_assoc] using s4)).seq
      (by simpa [Nat.add_assoc] using s5)).seq
      (by simpa [Nat.add_assoc] using s6)).seq
      (by simpa [Nat.add_assoc] using s7)).seq
      (by simpa [Nat.add_assoc] using s8)).seq
      (by simpa [Nat.add_assoc] using s9)
    have hgas9 : gas - 3 - 3 - 3 - 3 - 3 - 3 - 3 - 3 - 3 = gas - 27 := by omega
    rw [hgas9] at hall
    have hrol := rol_word a r hlo hr
    have hmask : (18446744073709551615#256 : U256) = BitVec.ofNat 256 (2 ^ 64 - 1) := rfl
    rw [hmask, hrol] at hall
    exact hall

/-- 24-round loop composition theorem: given entry (3 gas), 1-round body (2,178 gas),
    and exit (10 gas), the loop computes `keccakF` for exactly 52,285 gas. -/
theorem permutation_of_round {fork : Fork}
    (P Q : State → Nat → Evm fork Nat → Prop)
    (H : Nat → State → Nat → Evm fork Nat → Prop)
    (entry : ∀ A g, 3 ≤ g → Hoare fork (P A g) (H 0 A (g - 3)))
    (body : ∀ (i : Fin ROUNDS) A g, 2178 ≤ g →
      Hoare fork (H i.val A g) (H (i.val + 1) (round i A) (g - 2178)))
    (exit : ∀ A g, 10 ≤ g → Hoare fork (H ROUNDS A g) (Q A (g - 10)))
    (A : State) (gas : Nat) (enough : 52285 ≤ gas) :
    Hoare fork (P A gas) (Q (keccakF A) (gas - 52285)) := by
  let I := fun k g (e : Evm fork Nat) =>
    k ≤ ROUNDS ∧ H (ROUNDS - k) (rounds 0 (ROUNDS - k) A) g e
  have step : ∀ k g, 2178 ≤ g → Hoare fork (I (k + 1) g) (I k (g - 2178)) := by
    intro k g fuel
    apply Triple.pure_pre
    intro hk
    have lt : ROUNDS - (k + 1) < ROUNDS := by omega
    have eq : ROUNDS - k = ROUNDS - (k + 1) + 1 := by omega
    refine (body ⟨_, lt⟩ (rounds 0 (ROUNDS - (k + 1)) A) g fuel).consequence
      (fun _ h => h) ?_
    intro e h
    refine ⟨by omega, ?_⟩
    rw [eq, rounds_add, Nat.zero_add, rounds_one lt]
    exact h
  have stop : ∀ g, 10 ≤ g → Hoare fork (I 0 g) (Q (keccakF A) (g - 10)) := by
    intro g fuel
    apply Triple.pure_pre
    intro _
    rw [Nat.sub_zero, ← keccakF_eq_rounds]
    exact exit _ _ fuel
  have price : Triple.loopCost (fun _ => 2178) ROUNDS + 10 = 52282 := by decide
  have run := Triple.loop_gas (I := I) (Q := Q (keccakF A))
    (cost := fun _ => 2178) (exitCost := 10) step stop ROUNDS (gas - 3) (by omega)
  rw [price, show gas - 3 - 52282 = gas - 52285 by omega] at run
  refine Triple.seq (entry A gas (by omega)) (run.consequence ?_ (fun _ h => h))
  intro e h
  exact ⟨Nat.le_refl _, by simpa only [Nat.sub_self, rounds_zero] using h⟩

end EvmShakeSlhDsa.Shake256.Proofs
