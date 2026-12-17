import EvmShakeSlhDsa.Shake256.Proofs.LaneOps

/-!
# Single-Round Keccak-f[1600] EVM Refinement (`parity`, `delta`, `row`)

Proves the complete straight-line body of one Keccak-f[1600] round:
- `parity_all_spec`: 5 column parities `C[0..4]` (111 bytes, 209 gas)
- `delta_all_spec`: 5 θ corrections `D[0..4]` (110 bytes, 180 gas)
- `rows_all_spec`: 5 rows of fused `χ ∘ π ∘ ρ ∘ θ` written to bank 1 `800..1599` (872 bytes, 1,597 gas)
  with exact memory preservation for bank 0 (`0..799`) and `s ≥ 1600`.
-/

namespace EvmShakeSlhDsa.Shake256.Proofs

open EthLib.Base (Fork U256)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Cryptography.Hash.Keccak
open EvmShakeSlhDsa.Asm

/-! ## Helpers -/

theorem uint64_xor_comm (a b : UInt64) : a ^^^ b = b ^^^ a := by
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [UInt64.toBitVec_xor, Bool.xor_comm]

theorem lane_eq_get (A : State) (x y : Fin 5) :
    A.lane x y = A.get ⟨x.val + 5 * y.val, by omega⟩ := by
  rw [State.lane_eq_get]
  rfl

theorem size_flatBytes_rd (a : Nat) : (flatBytes (Asm.rd a)).size = pushLen a + 1 := by
  simp [Asm.rd, flatBytes_append, flatBytes_raw, size_flatBytes_push]

theorem size_flatBytes_wr (a : Nat) : (flatBytes (Asm.wr a)).size = pushLen a + 1 := by
  simp [Asm.wr, flatBytes_append, flatBytes_raw, size_flatBytes_push]

theorem size_single_byte (b : UInt8) : ([b].toByteArray).size = 1 := rfl

/-! ## Step 1: `parity` (5 column parities `C[0..4]`) -/

def parityStepLen (x y : Nat) : Nat := pushLen (32 * (x + 5 * (y + 1))) + 2
def parityStepCost (x y : Nat) : Nat := pushCost (32 * (x + 5 * (y + 1))) + 6

def parityLen (x : Nat) : Nat :=
  pushLen (32 * x) + 1 +
    parityStepLen x 0 + parityStepLen x 1 + parityStepLen x 2 + parityStepLen x 3

def parityCost (x : Nat) : Nat :=
  pushCost (32 * x) + 3 +
    parityStepCost x 0 + parityStepCost x 1 + parityStepCost x 2 + parityStepCost x 3

/-- One step `rd (32 * (x + 5*(y+1))) ++ [XOR]` XORs lane `(x, y+1)` into accumulator on stack. -/
theorem parity_step_spec {fork : Fork} (hfork : .shapella ≤ fork)
    {code mem rd : ByteArray} {msg : Message fork}
    {st : EthLib.Execution.State.TransactionState} {ss : Substate}
    {pc gas : Nat} {A : State} (x : Fin 5) (y : Fin 4) {acc : UInt64} {rest : List U256}
    (hcode : Holds code pc (flatBytes (Asm.rd (32 * (x.val + 5 * (y.val + 1))) ++ raw [0x18])))
    (hA : StateMem mem 0 A)
    (hroom : rest.length + 1 < STACK_LIMIT)
    (hgas : parityStepCost x.val y.val ≤ gas) :
    Hoare fork (At code msg pc (lane acc :: rest) mem gas st ss rd)
      (At code msg (pc + parityStepLen x.val y.val)
        (lane (acc ^^^ A.lane x ⟨y.val + 1, by omega⟩) :: rest)
        mem (gas - parityStepCost x.val y.val) st ss rd) := by
  rw [flatBytes_append, flatBytes_raw] at hcode
  let idx : Fin 25 := ⟨x.val + 5 * (y.val + 1), by omega⟩
  have hmem : Holds mem (32 * idx.val) (wordBytes (lane (A.get idx))) := by
    simpa [Nat.zero_add] using hA idx
  have hgas' : pushCost (32 * idx.val) + 6 ≤ gas := by
    simpa [parityStepCost, idx] using hgas
  have s1 := rd_spec (fork := fork) hfork (mem := mem) (rd := rd) (msg := msg)
    (st := st) (ss := ss) (pc := pc) (gas := gas) (a := 32 * idx.val)
    (w := lane (A.get idx)) (stack := lane acc :: rest)
    (by omega) hcode.left hmem (by simp only [List.length_cons]; omega) (by omega)
  have hright := hcode.right
  rw [size_flatBytes_rd] at hright
  have s2 := xor_rule (fork := fork) (code := code) (message := msg)
    (pc := pc + (pushLen (32 * idx.val) + 1))
    (x := lane (A.get idx)) (y := lane acc) (rest := rest)
    (memory := mem) (gas := gas - (pushCost (32 * idx.val) + 3))
    (state := st) (substate := ss) (returnData := rd)
    (hright.lt (i := 0) (by decide)) (hright.getElem (i := 0) (by decide)) (by omega)
  have hcomp := s1.seq s2
  rw [xor_lane, uint64_xor_comm, ← lane_eq_get A x ⟨y.val + 1, by omega⟩] at hcomp
  have hpc : pc + (pushLen (32 * idx.val) + 1) + 1 = pc + parityStepLen x.val y.val := by
    dsimp only [parityStepLen, idx]; omega
  have hgc : gas - (pushCost (32 * idx.val) + 3) - 3 = gas - parityStepCost x.val y.val := by
    dsimp only [parityStepCost, idx]; omega
  rw [hpc, hgc] at hcomp
  exact hcomp

/-- Full column parity `parity x` pushes `lane (A.column x)` onto the stack. -/
theorem parity_col_spec {fork : Fork} (hfork : .shapella ≤ fork)
    {code mem rd : ByteArray} {msg : Message fork}
    {st : EthLib.Execution.State.TransactionState} {ss : Substate}
    {pc gas : Nat} {A : State} (x : Fin 5) {rest : List U256}
    (hcode : Holds code pc (flatBytes (parity x.val)))
    (hA : StateMem mem 0 A)
    (hroom : rest.length + 1 < STACK_LIMIT)
    (hgas : parityCost x.val ≤ gas) :
    Hoare fork (At code msg pc rest mem gas st ss rd)
      (At code msg (pc + parityLen x.val) (lane (A.column x) :: rest)
        mem (gas - parityCost x.val) st ss rd) := by
  have hunf : parity x.val =
      Asm.rd (32 * x.val) ++
      (Asm.rd (32 * (x.val + 5 * 1)) ++ raw [0x18]) ++
      (Asm.rd (32 * (x.val + 5 * 2)) ++ raw [0x18]) ++
      (Asm.rd (32 * (x.val + 5 * 3)) ++ raw [0x18]) ++
      (Asm.rd (32 * (x.val + 5 * 4)) ++ raw [0x18]) := by
    simp [parity, many, List.range_succ, List.append_assoc]
  rw [hunf, flatBytes_append, flatBytes_append, flatBytes_append, flatBytes_append] at hcode
  have c0 := hcode.left.left.left.left
  have c1 := hcode.left.left.left.right
  have c2 := hcode.left.left.right
  have c3 := hcode.left.right
  have c4 := hcode.right
  have hsz1 : ∀ y : Nat, (flatBytes (Asm.rd (32 * (x.val + 5 * (y + 1))) ++ raw [0x18])).size =
      parityStepLen x.val y := fun y => by
    simp only [flatBytes_append, flatBytes_raw, ByteArray.size_append, size_flatBytes_rd,
      size_single_byte, parityStepLen]
  simp only [ByteArray.size_append, size_flatBytes_rd, hsz1 0, hsz1 1, hsz1 2] at c1 c2 c3 c4
  have hgc0 : pushCost (32 * x.val) + 3 + parityStepCost x.val 0 + parityStepCost x.val 1 +
      parityStepCost x.val 2 + parityStepCost x.val 3 ≤ gas := by
    simpa [parityCost] using hgas
  let idx0 : Fin 25 := ⟨x.val, by omega⟩
  have hmem0 : Holds mem (32 * x.val) (wordBytes (lane (A.lane x 0))) := by
    have h := hA idx0
    rw [lane_eq_get]
    simpa [idx0, Nat.zero_add] using h
  have s0 := rd_spec (fork := fork) hfork (mem := mem) (rd := rd) (msg := msg)
    (st := st) (ss := ss) (pc := pc) (gas := gas) (a := 32 * x.val)
    (w := lane (A.lane x 0)) (stack := rest) (by omega) c0 hmem0 (by omega) (by omega)
  have s1 := parity_step_spec hfork (mem := mem) (rd := rd) (msg := msg) (st := st) (ss := ss)
    (pc := pc + (pushLen (32 * x.val) + 1)) (gas := gas - (pushCost (32 * x.val) + 3))
    (A := A) x ⟨0, by omega⟩ (acc := A.lane x 0) (rest := rest) c1 hA hroom (by dsimp only; omega)
  have s2 := parity_step_spec hfork (mem := mem) (rd := rd) (msg := msg) (st := st) (ss := ss)
    (pc := pc + (pushLen (32 * x.val) + 1 + parityStepLen x.val 0))
    (gas := gas - (pushCost (32 * x.val) + 3) - parityStepCost x.val 0)
    (A := A) x ⟨1, by omega⟩ (acc := A.lane x 0 ^^^ A.lane x 1) (rest := rest) c2 hA hroom
    (by dsimp only; omega)
  have s3 := parity_step_spec hfork (mem := mem) (rd := rd) (msg := msg) (st := st) (ss := ss)
    (pc := pc + (pushLen (32 * x.val) + 1 + parityStepLen x.val 0 + parityStepLen x.val 1))
    (gas := gas - (pushCost (32 * x.val) + 3) - parityStepCost x.val 0 - parityStepCost x.val 1)
    (A := A) x ⟨2, by omega⟩ (acc := A.lane x 0 ^^^ A.lane x 1 ^^^ A.lane x 2) (rest := rest)
    c3 hA hroom (by dsimp only; omega)
  have s4 := parity_step_spec hfork (mem := mem) (rd := rd) (msg := msg) (st := st) (ss := ss)
    (pc := pc + (pushLen (32 * x.val) + 1 + parityStepLen x.val 0 + parityStepLen x.val 1 + parityStepLen x.val 2))
    (gas := gas - (pushCost (32 * x.val) + 3) - parityStepCost x.val 0 - parityStepCost x.val 1 - parityStepCost x.val 2)
    (A := A) x ⟨3, by omega⟩ (acc := A.lane x 0 ^^^ A.lane x 1 ^^^ A.lane x 2 ^^^ A.lane x 3)
    (rest := rest) c4 hA hroom (by dsimp only; omega)
  have hall := (((s0.seq s1).seq (by simpa [Nat.add_assoc] using s2)).seq
    (by simpa [Nat.add_assoc] using s3)).seq (by simpa [Nat.add_assoc] using s4)
  have hpc : pc + (pushLen (32 * x.val) + (1 + (parityStepLen x.val 0 + (parityStepLen x.val 1 +
      (parityStepLen x.val 2 + parityStepLen x.val 3))))) = pc + parityLen x.val := by
    dsimp only [parityLen]; omega
  have hgc : gas - (pushCost (32 * x.val) + 3) - parityStepCost x.val 0 - parityStepCost x.val 1 -
      parityStepCost x.val 2 - parityStepCost x.val 3 = gas - parityCost x.val := by
    dsimp only [parityCost]; omega
  simpa [State.column, Nat.add_assoc, hpc, hgc] using hall

theorem size_flatBytes_parity (x : Nat) : (flatBytes (parity x)).size = parityLen x := by
  have hunf : parity x =
      Asm.rd (32 * x) ++
      (Asm.rd (32 * (x + 5 * 1)) ++ raw [0x18]) ++
      (Asm.rd (32 * (x + 5 * 2)) ++ raw [0x18]) ++
      (Asm.rd (32 * (x + 5 * 3)) ++ raw [0x18]) ++
      (Asm.rd (32 * (x + 5 * 4)) ++ raw [0x18]) := by
    simp [parity, many, List.range_succ, List.append_assoc]
  rw [hunf]
  simp only [flatBytes_append, flatBytes_raw, ByteArray.size_append, size_flatBytes_rd,
    size_single_byte, parityLen, parityStepLen]

/-- Exact byte length of `many 5 parity` (111 bytes). -/
theorem size_flatBytes_many5_parity : (flatBytes (many 5 parity)).size = 111 := by
  have hunf : many 5 parity = parity 0 ++ parity 1 ++ parity 2 ++ parity 3 ++ parity 4 := by
    simp [many, List.range_succ, List.append_assoc]
  rw [hunf]
  simp only [flatBytes_append, ByteArray.size_append, size_flatBytes_parity]
  decide

/-- All 5 column parities push `C[4] :: C[3] :: C[2] :: C[1] :: C[0] :: rest` in 111 bytes, 209 gas. -/
theorem parity_all_spec {fork : Fork} (hfork : .shapella ≤ fork)
    {code mem rd : ByteArray} {msg : Message fork}
    {st : EthLib.Execution.State.TransactionState} {ss : Substate}
    {pc gas : Nat} {A : State} {rest : List U256}
    (hcode : Holds code pc (flatBytes (many 5 parity)))
    (hA : StateMem mem 0 A)
    (hroom : rest.length + 5 < STACK_LIMIT)
    (hgas : 209 ≤ gas) :
    Hoare fork (At code msg pc rest mem gas st ss rd)
      (At code msg (pc + 111)
        (lane (A.column 4) :: lane (A.column 3) :: lane (A.column 2) ::
         lane (A.column 1) :: lane (A.column 0) :: rest)
        mem (gas - 209) st ss rd) := by
  have hunf : many 5 parity = parity 0 ++ parity 1 ++ parity 2 ++ parity 3 ++ parity 4 := by
    simp [many, List.range_succ, List.append_assoc]
  rw [hunf, flatBytes_append, flatBytes_append, flatBytes_append, flatBytes_append] at hcode
  have c0 := hcode.left.left.left.left
  have c1 := hcode.left.left.left.right
  have c2 := hcode.left.left.right
  have c3 := hcode.left.right
  have c4 := hcode.right
  have hp0 : parityLen 0 = 21 ∧ parityCost 0 = 41 := by decide
  have hp1 : parityLen 1 = 22 ∧ parityCost 1 = 42 := by decide
  have hp2 : parityLen 2 = 22 ∧ parityCost 2 = 42 := by decide
  have hp3 : parityLen 3 = 23 ∧ parityCost 3 = 42 := by decide
  have hp4 : parityLen 4 = 23 ∧ parityCost 4 = 42 := by decide
  have hl0 : (flatBytes (parity 0)).size = 21 := (size_flatBytes_parity 0).trans hp0.1
  have hl1 : (flatBytes (parity 1)).size = 22 := (size_flatBytes_parity 1).trans hp1.1
  have hl2 : (flatBytes (parity 2)).size = 22 := (size_flatBytes_parity 2).trans hp2.1
  have hl3 : (flatBytes (parity 3)).size = 23 := (size_flatBytes_parity 3).trans hp3.1
  simp only [ByteArray.size_append, hl0, hl1, hl2, hl3] at c1 c2 c3 c4
  have s0 := parity_col_spec hfork (mem := mem) (rd := rd) (msg := msg) (st := st) (ss := ss)
    (pc := pc) (gas := gas) (A := A) 0 (rest := rest) c0 hA (by omega)
    (by change parityCost 0 ≤ gas; rw [hp0.2]; omega)
  have s1 := parity_col_spec hfork (mem := mem) (rd := rd) (msg := msg) (st := st) (ss := ss)
    (pc := pc + 21) (gas := gas - 41) (A := A) 1 (rest := lane (A.column 0) :: rest) c1 hA
    (by simp only [List.length_cons]; omega)
    (by change parityCost 1 ≤ gas - 41; rw [hp1.2]; omega)
  have s2 := parity_col_spec hfork (mem := mem) (rd := rd) (msg := msg) (st := st) (ss := ss)
    (pc := pc + (21 + 22)) (gas := gas - 41 - 42) (A := A) 2
    (rest := lane (A.column 1) :: lane (A.column 0) :: rest) c2 hA
    (by simp only [List.length_cons]; omega)
    (by change parityCost 2 ≤ gas - 41 - 42; rw [hp2.2]; omega)
  have s3 := parity_col_spec hfork (mem := mem) (rd := rd) (msg := msg) (st := st) (ss := ss)
    (pc := pc + (21 + 22 + 22)) (gas := gas - 41 - 42 - 42) (A := A) 3
    (rest := lane (A.column 2) :: lane (A.column 1) :: lane (A.column 0) :: rest) c3 hA
    (by simp only [List.length_cons]; omega)
    (by change parityCost 3 ≤ gas - 41 - 42 - 42; rw [hp3.2]; omega)
  have s4 := parity_col_spec hfork (mem := mem) (rd := rd) (msg := msg) (st := st) (ss := ss)
    (pc := pc + (21 + 22 + 22 + 23)) (gas := gas - 41 - 42 - 42 - 42) (A := A) 4
    (rest := lane (A.column 3) :: lane (A.column 2) :: lane (A.column 1) :: lane (A.column 0) :: rest)
    c4 hA (by simp only [List.length_cons]; omega)
    (by change parityCost 4 ≤ gas - 41 - 42 - 42 - 42; rw [hp4.2]; omega)
  change Hoare _ _ (At code msg (pc + parityLen 0) _ _ (gas - parityCost 0) _ _ _) at s0
  change Hoare _ _ (At code msg (pc + 21 + parityLen 1) _ _ (gas - 41 - parityCost 1) _ _ _) at s1
  change Hoare _ _ (At code msg (pc + (21 + 22) + parityLen 2) _ _ (gas - 41 - 42 - parityCost 2) _ _ _) at s2
  change Hoare _ _ (At code msg (pc + (21 + 22 + 22) + parityLen 3) _ _ (gas - 41 - 42 - 42 - parityCost 3) _ _ _) at s3
  change Hoare _ _ (At code msg (pc + (21 + 22 + 22 + 23) + parityLen 4) _ _ (gas - 41 - 42 - 42 - 42 - parityCost 4) _ _ _) at s4
  rw [hp0.1, hp0.2] at s0
  rw [hp1.1, hp1.2] at s1
  rw [hp2.1, hp2.2] at s2
  rw [hp3.1, hp3.2] at s3
  rw [hp4.1, hp4.2] at s4
  have hall := (((s0.seq s1).seq (by simpa [Nat.add_assoc] using s2)).seq
    (by simpa [Nat.add_assoc] using s3)).seq (by simpa [Nat.add_assoc] using s4)
  rw [show pc + (21 + 22 + 22 + 23) + 23 = pc + 111 by omega,
      show gas - 41 - 42 - 42 - 42 - 42 = gas - 209 by omega] at hall
  exact hall

/-! ## Step 2: `delta` (5 θ corrections `D[0..4]`) -/

/-- The θ correction `D[x] = C[x - 1] ⊕ rotl(C[x + 1], 1)`. -/
def thetaD (A : State) (x : Fin 5) : UInt64 :=
  A.column (x - 1) ^^^ rotl (A.column (x + 1)) 1

theorem size_flatBytes_delta (x : Nat) : (flatBytes (delta x)).size = 22 := by
  have hrol : (flatBytes (rol 1)).size = 19 := size_flatBytes_rol (by omega)
  simp only [delta, Asm.dup, flatBytes_append, flatBytes_raw, ByteArray.size_append,
    size_single_byte, hrol]

theorem size_flatBytes_many5_delta : (flatBytes (many 5 delta)).size = 110 := by
  have hunf : many 5 delta = delta 0 ++ delta 1 ++ delta 2 ++ delta 3 ++ delta 4 := by
    simp [many, List.range_succ, List.append_assoc]
  rw [hunf]
  simp only [flatBytes_append, ByteArray.size_append, size_flatBytes_delta]

/-- One `delta x` block (22 bytes, 36 gas) pushes `lane (thetaD A x)`. -/
theorem delta_col_spec {fork : Fork} (hfork : .shapella ≤ fork)
    {code mem rd : ByteArray} {msg : Message fork}
    {st : EthLib.Execution.State.TransactionState} {ss : Substate}
    {pc gas : Nat} {A : State} (x : Fin 5) {s : List U256}
    (hcode : Holds code pc (flatBytes (delta x.val)))
    (hd1 : s[x.val + 5 - (x.val + 1) % 5 - 1]? = some (lane (A.column (x + 1))))
    (hd2 : (lane (rotl (A.column (x + 1)) 1) :: s)[x.val + 6 - (x.val + 4) % 5 - 1]? =
      some (lane (A.column (x - 1))))
    (hroom : s.length + 3 < STACK_LIMIT)
    (hgas : 36 ≤ gas) :
    Hoare fork (At code msg pc s mem gas st ss rd)
      (At code msg (pc + 22) (lane (thetaD A x) :: s) mem (gas - 36) st ss rd) := by
  simp only [delta, Asm.dup, List.append_assoc, flatBytes_append] at hcode
  have c_d1 := hcode.left
  have h1 := hcode.right
  have c_rol := h1.left
  have h2 := h1.right
  have c_d2 := h2.left
  have c_xor := h2.right
  have hrol_sz : (flatBytes (rol 1)).size = 19 := size_flatBytes_rol (by omega)
  simp only [flatBytes_raw, size_single_byte, hrol_sz, Nat.add_assoc]
    at c_d1 c_rol c_d2 c_xor
  let n1 : Fin 16 := ⟨x.val + 5 - (x.val + 1) % 5 - 1, by omega⟩
  let n2 : Fin 16 := ⟨x.val + 6 - (x.val + 4) % 5 - 1, by omega⟩
  have hlt1 : pc < code.size := c_d1.lt (i := 0) (by rw [size_single_byte]; omega)
  have hb1 : code[pc]'hlt1 = (0x80 + n1.val).toUInt8 := by
    have := c_d1.getElem (i := 0) (by rw [size_single_byte]; omega)
    have heq : (0x7f + (x.val + 5 - (x.val + 1) % 5)).toUInt8 = (0x80 + n1.val).toUInt8 := by
      congr 1; dsimp only [n1]; omega
    simpa [heq] using this
  have hlt2 : pc + (1 + 19) < code.size := c_d2.lt (i := 0) (by rw [size_single_byte]; omega)
  have hb2 : code[pc + (1 + 19)]'hlt2 = (0x80 + n2.val).toUInt8 := by
    have := c_d2.getElem (i := 0) (by rw [size_single_byte]; omega)
    have heq : (0x7f + (x.val + 6 - (x.val + 4) % 5)).toUInt8 = (0x80 + n2.val).toUInt8 := by
      congr 1; dsimp only [n2]; omega
    simpa [heq] using this
  have s1 := Logic.dup (fork := fork) (code := code) (message := msg) (pc := pc)
    (memory := mem) (gas := gas) (state := st) (substate := ss) (returnData := rd)
    n1 hlt1 hb1 hd1 (by omega) (by omega)
  have hrc1 : rolCost (1 : UInt64).toNat = 27 := rfl
  have hrl1 : rolLen (1 : UInt64).toNat = 19 := rfl
  have s2 := rol_spec (fork := fork) hfork (mem := mem) (rd := rd) (msg := msg)
    (st := st) (ss := ss) (pc := pc + 1) (gas := gas - 3)
    (a := A.column (x + 1)) (r := 1) (rest := s) (by decide) c_rol (by omega) (by rw [hrc1]; omega)
  rw [hrl1, hrc1] at s2
  have s3 := Logic.dup (fork := fork) (code := code) (message := msg) (pc := pc + (1 + 19))
    (memory := mem) (gas := gas - 3 - 27) (state := st) (substate := ss) (returnData := rd)
    n2 hlt2 hb2 hd2 (by omega) (by simp only [List.length_cons]; omega)
  have s4 := xor_rule (fork := fork) (code := code) (message := msg)
    (pc := pc + (1 + (19 + 1))) (x := lane (A.column (x - 1)))
    (y := lane (rotl (A.column (x + 1)) 1)) (rest := s)
    (memory := mem) (gas := gas - 3 - 27 - 3) (state := st) (substate := ss) (returnData := rd)
    (c_xor.lt (i := 0) (by decide)) (c_xor.getElem (i := 0) (by decide)) (by omega)
  have hall := ((s1.seq s2).seq (by simpa [Nat.add_assoc] using s3)).seq
    (by simpa [Nat.add_assoc] using s4)
  rw [xor_lane, show pc + (1 + (19 + 1)) + 1 = pc + 22 by omega,
      show gas - 3 - 27 - 3 - 3 = gas - 36 by omega] at hall
  exact hall

/-- All 5 θ deltas push `D[4]..D[0]` above `C[4]..C[0]` in 110 bytes, 180 gas. -/
theorem delta_all_spec {fork : Fork} (hfork : .shapella ≤ fork)
    {code mem rd : ByteArray} {msg : Message fork}
    {st : EthLib.Execution.State.TransactionState} {ss : Substate}
    {pc gas : Nat} {A : State} {rest : List U256}
    (hcode : Holds code pc (flatBytes (many 5 delta)))
    (hroom : rest.length + 13 < STACK_LIMIT)
    (hgas : 180 ≤ gas) :
    let cs := lane (A.column 4) :: lane (A.column 3) :: lane (A.column 2) ::
      lane (A.column 1) :: lane (A.column 0) :: rest
    let ds := lane (thetaD A 4) :: lane (thetaD A 3) :: lane (thetaD A 2) ::
      lane (thetaD A 1) :: lane (thetaD A 0) :: cs
    Hoare fork (At code msg pc cs mem gas st ss rd)
      (At code msg (pc + 110) ds mem (gas - 180) st ss rd) := by
  intro cs ds
  have hunf : many 5 delta = delta 0 ++ delta 1 ++ delta 2 ++ delta 3 ++ delta 4 := by
    simp [many, List.range_succ, List.append_assoc]
  rw [hunf, flatBytes_append, flatBytes_append, flatBytes_append, flatBytes_append] at hcode
  have c0 := hcode.left.left.left.left
  have c1 := hcode.left.left.left.right
  have c2 := hcode.left.left.right
  have c3 := hcode.left.right
  have c4 := hcode.right
  simp only [ByteArray.size_append, size_flatBytes_delta] at c1 c2 c3 c4
  have s0 := delta_col_spec hfork (mem := mem) (rd := rd) (msg := msg) (st := st) (ss := ss)
    (pc := pc) (gas := gas) (A := A) 0 (s := cs) c0 rfl rfl
    (by simp only [cs, List.length_cons]; omega) (by omega)
  have s1 := delta_col_spec hfork (mem := mem) (rd := rd) (msg := msg) (st := st) (ss := ss)
    (pc := pc + 22) (gas := gas - 36) (A := A) 1 (s := lane (thetaD A 0) :: cs) c1 rfl rfl
    (by simp only [cs, List.length_cons]; omega) (by omega)
  have s2 := delta_col_spec hfork (mem := mem) (rd := rd) (msg := msg) (st := st) (ss := ss)
    (pc := pc + (22 + 22)) (gas := gas - 36 - 36) (A := A) 2
    (s := lane (thetaD A 1) :: lane (thetaD A 0) :: cs) c2 rfl rfl
    (by simp only [cs, List.length_cons]; omega) (by omega)
  have s3 := delta_col_spec hfork (mem := mem) (rd := rd) (msg := msg) (st := st) (ss := ss)
    (pc := pc + (22 + 22 + 22)) (gas := gas - 36 - 36 - 36) (A := A) 3
    (s := lane (thetaD A 2) :: lane (thetaD A 1) :: lane (thetaD A 0) :: cs) c3 rfl rfl
    (by simp only [cs, List.length_cons]; omega) (by omega)
  have s4 := delta_col_spec hfork (mem := mem) (rd := rd) (msg := msg) (st := st) (ss := ss)
    (pc := pc + (22 + 22 + 22 + 22)) (gas := gas - 36 - 36 - 36 - 36) (A := A) 4
    (s := lane (thetaD A 3) :: lane (thetaD A 2) :: lane (thetaD A 1) :: lane (thetaD A 0) :: cs)
    c4 rfl rfl (by simp only [cs, List.length_cons]; omega) (by omega)
  have hall := (((s0.seq s1).seq (by simpa [Nat.add_assoc] using s2)).seq
    (by simpa [Nat.add_assoc] using s3)).seq (by simpa [Nat.add_assoc] using s4)
  rw [show pc + (22 + 22 + 22 + 22) + 22 = pc + 110 by omega,
      show gas - 36 - 36 - 36 - 36 - 36 = gas - 180 by omega] at hall
  exact hall

/-! ## Step 3: `row` (5 fused `χ ∘ π ∘ ρ ∘ θ` rows written to bank 1 `800..1599`) -/

/-- Partial Bank 1 invariant: lanes `0 .. k-1` at `800 + 32*j` hold `B.get j`. -/
def Bank1UpTo (mem : ByteArray) (k : Nat) (B : State) : Prop :=
  ∀ i : Fin 25, i.val < k → Holds mem (800 + 32 * i.val) (wordBytes (lane (B.get i)))

theorem bank1UpTo_zero (mem : ByteArray) (B : State) : Bank1UpTo mem 0 B :=
  fun _ h => absurd h (Nat.not_lt_zero _)

theorem bank1UpTo_full {mem : ByteArray} {B : State} (h : Bank1UpTo mem 25 B) :
    StateMem mem 800 B :=
  fun i => h i i.isLt

theorem bank1UpTo_write {mem : ByteArray} {k : Nat} {B : State} (hk : k < 25)
    (hfit : 800 + 32 * k + 32 ≤ mem.size)
    (hprev : Bank1UpTo mem k B) :
    Bank1UpTo (memoryWrite mem (800 + 32 * k) (wordBytes (lane (B.get ⟨k, hk⟩)))) (k + 1) B := by
  have hfit' : 800 + 32 * k + (wordBytes (lane (B.get ⟨k, hk⟩))).size ≤ mem.size := by
    rw [size_wordBytes]; exact hfit
  intro i hi
  by_cases hik : i.val = k
  · have hfi : i = ⟨k, hk⟩ := Fin.ext hik
    subst hfi
    exact holds_memoryWrite hfit'
  · have hlt : i.val < k := by omega
    have hdisj : 800 + 32 * i.val + (wordBytes (lane (B.get i))).size ≤ 800 + 32 * k ∨
        800 + 32 * k + (wordBytes (lane (B.get ⟨k, hk⟩))).size ≤ 800 + 32 * i.val := by
      rw [size_wordBytes, size_wordBytes]; omega
    exact (hprev i hlt).memoryWrite_of_disjoint hfit' hdisj

/-- Source lane index of `π` for output `(x, y)` in `Shake256.row`. -/
def rowSrc (y x : Fin 5) : Fin 25 :=
  ⟨(x.val + 3 * y.val) % 5 + 5 * x.val, by omega⟩

theorem rowSrc_eq_piSource (y x : Fin 5) :
    rowSrc y x = piSource ⟨x.val + 5 * y.val, by omega⟩ := by
  apply Fin.ext
  simp only [rowSrc, piSource, laneIndex]
  have h1 : (x.val + 5 * y.val) % 5 = x.val := by omega
  have h2 : (x.val + 5 * y.val) / 5 = y.val := by omega
  rw [h1, h2]

def rowLaneCode (y x : Fin 5) : Code :=
  let col := (x.val + 3 * y.val) % 5
  let i : Fin LANES := ⟨col + 5 * (x.val % 5), by simp only [LANES, col]; omega⟩
  Asm.rd (32 * i.val) ++ Asm.dup (6 + x.val - col) ++ raw [0x18] ++ rol (RHO[i]).toNat

def rowLaneLen (y x : Fin 5) : Nat :=
  let i := rowSrc y x
  pushLen (32 * i.val) + 3 + rolLen (RHO[i.val]'(by simp [LANES])).toNat

def rowLaneCost (y x : Fin 5) : Nat :=
  let i := rowSrc y x
  pushCost (32 * i.val) + 9 + rolCost (RHO[i.val]'(by simp [LANES])).toNat

theorem rho_lt_64 (i : Fin 25) : (RHO[i.val]'(by simp [LANES])).toNat < 64 := by
  revert i; decide

theorem rowLaneCode_eq (y x : Fin 5) :
    rowLaneCode y x =
      Asm.rd (32 * (rowSrc y x).val) ++ Asm.dup (6 + x.val - (x.val + 3 * y.val) % 5) ++
      raw [0x18] ++ rol (RHO[(rowSrc y x).val]'(by simp [LANES])).toNat := by
  unfold rowLaneCode rowSrc
  have hmod : x.val % 5 = x.val := Nat.mod_eq_of_lt x.isLt
  simp only [hmod, Fin.getElem_fin]
  rfl

theorem size_flatBytes_rowLaneCode (y x : Fin 5) :
    (flatBytes (rowLaneCode y x)).size = rowLaneLen y x := by
  rw [rowLaneCode_eq]
  have hrol := size_flatBytes_rol (rho_lt_64 (rowSrc y x))
  simp only [rowLaneLen, Asm.dup, flatBytes_append, flatBytes_raw,
    ByteArray.size_append, size_flatBytes_rd, size_single_byte, hrol]

/-- One lane of `row y`'s `lanes` phase computes `lane ((lambda A).get ⟨x + 5*y, _⟩)`. -/
theorem row_lane_spec {fork : Fork} (hfork : .shapella ≤ fork)
    {code mem rd : ByteArray} {msg : Message fork}
    {st : EthLib.Execution.State.TransactionState} {ss : Substate}
    {pc gas : Nat} {A : State} (y x : Fin 5) {s : List U256}
    (hcode : Holds code pc (flatBytes (rowLaneCode y x)))
    (hA : StateMem mem 0 A)
    (hD : (lane (A.get (rowSrc y x)) :: s)[6 + x.val - (x.val + 3 * y.val) % 5 - 1]? =
      some (lane (thetaD A ⟨(x.val + 3 * y.val) % 5, by omega⟩)))
    (hroom : s.length + 3 < STACK_LIMIT)
    (hgas : rowLaneCost y x ≤ gas) :
    Hoare fork (At code msg pc s mem gas st ss rd)
      (At code msg (pc + rowLaneLen y x)
        (lane ((lambda A).get ⟨x.val + 5 * y.val, by omega⟩) :: s)
        mem (gas - rowLaneCost y x) st ss rd) := by
  let col : Nat := (x.val + 3 * y.val) % 5
  let src : Fin 25 := rowSrc y x
  let r : UInt64 := RHO[src.val]'(by simp [LANES])
  have hcol_eq : src.val % 5 = col := by simp only [src, rowSrc, col]; omega
  rw [rowLaneCode_eq] at hcode
  change Holds code pc (flatBytes (Asm.rd (32 * src.val) ++ Asm.dup (6 + x.val - col) ++
    raw [0x18] ++ rol r.toNat)) at hcode
  simp only [Asm.dup, List.append_assoc, flatBytes_append] at hcode
  have c_rd  := hcode.left
  have h1    := hcode.right
  have c_dup := h1.left
  have h2    := h1.right
  have c_xor := h2.left
  have c_rol := h2.right
  have hr64 : r.toNat < 64 := rho_lt_64 src
  simp only [flatBytes_raw, size_flatBytes_rd, size_single_byte, Nat.add_assoc]
    at c_rd c_dup c_xor c_rol
  have hgas' : pushCost (32 * src.val) + 9 + rolCost r.toNat ≤ gas := by
    simpa [rowLaneCost, src, r] using hgas
  have hmem : Holds mem (32 * src.val) (wordBytes (lane (A.get src))) := by
    simpa [Nat.zero_add] using hA src
  have s1 := rd_spec (fork := fork) hfork (mem := mem) (rd := rd) (msg := msg)
    (st := st) (ss := ss) (pc := pc) (gas := gas) (a := 32 * src.val)
    (w := lane (A.get src)) (stack := s) (by omega) c_rd hmem (by omega) (by omega)
  let nd : Fin 16 := ⟨6 + x.val - col - 1, by omega⟩
  have hlt_d : pc + (pushLen (32 * src.val) + 1) < code.size :=
    c_dup.lt (i := 0) (by rw [size_single_byte]; omega)
  have hbd : code[pc + (pushLen (32 * src.val) + 1)]'hlt_d = (0x80 + nd.val).toUInt8 := by
    have := c_dup.getElem (i := 0) (by rw [size_single_byte]; omega)
    have heq : (0x7f + (6 + x.val - col)).toUInt8 = (0x80 + nd.val).toUInt8 := by
      congr 1; dsimp only [nd]; omega
    simpa [heq] using this
  have s2 := Logic.dup (fork := fork) (code := code) (message := msg)
    (pc := pc + (pushLen (32 * src.val) + 1)) (memory := mem)
    (gas := gas - (pushCost (32 * src.val) + 3)) (state := st) (substate := ss)
    (returnData := rd) nd hlt_d hbd hD (by omega) (by simp only [List.length_cons]; omega)
  have s3 := xor_rule (fork := fork) (code := code) (message := msg)
    (pc := pc + (pushLen (32 * src.val) + 1 + 1))
    (x := lane (thetaD A ⟨col, by omega⟩)) (y := lane (A.get src)) (rest := s)
    (memory := mem) (gas := gas - (pushCost (32 * src.val) + 3) - 3)
    (state := st) (substate := ss) (returnData := rd)
    (c_xor.lt (i := 0) (by decide)) (c_xor.getElem (i := 0) (by decide)) (by omega)
  have hth : thetaD A ⟨col, by omega⟩ ^^^ A.get src = (theta A).get src := by
    rw [uint64_xor_comm, get_theta]
    congr 1
    simp only [thetaD]
    have hfin : (⟨src.val % 5, by omega⟩ : Fin 5) = ⟨col, by omega⟩ := Fin.ext hcol_eq
    rw [hfin]
  have s4 := rol_spec (fork := fork) hfork (mem := mem) (rd := rd) (msg := msg)
    (st := st) (ss := ss) (pc := pc + (pushLen (32 * src.val) + 1 + 1) + 1)
    (gas := gas - (pushCost (32 * src.val) + 3) - 3 - 3)
    (a := (theta A).get src) (r := r) (rest := s) hr64 (by simpa [Nat.add_assoc] using c_rol)
    (by omega) (by omega)
  have hlam : rotl ((theta A).get src) r = (lambda A).get ⟨x.val + 5 * y.val, by omega⟩ := by
    rw [get_lambda]
    have hcongr : ∀ (i j : Fin 25), i = j →
        rotl ((theta A).get i) (RHO[i.val]'(by simp [LANES])) =
        rotl ((theta A).get j) (RHO[j.val]'(by simp [LANES])) := by
      rintro i _ rfl; rfl
    exact hcongr src (piSource ⟨x.val + 5 * y.val, by omega⟩) (rowSrc_eq_piSource y x)
  have hall := ((s1.seq s2).seq (by simpa [Nat.add_assoc] using s3)).seq
    (by rw [xor_lane, hth]; simpa [Nat.add_assoc] using s4)
  rw [hlam] at hall
  have hpc' : pc + (pushLen (32 * src.val) + (3 + rolLen r.toNat)) =
      pc + rowLaneLen y x := by
    dsimp only [rowLaneLen, src, r]; omega
  have hgc : gas - (pushCost (32 * src.val) + 3) - 3 - 3 - rolCost r.toNat =
      gas - rowLaneCost y x := by
    dsimp only [rowLaneCost, src, r]; omega
  simpa [Nat.add_assoc, hpc', hgc] using hall

/-- One lane of `chiRow` computes `chi (lambda A)` at `(x, y)` and stores it to bank 1. -/
def chiStoreCode (y x : Fin 5) : Code :=
  Asm.dup (5 - (x.val + 1) % 5) ++ raw [0x19] ++
  Asm.dup (6 - (x.val + 2) % 5) ++ raw [0x16] ++
  Asm.dup (6 - x.val) ++ raw [0x18] ++
  Asm.wr (800 + 32 * (x.val + 5 * y.val))

theorem chiStore_pushLen (y x : Fin 5) : pushLen (800 + 32 * (x.val + 5 * y.val)) = 3 := by
  revert y x; decide

theorem chiStore_pushCost (y x : Fin 5) : pushCost (800 + 32 * (x.val + 5 * y.val)) = 3 := by
  revert y x; decide

theorem chiFrag_eq (x : Fin 5) :
    let ib : Fin 16 := ⟨5 - (x.val + 1) % 5 - 1, by omega⟩
    let ic : Fin 16 := ⟨6 - (x.val + 2) % 5 - 1, by omega⟩
    let ia : Fin 16 := ⟨6 - x.val - 1, by omega⟩
    [(0x7f + (5 - (x.val + 1) % 5)).toUInt8].toByteArray ++
      [0x19].toByteArray ++
      [(0x7f + (6 - (x.val + 2) % 5)).toUInt8].toByteArray ++
      [0x16].toByteArray ++
      [(0x7f + (6 - x.val)).toUInt8].toByteArray ++
      [0x18].toByteArray = chiFrag ib ic ia := by
  revert x; decide

theorem size_flatBytes_chiStoreCode (y x : Fin 5) :
    (flatBytes (chiStoreCode y x)).size = 10 := by
  have hpl := chiStore_pushLen y x
  simp only [chiStoreCode, Asm.dup, flatBytes_append, flatBytes_raw, ByteArray.size_append,
    size_flatBytes_wr, size_single_byte, hpl]

theorem chiStore_spec {fork : Fork} (hfork : .shapella ≤ fork)
    {code mem rd : ByteArray} {msg : Message fork}
    {st : EthLib.Execution.State.TransactionState} {ss : Substate}
    {pc gas : Nat} {A : State} (y x : Fin 5) {tail : List U256}
    (hcode : Holds code pc (flatBytes (chiStoreCode y x)))
    (hmem_sz : 1600 ≤ mem.size)
    (hroom : tail.length + 7 < STACK_LIMIT)
    (hgas : 24 ≤ gas) :
    let u : Fin 5 → UInt64 := fun k => (lambda A).get ⟨k.val + 5 * y.val, by omega⟩
    let s := lane (u 4) :: lane (u 3) :: lane (u 2) :: lane (u 1) :: lane (u 0) :: tail
    let out := (chi (lambda A)).get ⟨x.val + 5 * y.val, by omega⟩
    Hoare fork (At code msg pc s mem gas st ss rd)
      (At code msg (pc + 10) s
        (memoryWrite mem (800 + 32 * (x.val + 5 * y.val)) (wordBytes (lane out)))
        (gas - 24) st ss rd) := by
  intro u s out
  let ib : Fin 16 := ⟨5 - (x.val + 1) % 5 - 1, by omega⟩
  let ic : Fin 16 := ⟨6 - (x.val + 2) % 5 - 1, by omega⟩
  let ia : Fin 16 := ⟨6 - x.val - 1, by omega⟩
  have hsplit : flatBytes (chiStoreCode y x) =
      chiFrag ib ic ia ++ flatBytes (Asm.wr (800 + 32 * (x.val + 5 * y.val))) := by
    simp only [chiStoreCode, Asm.dup, flatBytes_append, flatBytes_raw]
    rw [chiFrag_eq x]
  rw [hsplit] at hcode
  have hb : s[ib.val]? = some (lane (u (x + 1))) := by fin_cases x <;> rfl
  have hc : (bitwiseNot (lane (u (x + 1))) :: s)[ic.val]? = some (lane (u (x + 2))) := by
    fin_cases x <;> rfl
  have ha : (bitwiseAnd (lane (u (x + 2))) (bitwiseNot (lane (u (x + 1)))) :: s)[ia.val]? =
      some (lane (u x)) := by fin_cases x <;> rfl
  have h1 := chi_fragment (fork := fork) (code := code) (mem := mem) (rd := rd) (msg := msg)
    (st := st) (ss := ss) (pc := pc) (gas := gas) (s := s)
    (a := u x) (b := u (x + 1)) (c := u (x + 2)) (ia := ia) (ib := ib) (ic := ic)
    hcode.left hb hc ha (by simp only [s, List.length_cons]; omega) (by omega)
  have hout : u x ^^^ (~~~u (x + 1) &&& u (x + 2)) = out := by
    change u x ^^^ (~~~u (x + 1) &&& u (x + 2)) = (chi (lambda A)).get ⟨x.val + 5 * y.val, by omega⟩
    rw [get_chi]
    have h1x : (⟨(x.val + 5 * y.val) % 5, by omega⟩ : Fin 5) = x := Fin.ext (by dsimp only; omega)
    have h1y : (⟨(x.val + 5 * y.val) / 5, by omega⟩ : Fin 5) = y := Fin.ext (by dsimp only; omega)
    rw [h1x, h1y, lane_eq_get, lane_eq_get]
  rw [hout] at h1
  have hwr_code := hcode.right
  have hsz_frag : (chiFrag ib ic ia).size = 6 := rfl
  rw [hsz_frag] at hwr_code
  have hplen := chiStore_pushLen y x
  have hpcost := chiStore_pushCost y x
  have h2 := wr_spec (fork := fork) hfork (mem := mem) (rd := rd) (msg := msg)
    (st := st) (ss := ss) (pc := pc + 6) (gas := gas - 18)
    (a := 800 + 32 * (x.val + 5 * y.val)) (v := lane out) (stack := s)
    (by omega) hwr_code (by omega) (by simp only [s, List.length_cons]; omega) (by rw [hpcost]; omega)
  rw [hplen, hpcost] at h2
  have hall := h1.seq h2
  rw [show pc + 6 + (3 + 1) = pc + 10 by omega, show gas - 18 - (3 + 3) = gas - 24 by omega] at hall
  exact hall

/-- Exact byte length of `row y`. -/
def rowLen (y : Fin 5) : Nat :=
  rowLaneLen y 0 + rowLaneLen y 1 + rowLaneLen y 2 + rowLaneLen y 3 + rowLaneLen y 4 + 55

/-- Exact gas cost of `row y`. -/
def rowCost (y : Fin 5) : Nat :=
  rowLaneCost y 0 + rowLaneCost y 1 + rowLaneCost y 2 + rowLaneCost y 3 + rowLaneCost y 4 + 130

theorem size_flatBytes_row (y : Fin 5) : (flatBytes (row y.val)).size = rowLen y := by
  have hunf : row y.val =
      (rowLaneCode y 0 ++ rowLaneCode y 1 ++ rowLaneCode y 2 ++ rowLaneCode y 3 ++ rowLaneCode y 4) ++
      (chiStoreCode y 0 ++ chiStoreCode y 1 ++ chiStoreCode y 2 ++ chiStoreCode y 3 ++ chiStoreCode y 4) ++
      raw (List.replicate 5 0x50) := by
    simp [row, many, List.range_succ, rowLaneCode, chiStoreCode, List.append_assoc]
  rw [hunf]
  have hp5 : (flatBytes (raw (List.replicate 5 (0x50 : UInt8)))).size = 5 := rfl
  simp only [flatBytes_append, ByteArray.size_append,
    size_flatBytes_rowLaneCode, size_flatBytes_chiStoreCode, hp5, rowLen]

theorem rowLen_0 : rowLen 0 = 158 := by decide
theorem rowLen_1 : rowLen 1 = 179 := by decide
theorem rowLen_2 : rowLen 2 = 178 := by decide
theorem rowLen_3 : rowLen 3 = 178 := by decide
theorem rowLen_4 : rowLen 4 = 179 := by decide
theorem rowCost_0 : rowCost 0 = 297 := by decide
theorem rowCost_1 : rowCost 1 = 325 := by decide
theorem rowCost_2 : rowCost 2 = 325 := by decide
theorem rowCost_3 : rowCost 3 = 325 := by decide
theorem rowCost_4 : rowCost 4 = 325 := by decide

theorem size_flatBytes_many5_row : (flatBytes (many 5 row)).size = 872 := by
  have hunf : many 5 row = row (0 : Fin 5).val ++ row (1 : Fin 5).val ++ row (2 : Fin 5).val ++
      row (3 : Fin 5).val ++ row (4 : Fin 5).val := by
    simp [many, List.range_succ, List.append_assoc]
  rw [hunf]
  simp only [flatBytes_append, ByteArray.size_append, size_flatBytes_row,
    rowLen_0, rowLen_1, rowLen_2, rowLen_3, rowLen_4]

/-- Complete single-row specification: writes row `y` of `chi (lambda A)` into bank 1,
    preserves bank 0 and all memory `s ≥ 1600`, restores stack to `ds`. -/
theorem row_spec {fork : Fork} (hfork : .shapella ≤ fork)
    {code mem rd : ByteArray} {msg : Message fork}
    {st : EthLib.Execution.State.TransactionState} {ss : Substate}
    {pc gas : Nat} {A : State} (y : Fin 5) {rest : List U256}
    (hcode : Holds code pc (flatBytes (row y.val)))
    (hA : StateMem mem 0 A)
    (hprev : Bank1UpTo mem (5 * y.val) (chi (lambda A)))
    (hmem_sz : 1600 ≤ mem.size)
    (hroom : rest.length + 17 < STACK_LIMIT)
    (hgas : rowCost y ≤ gas) :
    let cs := lane (A.column 4) :: lane (A.column 3) :: lane (A.column 2) ::
      lane (A.column 1) :: lane (A.column 0) :: rest
    let ds := lane (thetaD A 4) :: lane (thetaD A 3) :: lane (thetaD A 2) ::
      lane (thetaD A 1) :: lane (thetaD A 0) :: cs
    Hoare fork (At code msg pc ds mem gas st ss rd)
      (fun evm => ∃ mem',
        (mem'.size = mem.size ∧
         StateMem mem' 0 A ∧
         Bank1UpTo mem' (5 * (y.val + 1)) (chi (lambda A)) ∧
         (∀ s bs, 1600 ≤ s → Holds mem s bs → Holds mem' s bs)) ∧
        At code msg (pc + rowLen y) ds mem' (gas - rowCost y) st ss rd evm) := by
  intro cs ds
  have hunf : row y.val =
      (rowLaneCode y 0 ++ rowLaneCode y 1 ++ rowLaneCode y 2 ++ rowLaneCode y 3 ++ rowLaneCode y 4) ++
      (chiStoreCode y 0 ++ chiStoreCode y 1 ++ chiStoreCode y 2 ++ chiStoreCode y 3 ++ chiStoreCode y 4) ++
      raw (List.replicate 5 0x50) := by
    simp [row, many, List.range_succ, rowLaneCode, chiStoreCode, List.append_assoc]
  rw [hunf, flatBytes_append, flatBytes_append] at hcode
  have c_lanes := hcode.left.left
  have c_chi   := hcode.left.right
  have c_pop   := hcode.right
  have hlanes_sz : (flatBytes (rowLaneCode y 0 ++ rowLaneCode y 1 ++ rowLaneCode y 2 ++
      rowLaneCode y 3 ++ rowLaneCode y 4)).size =
      rowLaneLen y 0 + rowLaneLen y 1 + rowLaneLen y 2 + rowLaneLen y 3 + rowLaneLen y 4 := by
    simp only [flatBytes_append, ByteArray.size_append, size_flatBytes_rowLaneCode]
  have hchi_sz : (flatBytes (chiStoreCode y 0 ++ chiStoreCode y 1 ++ chiStoreCode y 2 ++
      chiStoreCode y 3 ++ chiStoreCode y 4)).size = 50 := by
    simp only [flatBytes_append, ByteArray.size_append, size_flatBytes_chiStoreCode]
  rw [hlanes_sz] at c_chi
  rw [ByteArray.size_append, hlanes_sz, hchi_sz] at c_pop
  rw [flatBytes_append, flatBytes_append, flatBytes_append, flatBytes_append] at c_lanes
  have l0 := c_lanes.left.left.left.left
  have l1 := c_lanes.left.left.left.right
  have l2 := c_lanes.left.left.right
  have l3 := c_lanes.left.right
  have l4 := c_lanes.right
  simp only [ByteArray.size_append, size_flatBytes_rowLaneCode] at l1 l2 l3 l4
  let u : Fin 5 → UInt64 := fun k => (lambda A).get ⟨k.val + 5 * y.val, by omega⟩
  have hD0 : (lane (A.get (rowSrc y 0)) :: ds)[6 + 0 - (0 + 3 * y.val) % 5 - 1]? =
      some (lane (thetaD A ⟨(0 + 3 * y.val) % 5, by omega⟩)) := by fin_cases y <;> rfl
  have hD1 : (lane (A.get (rowSrc y 1)) :: lane (u 0) :: ds)[6 + 1 - (1 + 3 * y.val) % 5 - 1]? =
      some (lane (thetaD A ⟨(1 + 3 * y.val) % 5, by omega⟩)) := by fin_cases y <;> rfl
  have hD2 : (lane (A.get (rowSrc y 2)) :: lane (u 1) :: lane (u 0) :: ds)[6 + 2 - (2 + 3 * y.val) % 5 - 1]? =
      some (lane (thetaD A ⟨(2 + 3 * y.val) % 5, by omega⟩)) := by fin_cases y <;> rfl
  have hD3 : (lane (A.get (rowSrc y 3)) :: lane (u 2) :: lane (u 1) :: lane (u 0) :: ds)[6 + 3 - (3 + 3 * y.val) % 5 - 1]? =
      some (lane (thetaD A ⟨(3 + 3 * y.val) % 5, by omega⟩)) := by fin_cases y <;> rfl
  have hD4 : (lane (A.get (rowSrc y 4)) :: lane (u 3) :: lane (u 2) :: lane (u 1) :: lane (u 0) :: ds)[6 + 4 - (4 + 3 * y.val) % 5 - 1]? =
      some (lane (thetaD A ⟨(4 + 3 * y.val) % 5, by omega⟩)) := by fin_cases y <;> rfl
  have hgc : rowLaneCost y 0 + rowLaneCost y 1 + rowLaneCost y 2 + rowLaneCost y 3 +
      rowLaneCost y 4 + 130 ≤ gas := by simpa [rowCost] using hgas
  have r0 := row_lane_spec hfork (mem := mem) (rd := rd) (msg := msg) (st := st) (ss := ss)
    (pc := pc) (gas := gas) (A := A) y 0 (s := ds) l0 hA hD0
    (by simp only [ds, cs, List.length_cons]; omega) (by omega)
  have r1 := row_lane_spec hfork (mem := mem) (rd := rd) (msg := msg) (st := st) (ss := ss)
    (pc := pc + rowLaneLen y 0) (gas := gas - rowLaneCost y 0)
    (A := A) y 1 (s := lane (u 0) :: ds) l1 hA hD1
    (by simp only [ds, cs, List.length_cons]; omega) (by omega)
  have r2 := row_lane_spec hfork (mem := mem) (rd := rd) (msg := msg) (st := st) (ss := ss)
    (pc := pc + rowLaneLen y 0 + rowLaneLen y 1)
    (gas := gas - rowLaneCost y 0 - rowLaneCost y 1)
    (A := A) y 2 (s := lane (u 1) :: lane (u 0) :: ds) (by simpa [Nat.add_assoc] using l2) hA hD2
    (by simp only [ds, cs, List.length_cons]; omega) (by omega)
  have r3 := row_lane_spec hfork (mem := mem) (rd := rd) (msg := msg) (st := st) (ss := ss)
    (pc := pc + rowLaneLen y 0 + rowLaneLen y 1 + rowLaneLen y 2)
    (gas := gas - rowLaneCost y 0 - rowLaneCost y 1 - rowLaneCost y 2)
    (A := A) y 3 (s := lane (u 2) :: lane (u 1) :: lane (u 0) :: ds) (by simpa [Nat.add_assoc] using l3) hA hD3
    (by simp only [ds, cs, List.length_cons]; omega) (by omega)
  have r4 := row_lane_spec hfork (mem := mem) (rd := rd) (msg := msg) (st := st) (ss := ss)
    (pc := pc + rowLaneLen y 0 + rowLaneLen y 1 + rowLaneLen y 2 + rowLaneLen y 3)
    (gas := gas - rowLaneCost y 0 - rowLaneCost y 1 - rowLaneCost y 2 - rowLaneCost y 3)
    (A := A) y 4 (s := lane (u 3) :: lane (u 2) :: lane (u 1) :: lane (u 0) :: ds) (by simpa [Nat.add_assoc] using l4) hA hD4
    (by simp only [ds, cs, List.length_cons]; omega) (by omega)
  have rAll := (((r0.seq r1).seq r2).seq r3).seq r4
  rw [flatBytes_append, flatBytes_append, flatBytes_append, flatBytes_append] at c_chi
  have k0 := c_chi.left.left.left.left
  have k1 := c_chi.left.left.left.right
  have k2 := c_chi.left.left.right
  have k3 := c_chi.left.right
  have k4 := c_chi.right
  simp only [ByteArray.size_append, size_flatBytes_chiStoreCode] at k1 k2 k3 k4
  let L := rowLaneLen y 0 + rowLaneLen y 1 + rowLaneLen y 2 + rowLaneLen y 3 + rowLaneLen y 4
  let C := rowLaneCost y 0 + rowLaneCost y 1 + rowLaneCost y 2 + rowLaneCost y 3 + rowLaneCost y 4
  let wv : Fin 5 → ByteArray := fun x =>
    wordBytes (lane ((chi (lambda A)).get ⟨x.val + 5 * y.val, by omega⟩))
  have hwv : ∀ x : Fin 5, (wv x).size = 32 := fun x => size_wordBytes _
  let m1 := memoryWrite mem (800 + 32 * (0 + 5 * y.val)) (wv 0)
  let m2 := memoryWrite m1 (800 + 32 * (1 + 5 * y.val)) (wv 1)
  let m3 := memoryWrite m2 (800 + 32 * (2 + 5 * y.val)) (wv 2)
  let m4 := memoryWrite m3 (800 + 32 * (3 + 5 * y.val)) (wv 3)
  let m5 := memoryWrite m4 (800 + 32 * (4 + 5 * y.val)) (wv 4)
  have hm1 : m1.size = mem.size := size_memoryWrite (by rw [hwv 0]; omega)
  have hm2 : m2.size = mem.size := (size_memoryWrite (by rw [hwv 1, hm1]; omega)).trans hm1
  have hm3 : m3.size = mem.size := (size_memoryWrite (by rw [hwv 2, hm2]; omega)).trans hm2
  have hm4 : m4.size = mem.size := (size_memoryWrite (by rw [hwv 3, hm3]; omega)).trans hm3
  have hm5 : m5.size = mem.size := (size_memoryWrite (by rw [hwv 4, hm4]; omega)).trans hm4
  have c0 := chiStore_spec hfork (rd := rd) (msg := msg) (st := st) (ss := ss)
    (pc := pc + L) (gas := gas - C) (mem := mem) (A := A) y 0
    (tail := ds) k0 (by omega) (by simp only [ds, cs, List.length_cons]; omega) (by dsimp only [C]; omega)
  have c1 := chiStore_spec hfork (rd := rd) (msg := msg) (st := st) (ss := ss)
    (pc := pc + L + 10) (gas := gas - C - 24) (mem := m1) (A := A) y 1
    (tail := ds) k1 (by omega) (by simp only [ds, cs, List.length_cons]; omega) (by dsimp only [C]; omega)
  have k2' : Holds code (pc + L + 10 + 10) (flatBytes (chiStoreCode y 2)) := by
    rw [show pc + L + 10 + 10 = pc + L + (10 + 10) by omega]; exact k2
  have k3' : Holds code (pc + L + 10 + 10 + 10) (flatBytes (chiStoreCode y 3)) := by
    rw [show pc + L + 10 + 10 + 10 = pc + L + (10 + 10 + 10) by omega]; exact k3
  have k4' : Holds code (pc + L + 10 + 10 + 10 + 10) (flatBytes (chiStoreCode y 4)) := by
    rw [show pc + L + 10 + 10 + 10 + 10 = pc + L + (10 + 10 + 10 + 10) by omega]; exact k4
  have c2 := chiStore_spec hfork (rd := rd) (msg := msg) (st := st) (ss := ss)
    (pc := pc + L + 10 + 10) (gas := gas - C - 24 - 24) (mem := m2) (A := A) y 2
    (tail := ds) k2' (by omega)
    (by simp only [ds, cs, List.length_cons]; omega) (by dsimp only [C]; omega)
  have c3 := chiStore_spec hfork (rd := rd) (msg := msg) (st := st) (ss := ss)
    (pc := pc + L + 10 + 10 + 10) (gas := gas - C - 24 - 24 - 24) (mem := m3) (A := A) y 3
    (tail := ds) k3' (by omega)
    (by simp only [ds, cs, List.length_cons]; omega) (by dsimp only [C]; omega)
  have c4 := chiStore_spec hfork (rd := rd) (msg := msg) (st := st) (ss := ss)
    (pc := pc + L + 10 + 10 + 10 + 10) (gas := gas - C - 24 - 24 - 24 - 24) (mem := m4) (A := A) y 4
    (tail := ds) k4' (by omega)
    (by simp only [ds, cs, List.length_cons]; omega) (by dsimp only [C]; omega)
  have cAll := (((c0.seq c1).seq c2).seq c3).seq c4
  have pAll := popN_spec (fork := fork) (code := code) (mem := m5) (rd := rd) (msg := msg)
    (st := st) (ss := ss) 5 (pc + (L + 50)) (gas - C - 120)
    [lane (u 4), lane (u 3), lane (u 2), lane (u 1), lane (u 0)] ds rfl
    (by simpa [flatBytes_raw, L] using c_pop) (by dsimp only [C]; omega)
  have htotal : Hoare fork (At code msg pc ds mem gas st ss rd)
      (At code msg (pc + rowLen y) ds m5 (gas - rowCost y) st ss rd) := by
    have hpc1 : pc + rowLaneLen y 0 + rowLaneLen y 1 + rowLaneLen y 2 + rowLaneLen y 3 +
        rowLaneLen y 4 = pc + L := by dsimp only [L]; omega
    have hgc1 : gas - rowLaneCost y 0 - rowLaneCost y 1 - rowLaneCost y 2 - rowLaneCost y 3 -
        rowLaneCost y 4 = gas - C := by dsimp only [C]; omega
    rw [hpc1, hgc1] at rAll
    have h1 := rAll.seq cAll
    have hpc2 : pc + L + 10 + 10 + 10 + 10 + 10 = pc + (L + 50) := by omega
    have hgc2 : gas - C - 24 - 24 - 24 - 24 - 24 = gas - C - 120 := by omega
    rw [hpc2, hgc2] at h1
    have h2 := h1.seq pAll
    rw [show pc + (L + 50) + 5 = pc + rowLen y by dsimp only [rowLen, L]; omega,
        show gas - C - 120 - 2 * 5 = gas - rowCost y by dsimp only [rowCost, C]; omega] at h2
    exact h2
  have hA5 : StateMem m5 0 A := by
    have hA1 := stateMem_write_disjoint hA (t := 800 + 32 * (0 + 5 * y.val)) (value := wv 0)
      (by rw [hwv 0]; omega) (.inl (by omega))
    have hA2 := stateMem_write_disjoint hA1 (t := 800 + 32 * (1 + 5 * y.val)) (value := wv 1)
      (by rw [hwv 1, hm1]; omega) (.inl (by omega))
    have hA3 := stateMem_write_disjoint hA2 (t := 800 + 32 * (2 + 5 * y.val)) (value := wv 2)
      (by rw [hwv 2, hm2]; omega) (.inl (by omega))
    have hA4 := stateMem_write_disjoint hA3 (t := 800 + 32 * (3 + 5 * y.val)) (value := wv 3)
      (by rw [hwv 3, hm3]; omega) (.inl (by omega))
    exact stateMem_write_disjoint hA4 (t := 800 + 32 * (4 + 5 * y.val)) (value := wv 4)
      (by rw [hwv 4, hm4]; omega) (.inl (by omega))
  have hB5 : Bank1UpTo m5 (5 * (y.val + 1)) (chi (lambda A)) := by
    have hb1 : Bank1UpTo m1 (5 * y.val + 1) (chi (lambda A)) := by
      have h := bank1UpTo_write (k := 5 * y.val) (by omega) (by omega) hprev
      have heq : 0 + 5 * y.val = 5 * y.val := by omega
      simpa [m1, wv, heq] using h
    have hb2 : Bank1UpTo m2 (5 * y.val + 2) (chi (lambda A)) := by
      have h := bank1UpTo_write (k := 5 * y.val + 1) (by omega) (by omega) hb1
      have heq : 1 + 5 * y.val = 5 * y.val + 1 := by omega
      simpa [m2, wv, heq] using h
    have hb3 : Bank1UpTo m3 (5 * y.val + 3) (chi (lambda A)) := by
      have h := bank1UpTo_write (k := 5 * y.val + 2) (by omega) (by omega) hb2
      have heq : 2 + 5 * y.val = 5 * y.val + 2 := by omega
      simpa [m3, wv, heq] using h
    have hb4 : Bank1UpTo m4 (5 * y.val + 4) (chi (lambda A)) := by
      have h := bank1UpTo_write (k := 5 * y.val + 3) (by omega) (by omega) hb3
      have heq : 3 + 5 * y.val = 5 * y.val + 3 := by omega
      simpa [m4, wv, heq] using h
    have hb5 : Bank1UpTo m5 (5 * y.val + 5) (chi (lambda A)) := by
      have h := bank1UpTo_write (k := 5 * y.val + 4) (by omega) (by omega) hb4
      have heq : 4 + 5 * y.val = 5 * y.val + 4 := by omega
      simpa [m5, wv, heq] using h
    simpa [show 5 * y.val + 5 = 5 * (y.val + 1) by omega] using hb5
  have hframe5 : ∀ s bs, 1600 ≤ s → Holds mem s bs → Holds m5 s bs := by
    intro s bs hs hsb
    have f1 := hsb.memoryWrite_of_disjoint (value := wv 0) (s := 800 + 32 * (0 + 5 * y.val))
      (by rw [hwv 0]; omega) (.inr (by rw [hwv 0]; omega))
    have f2 := f1.memoryWrite_of_disjoint (value := wv 1) (s := 800 + 32 * (1 + 5 * y.val))
      (by rw [hwv 1, hm1]; omega) (.inr (by rw [hwv 1]; omega))
    have f3 := f2.memoryWrite_of_disjoint (value := wv 2) (s := 800 + 32 * (2 + 5 * y.val))
      (by rw [hwv 2, hm2]; omega) (.inr (by rw [hwv 2]; omega))
    have f4 := f3.memoryWrite_of_disjoint (value := wv 3) (s := 800 + 32 * (3 + 5 * y.val))
      (by rw [hwv 3, hm3]; omega) (.inr (by rw [hwv 3]; omega))
    exact f4.memoryWrite_of_disjoint (value := wv 4) (s := 800 + 32 * (4 + 5 * y.val))
      (by rw [hwv 4, hm4]; omega) (.inr (by rw [hwv 4]; omega))
  exact htotal.consequence (fun _ h => h) fun evm h => ⟨m5, ⟨hm5, hA5, hB5, hframe5⟩, h⟩

/-- All 5 rows (`many 5 row`) compute `chi (lambda A)` into bank 1 (`800..1599`)
    in exact 872 bytes and 1,597 gas, preserving `s ≥ 1600`. -/
theorem rows_all_spec {fork : Fork} (hfork : .shapella ≤ fork)
    {code mem rd : ByteArray} {msg : Message fork}
    {st : EthLib.Execution.State.TransactionState} {ss : Substate}
    {pc gas : Nat} {A : State} {rest : List U256}
    (hcode : Holds code pc (flatBytes (many 5 row)))
    (hA : StateMem mem 0 A)
    (hmem_sz : 1600 ≤ mem.size)
    (hroom : rest.length + 17 < STACK_LIMIT)
    (hgas : 1597 ≤ gas) :
    let cs := lane (A.column 4) :: lane (A.column 3) :: lane (A.column 2) ::
      lane (A.column 1) :: lane (A.column 0) :: rest
    let ds := lane (thetaD A 4) :: lane (thetaD A 3) :: lane (thetaD A 2) ::
      lane (thetaD A 1) :: lane (thetaD A 0) :: cs
    Hoare fork (At code msg pc ds mem gas st ss rd)
      (fun evm => ∃ mem',
        (mem'.size = mem.size ∧
         StateMem mem' 800 (chi (lambda A)) ∧
         (∀ s bs, 1600 ≤ s → Holds mem s bs → Holds mem' s bs)) ∧
        At code msg (pc + 872) ds mem' (gas - 1597) st ss rd evm) := by
  intro cs ds
  have hunf : many 5 row = row (0 : Fin 5).val ++ row (1 : Fin 5).val ++ row (2 : Fin 5).val ++
      row (3 : Fin 5).val ++ row (4 : Fin 5).val := by
    simp [many, List.range_succ, List.append_assoc]
  rw [hunf, flatBytes_append, flatBytes_append, flatBytes_append, flatBytes_append] at hcode
  have c0 := hcode.left.left.left.left
  have c1 := hcode.left.left.left.right
  have c2 := hcode.left.left.right
  have c3 := hcode.left.right
  have c4 := hcode.right
  simp only [ByteArray.size_append, size_flatBytes_row,
    rowLen_0, rowLen_1, rowLen_2, rowLen_3] at c1 c2 c3 c4
  refine Triple.seq (row_spec hfork (rd := rd) (msg := msg) (st := st) (ss := ss)
    (pc := pc) (gas := gas) (A := A) 0 (rest := rest) c0 hA
    (bank1UpTo_zero mem _) hmem_sz hroom (by rw [rowCost_0]; omega)) ?_
  apply Triple.exists_pre; intro m1
  apply Triple.pure_pre; rintro ⟨hsz1, hA1, hB1, hfr1⟩
  have step1 := row_spec hfork (rd := rd) (msg := msg) (st := st) (ss := ss)
    (pc := pc + 158) (gas := gas - 297) (mem := m1) (A := A) 1 (rest := rest) c1
    hA1 hB1 (by omega) hroom (by rw [rowCost_1]; omega)
  refine Triple.seq (Triple.of_imp (fun _ hm => by simpa [rowLen_0, rowCost_0] using hm)) ?_
  refine Triple.seq step1 ?_
  apply Triple.exists_pre; intro m2
  apply Triple.pure_pre; rintro ⟨hsz2, hA2, hB2, hfr2⟩
  have step2 := row_spec hfork (rd := rd) (msg := msg) (st := st) (ss := ss)
    (pc := pc + (158 + 179)) (gas := gas - 297 - 325) (mem := m2)
    (A := A) 2 (rest := rest) c2 hA2 hB2 (by omega) hroom (by rw [rowCost_2]; omega)
  refine Triple.seq (Triple.of_imp (fun _ hm => by simpa [rowLen_1, rowCost_1, Nat.add_assoc] using hm)) ?_
  refine Triple.seq step2 ?_
  apply Triple.exists_pre; intro m3
  apply Triple.pure_pre; rintro ⟨hsz3, hA3, hB3, hfr3⟩
  have step3 := row_spec hfork (rd := rd) (msg := msg) (st := st) (ss := ss)
    (pc := pc + (158 + 179 + 178)) (gas := gas - 297 - 325 - 325)
    (mem := m3) (A := A) 3 (rest := rest) c3 hA3 hB3 (by omega) hroom (by rw [rowCost_3]; omega)
  refine Triple.seq (Triple.of_imp (fun _ hm => by simpa [rowLen_2, rowCost_2, Nat.add_assoc] using hm)) ?_
  refine Triple.seq step3 ?_
  apply Triple.exists_pre; intro m4
  apply Triple.pure_pre; rintro ⟨hsz4, hA4, hB4, hfr4⟩
  have step4 := row_spec hfork (rd := rd) (msg := msg) (st := st) (ss := ss)
    (pc := pc + (158 + 179 + 178 + 178))
    (gas := gas - 297 - 325 - 325 - 325) (mem := m4) (A := A) 4 (rest := rest) c4 hA4 hB4
    (by omega) hroom (by rw [rowCost_4]; omega)
  refine Triple.seq (Triple.of_imp (fun _ hm => by simpa [rowLen_3, rowCost_3, Nat.add_assoc] using hm)) ?_
  refine step4.consequence (fun _ h => h) ?_
  rintro evm ⟨m5, ⟨hsz5, -, hB5, hfr5⟩, hat⟩
  refine ⟨m5, ⟨by omega, bank1UpTo_full (by simpa using hB5), fun s bs hs hsb =>
    hfr5 s bs hs (hfr4 s bs hs (hfr3 s bs hs (hfr2 s bs hs (hfr1 s bs hs hsb))))⟩, ?_⟩
  rw [rowLen_4, rowCost_4,
      show pc + (158 + 179 + 178 + 178) + 179 = pc + 872 by omega,
      show gas - 297 - 325 - 325 - 325 - 325 = gas - 1597 by omega] at hat
  exact hat

end EvmShakeSlhDsa.Shake256.Proofs
