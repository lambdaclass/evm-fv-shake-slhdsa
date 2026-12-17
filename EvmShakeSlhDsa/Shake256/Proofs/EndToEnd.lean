import EvmShakeSlhDsa.Shake256.Proofs.Perm
import EvmShakeSlhDsa.Shake256.Proofs.Xof

/-!
# End-to-End Formal Verification of the Complete 4,562-Byte EVM `SHAKE256` Contract

Combines `Perm.lean` (`perm_spec`, 24-round Keccak-f[1600], 52,285 gas) with
`Rev64.lean`, `Absorb.lean`, `Squeeze.lean`, and `Xof.lean` to prove end-to-end correctness (with zero layout or subroutine hypotheses) of the concrete 4,562-byte EVM runtime bytecode `xofBytecode`
against `EthLib.Cryptography.Hash.Keccak.shake256` over `EthLib.Execution.Evm.runFrame`
on any Dencun+ EVM fork.
-/

namespace EvmShakeSlhDsa.Shake256.Proofs

open EthLib.Base (Fork U256 byteAtOrZero)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Cryptography.Hash.Keccak
open EvmShakeSlhDsa.Asm

/-- The concrete 4,562-byte EVM runtime bytecode of the standalone `SHAKE256` contract
    (3,188-byte wrapper + sponge prefix concatenated with the 1,374-byte relocated `perm`). -/
def xofBytecode : ByteArray :=
  runtimePrefix.extract 0 3188 ++ permBytesAt 3188

theorem size_permBody (o : Nat) :
    (flatBytes (raw [0x5b, 0x5f, 0x5b] ++ many 5 parity ++ many 5 delta ++
      many 5 row ++ raw (List.replicate 10 0x50) ++ iotaCopyCode o ++ loopStepCode o ++
      raw [0x50, 0x56])).size = 1158 := by
  have hhdr : (flatBytes (raw [0x5b, 0x5f, 0x5b])).size = 3 := rfl
  have hpop : (flatBytes (raw (List.replicate 10 (0x50 : UInt8)))).size = 10 := rfl
  have hexit : (flatBytes (raw [0x50, 0x56])).size = 2 := rfl
  simp only [flatBytes_append, ByteArray.size_append, hhdr, size_flatBytes_many5_parity,
    size_flatBytes_many5_delta, size_flatBytes_many5_row, hpop, size_iotaCopyCode,
    size_loopStepCode, hexit]

theorem size_permBytesAt (o : Nat) : (permBytesAt o).size = 1374 := by
  unfold permBytesAt
  rw [ByteArray.size_append, size_permBody, size_rcTableBytes]

theorem size_runtimePrefix : runtimePrefix.size = 3189 := by
  rw [runtimePrefix, NatCode.size_ofNat]

theorem size_xofBytecode : xofBytecode.size = 4562 := by
  rw [xofBytecode, ByteArray.size_append, ByteArray.size_extract, size_runtimePrefix,
    size_permBytesAt]
  decide

theorem byteAtOrZero_append (a b : ByteArray) (i : Nat) :
    byteAtOrZero (a ++ b) i = if i < a.size then byteAtOrZero a i else byteAtOrZero b (i - a.size) := by
  by_cases hi : i < a.size
  · have hlt : i < (a ++ b).size := by rw [ByteArray.size_append]; omega
    simp only [hi, ↓reduceIte, byteAtOrZero, hlt, ↓reduceDIte]
    exact ByteArray.getElem_append_left hi
  · simp only [hi, ↓reduceIte]
    by_cases hib : i - a.size < b.size
    · have hlt : i < (a ++ b).size := by rw [ByteArray.size_append]; omega
      simp only [byteAtOrZero, hlt, hib, ↓reduceDIte]
      exact ByteArray.getElem_append_right (Nat.le_of_not_lt hi)
    · have hge : ¬ i < (a ++ b).size := by rw [ByteArray.size_append]; omega
      simp only [byteAtOrZero, hge, hib, ↓reduceDIte]

private theorem permBytesAt_head (o : Nat) (i : Nat) (hi : i < 3) :
    byteAtOrZero (permBytesAt o) i = byteAtOrZero ([0x5b, 0x5f, 0x5b] : List UInt8).toByteArray i := by
  unfold permBytesAt
  rw [byteAtOrZero_append, size_permBody]
  simp only [show i < 1158 by omega, ↓reduceIte]
  simp only [List.append_assoc, flatBytes_append]
  rw [byteAtOrZero_append, flatBytes_raw]
  have hsz3 : ([0x5b, 0x5f, 0x5b] : List UInt8).toByteArray.size = 3 := rfl
  simp only [hsz3, hi, ↓reduceIte]

private theorem byteAtOrZero_extract_lt (a : ByteArray) (n i : Nat)
    (hn : n ≤ a.size) (hi : i < n) :
    byteAtOrZero (a.extract 0 n) i = byteAtOrZero a i := by
  have hsz : (a.extract 0 n).size = n := by rw [ByteArray.size_extract]; omega
  have hlt1 : i < (a.extract 0 n).size := by omega
  have hlt2 : i < a.size := by omega
  simp only [byteAtOrZero, hlt1, hlt2, ↓reduceDIte]
  simpa using ByteArray.getElem_extract hlt1

theorem xofBytecode_holds_prefix : Holds xofBytecode 0 runtimePrefix := by
  apply Holds.of_byteAtOrZero (by rw [size_xofBytecode, size_runtimePrefix]; omega)
  intro i hi
  rw [size_runtimePrefix] at hi
  rw [Nat.zero_add, xofBytecode, byteAtOrZero_append]
  have hsz_ext : (runtimePrefix.extract 0 3188).size = 3188 := by
    rw [ByteArray.size_extract, size_runtimePrefix]; decide
  rw [hsz_ext]
  by_cases hlt : i < 3188
  · simp only [hlt, ↓reduceIte]
    exact byteAtOrZero_extract_lt runtimePrefix 3188 i (by rw [size_runtimePrefix]; omega) hlt
  · have hi3188 : i = 3188 := by omega
    subst hi3188
    simp only [lt_irrefl, ↓reduceIte, Nat.sub_self]
    rw [permBytesAt_head 3188 0 (by decide)]
    have hr : byteAtOrZero runtimePrefix 3188 = 0x5b := by
      have h := NatCode.byteAtOrZero_ofNat prefixNumber 3189 3188
      have hv : NatCode.natByte prefixNumber 3189 3188 = 0x5b := by decide +kernel
      simpa [runtimePrefix, hv] using h
    rw [hr]
    rfl

theorem xofBytecode_holds_perm : Holds xofBytecode 3188 (permBytesAt 3188) := by
  apply Holds.of_byteAtOrZero (by rw [size_xofBytecode, size_permBytesAt])
  intro i _
  rw [xofBytecode, byteAtOrZero_append]
  have hsz_ext : (runtimePrefix.extract 0 3188).size = 3188 := by
    rw [ByteArray.size_extract, size_runtimePrefix]; decide
  rw [hsz_ext]
  have hnot : ¬ (3188 + i < 3188) := by omega
  simp only [hnot, ↓reduceIte, Nat.add_sub_cancel_left]

private theorem boundaryFrom_trans {code : ByteArray} {a b c : Nat}
    (h1 : BoundaryFrom code a b) (h2 : BoundaryFrom code b c) : BoundaryFrom code a c := by
  induction h1 with
  | here _ => exact h2
  | step lt rest ih => exact .step lt (ih h2)

theorem xofBytecode_hasPerm : HasPerm xofBytecode 3188 := by
  have hlay := xof_layout size_xofBytecode xofBytecode_holds_prefix
  have vperm : isValidJumpDest (validJumpDestinations xofBytecode) 3188 = true :=
    hlay.body.absorb.call.validEntry
  have vround : isValidJumpDest (validJumpDestinations xofBytecode) 3190 = true := by
    obtain ⟨bd, _⟩ := isValidJumpDest_iff_boundaryFrom.mp vperm
    have hbyte : ∀ j < 3, byteAtOrZero xofBytecode (3188 + j) =
        byteAtOrZero ([0x5b, 0x5f, 0x5b] : List UInt8).toByteArray j := by
      intro j hj
      have e := xofBytecode_holds_perm.byteAtOrZero_eq (i := j) (by rw [size_permBytesAt]; omega)
      exact e.trans (permBytesAt_head 3188 j hj)
    have b0 : byteAtOrZero xofBytecode 3188 = 0x5b := (hbyte 0 (by decide)).trans (by decide)
    have b1 : byteAtOrZero xofBytecode 3189 = 0x5f := (hbyte 1 (by decide)).trans (by decide)
    have b2 : byteAtOrZero xofBytecode 3190 = 0x5b := (hbyte 2 (by decide)).trans (by decide)
    have hstep : BoundaryFrom xofBytecode 3188 3190 := by
      refine .step (by rw [size_xofBytecode]; omega) ?_
      rw [show nextOpcode xofBytecode 3188 = 3189 by rw [nextOpcode_eq, b0]; decide]
      refine .step (by rw [size_xofBytecode]; omega) ?_
      rw [show nextOpcode xofBytecode 3189 = 3190 by rw [nextOpcode_eq, b1]; decide]
      exact .here (by rw [size_xofBytecode]; omega)
    exact isValidJumpDest_iff_boundaryFrom.mpr ⟨boundaryFrom_trans bd hstep, b2⟩
  exact ⟨by decide, xofBytecode_holds_perm, vperm, vround⟩

theorem xofBytecode_permAt {fork : Fork} (hf : .dencun ≤ fork)
    {msg : Message fork} {st : EthLib.Execution.State.TransactionState}
    {ss : Substate} {rd : ByteArray} :
    PermAt xofBytecode 3188 msg st ss rd := by
  intro m g A ret xs vret hA space room fuel
  have hp := perm_spec hf (code := xofBytecode) (mem := m) (rd := rd) (msg := msg)
    (st := st) (ss := ss) (o := 3188) (gas := g) (A := A) (ret := ret) (rest := xs)
    xofBytecode_hasPerm vret hA space room fuel
  refine hp.consequence (fun _ h => h) ?_
  intro e ⟨m', ⟨hsz, hS, hfr⟩, hat⟩
  exact ⟨m', hat, hsz, hS, hfr⟩

/-- End-to-end `Spec` theorem for the concrete 4,562-byte EVM `SHAKE256` contract (zero layout hypotheses):
    for every Dencun+ fork, every calldata `outLen (32B BE) || msg`, and sufficient gas,
    the contract halts cleanly returning `EthLib.Cryptography.Hash.Keccak.shake256 msg outLen`
    and consumes exact gas `xofCost (msg.data.size - 32) (requested msg.data)`. -/
theorem xofBytecode_spec {fork : Fork} (hf : .dencun ≤ fork)
    {msg : Message fork} {st : EthLib.Execution.State.TransactionState}
    {ss : Substate} {rd : ByteArray} {gas : Nat}
    (hs : 32 ≤ msg.data.size)
    (hu : 8192 + max (msg.data.size - 32) (requested msg.data) < 2 ^ 256)
    (hg : xofCost (msg.data.size - 32) (requested msg.data) ≤ gas) :
    Spec fork (At xofBytecode msg 0 [] .empty gas st ss rd)
      (Halted false (shake256 (payload msg.data) (requested msg.data))
        (gas - xofCost (msg.data.size - 32) (requested msg.data)) st ss) :=
  xof_runtime_spec hf size_xofBytecode xofBytecode_holds_prefix
    (xofBytecode_permAt hf) hs hu hg

/-- Concrete `runFrame` execution theorem for the 4,562-byte EVM `SHAKE256` contract. -/
theorem xofBytecode_runFrame {fork : Fork} (hf : .dencun ≤ fork)
    {msg : Message fork} {st : EthLib.Execution.State.TransactionState}
    {ss : Substate} {rd : ByteArray} {gas : Nat}
    (hs : 32 ≤ msg.data.size)
    (hu : 8192 + max (msg.data.size - 32) (requested msg.data) < 2 ^ 256)
    (hg : xofCost (msg.data.size - 32) (requested msg.data) ≤ gas)
    {bound : Nat} {runChild : MessageRunner fork Nat bound} {e : Evm fork Nat}
    (start : At xofBytecode msg 0 [] .empty gas st ss rd e) (within : e.gas ≤ bound) :
    ∃ z, runFrame (step fork) (step_decreases fork) bound runChild e within = .ok z ∧
      z.running = false ∧ z.error = none ∧
      z.output = shake256 (payload msg.data) (requested msg.data) ∧
      z.gas = gas - xofCost (msg.data.size - 32) (requested msg.data) ∧
      z.state = st ∧ z.substate = ss :=
  xof_runFrame hf (xof_layout size_xofBytecode xofBytecode_holds_prefix)
    (xofBytecode_permAt hf) hs hu hg start within

/-- Concrete `RunsOk` theorem (zero faults) for the 4,562-byte EVM `SHAKE256` contract. -/
theorem xofBytecode_runsOk {fork : Fork} (hf : .dencun ≤ fork)
    {msg : Message fork} {st : EthLib.Execution.State.TransactionState}
    {ss : Substate} {rd : ByteArray} {gas : Nat}
    (hs : 32 ≤ msg.data.size)
    (hu : 8192 + max (msg.data.size - 32) (requested msg.data) < 2 ^ 256)
    (hg : xofCost (msg.data.size - 32) (requested msg.data) ≤ gas)
    {bound : Nat} {runChild : MessageRunner fork Nat bound} {e : Evm fork Nat}
    (start : At xofBytecode msg 0 [] .empty gas st ss rd e) (within : e.gas ≤ bound) :
    RunsOk bound runChild e within :=
  xof_runsOk hf (xof_layout size_xofBytecode xofBytecode_holds_prefix)
    (xofBytecode_permAt hf) hs hu hg start within

/-- Calldata shorter than 32 bytes reverts cleanly with empty return data in exactly 26 gas. -/
theorem xofBytecode_short_reverts {fork : Fork} (hf : .dencun ≤ fork)
    {msg : Message fork} {st : EthLib.Execution.State.TransactionState}
    {ss : Substate} {rd : ByteArray} {gas : Nat}
    (hs : msg.data.size < 32) (hg : 26 ≤ gas) :
    Spec fork (At xofBytecode msg 0 [] .empty gas st ss rd)
      (Halted true .empty (gas - 26) st ss) :=
  xof_runtime_revert hf size_xofBytecode xofBytecode_holds_prefix hs hg

end EvmShakeSlhDsa.Shake256.Proofs
