import EvmShakeSlhDsa.Shake256.Proofs.EndToEnd
import EvmShakeSlhDsa.Supported
import EthLib.Execution.Proofs.Evm.Logic.CallMeter

/-!
# The `SHAKE256` contract as its callers see it

- A whole message call of the contract ends with the frame of its specification.
- The runner of the interpreter meets the callee assumption that the call rules of EthLib take.
- The code passes the check of the state gas meter of EIP-8037, so the result carries over to that
  meter, under which calls run from Glamsterdam.
-/

namespace EvmShakeSlhDsa.Shake256.Proofs

open EthLib.Base (Fork)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)
open EthLib.Cryptography.Hash.Keccak

variable {fork : Fork}

/-- The `SHAKE256` contract creates nothing and reads GAS nowhere. -/
theorem supportedCode_xofBytecode : SupportedCode xofBytecode = true := by
  rw [supportedCode_eq, xofBytecode, runtimePrefix, data_toList_ofNat_extract_append,
    permBytesAt, data_toList_append, data_toList_flatBytes, rcTableBytes, data_toList_toByteArray]
  decide +kernel

/-- The messages that the result covers: a 32-byte output length, sizes whose memory fits a word,
and gas for the exact cost. -/
abbrev XofCovers (message : Message fork) (_ : TransactionState) (_ : Substate) : Prop :=
  32 ≤ message.data.size ∧
    8192 + max (message.data.size - 32) (requested message.data) < 2 ^ 256 ∧
    xofCost (message.data.size - 32) (requested message.data) ≤ message.gas

/-- What a stopped frame of the contract holds: it returns `SHAKE256` of the payload at the
requested length, spends exactly its cost, and keeps the start state and the substate. -/
abbrev XofStops (message : Message fork) (state : TransactionState) (substate : Substate)
    (evm : Evm fork Nat) : Prop :=
  Halted false (shake256 (payload message.data) (requested message.data))
    (message.gas - xofCost (message.data.size - 32) (requested message.data))
    (startState fork message state) substate evm

/-- **A message call of the `SHAKE256` contract ends with its digest.**

From Dencun, a message to the contract, with no value, no precompile and a covered calldata and
gas, ends with a stopped frame that returns the digest and spends exactly its cost.

The message call ends with that frame, rolled back on a failure. -/
theorem xof_processMessage_answers (hf : .dencun ≤ fork) {message : Message fork}
    {state : TransactionState} {substate : Substate} (hcode : message.code = xofBytecode)
    (hc : XofCovers message state substate)
    (noValue : ¬(message.shouldTransferValue = true ∧ message.value ≠ 0))
    (noPrecompile : precompileAddress fork message = none) :
    ∃ stopped, XofStops message state substate stopped ∧
      (processMessage fork message state substate).map Subtype.val =
        .ok (rollbackOnError state stopped) :=
  processMessage_of_spec (xofBytecode_spec hf hc.1 hc.2.1 hc.2.2) noValue noPrecompile
    (at_startFrame hcode _ _)

/-- **The callee assumption of the `SHAKE256` contract.** -/
theorem xof_meets_answers (hf : .dencun ≤ fork) (bound : Nat) :
    Meets (RunsAs xofBytecode XofCovers XofStops) (processRunner fork bound) :=
  meets_of_spec (fun _ _ _ _ hc => xofBytecode_spec hf hc.1 hc.2.1 hc.2.2) bound

/-- **The callee assumption of the `SHAKE256` contract under the state gas meter.** -/
theorem xof_meets_answers_meter (hf : .dencun ≤ fork) (bound : Nat) :
    Meets (RunsAsMeter xofBytecode XofCovers XofStops)
      (processRunner (Meter := StateGasMeter) fork bound) :=
  meets_runsAsMeter (A := fun _ _ _ => True) (AH := fun _ _ _ => True)
    supportedCode_xofBytecode
    (fun _ _ _ _ hc => SpecUnder.of_spec (xofBytecode_spec hf hc.1 hc.2.1 hc.2.2))
    (fun _ _ _ _ halted => Or.inl halted.2.1)
    (fun _ _ _ _ _ _ _ _ _ => trivial) (meets_process fork) bound

end EvmShakeSlhDsa.Shake256.Proofs
