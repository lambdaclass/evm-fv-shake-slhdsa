import EvmShakeSlhDsa.SlhDsa.Proofs.FipsEndToEnd
import EvmShakeSlhDsa.Supported
import EthLib.Execution.Proofs.Evm.Logic.CallMeter
import EthLib.Execution.Proofs.State.Frame

/-!
# The verifiers as their callers see them

- A whole message call of a verifier code ends with the answer of its frame.
- The runner of the interpreter meets the callee assumption that the call rules of EthLib take.
- Each verifier code passes the check of the state gas meter of EIP-8037, so the result carries
  over to that meter, under which calls run from Glamsterdam.
- The answer keeps the state and the substate and bounds the gas spent. It also reads as the word
  answer that a caller of a system contract expects.
-/

namespace EvmShakeSlhDsa.SlhDsa.Proofs

open EthLib.Base (Fork U256)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)
open EthLib.Cryptography.SlhDsa
open EvmShakeSlhDsa.Shake256.Proofs

variable {fork : Fork}

/-! ## The word answer that a caller reads -/

/-- The answer that a caller reads from a stopped frame: the state reads as `state`, a word
returns its 32 bytes with no error, and no word reverts with no output.

It has the body of `EthLib.Execution.Blocks.SystemContract.Answer`, which sits in a module of
block proofs that this library does not import. -/
def WordAnswer (state : TransactionState) (result : Option U256) (evm : Evm fork Nat) : Prop :=
  TransactionState.ReadsAs evm.state state ∧
    match result with
    | some word => evm.error = none ∧ evm.output = wordBytes word
    | none => evm.error = some .revert ∧ evm.output = .empty

/-- An answer within a bound is the word answer of the verdict. -/
theorem AnswerWithin.wordAnswer {v : Profile} {msg : Message fork} {bound gas : Nat}
    {st : TransactionState} {ss : Substate} {e : Evm fork Nat}
    (h : AnswerWithin v msg bound gas st ss e) :
    WordAnswer st (some (if verifyData v msg.data.toList then 1 else 0)) e := by
  obtain ⟨-, -, -, -, error, output, -, state, -⟩ := h
  exact ⟨state ▸ TransactionState.ReadsAs.refl _, error, output⟩

/-- The answer of a verifier is the word answer of its verdict. -/
theorem Answer.wordAnswer {v : Profile} {msg : Message fork} {gas : Nat}
    {st : TransactionState} {ss : Substate} {e : Evm fork Nat} (h : Answer v msg gas st ss e) :
    WordAnswer st (some (if verifyData v msg.data.toList then 1 else 0)) e :=
  AnswerWithin.wordAnswer (bound := verifierGas (plan v) (messageSize (plan v) msg.data.size)) h

/-! ## The check of the state gas meter -/

/-- The `leanSPHINCS` verifier creates nothing and reads GAS nowhere. -/
theorem supportedCode_leanSphincsCode : SupportedCode leanSphincsCode = true := by
  rw [supportedCode_eq, leanSphincsCode, data_toList_ofNat]
  decide +kernel

theorem supportedCode_fips128sCode : SupportedCode fips128sCode = true := by
  rw [supportedCode_eq, fips128sCode, fipsBytecode, data_toList_ofNat_extract_append,
    permBytesAt, data_toList_append, data_toList_flatBytes, rcTableBytes, data_toList_toByteArray]
  decide +kernel

theorem supportedCode_fips128fCode : SupportedCode fips128fCode = true := by
  rw [supportedCode_eq, fips128fCode, fipsBytecode, data_toList_ofNat_extract_append,
    permBytesAt, data_toList_append, data_toList_flatBytes, rcTableBytes, data_toList_toByteArray]
  decide +kernel

theorem supportedCode_fips192sCode : SupportedCode fips192sCode = true := by
  rw [supportedCode_eq, fips192sCode, fipsBytecode, data_toList_ofNat_extract_append,
    permBytesAt, data_toList_append, data_toList_flatBytes, rcTableBytes, data_toList_toByteArray]
  decide +kernel

theorem supportedCode_fips192fCode : SupportedCode fips192fCode = true := by
  rw [supportedCode_eq, fips192fCode, fipsBytecode, data_toList_ofNat_extract_append,
    permBytesAt, data_toList_append, data_toList_flatBytes, rcTableBytes, data_toList_toByteArray]
  decide +kernel

theorem supportedCode_fips256sCode : SupportedCode fips256sCode = true := by
  rw [supportedCode_eq, fips256sCode, fipsBytecode, data_toList_ofNat_extract_append,
    permBytesAt, data_toList_append, data_toList_flatBytes, rcTableBytes, data_toList_toByteArray]
  decide +kernel

theorem supportedCode_fips256fCode : SupportedCode fips256fCode = true := by
  rw [supportedCode_eq, fips256fCode, fipsBytecode, data_toList_ofNat_extract_append,
    permBytesAt, data_toList_append, data_toList_flatBytes, rcTableBytes, data_toList_toByteArray]
  decide +kernel

/-- Every verified verifier code passes the check of the state gas meter. -/
theorem supportedCode_verifiedBytecode (v : Profile) : SupportedCode (verifiedBytecode v) = true := by
  cases v with
  | leanSphincs => exact supportedCode_leanSphincsCode
  | fips par hp =>
    have hmem : par ∈ standard := hp
    simp only [standard, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact supportedCode_fips128sCode
    · exact supportedCode_fips128fCode
    · exact supportedCode_fips192sCode
    · exact supportedCode_fips192fCode
    · exact supportedCode_fips256sCode
    · exact supportedCode_fips256fCode

/-! ## Message calls of every profile -/

/-- The messages that the result covers for a profile: calldata that fits and gas for the bound. -/
abbrev Covers (v : Profile) (message : Message fork) (_ : TransactionState) (_ : Substate) :
    Prop :=
  InputFits (plan v) message.data.size ∧
    verifierGas (plan v) (messageSize (plan v) message.data.size) ≤ message.gas

/-- What a stopped frame of a verifier holds: its answer, from the state that the message starts. -/
abbrev Stops (v : Profile) (message : Message fork) (state : TransactionState)
    (substate : Substate) (evm : Evm fork Nat) : Prop :=
  Answer v message message.gas (startState fork message state) substate evm

/-- **A message call of a verifier ends with its answer.**

From Dencun, a message to the code of a profile, with no value, no precompile, calldata that fits
and gas for the bound, ends with a stopped frame. That frame answers the verdict on the calldata,
keeps the start state and the substate, and spends at most the bound.

The message call ends with that frame, rolled back on a failure. -/
theorem processMessage_answers (v : Profile) (hf : .dencun ≤ fork) {message : Message fork}
    {state : TransactionState} {substate : Substate} (hcode : message.code = verifiedBytecode v)
    (fit : InputFits (plan v) message.data.size)
    (hg : verifierGas (plan v) (messageSize (plan v) message.data.size) ≤ message.gas)
    (noValue : ¬(message.shouldTransferValue = true ∧ message.value ≠ 0))
    (noPrecompile : precompileAddress fork message = none) :
    ∃ stopped, Answer v message message.gas (startState fork message state) substate stopped ∧
      (processMessage fork message state substate).map Subtype.val =
        .ok (rollbackOnError state stopped) :=
  processMessage_of_spec (all_profiles_verify_spec v hf fit hg) noValue noPrecompile
    (at_startFrame hcode _ _)

/-- **The callee assumption of a verifier.**

The runner of the interpreter meets the assumption that a call of the code of a profile ends
with a stopped frame of its answer, for each bound on the gas of messages. -/
theorem meets_answers (v : Profile) (hf : .dencun ≤ fork) (bound : Nat) :
    Meets (RunsAs (verifiedBytecode v) (Covers v) (Stops v)) (processRunner fork bound) :=
  meets_of_spec (fun _ _ _ _ hc => all_profiles_verify_spec v hf hc.1 hc.2) bound

/-- **The callee assumption of a verifier under the state gas meter.**

The runner of the state gas meter of EIP-8037 meets the same assumption, seen under one counter. -/
theorem meets_answers_meter (v : Profile) (hf : .dencun ≤ fork) (bound : Nat) :
    Meets (RunsAsMeter (verifiedBytecode v) (Covers v) (Stops v))
      (processRunner (Meter := StateGasMeter) fork bound) :=
  meets_runsAsMeter (A := fun _ _ _ => True) (AH := fun _ _ _ => True)
    (supportedCode_verifiedBytecode v)
    (fun _ _ _ _ hc => SpecUnder.of_spec (all_profiles_verify_spec v hf hc.1 hc.2))
    (fun _ _ _ _ ⟨_, _, _, halted⟩ => Or.inl halted.2.1)
    (fun _ _ _ _ _ _ _ _ _ => trivial) (meets_process fork) bound

/-! ## Message calls of `leanSPHINCS` -/

/-- The messages that the `leanSPHINCS` result covers: any calldata that fits a word, and at least
`leanSphincsMaxGas` gas. -/
abbrev LeanCovers (message : Message fork) (_ : TransactionState) (_ : Substate) : Prop :=
  message.data.size < 2 ^ 256 ∧ leanSphincsMaxGas ≤ message.gas

/-- What a stopped frame of the `leanSPHINCS` verifier holds: its answer within
`leanSphincsMaxGas`, from the state that the message starts. -/
abbrev LeanStops (message : Message fork) (state : TransactionState) (substate : Substate)
    (evm : Evm fork Nat) : Prop :=
  AnswerWithin .leanSphincs message leanSphincsMaxGas message.gas (startState fork message state)
    substate evm

/-- **A message call of the `leanSPHINCS` verifier ends with its answer within 284,641 gas.** -/
theorem leanSphincs_processMessage_answers (hf : .dencun ≤ fork) {message : Message fork}
    {state : TransactionState} {substate : Substate} (hcode : message.code = leanSphincsCode)
    (fit : message.data.size < 2 ^ 256) (hg : leanSphincsMaxGas ≤ message.gas)
    (noValue : ¬(message.shouldTransferValue = true ∧ message.value ≠ 0))
    (noPrecompile : precompileAddress fork message = none) :
    ∃ stopped, AnswerWithin .leanSphincs message leanSphincsMaxGas message.gas
        (startState fork message state) substate stopped ∧
      (processMessage fork message state substate).map Subtype.val =
        .ok (rollbackOnError state stopped) :=
  processMessage_of_spec (leanSphincs_verify_spec_max hf fit hg) noValue noPrecompile
    (at_startFrame hcode _ _)

/-- **The callee assumption of the `leanSPHINCS` verifier.** -/
theorem leanSphincs_meets_answers (hf : .dencun ≤ fork) (bound : Nat) :
    Meets (RunsAs leanSphincsCode LeanCovers LeanStops) (processRunner fork bound) :=
  meets_of_spec (fun _ _ _ _ hc => leanSphincs_verify_spec_max hf hc.1 hc.2) bound

/-- **The callee assumption of the `leanSPHINCS` verifier under the state gas meter.** -/
theorem leanSphincs_meets_answers_meter (hf : .dencun ≤ fork) (bound : Nat) :
    Meets (RunsAsMeter leanSphincsCode LeanCovers LeanStops)
      (processRunner (Meter := StateGasMeter) fork bound) :=
  meets_runsAsMeter (A := fun _ _ _ => True) (AH := fun _ _ _ => True)
    supportedCode_leanSphincsCode
    (fun _ _ _ _ hc => SpecUnder.of_spec (leanSphincs_verify_spec_max hf hc.1 hc.2))
    (fun _ _ _ _ ⟨_, _, _, halted⟩ => Or.inl halted.2.1)
    (fun _ _ _ _ _ _ _ _ _ => trivial) (meets_process fork) bound

end EvmShakeSlhDsa.SlhDsa.Proofs
