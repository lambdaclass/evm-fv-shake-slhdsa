import EvmShakeSlhDsa.Asm
import EvmShakeSlhDsa.Shake256.Code
import EvmShakeSlhDsa.SlhDsa.Code
import EvmShakeSlhDsa.Shake256.Proofs.EndToEnd
import EvmShakeSlhDsa.Shake256.Proofs.Relocated
import EvmShakeSlhDsa.Shake256.Proofs.Calls
import EvmShakeSlhDsa.SlhDsa.Proofs.FipsEndToEnd
import EvmShakeSlhDsa.SlhDsa.Proofs.Start
import EvmShakeSlhDsa.SlhDsa.Proofs.Calls
import EvmShakeSlhDsa.SlhDsa.Proofs.Constructor
import Lean.Util.CollectAxioms
import Lean.Elab.Command

/-!
# The axioms of the main results

- The build fails if a pinned theorem or definition rests on anything but Lean's three standard
  axioms: `propext`, `Classical.choice` and `Quot.sound`.
- So `sorryAx`, `Lean.ofReduceBool` from `native_decide`, and any new `axiom` fail it, as does a
  name that no longer exists.
-/

namespace EvmShakeSlhDsa.Checks

open Lean Elab Command

/-- Fails unless each named constant exists and rests only on the three standard axioms. -/
elab "#assert_standard_axioms " ids:ident* : command => do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  if ids.isEmpty then
    throwError "#assert_standard_axioms needs at least one constant"
  for id in ids do
    let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    let axioms ← liftCoreM <| collectAxioms name
    for ax in axioms do
      unless allowed.contains ax do
        throwErrorAt id "{name} depends on the axiom {ax}"

end EvmShakeSlhDsa.Checks

/-! ## Every theorem and definition that `Checks.Statements` pins -/

#assert_standard_axioms
  EvmShakeSlhDsa.SlhDsa.Proofs.leanSphincs_verify_spec
  EvmShakeSlhDsa.SlhDsa.Proofs.leanSphincs_verify_runFrame
  EvmShakeSlhDsa.SlhDsa.Proofs.leanSphincs_verify_runsOk
  EvmShakeSlhDsa.SlhDsa.Proofs.leanSphincs_wrong_length_spec
  EvmShakeSlhDsa.SlhDsa.Proofs.fips128s_verify_spec
  EvmShakeSlhDsa.SlhDsa.Proofs.fips128s_verify_runFrame
  EvmShakeSlhDsa.SlhDsa.Proofs.fips128s_verify_runsOk
  EvmShakeSlhDsa.SlhDsa.Proofs.fips128f_verify_spec
  EvmShakeSlhDsa.SlhDsa.Proofs.fips128f_verify_runFrame
  EvmShakeSlhDsa.SlhDsa.Proofs.fips128f_verify_runsOk
  EvmShakeSlhDsa.SlhDsa.Proofs.fips192s_verify_spec
  EvmShakeSlhDsa.SlhDsa.Proofs.fips192s_verify_runFrame
  EvmShakeSlhDsa.SlhDsa.Proofs.fips192s_verify_runsOk
  EvmShakeSlhDsa.SlhDsa.Proofs.fips192f_verify_spec
  EvmShakeSlhDsa.SlhDsa.Proofs.fips192f_verify_runFrame
  EvmShakeSlhDsa.SlhDsa.Proofs.fips192f_verify_runsOk
  EvmShakeSlhDsa.SlhDsa.Proofs.fips256s_verify_spec
  EvmShakeSlhDsa.SlhDsa.Proofs.fips256s_verify_runFrame
  EvmShakeSlhDsa.SlhDsa.Proofs.fips256s_verify_runsOk
  EvmShakeSlhDsa.SlhDsa.Proofs.fips256f_verify_spec
  EvmShakeSlhDsa.SlhDsa.Proofs.fips256f_verify_runFrame
  EvmShakeSlhDsa.SlhDsa.Proofs.fips256f_verify_runsOk
  EvmShakeSlhDsa.SlhDsa.Proofs.all_profiles_verify_spec
  EvmShakeSlhDsa.SlhDsa.Proofs.all_profiles_verify_runFrame
  EvmShakeSlhDsa.SlhDsa.Proofs.all_profiles_verify_runsOk
  EvmShakeSlhDsa.SlhDsa.Proofs.leanSphincs_required
  EvmShakeSlhDsa.SlhDsa.Proofs.leanSphincsGas_required
  EvmShakeSlhDsa.SlhDsa.Proofs.leanSphincs_verify_spec_max
  EvmShakeSlhDsa.Shake256.Proofs.xofBytecode_spec
  EvmShakeSlhDsa.Shake256.Proofs.xofBytecode_runFrame
  EvmShakeSlhDsa.Shake256.Proofs.xofBytecode_runsOk
  EvmShakeSlhDsa.Shake256.Proofs.xofBytecode_short_reverts
  EvmShakeSlhDsa.SlhDsa.Proofs.processMessage_answers
  EvmShakeSlhDsa.SlhDsa.Proofs.meets_answers
  EvmShakeSlhDsa.SlhDsa.Proofs.leanSphincs_processMessage_answers
  EvmShakeSlhDsa.SlhDsa.Proofs.leanSphincs_meets_answers
  EvmShakeSlhDsa.Shake256.Proofs.xof_processMessage_answers
  EvmShakeSlhDsa.Shake256.Proofs.xof_meets_answers
  EvmShakeSlhDsa.SlhDsa.Proofs.AnswerWithin.wordAnswer
  EvmShakeSlhDsa.SlhDsa.Proofs.Answer.wordAnswer
  EvmShakeSlhDsa.supportedCode_eq
  EvmShakeSlhDsa.SlhDsa.Proofs.supportedCode_verifiedBytecode
  EvmShakeSlhDsa.SlhDsa.Proofs.supportedCode_leanSphincsCode
  EvmShakeSlhDsa.SlhDsa.Proofs.supportedCode_fips128sCode
  EvmShakeSlhDsa.SlhDsa.Proofs.supportedCode_fips128fCode
  EvmShakeSlhDsa.SlhDsa.Proofs.supportedCode_fips192sCode
  EvmShakeSlhDsa.SlhDsa.Proofs.supportedCode_fips192fCode
  EvmShakeSlhDsa.SlhDsa.Proofs.supportedCode_fips256sCode
  EvmShakeSlhDsa.SlhDsa.Proofs.supportedCode_fips256fCode
  EvmShakeSlhDsa.Shake256.Proofs.supportedCode_xofBytecode
  EvmShakeSlhDsa.SlhDsa.Proofs.meets_answers_meter
  EvmShakeSlhDsa.SlhDsa.Proofs.leanSphincs_meets_answers_meter
  EvmShakeSlhDsa.Shake256.Proofs.xof_meets_answers_meter
  EvmShakeSlhDsa.initCode_returns
  EvmShakeSlhDsa.initCodeGas_eq
  EvmShakeSlhDsa.leanSphincs_initCode_returns
  EvmShakeSlhDsa.fips128s_initCode_returns
  EvmShakeSlhDsa.fips128f_initCode_returns
  EvmShakeSlhDsa.fips192s_initCode_returns
  EvmShakeSlhDsa.fips192f_initCode_returns
  EvmShakeSlhDsa.fips256s_initCode_returns
  EvmShakeSlhDsa.fips256f_initCode_returns
  EvmShakeSlhDsa.xof_initCode_returns
  EvmShakeSlhDsa.SlhDsa.Proofs.verifyData
  EvmShakeSlhDsa.SlhDsa.Proofs.InputFits
  EvmShakeSlhDsa.SlhDsa.Proofs.messageSize
  EvmShakeSlhDsa.SlhDsa.Proofs.Answer
  EvmShakeSlhDsa.SlhDsa.Proofs.AnswerWithin
  EvmShakeSlhDsa.SlhDsa.Proofs.WordAnswer
  EvmShakeSlhDsa.SlhDsa.Proofs.Covers
  EvmShakeSlhDsa.SlhDsa.Proofs.Stops
  EvmShakeSlhDsa.SlhDsa.Proofs.LeanCovers
  EvmShakeSlhDsa.SlhDsa.Proofs.LeanStops
  EvmShakeSlhDsa.Shake256.Proofs.XofCovers
  EvmShakeSlhDsa.Shake256.Proofs.XofStops
  EvmShakeSlhDsa.Shake256.Proofs.payload
  EvmShakeSlhDsa.Shake256.Proofs.requested
  EvmShakeSlhDsa.SlhDsa.Proofs.leanSphincsCode
  EvmShakeSlhDsa.SlhDsa.Proofs.fipsBytecode
  EvmShakeSlhDsa.SlhDsa.Proofs.fips128sCode
  EvmShakeSlhDsa.SlhDsa.Proofs.fips128fCode
  EvmShakeSlhDsa.SlhDsa.Proofs.fips192sCode
  EvmShakeSlhDsa.SlhDsa.Proofs.fips192fCode
  EvmShakeSlhDsa.SlhDsa.Proofs.fips256sCode
  EvmShakeSlhDsa.SlhDsa.Proofs.fips256fCode
  EvmShakeSlhDsa.SlhDsa.Proofs.profile128s
  EvmShakeSlhDsa.SlhDsa.Proofs.profile128f
  EvmShakeSlhDsa.SlhDsa.Proofs.profile192s
  EvmShakeSlhDsa.SlhDsa.Proofs.profile192f
  EvmShakeSlhDsa.SlhDsa.Proofs.profile256s
  EvmShakeSlhDsa.SlhDsa.Proofs.profile256f
  EvmShakeSlhDsa.SlhDsa.Proofs.verifiedBytecode
  EvmShakeSlhDsa.Shake256.Proofs.xofBytecode
  EvmShakeSlhDsa.ctorBytes
  EvmShakeSlhDsa.initCode
  EvmShakeSlhDsa.SlhDsa.Proofs.leanSphincsMaxGas
  EvmShakeSlhDsa.SlhDsa.Proofs.leanSphincsGas
  EvmShakeSlhDsa.SlhDsa.Proofs.fips128sGas
  EvmShakeSlhDsa.SlhDsa.Proofs.fips128fGas
  EvmShakeSlhDsa.SlhDsa.Proofs.fips192sGas
  EvmShakeSlhDsa.SlhDsa.Proofs.fips192fGas
  EvmShakeSlhDsa.SlhDsa.Proofs.fips256sGas
  EvmShakeSlhDsa.SlhDsa.Proofs.fips256fGas
  EvmShakeSlhDsa.SlhDsa.Proofs.verifierGas
  EvmShakeSlhDsa.SlhDsa.Proofs.shakeFee
  EvmShakeSlhDsa.SlhDsa.Proofs.htGas
  EvmShakeSlhDsa.SlhDsa.Proofs.layerGas
  EvmShakeSlhDsa.SlhDsa.Proofs.wotsGas
  EvmShakeSlhDsa.SlhDsa.Proofs.wotsLoopGas
  EvmShakeSlhDsa.SlhDsa.Proofs.stepBound
  EvmShakeSlhDsa.SlhDsa.Proofs.wotsItemGas
  EvmShakeSlhDsa.SlhDsa.Proofs.chainSteps
  EvmShakeSlhDsa.SlhDsa.Proofs.prefixSum
  EvmShakeSlhDsa.SlhDsa.Proofs.chainGas
  EvmShakeSlhDsa.SlhDsa.Proofs.climbGas
  EvmShakeSlhDsa.Shake256.Proofs.xofCost
  EvmShakeSlhDsa.initCodeGas
  EvmShakeSlhDsa.SlhDsa.Proofs.leanSphincsNumber
  EvmShakeSlhDsa.SlhDsa.Proofs.fips128sPrefixNumber
  EvmShakeSlhDsa.SlhDsa.Proofs.fips128fPrefixNumber
  EvmShakeSlhDsa.SlhDsa.Proofs.fips192sPrefixNumber
  EvmShakeSlhDsa.SlhDsa.Proofs.fips192fPrefixNumber
  EvmShakeSlhDsa.SlhDsa.Proofs.fips256sPrefixNumber
  EvmShakeSlhDsa.SlhDsa.Proofs.fips256fPrefixNumber
  EvmShakeSlhDsa.SlhDsa.Proofs.fips128sShakeOff
  EvmShakeSlhDsa.SlhDsa.Proofs.fips128fShakeOff
  EvmShakeSlhDsa.SlhDsa.Proofs.fips192sShakeOff
  EvmShakeSlhDsa.SlhDsa.Proofs.fips192fShakeOff
  EvmShakeSlhDsa.SlhDsa.Proofs.fips256sShakeOff
  EvmShakeSlhDsa.SlhDsa.Proofs.fips256fShakeOff
  EvmShakeSlhDsa.Shake256.Proofs.prefixNumber
  EvmShakeSlhDsa.Shake256.Proofs.runtimePrefix
  EvmShakeSlhDsa.Shake256.Proofs.permBytesAt
  EvmShakeSlhDsa.Shake256.Proofs.iotaCopyCode
  EvmShakeSlhDsa.Shake256.Proofs.loopStepCode
