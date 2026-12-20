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
import EvmShakeSlhDsa.Checks.Bytecode
import Batteries.Tactic.OpenPrivate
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

open private EvmShakeSlhDsa.Shake256.Proofs.ShakeReloc
  from EvmShakeSlhDsa.Shake256.Proofs.Relocated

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
  EvmShakeSlhDsa.Shake256.Proofs.perm_spec
  EvmShakeSlhDsa.Shake256.Proofs.relocated_shake_subroutine_spec
  EvmShakeSlhDsa.SlhDsa.Proofs.verifyData_encode
  EvmShakeSlhDsa.SlhDsa.Proofs.wrong_length_verify_spec
  EvmShakeSlhDsa.Shake256.Proofs.HasPerm
  EvmShakeSlhDsa.Shake256.Proofs.StateMem
  EvmShakeSlhDsa.Shake256.Proofs.lane
  EvmShakeSlhDsa.Shake256.Proofs.ShakeReloc
  EvmShakeSlhDsa.Shake256.Proofs.shakeBlock
  EvmShakeSlhDsa.Shake256.Proofs.shakePrefixNumber
  EvmShakeSlhDsa.Shake256.Proofs.shakeFixedMask
  EvmShakeSlhDsa.Shake256.Proofs.shakeRelocMask
  EvmShakeSlhDsa.Shake256.Proofs.shakeDestMask
  EvmShakeSlhDsa.Shake256.Proofs.Dest
  EvmShakeSlhDsa.Shake256.Proofs.Preserved
  EvmShakeSlhDsa.Shake256.Proofs.W
  EvmShakeSlhDsa.Shake256.Proofs.absorbCost
  EvmShakeSlhDsa.Shake256.Proofs.squeezeCost
  EvmShakeSlhDsa.Shake256.Proofs.passCost
  EvmShakeSlhDsa.Shake256.Proofs.takeCost
  EvmShakeSlhDsa.Shake256.Proofs.moreCost
  EvmShakeSlhDsa.SlhDsa.Proofs.CheckAt
  EvmShakeSlhDsa.SlhDsa.Proofs.RejectAt
  EvmShakeSlhDsa.SlhDsa.Proofs.PushAt
  EvmShakeSlhDsa.SlhDsa.Proofs.JumpIfAt
  EvmShakeSlhDsa.SlhDsa.Proofs.RetAt
  EvmShakeSlhDsa.SlhDsa.Proofs.badLength
  EvmShakeSlhDsa.SlhDsa.Proofs.badGas
  EvmShakeSlhDsa.SlhDsa.Proofs.requiredBytes
  EvmShakeSlhDsa.SlhDsa.Proofs.fips128sGas_7920
  EvmShakeSlhDsa.SlhDsa.Proofs.fips128fGas_17152
  EvmShakeSlhDsa.SlhDsa.Proofs.fips192sGas_16304
  EvmShakeSlhDsa.SlhDsa.Proofs.fips192fGas_35744
  EvmShakeSlhDsa.SlhDsa.Proofs.fips256sGas_29888
  EvmShakeSlhDsa.SlhDsa.Proofs.fips256fGas_49952
  EvmShakeSlhDsa.SlhDsa.Proofs.prefixSum.eq_1
  EvmShakeSlhDsa.SlhDsa.Proofs.prefixSum.eq_2
  EvmShakeSlhDsa.SlhDsa.Proofs.frameGas.eq_1
  EvmShakeSlhDsa.SlhDsa.Proofs.frameGas.eq_2
  EvmShakeSlhDsa.SlhDsa.Proofs.startGas
  EvmShakeSlhDsa.SlhDsa.Proofs.bufferGas
  EvmShakeSlhDsa.SlhDsa.Proofs.msgHashGas
  EvmShakeSlhDsa.SlhDsa.Proofs.fixedSize
  EvmShakeSlhDsa.SlhDsa.Proofs.headerSize
  EvmShakeSlhDsa.SlhDsa.Proofs.forsGas
  EvmShakeSlhDsa.SlhDsa.Proofs.treeGas
  EvmShakeSlhDsa.SlhDsa.Proofs.compressGas
  EvmShakeSlhDsa.SlhDsa.Proofs.prepGas
  EvmShakeSlhDsa.SlhDsa.Proofs.encodeGas
  EvmShakeSlhDsa.SlhDsa.Proofs.layerHeight
  EvmShakeSlhDsa.SlhDsa.Proofs.thGas
  EvmShakeSlhDsa.SlhDsa.Proofs.frameGas
  EvmShakeSlhDsa.SlhDsa.Proofs.copyCost
  EvmShakeSlhDsa.SlhDsa.Proofs.addrGas
  EvmShakeSlhDsa.SlhDsa.Proofs.tagGas
  EvmShakeSlhDsa.SlhDsa.Proofs.keyGas
  EvmShakeSlhDsa.SlhDsa.Proofs.opGas
  EvmShakeSlhDsa.SlhDsa.Proofs.byteGas
  EvmShakeSlhDsa.SlhDsa.Proofs.finishGas
  EvmShakeSlhDsa.SlhDsa.Proofs.shrGas
  EvmShakeSlhDsa.SlhDsa.Proofs.w256
  EvmShakeSlhDsa.Asm.Piece
  EvmShakeSlhDsa.Asm.Code
  EvmShakeSlhDsa.Asm.raw
  EvmShakeSlhDsa.Asm.be
  EvmShakeSlhDsa.Asm.push
  EvmShakeSlhDsa.Asm.dup
  EvmShakeSlhDsa.Asm.add
  EvmShakeSlhDsa.Asm.shl
  EvmShakeSlhDsa.Asm.shr
  EvmShakeSlhDsa.Asm.mask
  EvmShakeSlhDsa.Asm.rd
  EvmShakeSlhDsa.Asm.wr
  EvmShakeSlhDsa.Asm.copy
  EvmShakeSlhDsa.Asm.many
  EvmShakeSlhDsa.Shake256.rol
  EvmShakeSlhDsa.Shake256.parity
  EvmShakeSlhDsa.Shake256.delta
  EvmShakeSlhDsa.Shake256.row
  EvmShakeSlhDsa.Shake256.Proofs.flatBytes
  EvmShakeSlhDsa.Shake256.Proofs.rcTableBytes
  EvmShakeSlhDsa.Shake256.Proofs.rcTableList
  EvmShakeSlhDsa.Shake256.Proofs.xofBytecode_size
  EvmShakeSlhDsa.Shake256.Proofs.xofBytecode_keccak256
  EvmShakeSlhDsa.SlhDsa.Proofs.leanSphincsCode_size
  EvmShakeSlhDsa.SlhDsa.Proofs.leanSphincsCode_keccak256
  EvmShakeSlhDsa.SlhDsa.Proofs.fips128sCode_size
  EvmShakeSlhDsa.SlhDsa.Proofs.fips128sCode_keccak256
  EvmShakeSlhDsa.SlhDsa.Proofs.fips128fCode_size
  EvmShakeSlhDsa.SlhDsa.Proofs.fips128fCode_keccak256
  EvmShakeSlhDsa.SlhDsa.Proofs.fips192sCode_size
  EvmShakeSlhDsa.SlhDsa.Proofs.fips192sCode_keccak256
  EvmShakeSlhDsa.SlhDsa.Proofs.fips192fCode_size
  EvmShakeSlhDsa.SlhDsa.Proofs.fips192fCode_keccak256
  EvmShakeSlhDsa.SlhDsa.Proofs.fips256sCode_size
  EvmShakeSlhDsa.SlhDsa.Proofs.fips256sCode_keccak256
  EvmShakeSlhDsa.SlhDsa.Proofs.fips256fCode_size
  EvmShakeSlhDsa.SlhDsa.Proofs.fips256fCode_keccak256

/-! ## The other theorems of `Checks.Bytecode`: the images of the runtimes and their lemmas -/

#assert_standard_axioms
  EvmShakeSlhDsa.eq_of_data_toList
  EvmShakeSlhDsa.laneAt_ofNat
  EvmShakeSlhDsa.keccak256_ofNat
  EvmShakeSlhDsa.Shake256.Proofs.xofBytecode_eq
  EvmShakeSlhDsa.SlhDsa.Proofs.leanSphincsCode_eq
  EvmShakeSlhDsa.SlhDsa.Proofs.fips128sCode_eq
  EvmShakeSlhDsa.SlhDsa.Proofs.fips128fCode_eq
  EvmShakeSlhDsa.SlhDsa.Proofs.fips192sCode_eq
  EvmShakeSlhDsa.SlhDsa.Proofs.fips192fCode_eq
  EvmShakeSlhDsa.SlhDsa.Proofs.fips256sCode_eq
  EvmShakeSlhDsa.SlhDsa.Proofs.fips256fCode_eq
