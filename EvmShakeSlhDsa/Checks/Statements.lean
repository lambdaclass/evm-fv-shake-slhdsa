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

/-!
# The statements that the proofs are about

- A check, not an assumption: this file adds no axiom and no declaration.
- It fails to build if a theorem or a definition of its statement is not the one written here.
-/

-- `ShakeReloc` is private to its module; opening it lets this file print its definition.
open private EvmShakeSlhDsa.Shake256.Proofs.ShakeReloc
  from EvmShakeSlhDsa.Shake256.Proofs.Relocated

/-! ## The end-to-end theorems of the verifiers -/

/--
info: @EvmShakeSlhDsa.SlhDsa.Proofs.leanSphincs_verify_spec : ∀ {fork : EthLib.Base.Fork}
  {msg : EthLib.Execution.Evm.Message fork} {st : EthLib.Execution.State.TransactionState}
  {ss : EthLib.Execution.Evm.Substate} {rd : ByteArray} {gas : ℕ},
  EthLib.Base.Fork.dencun ≤ fork →
    msg.data.size < 2 ^ 256 →
      EvmShakeSlhDsa.SlhDsa.Proofs.leanSphincsGas msg.data.size ≤ gas →
        EthLib.Execution.Evm.Logic.Spec fork
          (EthLib.Execution.Evm.Logic.At EvmShakeSlhDsa.SlhDsa.Proofs.leanSphincsCode msg 0 [] ByteArray.empty gas st ss
            rd)
          fun e => EvmShakeSlhDsa.SlhDsa.Proofs.Answer EthLib.Cryptography.SlhDsa.Profile.leanSphincs msg gas st ss e
-/
#guard_msgs (whitespace := lax) in
#check @EvmShakeSlhDsa.SlhDsa.Proofs.leanSphincs_verify_spec

/--
info: @EvmShakeSlhDsa.SlhDsa.Proofs.leanSphincs_verify_runFrame : ∀ {fork : EthLib.Base.Fork}
  {msg : EthLib.Execution.Evm.Message fork} {st : EthLib.Execution.State.TransactionState}
  {ss : EthLib.Execution.Evm.Substate} {rd : ByteArray} {gas bound : ℕ}
  {runChild : EthLib.Execution.Evm.MessageRunner fork ℕ bound} {evm : EthLib.Execution.Evm.Evm fork ℕ},
  EthLib.Base.Fork.dencun ≤ fork →
    msg.data.size < 2 ^ 256 →
      EvmShakeSlhDsa.SlhDsa.Proofs.leanSphincsGas msg.data.size ≤ gas →
        EthLib.Execution.Evm.Logic.At EvmShakeSlhDsa.SlhDsa.Proofs.leanSphincsCode msg 0 [] ByteArray.empty gas st ss rd
            evm →
          ∀ (within : EthLib.Execution.Evm.GasMeter.gasHeld evm.gas ≤ bound),
            ∃ stopped,
              EthLib.Execution.Evm.runFrame (EthLib.Execution.Evm.step fork) ⋯ bound runChild evm within =
                  Except.ok stopped ∧
                ∃ g ≤ gas,
                  gas - g ≤ EvmShakeSlhDsa.SlhDsa.Proofs.leanSphincsGas msg.data.size ∧
                    EthLib.Execution.Evm.Logic.Halted false
                      (EthLib.Execution.Evm.wordBytes
                        (if
                            EvmShakeSlhDsa.SlhDsa.Proofs.verifyData EthLib.Cryptography.SlhDsa.Profile.leanSphincs
                                msg.data.toList =
                              true then
                          1
                        else 0))
                      g st ss stopped
-/
#guard_msgs (whitespace := lax) in
#check @EvmShakeSlhDsa.SlhDsa.Proofs.leanSphincs_verify_runFrame

/--
info: @EvmShakeSlhDsa.SlhDsa.Proofs.leanSphincs_verify_runsOk : ∀ {fork : EthLib.Base.Fork}
  {msg : EthLib.Execution.Evm.Message fork} {st : EthLib.Execution.State.TransactionState}
  {ss : EthLib.Execution.Evm.Substate} {rd : ByteArray} {gas bound : ℕ}
  {runChild : EthLib.Execution.Evm.MessageRunner fork ℕ bound} {evm : EthLib.Execution.Evm.Evm fork ℕ},
  EthLib.Base.Fork.dencun ≤ fork →
    msg.data.size < 2 ^ 256 →
      EvmShakeSlhDsa.SlhDsa.Proofs.leanSphincsGas msg.data.size ≤ gas →
        EthLib.Execution.Evm.Logic.At EvmShakeSlhDsa.SlhDsa.Proofs.leanSphincsCode msg 0 [] ByteArray.empty gas st ss rd
            evm →
          ∀ (within : EthLib.Execution.Evm.GasMeter.gasHeld evm.gas ≤ bound),
            EthLib.Execution.Evm.Logic.RunsOk bound runChild evm within
-/
#guard_msgs (whitespace := lax) in
#check @EvmShakeSlhDsa.SlhDsa.Proofs.leanSphincs_verify_runsOk

/--
info: @EvmShakeSlhDsa.SlhDsa.Proofs.leanSphincs_wrong_length_spec : ∀ {fork : EthLib.Base.Fork}
  {msg : EthLib.Execution.Evm.Message fork} {st : EthLib.Execution.State.TransactionState}
  {ss : EthLib.Execution.Evm.Substate} {rd : ByteArray} {gas : ℕ},
  EthLib.Base.Fork.dencun ≤ fork →
    msg.data.size < 2 ^ 256 →
      msg.data.size ≠ 6852 →
        40 ≤ gas →
          EthLib.Execution.Evm.Logic.Spec fork
            (EthLib.Execution.Evm.Logic.At EvmShakeSlhDsa.SlhDsa.Proofs.leanSphincsCode msg 0 [] ByteArray.empty gas st
              ss rd)
            (EthLib.Execution.Evm.Logic.Halted false (EthLib.Execution.Evm.wordBytes 0) (gas - 40) st ss)
-/
#guard_msgs (whitespace := lax) in
#check @EvmShakeSlhDsa.SlhDsa.Proofs.leanSphincs_wrong_length_spec

/--
info: @EvmShakeSlhDsa.SlhDsa.Proofs.fips128s_verify_spec : ∀ {fork : EthLib.Base.Fork}
  {msg : EthLib.Execution.Evm.Message fork} {st : EthLib.Execution.State.TransactionState}
  {ss : EthLib.Execution.Evm.Substate} {rd : ByteArray} {gas : ℕ},
  EthLib.Base.Fork.dencun ≤ fork →
    EvmShakeSlhDsa.SlhDsa.Proofs.InputFits (EthLib.Cryptography.SlhDsa.plan EvmShakeSlhDsa.SlhDsa.Proofs.profile128s)
        msg.data.size →
      EvmShakeSlhDsa.SlhDsa.Proofs.fips128sGas msg.data.size ≤ gas →
        EthLib.Execution.Evm.Logic.Spec fork
          (EthLib.Execution.Evm.Logic.At EvmShakeSlhDsa.SlhDsa.Proofs.fips128sCode msg 0 [] ByteArray.empty gas st ss
            rd)
          fun e => EvmShakeSlhDsa.SlhDsa.Proofs.Answer EvmShakeSlhDsa.SlhDsa.Proofs.profile128s msg gas st ss e
-/
#guard_msgs (whitespace := lax) in
#check @EvmShakeSlhDsa.SlhDsa.Proofs.fips128s_verify_spec

/--
info: @EvmShakeSlhDsa.SlhDsa.Proofs.fips128s_verify_runFrame : ∀ {fork : EthLib.Base.Fork}
  {msg : EthLib.Execution.Evm.Message fork} {st : EthLib.Execution.State.TransactionState}
  {ss : EthLib.Execution.Evm.Substate} {rd : ByteArray} {gas bound : ℕ}
  {runChild : EthLib.Execution.Evm.MessageRunner fork ℕ bound} {evm : EthLib.Execution.Evm.Evm fork ℕ},
  EthLib.Base.Fork.dencun ≤ fork →
    EvmShakeSlhDsa.SlhDsa.Proofs.InputFits (EthLib.Cryptography.SlhDsa.plan EvmShakeSlhDsa.SlhDsa.Proofs.profile128s)
        msg.data.size →
      EvmShakeSlhDsa.SlhDsa.Proofs.fips128sGas msg.data.size ≤ gas →
        EthLib.Execution.Evm.Logic.At EvmShakeSlhDsa.SlhDsa.Proofs.fips128sCode msg 0 [] ByteArray.empty gas st ss rd
            evm →
          ∀ (within : EthLib.Execution.Evm.GasMeter.gasHeld evm.gas ≤ bound),
            ∃ stopped,
              EthLib.Execution.Evm.runFrame (EthLib.Execution.Evm.step fork) ⋯ bound runChild evm within =
                  Except.ok stopped ∧
                EvmShakeSlhDsa.SlhDsa.Proofs.Answer EvmShakeSlhDsa.SlhDsa.Proofs.profile128s msg gas st ss stopped
-/
#guard_msgs (whitespace := lax) in
#check @EvmShakeSlhDsa.SlhDsa.Proofs.fips128s_verify_runFrame

/--
info: @EvmShakeSlhDsa.SlhDsa.Proofs.fips128s_verify_runsOk : ∀ {fork : EthLib.Base.Fork}
  {msg : EthLib.Execution.Evm.Message fork} {st : EthLib.Execution.State.TransactionState}
  {ss : EthLib.Execution.Evm.Substate} {rd : ByteArray} {gas bound : ℕ}
  {runChild : EthLib.Execution.Evm.MessageRunner fork ℕ bound} {evm : EthLib.Execution.Evm.Evm fork ℕ},
  EthLib.Base.Fork.dencun ≤ fork →
    EvmShakeSlhDsa.SlhDsa.Proofs.InputFits (EthLib.Cryptography.SlhDsa.plan EvmShakeSlhDsa.SlhDsa.Proofs.profile128s)
        msg.data.size →
      EvmShakeSlhDsa.SlhDsa.Proofs.fips128sGas msg.data.size ≤ gas →
        EthLib.Execution.Evm.Logic.At EvmShakeSlhDsa.SlhDsa.Proofs.fips128sCode msg 0 [] ByteArray.empty gas st ss rd
            evm →
          ∀ (within : EthLib.Execution.Evm.GasMeter.gasHeld evm.gas ≤ bound),
            EthLib.Execution.Evm.Logic.RunsOk bound runChild evm within
-/
#guard_msgs (whitespace := lax) in
#check @EvmShakeSlhDsa.SlhDsa.Proofs.fips128s_verify_runsOk

/--
info: @EvmShakeSlhDsa.SlhDsa.Proofs.fips128f_verify_spec : ∀ {fork : EthLib.Base.Fork}
  {msg : EthLib.Execution.Evm.Message fork} {st : EthLib.Execution.State.TransactionState}
  {ss : EthLib.Execution.Evm.Substate} {rd : ByteArray} {gas : ℕ},
  EthLib.Base.Fork.dencun ≤ fork →
    EvmShakeSlhDsa.SlhDsa.Proofs.InputFits (EthLib.Cryptography.SlhDsa.plan EvmShakeSlhDsa.SlhDsa.Proofs.profile128f)
        msg.data.size →
      EvmShakeSlhDsa.SlhDsa.Proofs.fips128fGas msg.data.size ≤ gas →
        EthLib.Execution.Evm.Logic.Spec fork
          (EthLib.Execution.Evm.Logic.At EvmShakeSlhDsa.SlhDsa.Proofs.fips128fCode msg 0 [] ByteArray.empty gas st ss
            rd)
          fun e => EvmShakeSlhDsa.SlhDsa.Proofs.Answer EvmShakeSlhDsa.SlhDsa.Proofs.profile128f msg gas st ss e
-/
#guard_msgs (whitespace := lax) in
#check @EvmShakeSlhDsa.SlhDsa.Proofs.fips128f_verify_spec

/--
info: @EvmShakeSlhDsa.SlhDsa.Proofs.fips128f_verify_runFrame : ∀ {fork : EthLib.Base.Fork}
  {msg : EthLib.Execution.Evm.Message fork} {st : EthLib.Execution.State.TransactionState}
  {ss : EthLib.Execution.Evm.Substate} {rd : ByteArray} {gas bound : ℕ}
  {runChild : EthLib.Execution.Evm.MessageRunner fork ℕ bound} {evm : EthLib.Execution.Evm.Evm fork ℕ},
  EthLib.Base.Fork.dencun ≤ fork →
    EvmShakeSlhDsa.SlhDsa.Proofs.InputFits (EthLib.Cryptography.SlhDsa.plan EvmShakeSlhDsa.SlhDsa.Proofs.profile128f)
        msg.data.size →
      EvmShakeSlhDsa.SlhDsa.Proofs.fips128fGas msg.data.size ≤ gas →
        EthLib.Execution.Evm.Logic.At EvmShakeSlhDsa.SlhDsa.Proofs.fips128fCode msg 0 [] ByteArray.empty gas st ss rd
            evm →
          ∀ (within : EthLib.Execution.Evm.GasMeter.gasHeld evm.gas ≤ bound),
            ∃ stopped,
              EthLib.Execution.Evm.runFrame (EthLib.Execution.Evm.step fork) ⋯ bound runChild evm within =
                  Except.ok stopped ∧
                EvmShakeSlhDsa.SlhDsa.Proofs.Answer EvmShakeSlhDsa.SlhDsa.Proofs.profile128f msg gas st ss stopped
-/
#guard_msgs (whitespace := lax) in
#check @EvmShakeSlhDsa.SlhDsa.Proofs.fips128f_verify_runFrame

/--
info: @EvmShakeSlhDsa.SlhDsa.Proofs.fips128f_verify_runsOk : ∀ {fork : EthLib.Base.Fork}
  {msg : EthLib.Execution.Evm.Message fork} {st : EthLib.Execution.State.TransactionState}
  {ss : EthLib.Execution.Evm.Substate} {rd : ByteArray} {gas bound : ℕ}
  {runChild : EthLib.Execution.Evm.MessageRunner fork ℕ bound} {evm : EthLib.Execution.Evm.Evm fork ℕ},
  EthLib.Base.Fork.dencun ≤ fork →
    EvmShakeSlhDsa.SlhDsa.Proofs.InputFits (EthLib.Cryptography.SlhDsa.plan EvmShakeSlhDsa.SlhDsa.Proofs.profile128f)
        msg.data.size →
      EvmShakeSlhDsa.SlhDsa.Proofs.fips128fGas msg.data.size ≤ gas →
        EthLib.Execution.Evm.Logic.At EvmShakeSlhDsa.SlhDsa.Proofs.fips128fCode msg 0 [] ByteArray.empty gas st ss rd
            evm →
          ∀ (within : EthLib.Execution.Evm.GasMeter.gasHeld evm.gas ≤ bound),
            EthLib.Execution.Evm.Logic.RunsOk bound runChild evm within
-/
#guard_msgs (whitespace := lax) in
#check @EvmShakeSlhDsa.SlhDsa.Proofs.fips128f_verify_runsOk

/--
info: @EvmShakeSlhDsa.SlhDsa.Proofs.fips192s_verify_spec : ∀ {fork : EthLib.Base.Fork}
  {msg : EthLib.Execution.Evm.Message fork} {st : EthLib.Execution.State.TransactionState}
  {ss : EthLib.Execution.Evm.Substate} {rd : ByteArray} {gas : ℕ},
  EthLib.Base.Fork.dencun ≤ fork →
    EvmShakeSlhDsa.SlhDsa.Proofs.InputFits (EthLib.Cryptography.SlhDsa.plan EvmShakeSlhDsa.SlhDsa.Proofs.profile192s)
        msg.data.size →
      EvmShakeSlhDsa.SlhDsa.Proofs.fips192sGas msg.data.size ≤ gas →
        EthLib.Execution.Evm.Logic.Spec fork
          (EthLib.Execution.Evm.Logic.At EvmShakeSlhDsa.SlhDsa.Proofs.fips192sCode msg 0 [] ByteArray.empty gas st ss
            rd)
          fun e => EvmShakeSlhDsa.SlhDsa.Proofs.Answer EvmShakeSlhDsa.SlhDsa.Proofs.profile192s msg gas st ss e
-/
#guard_msgs (whitespace := lax) in
#check @EvmShakeSlhDsa.SlhDsa.Proofs.fips192s_verify_spec

/--
info: @EvmShakeSlhDsa.SlhDsa.Proofs.fips192s_verify_runFrame : ∀ {fork : EthLib.Base.Fork}
  {msg : EthLib.Execution.Evm.Message fork} {st : EthLib.Execution.State.TransactionState}
  {ss : EthLib.Execution.Evm.Substate} {rd : ByteArray} {gas bound : ℕ}
  {runChild : EthLib.Execution.Evm.MessageRunner fork ℕ bound} {evm : EthLib.Execution.Evm.Evm fork ℕ},
  EthLib.Base.Fork.dencun ≤ fork →
    EvmShakeSlhDsa.SlhDsa.Proofs.InputFits (EthLib.Cryptography.SlhDsa.plan EvmShakeSlhDsa.SlhDsa.Proofs.profile192s)
        msg.data.size →
      EvmShakeSlhDsa.SlhDsa.Proofs.fips192sGas msg.data.size ≤ gas →
        EthLib.Execution.Evm.Logic.At EvmShakeSlhDsa.SlhDsa.Proofs.fips192sCode msg 0 [] ByteArray.empty gas st ss rd
            evm →
          ∀ (within : EthLib.Execution.Evm.GasMeter.gasHeld evm.gas ≤ bound),
            ∃ stopped,
              EthLib.Execution.Evm.runFrame (EthLib.Execution.Evm.step fork) ⋯ bound runChild evm within =
                  Except.ok stopped ∧
                EvmShakeSlhDsa.SlhDsa.Proofs.Answer EvmShakeSlhDsa.SlhDsa.Proofs.profile192s msg gas st ss stopped
-/
#guard_msgs (whitespace := lax) in
#check @EvmShakeSlhDsa.SlhDsa.Proofs.fips192s_verify_runFrame

/--
info: @EvmShakeSlhDsa.SlhDsa.Proofs.fips192s_verify_runsOk : ∀ {fork : EthLib.Base.Fork}
  {msg : EthLib.Execution.Evm.Message fork} {st : EthLib.Execution.State.TransactionState}
  {ss : EthLib.Execution.Evm.Substate} {rd : ByteArray} {gas bound : ℕ}
  {runChild : EthLib.Execution.Evm.MessageRunner fork ℕ bound} {evm : EthLib.Execution.Evm.Evm fork ℕ},
  EthLib.Base.Fork.dencun ≤ fork →
    EvmShakeSlhDsa.SlhDsa.Proofs.InputFits (EthLib.Cryptography.SlhDsa.plan EvmShakeSlhDsa.SlhDsa.Proofs.profile192s)
        msg.data.size →
      EvmShakeSlhDsa.SlhDsa.Proofs.fips192sGas msg.data.size ≤ gas →
        EthLib.Execution.Evm.Logic.At EvmShakeSlhDsa.SlhDsa.Proofs.fips192sCode msg 0 [] ByteArray.empty gas st ss rd
            evm →
          ∀ (within : EthLib.Execution.Evm.GasMeter.gasHeld evm.gas ≤ bound),
            EthLib.Execution.Evm.Logic.RunsOk bound runChild evm within
-/
#guard_msgs (whitespace := lax) in
#check @EvmShakeSlhDsa.SlhDsa.Proofs.fips192s_verify_runsOk

/--
info: @EvmShakeSlhDsa.SlhDsa.Proofs.fips192f_verify_spec : ∀ {fork : EthLib.Base.Fork}
  {msg : EthLib.Execution.Evm.Message fork} {st : EthLib.Execution.State.TransactionState}
  {ss : EthLib.Execution.Evm.Substate} {rd : ByteArray} {gas : ℕ},
  EthLib.Base.Fork.dencun ≤ fork →
    EvmShakeSlhDsa.SlhDsa.Proofs.InputFits (EthLib.Cryptography.SlhDsa.plan EvmShakeSlhDsa.SlhDsa.Proofs.profile192f)
        msg.data.size →
      EvmShakeSlhDsa.SlhDsa.Proofs.fips192fGas msg.data.size ≤ gas →
        EthLib.Execution.Evm.Logic.Spec fork
          (EthLib.Execution.Evm.Logic.At EvmShakeSlhDsa.SlhDsa.Proofs.fips192fCode msg 0 [] ByteArray.empty gas st ss
            rd)
          fun e => EvmShakeSlhDsa.SlhDsa.Proofs.Answer EvmShakeSlhDsa.SlhDsa.Proofs.profile192f msg gas st ss e
-/
#guard_msgs (whitespace := lax) in
#check @EvmShakeSlhDsa.SlhDsa.Proofs.fips192f_verify_spec

/--
info: @EvmShakeSlhDsa.SlhDsa.Proofs.fips192f_verify_runFrame : ∀ {fork : EthLib.Base.Fork}
  {msg : EthLib.Execution.Evm.Message fork} {st : EthLib.Execution.State.TransactionState}
  {ss : EthLib.Execution.Evm.Substate} {rd : ByteArray} {gas bound : ℕ}
  {runChild : EthLib.Execution.Evm.MessageRunner fork ℕ bound} {evm : EthLib.Execution.Evm.Evm fork ℕ},
  EthLib.Base.Fork.dencun ≤ fork →
    EvmShakeSlhDsa.SlhDsa.Proofs.InputFits (EthLib.Cryptography.SlhDsa.plan EvmShakeSlhDsa.SlhDsa.Proofs.profile192f)
        msg.data.size →
      EvmShakeSlhDsa.SlhDsa.Proofs.fips192fGas msg.data.size ≤ gas →
        EthLib.Execution.Evm.Logic.At EvmShakeSlhDsa.SlhDsa.Proofs.fips192fCode msg 0 [] ByteArray.empty gas st ss rd
            evm →
          ∀ (within : EthLib.Execution.Evm.GasMeter.gasHeld evm.gas ≤ bound),
            ∃ stopped,
              EthLib.Execution.Evm.runFrame (EthLib.Execution.Evm.step fork) ⋯ bound runChild evm within =
                  Except.ok stopped ∧
                EvmShakeSlhDsa.SlhDsa.Proofs.Answer EvmShakeSlhDsa.SlhDsa.Proofs.profile192f msg gas st ss stopped
-/
#guard_msgs (whitespace := lax) in
#check @EvmShakeSlhDsa.SlhDsa.Proofs.fips192f_verify_runFrame

/--
info: @EvmShakeSlhDsa.SlhDsa.Proofs.fips192f_verify_runsOk : ∀ {fork : EthLib.Base.Fork}
  {msg : EthLib.Execution.Evm.Message fork} {st : EthLib.Execution.State.TransactionState}
  {ss : EthLib.Execution.Evm.Substate} {rd : ByteArray} {gas bound : ℕ}
  {runChild : EthLib.Execution.Evm.MessageRunner fork ℕ bound} {evm : EthLib.Execution.Evm.Evm fork ℕ},
  EthLib.Base.Fork.dencun ≤ fork →
    EvmShakeSlhDsa.SlhDsa.Proofs.InputFits (EthLib.Cryptography.SlhDsa.plan EvmShakeSlhDsa.SlhDsa.Proofs.profile192f)
        msg.data.size →
      EvmShakeSlhDsa.SlhDsa.Proofs.fips192fGas msg.data.size ≤ gas →
        EthLib.Execution.Evm.Logic.At EvmShakeSlhDsa.SlhDsa.Proofs.fips192fCode msg 0 [] ByteArray.empty gas st ss rd
            evm →
          ∀ (within : EthLib.Execution.Evm.GasMeter.gasHeld evm.gas ≤ bound),
            EthLib.Execution.Evm.Logic.RunsOk bound runChild evm within
-/
#guard_msgs (whitespace := lax) in
#check @EvmShakeSlhDsa.SlhDsa.Proofs.fips192f_verify_runsOk

/--
info: @EvmShakeSlhDsa.SlhDsa.Proofs.fips256s_verify_spec : ∀ {fork : EthLib.Base.Fork}
  {msg : EthLib.Execution.Evm.Message fork} {st : EthLib.Execution.State.TransactionState}
  {ss : EthLib.Execution.Evm.Substate} {rd : ByteArray} {gas : ℕ},
  EthLib.Base.Fork.dencun ≤ fork →
    EvmShakeSlhDsa.SlhDsa.Proofs.InputFits (EthLib.Cryptography.SlhDsa.plan EvmShakeSlhDsa.SlhDsa.Proofs.profile256s)
        msg.data.size →
      EvmShakeSlhDsa.SlhDsa.Proofs.fips256sGas msg.data.size ≤ gas →
        EthLib.Execution.Evm.Logic.Spec fork
          (EthLib.Execution.Evm.Logic.At EvmShakeSlhDsa.SlhDsa.Proofs.fips256sCode msg 0 [] ByteArray.empty gas st ss
            rd)
          fun e => EvmShakeSlhDsa.SlhDsa.Proofs.Answer EvmShakeSlhDsa.SlhDsa.Proofs.profile256s msg gas st ss e
-/
#guard_msgs (whitespace := lax) in
#check @EvmShakeSlhDsa.SlhDsa.Proofs.fips256s_verify_spec

/--
info: @EvmShakeSlhDsa.SlhDsa.Proofs.fips256s_verify_runFrame : ∀ {fork : EthLib.Base.Fork}
  {msg : EthLib.Execution.Evm.Message fork} {st : EthLib.Execution.State.TransactionState}
  {ss : EthLib.Execution.Evm.Substate} {rd : ByteArray} {gas bound : ℕ}
  {runChild : EthLib.Execution.Evm.MessageRunner fork ℕ bound} {evm : EthLib.Execution.Evm.Evm fork ℕ},
  EthLib.Base.Fork.dencun ≤ fork →
    EvmShakeSlhDsa.SlhDsa.Proofs.InputFits (EthLib.Cryptography.SlhDsa.plan EvmShakeSlhDsa.SlhDsa.Proofs.profile256s)
        msg.data.size →
      EvmShakeSlhDsa.SlhDsa.Proofs.fips256sGas msg.data.size ≤ gas →
        EthLib.Execution.Evm.Logic.At EvmShakeSlhDsa.SlhDsa.Proofs.fips256sCode msg 0 [] ByteArray.empty gas st ss rd
            evm →
          ∀ (within : EthLib.Execution.Evm.GasMeter.gasHeld evm.gas ≤ bound),
            ∃ stopped,
              EthLib.Execution.Evm.runFrame (EthLib.Execution.Evm.step fork) ⋯ bound runChild evm within =
                  Except.ok stopped ∧
                EvmShakeSlhDsa.SlhDsa.Proofs.Answer EvmShakeSlhDsa.SlhDsa.Proofs.profile256s msg gas st ss stopped
-/
#guard_msgs (whitespace := lax) in
#check @EvmShakeSlhDsa.SlhDsa.Proofs.fips256s_verify_runFrame

/--
info: @EvmShakeSlhDsa.SlhDsa.Proofs.fips256s_verify_runsOk : ∀ {fork : EthLib.Base.Fork}
  {msg : EthLib.Execution.Evm.Message fork} {st : EthLib.Execution.State.TransactionState}
  {ss : EthLib.Execution.Evm.Substate} {rd : ByteArray} {gas bound : ℕ}
  {runChild : EthLib.Execution.Evm.MessageRunner fork ℕ bound} {evm : EthLib.Execution.Evm.Evm fork ℕ},
  EthLib.Base.Fork.dencun ≤ fork →
    EvmShakeSlhDsa.SlhDsa.Proofs.InputFits (EthLib.Cryptography.SlhDsa.plan EvmShakeSlhDsa.SlhDsa.Proofs.profile256s)
        msg.data.size →
      EvmShakeSlhDsa.SlhDsa.Proofs.fips256sGas msg.data.size ≤ gas →
        EthLib.Execution.Evm.Logic.At EvmShakeSlhDsa.SlhDsa.Proofs.fips256sCode msg 0 [] ByteArray.empty gas st ss rd
            evm →
          ∀ (within : EthLib.Execution.Evm.GasMeter.gasHeld evm.gas ≤ bound),
            EthLib.Execution.Evm.Logic.RunsOk bound runChild evm within
-/
#guard_msgs (whitespace := lax) in
#check @EvmShakeSlhDsa.SlhDsa.Proofs.fips256s_verify_runsOk

/--
info: @EvmShakeSlhDsa.SlhDsa.Proofs.fips256f_verify_spec : ∀ {fork : EthLib.Base.Fork}
  {msg : EthLib.Execution.Evm.Message fork} {st : EthLib.Execution.State.TransactionState}
  {ss : EthLib.Execution.Evm.Substate} {rd : ByteArray} {gas : ℕ},
  EthLib.Base.Fork.dencun ≤ fork →
    EvmShakeSlhDsa.SlhDsa.Proofs.InputFits (EthLib.Cryptography.SlhDsa.plan EvmShakeSlhDsa.SlhDsa.Proofs.profile256f)
        msg.data.size →
      EvmShakeSlhDsa.SlhDsa.Proofs.fips256fGas msg.data.size ≤ gas →
        EthLib.Execution.Evm.Logic.Spec fork
          (EthLib.Execution.Evm.Logic.At EvmShakeSlhDsa.SlhDsa.Proofs.fips256fCode msg 0 [] ByteArray.empty gas st ss
            rd)
          fun e => EvmShakeSlhDsa.SlhDsa.Proofs.Answer EvmShakeSlhDsa.SlhDsa.Proofs.profile256f msg gas st ss e
-/
#guard_msgs (whitespace := lax) in
#check @EvmShakeSlhDsa.SlhDsa.Proofs.fips256f_verify_spec

/--
info: @EvmShakeSlhDsa.SlhDsa.Proofs.fips256f_verify_runFrame : ∀ {fork : EthLib.Base.Fork}
  {msg : EthLib.Execution.Evm.Message fork} {st : EthLib.Execution.State.TransactionState}
  {ss : EthLib.Execution.Evm.Substate} {rd : ByteArray} {gas bound : ℕ}
  {runChild : EthLib.Execution.Evm.MessageRunner fork ℕ bound} {evm : EthLib.Execution.Evm.Evm fork ℕ},
  EthLib.Base.Fork.dencun ≤ fork →
    EvmShakeSlhDsa.SlhDsa.Proofs.InputFits (EthLib.Cryptography.SlhDsa.plan EvmShakeSlhDsa.SlhDsa.Proofs.profile256f)
        msg.data.size →
      EvmShakeSlhDsa.SlhDsa.Proofs.fips256fGas msg.data.size ≤ gas →
        EthLib.Execution.Evm.Logic.At EvmShakeSlhDsa.SlhDsa.Proofs.fips256fCode msg 0 [] ByteArray.empty gas st ss rd
            evm →
          ∀ (within : EthLib.Execution.Evm.GasMeter.gasHeld evm.gas ≤ bound),
            ∃ stopped,
              EthLib.Execution.Evm.runFrame (EthLib.Execution.Evm.step fork) ⋯ bound runChild evm within =
                  Except.ok stopped ∧
                EvmShakeSlhDsa.SlhDsa.Proofs.Answer EvmShakeSlhDsa.SlhDsa.Proofs.profile256f msg gas st ss stopped
-/
#guard_msgs (whitespace := lax) in
#check @EvmShakeSlhDsa.SlhDsa.Proofs.fips256f_verify_runFrame

/--
info: @EvmShakeSlhDsa.SlhDsa.Proofs.fips256f_verify_runsOk : ∀ {fork : EthLib.Base.Fork}
  {msg : EthLib.Execution.Evm.Message fork} {st : EthLib.Execution.State.TransactionState}
  {ss : EthLib.Execution.Evm.Substate} {rd : ByteArray} {gas bound : ℕ}
  {runChild : EthLib.Execution.Evm.MessageRunner fork ℕ bound} {evm : EthLib.Execution.Evm.Evm fork ℕ},
  EthLib.Base.Fork.dencun ≤ fork →
    EvmShakeSlhDsa.SlhDsa.Proofs.InputFits (EthLib.Cryptography.SlhDsa.plan EvmShakeSlhDsa.SlhDsa.Proofs.profile256f)
        msg.data.size →
      EvmShakeSlhDsa.SlhDsa.Proofs.fips256fGas msg.data.size ≤ gas →
        EthLib.Execution.Evm.Logic.At EvmShakeSlhDsa.SlhDsa.Proofs.fips256fCode msg 0 [] ByteArray.empty gas st ss rd
            evm →
          ∀ (within : EthLib.Execution.Evm.GasMeter.gasHeld evm.gas ≤ bound),
            EthLib.Execution.Evm.Logic.RunsOk bound runChild evm within
-/
#guard_msgs (whitespace := lax) in
#check @EvmShakeSlhDsa.SlhDsa.Proofs.fips256f_verify_runsOk

/--
info: @EvmShakeSlhDsa.SlhDsa.Proofs.all_profiles_verify_spec : ∀ {fork : EthLib.Base.Fork}
  {msg : EthLib.Execution.Evm.Message fork} {st : EthLib.Execution.State.TransactionState}
  {ss : EthLib.Execution.Evm.Substate} {rd : ByteArray} {gas : ℕ} (v : EthLib.Cryptography.SlhDsa.Profile),
  EthLib.Base.Fork.dencun ≤ fork →
    EvmShakeSlhDsa.SlhDsa.Proofs.InputFits (EthLib.Cryptography.SlhDsa.plan v) msg.data.size →
      EvmShakeSlhDsa.SlhDsa.Proofs.verifierGas (EthLib.Cryptography.SlhDsa.plan v)
            (EvmShakeSlhDsa.SlhDsa.Proofs.messageSize (EthLib.Cryptography.SlhDsa.plan v) msg.data.size) ≤
          gas →
        EthLib.Execution.Evm.Logic.Spec fork
          (EthLib.Execution.Evm.Logic.At (EvmShakeSlhDsa.SlhDsa.Proofs.verifiedBytecode v) msg 0 [] ByteArray.empty gas
            st ss rd)
          fun e => EvmShakeSlhDsa.SlhDsa.Proofs.Answer v msg gas st ss e
-/
#guard_msgs (whitespace := lax) in
#check @EvmShakeSlhDsa.SlhDsa.Proofs.all_profiles_verify_spec

/--
info: @EvmShakeSlhDsa.SlhDsa.Proofs.all_profiles_verify_runFrame : ∀ {fork : EthLib.Base.Fork}
  {msg : EthLib.Execution.Evm.Message fork} {st : EthLib.Execution.State.TransactionState}
  {ss : EthLib.Execution.Evm.Substate} {rd : ByteArray} {gas bound : ℕ}
  {runChild : EthLib.Execution.Evm.MessageRunner fork ℕ bound} {evm : EthLib.Execution.Evm.Evm fork ℕ}
  (v : EthLib.Cryptography.SlhDsa.Profile),
  EthLib.Base.Fork.dencun ≤ fork →
    EvmShakeSlhDsa.SlhDsa.Proofs.InputFits (EthLib.Cryptography.SlhDsa.plan v) msg.data.size →
      EvmShakeSlhDsa.SlhDsa.Proofs.verifierGas (EthLib.Cryptography.SlhDsa.plan v)
            (EvmShakeSlhDsa.SlhDsa.Proofs.messageSize (EthLib.Cryptography.SlhDsa.plan v) msg.data.size) ≤
          gas →
        EthLib.Execution.Evm.Logic.At (EvmShakeSlhDsa.SlhDsa.Proofs.verifiedBytecode v) msg 0 [] ByteArray.empty gas st
            ss rd evm →
          ∀ (within : EthLib.Execution.Evm.GasMeter.gasHeld evm.gas ≤ bound),
            ∃ stopped,
              EthLib.Execution.Evm.runFrame (EthLib.Execution.Evm.step fork) ⋯ bound runChild evm within =
                  Except.ok stopped ∧
                EvmShakeSlhDsa.SlhDsa.Proofs.Answer v msg gas st ss stopped
-/
#guard_msgs (whitespace := lax) in
#check @EvmShakeSlhDsa.SlhDsa.Proofs.all_profiles_verify_runFrame

/--
info: @EvmShakeSlhDsa.SlhDsa.Proofs.all_profiles_verify_runsOk : ∀ {fork : EthLib.Base.Fork}
  {msg : EthLib.Execution.Evm.Message fork} {st : EthLib.Execution.State.TransactionState}
  {ss : EthLib.Execution.Evm.Substate} {rd : ByteArray} {gas bound : ℕ}
  {runChild : EthLib.Execution.Evm.MessageRunner fork ℕ bound} {evm : EthLib.Execution.Evm.Evm fork ℕ}
  (v : EthLib.Cryptography.SlhDsa.Profile),
  EthLib.Base.Fork.dencun ≤ fork →
    EvmShakeSlhDsa.SlhDsa.Proofs.InputFits (EthLib.Cryptography.SlhDsa.plan v) msg.data.size →
      EvmShakeSlhDsa.SlhDsa.Proofs.verifierGas (EthLib.Cryptography.SlhDsa.plan v)
            (EvmShakeSlhDsa.SlhDsa.Proofs.messageSize (EthLib.Cryptography.SlhDsa.plan v) msg.data.size) ≤
          gas →
        EthLib.Execution.Evm.Logic.At (EvmShakeSlhDsa.SlhDsa.Proofs.verifiedBytecode v) msg 0 [] ByteArray.empty gas st
            ss rd evm →
          ∀ (within : EthLib.Execution.Evm.GasMeter.gasHeld evm.gas ≤ bound),
            EthLib.Execution.Evm.Logic.RunsOk bound runChild evm within
-/
#guard_msgs (whitespace := lax) in
#check @EvmShakeSlhDsa.SlhDsa.Proofs.all_profiles_verify_runsOk

/-! ## The gas bounds -/

/--
info: EvmShakeSlhDsa.SlhDsa.Proofs.leanSphincs_required : EvmShakeSlhDsa.SlhDsa.Proofs.requiredBytes
    (EthLib.Cryptography.SlhDsa.plan EthLib.Cryptography.SlhDsa.Profile.leanSphincs) =
  6852
-/
#guard_msgs (whitespace := lax) in
#check @EvmShakeSlhDsa.SlhDsa.Proofs.leanSphincs_required

/--
info: EvmShakeSlhDsa.SlhDsa.Proofs.leanSphincsGas_required : EvmShakeSlhDsa.SlhDsa.Proofs.leanSphincsGas 6852 =
  EvmShakeSlhDsa.SlhDsa.Proofs.leanSphincsMaxGas
-/
#guard_msgs (whitespace := lax) in
#check @EvmShakeSlhDsa.SlhDsa.Proofs.leanSphincsGas_required

/--
info: @EvmShakeSlhDsa.SlhDsa.Proofs.leanSphincs_verify_spec_max : ∀ {fork : EthLib.Base.Fork}
  {msg : EthLib.Execution.Evm.Message fork} {st : EthLib.Execution.State.TransactionState}
  {ss : EthLib.Execution.Evm.Substate} {rd : ByteArray} {gas : ℕ},
  EthLib.Base.Fork.dencun ≤ fork →
    msg.data.size < 2 ^ 256 →
      EvmShakeSlhDsa.SlhDsa.Proofs.leanSphincsMaxGas ≤ gas →
        EthLib.Execution.Evm.Logic.Spec fork
          (EthLib.Execution.Evm.Logic.At EvmShakeSlhDsa.SlhDsa.Proofs.leanSphincsCode msg 0 [] ByteArray.empty gas st ss
            rd)
          (EvmShakeSlhDsa.SlhDsa.Proofs.AnswerWithin EthLib.Cryptography.SlhDsa.Profile.leanSphincs msg
            EvmShakeSlhDsa.SlhDsa.Proofs.leanSphincsMaxGas gas st ss)
-/
#guard_msgs (whitespace := lax) in
#check @EvmShakeSlhDsa.SlhDsa.Proofs.leanSphincs_verify_spec_max

/-! ## The `SHAKE256` contract -/

/--
info: @EvmShakeSlhDsa.Shake256.Proofs.xofBytecode_spec : ∀ {fork : EthLib.Base.Fork},
  EthLib.Base.Fork.dencun ≤ fork →
    ∀ {msg : EthLib.Execution.Evm.Message fork} {st : EthLib.Execution.State.TransactionState}
      {ss : EthLib.Execution.Evm.Substate} {rd : ByteArray} {gas : ℕ},
      32 ≤ msg.data.size →
        8192 + max (msg.data.size - 32) (EvmShakeSlhDsa.Shake256.Proofs.requested msg.data) < 2 ^ 256 →
          EvmShakeSlhDsa.Shake256.Proofs.xofCost (msg.data.size - 32)
                (EvmShakeSlhDsa.Shake256.Proofs.requested msg.data) ≤
              gas →
            EthLib.Execution.Evm.Logic.Spec fork
              (EthLib.Execution.Evm.Logic.At EvmShakeSlhDsa.Shake256.Proofs.xofBytecode msg 0 [] ByteArray.empty gas st
                ss rd)
              (EthLib.Execution.Evm.Logic.Halted false
                (EthLib.Cryptography.Hash.Keccak.shake256 (EvmShakeSlhDsa.Shake256.Proofs.payload msg.data)
                  (EvmShakeSlhDsa.Shake256.Proofs.requested msg.data))
                (gas -
                  EvmShakeSlhDsa.Shake256.Proofs.xofCost (msg.data.size - 32)
                    (EvmShakeSlhDsa.Shake256.Proofs.requested msg.data))
                st ss)
-/
#guard_msgs (whitespace := lax) in
#check @EvmShakeSlhDsa.Shake256.Proofs.xofBytecode_spec

/--
info: @EvmShakeSlhDsa.Shake256.Proofs.xofBytecode_runFrame : ∀ {fork : EthLib.Base.Fork},
  EthLib.Base.Fork.dencun ≤ fork →
    ∀ {msg : EthLib.Execution.Evm.Message fork} {st : EthLib.Execution.State.TransactionState}
      {ss : EthLib.Execution.Evm.Substate} {rd : ByteArray} {gas : ℕ},
      32 ≤ msg.data.size →
        8192 + max (msg.data.size - 32) (EvmShakeSlhDsa.Shake256.Proofs.requested msg.data) < 2 ^ 256 →
          EvmShakeSlhDsa.Shake256.Proofs.xofCost (msg.data.size - 32)
                (EvmShakeSlhDsa.Shake256.Proofs.requested msg.data) ≤
              gas →
            ∀ {bound : ℕ} {runChild : EthLib.Execution.Evm.MessageRunner fork ℕ bound}
              {e : EthLib.Execution.Evm.Evm fork ℕ},
              EthLib.Execution.Evm.Logic.At EvmShakeSlhDsa.Shake256.Proofs.xofBytecode msg 0 [] ByteArray.empty gas st
                  ss rd e →
                ∀ (within : e.gas ≤ bound),
                  ∃ z,
                    EthLib.Execution.Evm.runFrame (EthLib.Execution.Evm.step fork) ⋯ bound runChild e within =
                        Except.ok z ∧
                      z.running = false ∧
                        z.error = none ∧
                          z.output =
                              EthLib.Cryptography.Hash.Keccak.shake256 (EvmShakeSlhDsa.Shake256.Proofs.payload msg.data)
                                (EvmShakeSlhDsa.Shake256.Proofs.requested msg.data) ∧
                            z.gas =
                                gas -
                                  EvmShakeSlhDsa.Shake256.Proofs.xofCost (msg.data.size - 32)
                                    (EvmShakeSlhDsa.Shake256.Proofs.requested msg.data) ∧
                              z.state = st ∧ z.substate = ss
-/
#guard_msgs (whitespace := lax) in
#check @EvmShakeSlhDsa.Shake256.Proofs.xofBytecode_runFrame

/--
info: @EvmShakeSlhDsa.Shake256.Proofs.xofBytecode_runsOk : ∀ {fork : EthLib.Base.Fork},
  EthLib.Base.Fork.dencun ≤ fork →
    ∀ {msg : EthLib.Execution.Evm.Message fork} {st : EthLib.Execution.State.TransactionState}
      {ss : EthLib.Execution.Evm.Substate} {rd : ByteArray} {gas : ℕ},
      32 ≤ msg.data.size →
        8192 + max (msg.data.size - 32) (EvmShakeSlhDsa.Shake256.Proofs.requested msg.data) < 2 ^ 256 →
          EvmShakeSlhDsa.Shake256.Proofs.xofCost (msg.data.size - 32)
                (EvmShakeSlhDsa.Shake256.Proofs.requested msg.data) ≤
              gas →
            ∀ {bound : ℕ} {runChild : EthLib.Execution.Evm.MessageRunner fork ℕ bound}
              {e : EthLib.Execution.Evm.Evm fork ℕ},
              EthLib.Execution.Evm.Logic.At EvmShakeSlhDsa.Shake256.Proofs.xofBytecode msg 0 [] ByteArray.empty gas st
                  ss rd e →
                ∀ (within : e.gas ≤ bound), EthLib.Execution.Evm.Logic.RunsOk bound runChild e within
-/
#guard_msgs (whitespace := lax) in
#check @EvmShakeSlhDsa.Shake256.Proofs.xofBytecode_runsOk

/--
info: @EvmShakeSlhDsa.Shake256.Proofs.xofBytecode_short_reverts : ∀ {fork : EthLib.Base.Fork},
  EthLib.Base.Fork.dencun ≤ fork →
    ∀ {msg : EthLib.Execution.Evm.Message fork} {st : EthLib.Execution.State.TransactionState}
      {ss : EthLib.Execution.Evm.Substate} {rd : ByteArray} {gas : ℕ},
      msg.data.size < 32 →
        26 ≤ gas →
          EthLib.Execution.Evm.Logic.Spec fork
            (EthLib.Execution.Evm.Logic.At EvmShakeSlhDsa.Shake256.Proofs.xofBytecode msg 0 [] ByteArray.empty gas st ss
              rd)
            (EthLib.Execution.Evm.Logic.Halted true ByteArray.empty (gas - 26) st ss)
-/
#guard_msgs (whitespace := lax) in
#check @EvmShakeSlhDsa.Shake256.Proofs.xofBytecode_short_reverts

/-! ## Message calls and the callee assumptions -/

/--
info: @EvmShakeSlhDsa.SlhDsa.Proofs.processMessage_answers : ∀ {fork : EthLib.Base.Fork}
  (v : EthLib.Cryptography.SlhDsa.Profile),
  EthLib.Base.Fork.dencun ≤ fork →
    ∀ {message : EthLib.Execution.Evm.Message fork} {state : EthLib.Execution.State.TransactionState}
      {substate : EthLib.Execution.Evm.Substate},
      message.code = EvmShakeSlhDsa.SlhDsa.Proofs.verifiedBytecode v →
        EvmShakeSlhDsa.SlhDsa.Proofs.InputFits (EthLib.Cryptography.SlhDsa.plan v) message.data.size →
          EvmShakeSlhDsa.SlhDsa.Proofs.verifierGas (EthLib.Cryptography.SlhDsa.plan v)
                (EvmShakeSlhDsa.SlhDsa.Proofs.messageSize (EthLib.Cryptography.SlhDsa.plan v) message.data.size) ≤
              message.gas →
            ¬(message.shouldTransferValue = true ∧ message.value ≠ 0) →
              EthLib.Execution.Evm.precompileAddress fork message = none →
                ∃ stopped,
                  EvmShakeSlhDsa.SlhDsa.Proofs.Answer v message message.gas
                      (EthLib.Execution.Evm.startState fork message state) substate stopped ∧
                    Except.map Subtype.val
                        (EthLib.Execution.Evm.processMessage fork message state substate
                          (EthLib.Execution.Evm.GasMeter.start message.gas message.reservoir) ⋯) =
                      Except.ok (EthLib.Execution.Evm.rollbackOnError state stopped)
-/
#guard_msgs (whitespace := lax) in
#check @EvmShakeSlhDsa.SlhDsa.Proofs.processMessage_answers

/--
info: @EvmShakeSlhDsa.SlhDsa.Proofs.meets_answers : ∀ {fork : EthLib.Base.Fork} (v : EthLib.Cryptography.SlhDsa.Profile),
  EthLib.Base.Fork.dencun ≤ fork →
    ∀ (bound : ℕ),
      EthLib.Execution.Evm.Logic.Meets
        (EthLib.Execution.Evm.Logic.RunsAs (EvmShakeSlhDsa.SlhDsa.Proofs.verifiedBytecode v)
          (EvmShakeSlhDsa.SlhDsa.Proofs.Covers v) (EvmShakeSlhDsa.SlhDsa.Proofs.Stops v))
        (EthLib.Execution.Evm.Logic.processRunner fork bound)
-/
#guard_msgs (whitespace := lax) in
#check @EvmShakeSlhDsa.SlhDsa.Proofs.meets_answers

/--
info: @EvmShakeSlhDsa.SlhDsa.Proofs.leanSphincs_processMessage_answers : ∀ {fork : EthLib.Base.Fork},
  EthLib.Base.Fork.dencun ≤ fork →
    ∀ {message : EthLib.Execution.Evm.Message fork} {state : EthLib.Execution.State.TransactionState}
      {substate : EthLib.Execution.Evm.Substate},
      message.code = EvmShakeSlhDsa.SlhDsa.Proofs.leanSphincsCode →
        message.data.size < 2 ^ 256 →
          EvmShakeSlhDsa.SlhDsa.Proofs.leanSphincsMaxGas ≤ message.gas →
            ¬(message.shouldTransferValue = true ∧ message.value ≠ 0) →
              EthLib.Execution.Evm.precompileAddress fork message = none →
                ∃ stopped,
                  EvmShakeSlhDsa.SlhDsa.Proofs.AnswerWithin EthLib.Cryptography.SlhDsa.Profile.leanSphincs message
                      EvmShakeSlhDsa.SlhDsa.Proofs.leanSphincsMaxGas message.gas
                      (EthLib.Execution.Evm.startState fork message state) substate stopped ∧
                    Except.map Subtype.val
                        (EthLib.Execution.Evm.processMessage fork message state substate
                          (EthLib.Execution.Evm.GasMeter.start message.gas message.reservoir) ⋯) =
                      Except.ok (EthLib.Execution.Evm.rollbackOnError state stopped)
-/
#guard_msgs (whitespace := lax) in
#check @EvmShakeSlhDsa.SlhDsa.Proofs.leanSphincs_processMessage_answers

/--
info: @EvmShakeSlhDsa.SlhDsa.Proofs.leanSphincs_meets_answers : ∀ {fork : EthLib.Base.Fork},
  EthLib.Base.Fork.dencun ≤ fork →
    ∀ (bound : ℕ),
      EthLib.Execution.Evm.Logic.Meets
        (EthLib.Execution.Evm.Logic.RunsAs EvmShakeSlhDsa.SlhDsa.Proofs.leanSphincsCode
          EvmShakeSlhDsa.SlhDsa.Proofs.LeanCovers EvmShakeSlhDsa.SlhDsa.Proofs.LeanStops)
        (EthLib.Execution.Evm.Logic.processRunner fork bound)
-/
#guard_msgs (whitespace := lax) in
#check @EvmShakeSlhDsa.SlhDsa.Proofs.leanSphincs_meets_answers

/--
info: @EvmShakeSlhDsa.Shake256.Proofs.xof_processMessage_answers : ∀ {fork : EthLib.Base.Fork},
  EthLib.Base.Fork.dencun ≤ fork →
    ∀ {message : EthLib.Execution.Evm.Message fork} {state : EthLib.Execution.State.TransactionState}
      {substate : EthLib.Execution.Evm.Substate},
      message.code = EvmShakeSlhDsa.Shake256.Proofs.xofBytecode →
        EvmShakeSlhDsa.Shake256.Proofs.XofCovers message state substate →
          ¬(message.shouldTransferValue = true ∧ message.value ≠ 0) →
            EthLib.Execution.Evm.precompileAddress fork message = none →
              ∃ stopped,
                EvmShakeSlhDsa.Shake256.Proofs.XofStops message state substate stopped ∧
                  Except.map Subtype.val
                      (EthLib.Execution.Evm.processMessage fork message state substate
                        (EthLib.Execution.Evm.GasMeter.start message.gas message.reservoir) ⋯) =
                    Except.ok (EthLib.Execution.Evm.rollbackOnError state stopped)
-/
#guard_msgs (whitespace := lax) in
#check @EvmShakeSlhDsa.Shake256.Proofs.xof_processMessage_answers

/--
info: @EvmShakeSlhDsa.Shake256.Proofs.xof_meets_answers : ∀ {fork : EthLib.Base.Fork},
  EthLib.Base.Fork.dencun ≤ fork →
    ∀ (bound : ℕ),
      EthLib.Execution.Evm.Logic.Meets
        (EthLib.Execution.Evm.Logic.RunsAs EvmShakeSlhDsa.Shake256.Proofs.xofBytecode
          EvmShakeSlhDsa.Shake256.Proofs.XofCovers EvmShakeSlhDsa.Shake256.Proofs.XofStops)
        (EthLib.Execution.Evm.Logic.processRunner fork bound)
-/
#guard_msgs (whitespace := lax) in
#check @EvmShakeSlhDsa.Shake256.Proofs.xof_meets_answers

/--
info: @EvmShakeSlhDsa.SlhDsa.Proofs.AnswerWithin.wordAnswer : ∀ {fork : EthLib.Base.Fork}
  {v : EthLib.Cryptography.SlhDsa.Profile} {msg : EthLib.Execution.Evm.Message fork} {bound gas : ℕ}
  {st : EthLib.Execution.State.TransactionState} {ss : EthLib.Execution.Evm.Substate}
  {e : EthLib.Execution.Evm.Evm fork ℕ},
  EvmShakeSlhDsa.SlhDsa.Proofs.AnswerWithin v msg bound gas st ss e →
    EvmShakeSlhDsa.SlhDsa.Proofs.WordAnswer st
      (some (if EvmShakeSlhDsa.SlhDsa.Proofs.verifyData v msg.data.toList = true then 1 else 0)) e
-/
#guard_msgs (whitespace := lax) in
#check @EvmShakeSlhDsa.SlhDsa.Proofs.AnswerWithin.wordAnswer

/--
info: @EvmShakeSlhDsa.SlhDsa.Proofs.Answer.wordAnswer : ∀ {fork : EthLib.Base.Fork} {v : EthLib.Cryptography.SlhDsa.Profile}
  {msg : EthLib.Execution.Evm.Message fork} {gas : ℕ} {st : EthLib.Execution.State.TransactionState}
  {ss : EthLib.Execution.Evm.Substate} {e : EthLib.Execution.Evm.Evm fork ℕ},
  EvmShakeSlhDsa.SlhDsa.Proofs.Answer v msg gas st ss e →
    EvmShakeSlhDsa.SlhDsa.Proofs.WordAnswer st
      (some (if EvmShakeSlhDsa.SlhDsa.Proofs.verifyData v msg.data.toList = true then 1 else 0)) e
-/
#guard_msgs (whitespace := lax) in
#check @EvmShakeSlhDsa.SlhDsa.Proofs.Answer.wordAnswer

/-! ## The state gas meter -/

/--
info: EvmShakeSlhDsa.supportedCode_eq : ∀ (code : ByteArray),
  EthLib.Execution.Evm.Logic.SupportedCode code = EvmShakeSlhDsa.supportedList code.data.toList
-/
#guard_msgs (whitespace := lax) in
#check @EvmShakeSlhDsa.supportedCode_eq

/--
info: EvmShakeSlhDsa.SlhDsa.Proofs.supportedCode_verifiedBytecode : ∀ (v : EthLib.Cryptography.SlhDsa.Profile),
  EthLib.Execution.Evm.Logic.SupportedCode (EvmShakeSlhDsa.SlhDsa.Proofs.verifiedBytecode v) = true
-/
#guard_msgs (whitespace := lax) in
#check @EvmShakeSlhDsa.SlhDsa.Proofs.supportedCode_verifiedBytecode

/--
info: EvmShakeSlhDsa.SlhDsa.Proofs.supportedCode_leanSphincsCode : EthLib.Execution.Evm.Logic.SupportedCode
    EvmShakeSlhDsa.SlhDsa.Proofs.leanSphincsCode =
  true
-/
#guard_msgs (whitespace := lax) in
#check @EvmShakeSlhDsa.SlhDsa.Proofs.supportedCode_leanSphincsCode

/--
info: EvmShakeSlhDsa.SlhDsa.Proofs.supportedCode_fips128sCode : EthLib.Execution.Evm.Logic.SupportedCode
    EvmShakeSlhDsa.SlhDsa.Proofs.fips128sCode =
  true
-/
#guard_msgs (whitespace := lax) in
#check @EvmShakeSlhDsa.SlhDsa.Proofs.supportedCode_fips128sCode

/--
info: EvmShakeSlhDsa.SlhDsa.Proofs.supportedCode_fips128fCode : EthLib.Execution.Evm.Logic.SupportedCode
    EvmShakeSlhDsa.SlhDsa.Proofs.fips128fCode =
  true
-/
#guard_msgs (whitespace := lax) in
#check @EvmShakeSlhDsa.SlhDsa.Proofs.supportedCode_fips128fCode

/--
info: EvmShakeSlhDsa.SlhDsa.Proofs.supportedCode_fips192sCode : EthLib.Execution.Evm.Logic.SupportedCode
    EvmShakeSlhDsa.SlhDsa.Proofs.fips192sCode =
  true
-/
#guard_msgs (whitespace := lax) in
#check @EvmShakeSlhDsa.SlhDsa.Proofs.supportedCode_fips192sCode

/--
info: EvmShakeSlhDsa.SlhDsa.Proofs.supportedCode_fips192fCode : EthLib.Execution.Evm.Logic.SupportedCode
    EvmShakeSlhDsa.SlhDsa.Proofs.fips192fCode =
  true
-/
#guard_msgs (whitespace := lax) in
#check @EvmShakeSlhDsa.SlhDsa.Proofs.supportedCode_fips192fCode

/--
info: EvmShakeSlhDsa.SlhDsa.Proofs.supportedCode_fips256sCode : EthLib.Execution.Evm.Logic.SupportedCode
    EvmShakeSlhDsa.SlhDsa.Proofs.fips256sCode =
  true
-/
#guard_msgs (whitespace := lax) in
#check @EvmShakeSlhDsa.SlhDsa.Proofs.supportedCode_fips256sCode

/--
info: EvmShakeSlhDsa.SlhDsa.Proofs.supportedCode_fips256fCode : EthLib.Execution.Evm.Logic.SupportedCode
    EvmShakeSlhDsa.SlhDsa.Proofs.fips256fCode =
  true
-/
#guard_msgs (whitespace := lax) in
#check @EvmShakeSlhDsa.SlhDsa.Proofs.supportedCode_fips256fCode

/--
info: EvmShakeSlhDsa.Shake256.Proofs.supportedCode_xofBytecode : EthLib.Execution.Evm.Logic.SupportedCode
    EvmShakeSlhDsa.Shake256.Proofs.xofBytecode =
  true
-/
#guard_msgs (whitespace := lax) in
#check @EvmShakeSlhDsa.Shake256.Proofs.supportedCode_xofBytecode

/--
info: @EvmShakeSlhDsa.SlhDsa.Proofs.meets_answers_meter : ∀ {fork : EthLib.Base.Fork}
  (v : EthLib.Cryptography.SlhDsa.Profile),
  EthLib.Base.Fork.dencun ≤ fork →
    ∀ (bound : ℕ),
      EthLib.Execution.Evm.Logic.Meets
        (EthLib.Execution.Evm.Logic.RunsAsMeter (EvmShakeSlhDsa.SlhDsa.Proofs.verifiedBytecode v)
          (EvmShakeSlhDsa.SlhDsa.Proofs.Covers v) (EvmShakeSlhDsa.SlhDsa.Proofs.Stops v))
        (EthLib.Execution.Evm.Logic.processRunner fork bound)
-/
#guard_msgs (whitespace := lax) in
#check @EvmShakeSlhDsa.SlhDsa.Proofs.meets_answers_meter

/--
info: @EvmShakeSlhDsa.SlhDsa.Proofs.leanSphincs_meets_answers_meter : ∀ {fork : EthLib.Base.Fork},
  EthLib.Base.Fork.dencun ≤ fork →
    ∀ (bound : ℕ),
      EthLib.Execution.Evm.Logic.Meets
        (EthLib.Execution.Evm.Logic.RunsAsMeter EvmShakeSlhDsa.SlhDsa.Proofs.leanSphincsCode
          EvmShakeSlhDsa.SlhDsa.Proofs.LeanCovers EvmShakeSlhDsa.SlhDsa.Proofs.LeanStops)
        (EthLib.Execution.Evm.Logic.processRunner fork bound)
-/
#guard_msgs (whitespace := lax) in
#check @EvmShakeSlhDsa.SlhDsa.Proofs.leanSphincs_meets_answers_meter

/--
info: @EvmShakeSlhDsa.Shake256.Proofs.xof_meets_answers_meter : ∀ {fork : EthLib.Base.Fork},
  EthLib.Base.Fork.dencun ≤ fork →
    ∀ (bound : ℕ),
      EthLib.Execution.Evm.Logic.Meets
        (EthLib.Execution.Evm.Logic.RunsAsMeter EvmShakeSlhDsa.Shake256.Proofs.xofBytecode
          EvmShakeSlhDsa.Shake256.Proofs.XofCovers EvmShakeSlhDsa.Shake256.Proofs.XofStops)
        (EthLib.Execution.Evm.Logic.processRunner fork bound)
-/
#guard_msgs (whitespace := lax) in
#check @EvmShakeSlhDsa.Shake256.Proofs.xof_meets_answers_meter

/-! ## The constructor -/

/--
info: @EvmShakeSlhDsa.initCode_returns : ∀ {fork : EthLib.Base.Fork} {msg : EthLib.Execution.Evm.Message fork}
  {st : EthLib.Execution.State.TransactionState} {ss : EthLib.Execution.Evm.Substate} {rd : ByteArray} {gas : ℕ}
  {runtime : ByteArray},
  runtime.size < 2 ^ 16 →
    EvmShakeSlhDsa.initCodeGas runtime.size ≤ gas →
      EthLib.Execution.Evm.Logic.Spec fork
        (EthLib.Execution.Evm.Logic.At (EvmShakeSlhDsa.initCode runtime) msg 0 [] ByteArray.empty gas st ss rd)
        (EthLib.Execution.Evm.Logic.Halted false runtime (gas - EvmShakeSlhDsa.initCodeGas runtime.size) st ss)
-/
#guard_msgs (whitespace := lax) in
#check @EvmShakeSlhDsa.initCode_returns

/--
info: @EvmShakeSlhDsa.initCodeGas_eq : ∀ {n : ℕ},
  n < 2 ^ 256 →
    EvmShakeSlhDsa.initCodeGas n =
      15 +
        (3 + 3 * EthLib.Execution.Evm.wordCount n +
          (EthLib.Execution.Evm.extendMemory 0
              [(EvmShakeSlhDsa.SlhDsa.Proofs.w256 0, EvmShakeSlhDsa.SlhDsa.Proofs.w256 n)]).cost)
-/
#guard_msgs (whitespace := lax) in
#check @EvmShakeSlhDsa.initCodeGas_eq

/--
info: @EvmShakeSlhDsa.leanSphincs_initCode_returns : ∀ {fork : EthLib.Base.Fork} {msg : EthLib.Execution.Evm.Message fork}
  {st : EthLib.Execution.State.TransactionState} {ss : EthLib.Execution.Evm.Substate} {rd : ByteArray} {gas : ℕ},
  310 ≤ gas →
    EthLib.Execution.Evm.Logic.Spec fork
      (EthLib.Execution.Evm.Logic.At (EvmShakeSlhDsa.initCode EvmShakeSlhDsa.SlhDsa.Proofs.leanSphincsCode) msg 0 []
        ByteArray.empty gas st ss rd)
      (EthLib.Execution.Evm.Logic.Halted false EvmShakeSlhDsa.SlhDsa.Proofs.leanSphincsCode (gas - 310) st ss)
-/
#guard_msgs (whitespace := lax) in
#check @EvmShakeSlhDsa.leanSphincs_initCode_returns

/--
info: @EvmShakeSlhDsa.fips128s_initCode_returns : ∀ {fork : EthLib.Base.Fork} {msg : EthLib.Execution.Evm.Message fork}
  {st : EthLib.Execution.State.TransactionState} {ss : EthLib.Execution.Evm.Substate} {rd : ByteArray} {gas : ℕ},
  1174 ≤ gas →
    EthLib.Execution.Evm.Logic.Spec fork
      (EthLib.Execution.Evm.Logic.At (EvmShakeSlhDsa.initCode EvmShakeSlhDsa.SlhDsa.Proofs.fips128sCode) msg 0 []
        ByteArray.empty gas st ss rd)
      (EthLib.Execution.Evm.Logic.Halted false EvmShakeSlhDsa.SlhDsa.Proofs.fips128sCode (gas - 1174) st ss)
-/
#guard_msgs (whitespace := lax) in
#check @EvmShakeSlhDsa.fips128s_initCode_returns

/--
info: @EvmShakeSlhDsa.fips128f_initCode_returns : ∀ {fork : EthLib.Base.Fork} {msg : EthLib.Execution.Evm.Message fork}
  {st : EthLib.Execution.State.TransactionState} {ss : EthLib.Execution.Evm.Substate} {rd : ByteArray} {gas : ℕ},
  1174 ≤ gas →
    EthLib.Execution.Evm.Logic.Spec fork
      (EthLib.Execution.Evm.Logic.At (EvmShakeSlhDsa.initCode EvmShakeSlhDsa.SlhDsa.Proofs.fips128fCode) msg 0 []
        ByteArray.empty gas st ss rd)
      (EthLib.Execution.Evm.Logic.Halted false EvmShakeSlhDsa.SlhDsa.Proofs.fips128fCode (gas - 1174) st ss)
-/
#guard_msgs (whitespace := lax) in
#check @EvmShakeSlhDsa.fips128f_initCode_returns

/--
info: @EvmShakeSlhDsa.fips192s_initCode_returns : ∀ {fork : EthLib.Base.Fork} {msg : EthLib.Execution.Evm.Message fork}
  {st : EthLib.Execution.State.TransactionState} {ss : EthLib.Execution.Evm.Substate} {rd : ByteArray} {gas : ℕ},
  1174 ≤ gas →
    EthLib.Execution.Evm.Logic.Spec fork
      (EthLib.Execution.Evm.Logic.At (EvmShakeSlhDsa.initCode EvmShakeSlhDsa.SlhDsa.Proofs.fips192sCode) msg 0 []
        ByteArray.empty gas st ss rd)
      (EthLib.Execution.Evm.Logic.Halted false EvmShakeSlhDsa.SlhDsa.Proofs.fips192sCode (gas - 1174) st ss)
-/
#guard_msgs (whitespace := lax) in
#check @EvmShakeSlhDsa.fips192s_initCode_returns

/--
info: @EvmShakeSlhDsa.fips192f_initCode_returns : ∀ {fork : EthLib.Base.Fork} {msg : EthLib.Execution.Evm.Message fork}
  {st : EthLib.Execution.State.TransactionState} {ss : EthLib.Execution.Evm.Substate} {rd : ByteArray} {gas : ℕ},
  1174 ≤ gas →
    EthLib.Execution.Evm.Logic.Spec fork
      (EthLib.Execution.Evm.Logic.At (EvmShakeSlhDsa.initCode EvmShakeSlhDsa.SlhDsa.Proofs.fips192fCode) msg 0 []
        ByteArray.empty gas st ss rd)
      (EthLib.Execution.Evm.Logic.Halted false EvmShakeSlhDsa.SlhDsa.Proofs.fips192fCode (gas - 1174) st ss)
-/
#guard_msgs (whitespace := lax) in
#check @EvmShakeSlhDsa.fips192f_initCode_returns

/--
info: @EvmShakeSlhDsa.fips256s_initCode_returns : ∀ {fork : EthLib.Base.Fork} {msg : EthLib.Execution.Evm.Message fork}
  {st : EthLib.Execution.State.TransactionState} {ss : EthLib.Execution.Evm.Substate} {rd : ByteArray} {gas : ℕ},
  1174 ≤ gas →
    EthLib.Execution.Evm.Logic.Spec fork
      (EthLib.Execution.Evm.Logic.At (EvmShakeSlhDsa.initCode EvmShakeSlhDsa.SlhDsa.Proofs.fips256sCode) msg 0 []
        ByteArray.empty gas st ss rd)
      (EthLib.Execution.Evm.Logic.Halted false EvmShakeSlhDsa.SlhDsa.Proofs.fips256sCode (gas - 1174) st ss)
-/
#guard_msgs (whitespace := lax) in
#check @EvmShakeSlhDsa.fips256s_initCode_returns

/--
info: @EvmShakeSlhDsa.fips256f_initCode_returns : ∀ {fork : EthLib.Base.Fork} {msg : EthLib.Execution.Evm.Message fork}
  {st : EthLib.Execution.State.TransactionState} {ss : EthLib.Execution.Evm.Substate} {rd : ByteArray} {gas : ℕ},
  1174 ≤ gas →
    EthLib.Execution.Evm.Logic.Spec fork
      (EthLib.Execution.Evm.Logic.At (EvmShakeSlhDsa.initCode EvmShakeSlhDsa.SlhDsa.Proofs.fips256fCode) msg 0 []
        ByteArray.empty gas st ss rd)
      (EthLib.Execution.Evm.Logic.Halted false EvmShakeSlhDsa.SlhDsa.Proofs.fips256fCode (gas - 1174) st ss)
-/
#guard_msgs (whitespace := lax) in
#check @EvmShakeSlhDsa.fips256f_initCode_returns

/--
info: @EvmShakeSlhDsa.xof_initCode_returns : ∀ {fork : EthLib.Base.Fork} {msg : EthLib.Execution.Evm.Message fork}
  {st : EthLib.Execution.State.TransactionState} {ss : EthLib.Execution.Evm.Substate} {rd : ByteArray} {gas : ℕ},
  915 ≤ gas →
    EthLib.Execution.Evm.Logic.Spec fork
      (EthLib.Execution.Evm.Logic.At (EvmShakeSlhDsa.initCode EvmShakeSlhDsa.Shake256.Proofs.xofBytecode) msg 0 []
        ByteArray.empty gas st ss rd)
      (EthLib.Execution.Evm.Logic.Halted false EvmShakeSlhDsa.Shake256.Proofs.xofBytecode (gas - 915) st ss)
-/
#guard_msgs (whitespace := lax) in
#check @EvmShakeSlhDsa.xof_initCode_returns

/-! ## The theorems the verifiers are built from -/

/--
info: @EvmShakeSlhDsa.Shake256.Proofs.perm_spec : ∀ {fork : EthLib.Base.Fork},
  EthLib.Base.Fork.dencun ≤ fork →
    ∀ {code mem rd : ByteArray} {msg : EthLib.Execution.Evm.Message fork} {st : EthLib.Execution.State.TransactionState}
      {ss : EthLib.Execution.Evm.Substate} {o gas : ℕ} {A : EthLib.Cryptography.Hash.Keccak.State}
      {ret : EthLib.Base.U256} {rest : List EthLib.Base.U256},
      EvmShakeSlhDsa.Shake256.Proofs.HasPerm code o →
        EthLib.Execution.Evm.isValidJumpDest (EthLib.Execution.Evm.validJumpDestinations code) (BitVec.toNat ret) =
            true →
          EvmShakeSlhDsa.Shake256.Proofs.StateMem mem 0 A →
            1632 ≤ mem.size →
              rest.length + 20 ≤ EthLib.Execution.Evm.STACK_LIMIT →
                52285 ≤ gas →
                  EthLib.Execution.Evm.Logic.Hoare fork
                    (EthLib.Execution.Evm.Logic.At code msg o (ret :: rest) mem gas st ss rd) fun evm =>
                    ∃ mem',
                      (mem'.size = mem.size ∧
                          EvmShakeSlhDsa.Shake256.Proofs.StateMem mem' 0 (EthLib.Cryptography.Hash.Keccak.keccakF A) ∧
                            ∀ (s : ℕ) (bs : ByteArray),
                              1632 ≤ s →
                                EthLib.Execution.Evm.Logic.Holds mem s bs →
                                  EthLib.Execution.Evm.Logic.Holds mem' s bs) ∧
                        EthLib.Execution.Evm.Logic.At code msg (BitVec.toNat ret) rest mem' (gas - 52285) st ss rd evm
-/
#guard_msgs (whitespace := lax) in
#check @EvmShakeSlhDsa.Shake256.Proofs.perm_spec

/--
info: @EvmShakeSlhDsa.Shake256.Proofs.relocated_shake_subroutine_spec : ∀ {fork : EthLib.Base.Fork},
  EthLib.Base.Fork.dencun ≤ fork →
    ∀ {code mem rd : ByteArray} {msg : EthLib.Execution.Evm.Message fork} {st : EthLib.Execution.State.TransactionState}
      {ss : EthLib.Execution.Evm.Substate} {o gas s d n : ℕ} {m : ByteArray} {ret : EthLib.Base.U256}
      {rest : List EthLib.Base.U256},
      o + 4298 < 65536 →
        EvmShakeSlhDsa.Shake256.Proofs.ShakeReloc code o →
          EthLib.Execution.Evm.Logic.Holds code (o + 3140) (EvmShakeSlhDsa.Shake256.Proofs.permBytesAt (o + 3140)) →
            msg.data.size < 2 ^ 256 →
              EvmShakeSlhDsa.Shake256.Proofs.Dest code (BitVec.toNat ret) →
                1920 ≤ s →
                  1920 ≤ d →
                    s + m.size < 2 ^ 256 →
                      d + n < 2 ^ 256 →
                        EthLib.Execution.Evm.Logic.Holds mem s m →
                          d + n ≤ mem.size →
                            mem.size % 32 = 0 →
                              rest.length + 21 ≤ EthLib.Execution.Evm.STACK_LIMIT →
                                110 + EvmShakeSlhDsa.Shake256.Proofs.absorbCost m.size +
                                        EvmShakeSlhDsa.Shake256.Proofs.squeezeCost n +
                                      9 ≤
                                    gas →
                                  EthLib.Execution.Evm.Logic.Hoare fork
                                    (EthLib.Execution.Evm.Logic.At code msg o
                                      (EvmShakeSlhDsa.Shake256.Proofs.W s ::
                                        EvmShakeSlhDsa.Shake256.Proofs.W m.size ::
                                          EvmShakeSlhDsa.Shake256.Proofs.W d ::
                                            EvmShakeSlhDsa.Shake256.Proofs.W n :: ret :: rest)
                                      mem gas st ss rd)
                                    fun e =>
                                    ∃ b,
                                      EthLib.Execution.Evm.Logic.At code msg (BitVec.toNat ret) rest b
                                          (gas -
                                            (110 + EvmShakeSlhDsa.Shake256.Proofs.absorbCost m.size +
                                                EvmShakeSlhDsa.Shake256.Proofs.squeezeCost n +
                                              9))
                                          st ss rd e ∧
                                        b.size = mem.size ∧
                                          EthLib.Execution.Evm.Logic.Holds b d
                                              (EthLib.Cryptography.Hash.Keccak.shake256 m n) ∧
                                            EvmShakeSlhDsa.Shake256.Proofs.Preserved mem b d n
-/
#guard_msgs (whitespace := lax) in
#check @EvmShakeSlhDsa.Shake256.Proofs.relocated_shake_subroutine_spec

/--
info: EvmShakeSlhDsa.SlhDsa.Proofs.verifyData_encode : ∀ (v : EthLib.Cryptography.SlhDsa.Profile)
  (pk message sig : EthLib.Cryptography.SlhDsa.Bytes),
  List.length pk = 2 * (EthLib.Cryptography.SlhDsa.plan v).n →
    List.length sig = (EthLib.Cryptography.SlhDsa.plan v).sigBytes →
      EvmShakeSlhDsa.SlhDsa.Proofs.verifyData v (pk ++ sig ++ message) =
        EthLib.Cryptography.SlhDsa.verify v pk message sig
-/
#guard_msgs (whitespace := lax) in
#check @EvmShakeSlhDsa.SlhDsa.Proofs.verifyData_encode

/--
info: @EvmShakeSlhDsa.SlhDsa.Proofs.wrong_length_verify_spec : ∀ {fork : EthLib.Base.Fork}
  {msg : EthLib.Execution.Evm.Message fork} {st : EthLib.Execution.State.TransactionState}
  {ss : EthLib.Execution.Evm.Substate} {code rd : ByteArray} {gas : ℕ} {v : EthLib.Cryptography.SlhDsa.Profile}
  {dst : ℕ},
  EthLib.Base.Fork.dencun ≤ fork →
    EvmShakeSlhDsa.SlhDsa.Proofs.CheckAt code (EthLib.Cryptography.SlhDsa.plan v) dst →
      EvmShakeSlhDsa.SlhDsa.Proofs.RejectAt code dst →
        dst < 2 ^ 256 →
          msg.data.size < 2 ^ 256 →
            EvmShakeSlhDsa.SlhDsa.Proofs.badLength (EthLib.Cryptography.SlhDsa.plan v) msg.data.size →
              EvmShakeSlhDsa.SlhDsa.Proofs.badGas (EthLib.Cryptography.SlhDsa.plan v) ≤ gas →
                EthLib.Execution.Evm.Logic.Spec fork
                  (EthLib.Execution.Evm.Logic.At code msg 0 [] ByteArray.empty gas st ss rd)
                  (EthLib.Execution.Evm.Logic.Halted false
                    (EthLib.Execution.Evm.wordBytes
                      (if EvmShakeSlhDsa.SlhDsa.Proofs.verifyData v msg.data.toList = true then 1 else 0))
                    (gas - EvmShakeSlhDsa.SlhDsa.Proofs.badGas (EthLib.Cryptography.SlhDsa.plan v)) st ss)
-/
#guard_msgs (whitespace := lax) in
#check @EvmShakeSlhDsa.SlhDsa.Proofs.wrong_length_verify_spec

/-! ## The definitions of the answers -/

/--
info: def EvmShakeSlhDsa.SlhDsa.Proofs.verifyData : EthLib.Cryptography.SlhDsa.Profile →
  EthLib.Cryptography.SlhDsa.Bytes → Bool :=
fun v input =>
  have p := EthLib.Cryptography.SlhDsa.plan v;
  EthLib.Cryptography.SlhDsa.verify v (List.take (2 * p.n) input) (List.drop (2 * p.n + p.sigBytes) input)
    (EthLib.Cryptography.SlhDsa.slice input (2 * p.n) p.sigBytes)
-/
#guard_msgs (whitespace := lax) in
#print EvmShakeSlhDsa.SlhDsa.Proofs.verifyData

/--
info: def EvmShakeSlhDsa.SlhDsa.Proofs.InputFits : EthLib.Cryptography.SlhDsa.Plan → ℕ → Prop :=
fun p size =>
  size < 2 ^ 256 ∧
    (p.plusC = false →
      9216 + EvmShakeSlhDsa.SlhDsa.Proofs.headerSize p + EvmShakeSlhDsa.SlhDsa.Proofs.messageSize p size < 2 ^ 256)
-/
#guard_msgs (whitespace := lax) in
#print EvmShakeSlhDsa.SlhDsa.Proofs.InputFits

/--
info: def EvmShakeSlhDsa.SlhDsa.Proofs.messageSize : EthLib.Cryptography.SlhDsa.Plan → ℕ → ℕ :=
fun p n => n - EvmShakeSlhDsa.SlhDsa.Proofs.fixedSize p
-/
#guard_msgs (whitespace := lax) in
#print EvmShakeSlhDsa.SlhDsa.Proofs.messageSize

/--
info: def EvmShakeSlhDsa.SlhDsa.Proofs.Answer : {fork : EthLib.Base.Fork} →
  EthLib.Cryptography.SlhDsa.Profile →
    EthLib.Execution.Evm.Message fork →
      ℕ →
        EthLib.Execution.State.TransactionState →
          EthLib.Execution.Evm.Substate →
            EthLib.Execution.Evm.Evm fork ℕ → optParam (ℕ → ℕ → ℕ) EvmShakeSlhDsa.SlhDsa.Proofs.shakeFee → Prop :=
fun {fork} profile msg gas st ss e cost =>
  ∃ g ≤ gas,
    gas - g ≤
        EvmShakeSlhDsa.SlhDsa.Proofs.verifierGas (EthLib.Cryptography.SlhDsa.plan profile)
          (EvmShakeSlhDsa.SlhDsa.Proofs.messageSize (EthLib.Cryptography.SlhDsa.plan profile) msg.data.size) cost ∧
      EthLib.Execution.Evm.Logic.Halted false
        (EthLib.Execution.Evm.wordBytes
          (if EvmShakeSlhDsa.SlhDsa.Proofs.verifyData profile msg.data.toList = true then 1 else 0))
        g st ss e
-/
#guard_msgs (whitespace := lax) in
#print EvmShakeSlhDsa.SlhDsa.Proofs.Answer

/--
info: def EvmShakeSlhDsa.SlhDsa.Proofs.AnswerWithin : {fork : EthLib.Base.Fork} →
  EthLib.Cryptography.SlhDsa.Profile →
    EthLib.Execution.Evm.Message fork →
      ℕ →
        ℕ →
          EthLib.Execution.State.TransactionState →
            EthLib.Execution.Evm.Substate → EthLib.Execution.Evm.Evm fork ℕ → Prop :=
fun {fork} profile msg bound gas st ss e =>
  ∃ g ≤ gas,
    gas - g ≤ bound ∧
      EthLib.Execution.Evm.Logic.Halted false
        (EthLib.Execution.Evm.wordBytes
          (if EvmShakeSlhDsa.SlhDsa.Proofs.verifyData profile msg.data.toList = true then 1 else 0))
        g st ss e
-/
#guard_msgs (whitespace := lax) in
#print EvmShakeSlhDsa.SlhDsa.Proofs.AnswerWithin

/--
info: def EvmShakeSlhDsa.SlhDsa.Proofs.WordAnswer : {fork : EthLib.Base.Fork} →
  EthLib.Execution.State.TransactionState → Option EthLib.Base.U256 → EthLib.Execution.Evm.Evm fork ℕ → Prop :=
fun {fork} state result evm =>
  evm.state.ReadsAs state ∧
    match result with
    | some word => evm.error = none ∧ evm.output = EthLib.Execution.Evm.wordBytes word
    | none => evm.error = some EthLib.Execution.Evm.EvmError.revert ∧ evm.output = ByteArray.empty
-/
#guard_msgs (whitespace := lax) in
#print EvmShakeSlhDsa.SlhDsa.Proofs.WordAnswer

/--
info: @[reducible] def EvmShakeSlhDsa.SlhDsa.Proofs.Covers : {fork : EthLib.Base.Fork} →
  EthLib.Cryptography.SlhDsa.Profile →
    EthLib.Execution.Evm.Message fork →
      EthLib.Execution.State.TransactionState → EthLib.Execution.Evm.Substate → Prop :=
fun {fork} v message x x_1 =>
  EvmShakeSlhDsa.SlhDsa.Proofs.InputFits (EthLib.Cryptography.SlhDsa.plan v) message.data.size ∧
    EvmShakeSlhDsa.SlhDsa.Proofs.verifierGas (EthLib.Cryptography.SlhDsa.plan v)
        (EvmShakeSlhDsa.SlhDsa.Proofs.messageSize (EthLib.Cryptography.SlhDsa.plan v) message.data.size) ≤
      message.gas
-/
#guard_msgs (whitespace := lax) in
#print EvmShakeSlhDsa.SlhDsa.Proofs.Covers

/--
info: @[reducible] def EvmShakeSlhDsa.SlhDsa.Proofs.Stops : {fork : EthLib.Base.Fork} →
  EthLib.Cryptography.SlhDsa.Profile →
    EthLib.Execution.Evm.Message fork →
      EthLib.Execution.State.TransactionState →
        EthLib.Execution.Evm.Substate → EthLib.Execution.Evm.Evm fork ℕ → Prop :=
fun {fork} v message state substate evm =>
  EvmShakeSlhDsa.SlhDsa.Proofs.Answer v message message.gas (EthLib.Execution.Evm.startState fork message state)
    substate evm
-/
#guard_msgs (whitespace := lax) in
#print EvmShakeSlhDsa.SlhDsa.Proofs.Stops

/--
info: @[reducible] def EvmShakeSlhDsa.SlhDsa.Proofs.LeanCovers : {fork : EthLib.Base.Fork} →
  EthLib.Execution.Evm.Message fork → EthLib.Execution.State.TransactionState → EthLib.Execution.Evm.Substate → Prop :=
fun {fork} message x x_1 => message.data.size < 2 ^ 256 ∧ EvmShakeSlhDsa.SlhDsa.Proofs.leanSphincsMaxGas ≤ message.gas
-/
#guard_msgs (whitespace := lax) in
#print EvmShakeSlhDsa.SlhDsa.Proofs.LeanCovers

/--
info: @[reducible] def EvmShakeSlhDsa.SlhDsa.Proofs.LeanStops : {fork : EthLib.Base.Fork} →
  EthLib.Execution.Evm.Message fork →
    EthLib.Execution.State.TransactionState → EthLib.Execution.Evm.Substate → EthLib.Execution.Evm.Evm fork ℕ → Prop :=
fun {fork} message state substate evm =>
  EvmShakeSlhDsa.SlhDsa.Proofs.AnswerWithin EthLib.Cryptography.SlhDsa.Profile.leanSphincs message
    EvmShakeSlhDsa.SlhDsa.Proofs.leanSphincsMaxGas message.gas (EthLib.Execution.Evm.startState fork message state)
    substate evm
-/
#guard_msgs (whitespace := lax) in
#print EvmShakeSlhDsa.SlhDsa.Proofs.LeanStops

/--
info: @[reducible] def EvmShakeSlhDsa.Shake256.Proofs.XofCovers : {fork : EthLib.Base.Fork} →
  EthLib.Execution.Evm.Message fork → EthLib.Execution.State.TransactionState → EthLib.Execution.Evm.Substate → Prop :=
fun {fork} message x x_1 =>
  32 ≤ message.data.size ∧
    8192 + max (message.data.size - 32) (EvmShakeSlhDsa.Shake256.Proofs.requested message.data) < 2 ^ 256 ∧
      EvmShakeSlhDsa.Shake256.Proofs.xofCost (message.data.size - 32)
          (EvmShakeSlhDsa.Shake256.Proofs.requested message.data) ≤
        message.gas
-/
#guard_msgs (whitespace := lax) in
#print EvmShakeSlhDsa.Shake256.Proofs.XofCovers

/--
info: @[reducible] def EvmShakeSlhDsa.Shake256.Proofs.XofStops : {fork : EthLib.Base.Fork} →
  EthLib.Execution.Evm.Message fork →
    EthLib.Execution.State.TransactionState → EthLib.Execution.Evm.Substate → EthLib.Execution.Evm.Evm fork ℕ → Prop :=
fun {fork} message state substate evm =>
  EthLib.Execution.Evm.Logic.Halted false
    (EthLib.Cryptography.Hash.Keccak.shake256 (EvmShakeSlhDsa.Shake256.Proofs.payload message.data)
      (EvmShakeSlhDsa.Shake256.Proofs.requested message.data))
    (message.gas -
      EvmShakeSlhDsa.Shake256.Proofs.xofCost (message.data.size - 32)
        (EvmShakeSlhDsa.Shake256.Proofs.requested message.data))
    (EthLib.Execution.Evm.startState fork message state) substate evm
-/
#guard_msgs (whitespace := lax) in
#print EvmShakeSlhDsa.Shake256.Proofs.XofStops

/--
info: def EvmShakeSlhDsa.Shake256.Proofs.payload : ByteArray → ByteArray :=
fun data => EthLib.Execution.Evm.memoryReadBytes data 32 (data.size - 32)
-/
#guard_msgs (whitespace := lax) in
#print EvmShakeSlhDsa.Shake256.Proofs.payload

/--
info: def EvmShakeSlhDsa.Shake256.Proofs.requested : ByteArray → ℕ :=
fun data => BitVec.toNat (EthLib.Execution.Evm.loadWord data 0 32)
-/
#guard_msgs (whitespace := lax) in
#print EvmShakeSlhDsa.Shake256.Proofs.requested

/-! ## The definitions in the statements of `perm_spec`, `relocated_shake_subroutine_spec` and
`wrong_length_verify_spec` -/

/--
info: structure EvmShakeSlhDsa.Shake256.Proofs.HasPerm (code : ByteArray) (o : ℕ) : Prop
number of parameters: 2
fields:
  EvmShakeSlhDsa.Shake256.Proofs.HasPerm.lt_u16 : o + 1158 < 65536
  EvmShakeSlhDsa.Shake256.Proofs.HasPerm.holds : EthLib.Execution.Evm.Logic.Holds code o
      (EvmShakeSlhDsa.Shake256.Proofs.permBytesAt o)
  EvmShakeSlhDsa.Shake256.Proofs.HasPerm.valid_perm : EthLib.Execution.Evm.isValidJumpDest
        (EthLib.Execution.Evm.validJumpDestinations code) o =
      true
  EvmShakeSlhDsa.Shake256.Proofs.HasPerm.valid_round : EthLib.Execution.Evm.isValidJumpDest
        (EthLib.Execution.Evm.validJumpDestinations code) (o + 2) =
      true
constructor:
  EvmShakeSlhDsa.Shake256.Proofs.HasPerm.mk {code : ByteArray} {o : ℕ} (lt_u16 : o + 1158 < 65536)
    (holds : EthLib.Execution.Evm.Logic.Holds code o (EvmShakeSlhDsa.Shake256.Proofs.permBytesAt o))
    (valid_perm : EthLib.Execution.Evm.isValidJumpDest (EthLib.Execution.Evm.validJumpDestinations code) o = true)
    (valid_round :
      EthLib.Execution.Evm.isValidJumpDest (EthLib.Execution.Evm.validJumpDestinations code) (o + 2) = true) :
    EvmShakeSlhDsa.Shake256.Proofs.HasPerm code o
-/
#guard_msgs (whitespace := lax) in
#print EvmShakeSlhDsa.Shake256.Proofs.HasPerm

/--
info: def EvmShakeSlhDsa.Shake256.Proofs.StateMem : ByteArray → ℕ → EthLib.Cryptography.Hash.Keccak.State → Prop :=
fun mem base A =>
  ∀ (i : Fin 25),
    EthLib.Execution.Evm.Logic.Holds mem (base + 32 * ↑i)
      (EthLib.Execution.Evm.wordBytes (EvmShakeSlhDsa.Shake256.Proofs.lane (A.get i)))
-/
#guard_msgs (whitespace := lax) in
#print EvmShakeSlhDsa.Shake256.Proofs.StateMem

/--
info: def EvmShakeSlhDsa.Shake256.Proofs.lane : UInt64 → EthLib.Base.U256 :=
fun x => BitVec.setWidth 256 x.toBitVec
-/
#guard_msgs (whitespace := lax) in
#print EvmShakeSlhDsa.Shake256.Proofs.lane

/--
info: @[reducible] private def EvmShakeSlhDsa.Shake256.Proofs.ShakeReloc : ByteArray → ℕ → Prop :=
fun code o =>
  EthLib.Execution.Evm.Logic.Relocated code o EvmShakeSlhDsa.Shake256.Proofs.shakeBlock
    EvmShakeSlhDsa.Shake256.Proofs.shakeFixedMask EvmShakeSlhDsa.Shake256.Proofs.shakeRelocMask
    EvmShakeSlhDsa.Shake256.Proofs.shakeDestMask
-/
#guard_msgs (whitespace := lax) in
#print EvmShakeSlhDsa.Shake256.Proofs.ShakeReloc

/--
info: def EvmShakeSlhDsa.Shake256.Proofs.shakeBlock : ByteArray :=
EthLib.Execution.Evm.Logic.NatCode.ofNat EvmShakeSlhDsa.Shake256.Proofs.shakePrefixNumber 3141
-/
#guard_msgs (whitespace := lax) in
#print EvmShakeSlhDsa.Shake256.Proofs.shakeBlock

/--
info: def EvmShakeSlhDsa.Shake256.Proofs.shakePrefixNumber : ℕ :=
EthLib.Execution.Evm.Logic.NatCode.ofWords
  (have y :=
    have y :=
      have y :=
        have y :=
          [115341536360915083045055878387269446352059834298844476006220630396621738153495,
            58072729325135560724630510068247505157184242594811454666004344698422591357009,
            58078022991438968658106878280469104222269211309687690553820694653727676563200,
            452306550072352587119688115124629207707093118031147146441386571713016991840,
            14524173047112996777284868059236509344997694267139384226876666322398776198752,
            43887158147491229676657582647616850546100227475757163776190798675443877695765,
            43896006348348735051210863990105605624851389231730298062949869640430594512475];
        43877219636335128061190813673859807466142309262762417747990025107149319182208 ::
          46135903653852135648697483970072691880293590099063992938429959779295166404192 ::
            14522712468424031251591437025281760652212594707708677556587382309064303247104 ::
              115379309810389743077857298761597866060136314348064754966062067308376305441680 ::
                43450499015841886248401443285899112676872286247683115314650215345089853521686 ::
                  10574138709069090938441104051886740500841822387541246699185940873074499321600 :: y;
      have y :=
        115790476820207258969729390569250303674336761021594849655064929190458557923072 ::
          115341536360915199596455735161843706644614290325676758141093285577503660834582 ::
            43450493256530318500967138537556386915294717141969650929736720243912764843007 ::
              115792082931150658832039118605465244964170642565389348684449756748747881078792 ::
                12846738133112329820774435124712942804733019621356751478839313675882139156480 ::
                  115790474862270930723617703192238240718863321071160071718660226277908278591570 :: y;
      452306550072352587119688115124629207707093118031147146441386571713016991840 ::
        14524173047112996777284868059236503769812021589919671380417379217307474485256 ::
          12467535675396259369253714498293848841584042202544080857999198382606989139045 ::
            115790322417210987830411153780847092606584848746307192158796628639007494946843 ::
              43886109109283204522876562013089134001157786947136263942732636983553553399552 ::
                115378809225939055211976806481685085125821564101741639839489244955507545079807 :: y;
    have y :=
      have y :=
        10120721586056756460837802025860437285525248485690289080838507475039883821311 ::
          450700428946834933897880073287491664297407477922127949086179950423344943131 ::
            65302778707770992293916497205222491576358398742577829441392743408142892662783 ::
              9992187898164161278956893466646420454543246213789609057004354673540155768576 ::
                115341536360915083045055878387269446352059834298844476006220630396621738153495 ::
                  58072729325135560724630510068247505157184242594811454666004344628053847113809 ::
                    58078022991438968658106878280469104222269211309687690553820694653727676563200 :: y;
      452306550072352587119688115124629207707093118031147146441386571713016991840 ::
        14524173047112996777284868059236500285319915510768985895676802806154927278107 ::
          65302723493905122092534316328651791407225217878989470582440017733734719317503 ::
            115339783290383051574654190681439204701875189316297362590253009568070648208225 ::
              2940602064030042865960220648483127689292383161402814663488880072007000063766 ::
                10630055919728822079526546375980171605486336079995616108006519399282603196415 :: y;
    have y :=
      115341536937283502609158199442533999977531810536001038898479570710813560168464 ::
        12467535891075422924727863642342953139119718690292472884791982467272646066175 ::
          115378808372710132789212788833607377450824899333597250134436099897679022941951 ::
            450552876409824543144749524950271274812733727729861234399299337486803664662 ::
              10630042116341437716667043614328396038212476132439626670209096784242481848401 ::
                58078022991438968658106878280469104222269211309687690553820694653727676563200 :: y;
    43450493256530318500967138537556386915294717141969650929736720243912764843007 ::
      115792082931150764720077665374368290596482361566712175495094095628676603381344 ::
        39522650312822112889154359529633841256506666002618387197080027559498623705169 ::
          9670038595046120030893981123651126717928986892532130746919028315712091259135 ::
            9992406324768301255461282095965289626474320307515968847562786592083482247167 ::
              115379310457428463240122808512661238046364731789937584920856164439993536806656 :: y;
  have y :=
    have y :=
      have y :=
        735576937980642177235235112454622856025619237196640758297112094975272746752 ::
          115341536929645190068144620943811467128701636055559047884149636433128732459107 ::
            115792089212712662877543552123030567801936687955095022331484771704443880527953 ::
              43761464811048662872594481361414500580324566647983779495750709262746150994021 ::
                115790322417210988285886410461130428174890614130685224252853718700336505839648 ::
                  12467536322433746853136358194119142365921840714020630242336418734166539435776 ::
                    115341536360915199596455735161843706644614290325676758141093285577503660834582 :: y;
      12841444466808921430660954442348926887099681255880487606420791967036446146304 ::
        115379309810389743077857298761597866060136314348064754966062067308376305441680 ::
          43450499015841886248401443285899112676872286247683115314650215345089853521686 ::
            10574590043858474933312612119569418154358126889560497108399042295527542329440 ::
              3668685359498601145348993418727407053245675378697192436697265569293699907328 ::
                452306542430745823139131653094680627808059847934219030151016509179482413153 :: y;
    have y :=
      10630042116341437716667043614328396038212476132439626671408490953129586610785 ::
        3025403824741248921225755488037749045235218877357494005690088634093404225302 ::
          10630055919728822079526546375980171605486336079995616108006519399282603196415 ::
            10120721586056756460837802025860437285611840097295459676511369984241626520704 ::
              46586463431902962258274758688038475682360058078056584727527078341404606267392 ::
                115790476818522262302640157471905077173015838215973669488994962358532349911072 :: y;
    10120611158115182100857534409096446717528259296039304921085170189132818816099 ::
      115792089212682736498444687055784821168499706971642508688061155854526660894728 ::
        12467535675396259369253714498293848841584042202544080857999198382606989139045 ::
          115790322417210987830411153780847092606584848746307192158796628639007494963456 ::
            36680414561188732792192407810808044803258329544114326942143791400913171408639 ::
              450552876409824543144749524950271274812733727729861234399299337486803664662 :: y;
  have y :=
    have y :=
      46586463431902962258267811683251938120093452429392585478051948804259994140927 ::
        115378809225728432235530839997573121445164104478634529915333996178533609656929 ::
          2968864718668340622679089968013975652728739392657474199030197235652040392470 ::
            10630055919728822079526546375980171605486336079995616108006519399282603196415 ::
              10120721586056756460837802025860437285525527396252614683088667819105125951231 ::
                450552876409824998423655215475951979080524571584674836488645646787123675135 :: y;
    12891627037641767345773806478608322359819643679482904233041535339356622290943 ::
      1766822461220127293436281699705582842605832492309168540786666295753972624 ::
        43478768514958858427500388254116866219613049394716398841661601474709484011264 ::
          115379309810389743077857298761597866060136314348064754966062067308376305441680 ::
            43450499015841886248401443285899112676872286247683115314650215345089853521686 ::
              10573698445489114374185214907275731329959117465946808933445029479107224668188 :: y;
  have y :=
    45231284858230414378617256912454018276555382708911207955090490541997280987163 ::
      65302723493905122092534316328651791407225217878989470582440017733734719317503 ::
        115339783290383051574654190681439204701875189316297362590253009568070637736216 ::
          43479141129059823769138659305415588330542733258292028932399803399925963751168 ::
            115341536929645190068144620943811467128701636055559047884149636433128732459107 ::
              115792089212712662877543552123030567801936687955035157265974195726169146482880 :: y;
  392469872722 ::
    43886937318847287652874861377677663669609529198453246716030929969138864971912 ::
      43886716436003883808885658149934114508047214688141231642674329610815424323678 ::
        43477475384520439266484589393365048979947169458425569425015338310600400601190 ::
          115341536360906404914097753251683173650636432087148158222258486592439981179135 ::
            115379310026069316465279135592283253708208493550915559121026441766433519050780 :: y)
-/
#guard_msgs (whitespace := lax) in
#print EvmShakeSlhDsa.Shake256.Proofs.shakePrefixNumber

/--
info: def EvmShakeSlhDsa.Shake256.Proofs.shakeFixedMask : ℕ :=
3429365761131590974157239446808904894469851656513089642605336185895386535600667002751820375354083000944323799018467923218839156326330356282657797571709543421612332235135303331739114477134474132012141246347207973831604001806684495262589442619572008985235444237507171310572564944396161991293349923878698972649556894458801684466551892016713712202414187035361636884187286125023038612807246787829878657514712979732386577985879773404718893256740914554197076299343515300994486860998702736614901297963899062229898450790462599431499044080102456131587487703877807551192433070068817665622550249307580816904811577652587892012156093670618834575666999422194548969884103154371563984786557251488697500622585130975895167739738513089108307544603820593626497968826665056694073307463403485458408349871569551478788462757735814466575914503725230083786145816403800664984023903342841514227031556717339106994095551546700934573390638322005583756291011875235020242837045247
-/
#guard_msgs (whitespace := lax) in
#print EvmShakeSlhDsa.Shake256.Proofs.shakeFixedMask

/--
info: def EvmShakeSlhDsa.Shake256.Proofs.shakeRelocMask : ℕ :=
3386295018862497260796461549621480198157715997025808685991975768434801656496555753268567933460445834690314741076475625595382769539964437979132125128416542593265167186978650546278139515447308381586932466323527423790275435903428090802755715690376976953967258375958987210102656743366658987169754721108284368661083980503601616807617381067300829030204062576008613175408943179105703017381217985120771099713406457304641127478489295326214333580944080297637919259551782507578313677454120611076770269581607921497574233211051710747336472762387251898695647947353068858392041635367608701590556692900645282116951746120791625369695781789812488919227879817727963843650816408563906364688706551066990699897975301921327733063355597512851900748786010068441982179121366440851362768636989480951039715142107208589754091277160540354867994694382747570341458214071407643996924997707652657317924895729399683660977731410320681360326063317318437812303534199425030160384
-/
#guard_msgs (whitespace := lax) in
#print EvmShakeSlhDsa.Shake256.Proofs.shakeRelocMask

/--
info: def EvmShakeSlhDsa.Shake256.Proofs.shakeDestMask : ℕ :=
2143420262851069173144701271576550399382231961848163264147161370235548976434533606928642462095183028323807811517506001970671242151601042933752252058378910948142696292298516869997919288877806243225159032999176063107940832342866774833396302980760345146935631895694802139792011661857561372301071525134485271253438521296225484153540851939208061722294009142663561714632802434455545418204412459273377821927008704282326551836183769942870809469915022522847163472064681934141069220286146660487881005435023079983034579986387304984317093016180333517729265532648082914328190314831102225411983298641769692877292822807009482404389047890066693923142816235079416207282184878544988335382139536395250531308749000505066395586163479709007747087990991067158464590931512786987002649661296340880844165823340986339436279680359170564848366622886739425109733482809954562843507610468626526786799584026338418974950116732741119999336841860931860241633622316158006435015294977
-/
#guard_msgs (whitespace := lax) in
#print EvmShakeSlhDsa.Shake256.Proofs.shakeDestMask

/--
info: @[reducible] def EvmShakeSlhDsa.Shake256.Proofs.Dest : ByteArray → ℕ → Prop :=
fun c p => EthLib.Execution.Evm.isValidJumpDest (EthLib.Execution.Evm.validJumpDestinations c) p = true
-/
#guard_msgs (whitespace := lax) in
#print EvmShakeSlhDsa.Shake256.Proofs.Dest

/--
info: def EvmShakeSlhDsa.Shake256.Proofs.Preserved : ByteArray → ByteArray → ℕ → ℕ → Prop :=
fun m b d n =>
  ∀ (s : ℕ) (v : ByteArray),
    1920 ≤ s →
      s + v.size ≤ d ∨ d + n ≤ s → EthLib.Execution.Evm.Logic.Holds m s v → EthLib.Execution.Evm.Logic.Holds b s v
-/
#guard_msgs (whitespace := lax) in
#print EvmShakeSlhDsa.Shake256.Proofs.Preserved

/--
info: @[reducible] def EvmShakeSlhDsa.Shake256.Proofs.W : ℕ → BitVec 256 :=
BitVec.ofNat 256
-/
#guard_msgs (whitespace := lax) in
#print EvmShakeSlhDsa.Shake256.Proofs.W

/--
info: def EvmShakeSlhDsa.Shake256.Proofs.absorbCost : ℕ → ℕ :=
fun n => 54580 * (n / 136) + 54573 + 3 * EthLib.Execution.Evm.wordCount (n % 136)
-/
#guard_msgs (whitespace := lax) in
#print EvmShakeSlhDsa.Shake256.Proofs.absorbCost

/--
info: def EvmShakeSlhDsa.Shake256.Proofs.squeezeCost : ℕ → ℕ :=
fun n =>
  if n = 0 then 23
  else
    have j := (n - 1) / 136;
    54435 * j + EvmShakeSlhDsa.Shake256.Proofs.passCost (n - 136 * j)
-/
#guard_msgs (whitespace := lax) in
#print EvmShakeSlhDsa.Shake256.Proofs.squeezeCost

/--
info: def EvmShakeSlhDsa.Shake256.Proofs.passCost : ℕ → ℕ :=
fun n => 2036 + EvmShakeSlhDsa.Shake256.Proofs.takeCost n + EvmShakeSlhDsa.Shake256.Proofs.moreCost n
-/
#guard_msgs (whitespace := lax) in
#print EvmShakeSlhDsa.Shake256.Proofs.passCost

/--
info: def EvmShakeSlhDsa.Shake256.Proofs.takeCost : ℕ → ℕ :=
fun n => if n < 136 then 19 + 3 * EthLib.Execution.Evm.wordCount n else 30
-/
#guard_msgs (whitespace := lax) in
#print EvmShakeSlhDsa.Shake256.Proofs.takeCost

/--
info: def EvmShakeSlhDsa.Shake256.Proofs.moreCost : ℕ → ℕ :=
fun n => if n < 136 then 0 else if n = 136 then 58 else 52369
-/
#guard_msgs (whitespace := lax) in
#print EvmShakeSlhDsa.Shake256.Proofs.moreCost

/--
info: def EvmShakeSlhDsa.SlhDsa.Proofs.CheckAt : ByteArray → EthLib.Cryptography.SlhDsa.Plan → ℕ → Prop :=
fun code p dst =>
  EvmShakeSlhDsa.SlhDsa.Proofs.PushAt code 0 2 (EvmShakeSlhDsa.SlhDsa.Proofs.requiredBytes p) ∧
    EthLib.Execution.Evm.Logic.ByteAt code 3 54 ∧
      if p.plusC = true then
        EthLib.Execution.Evm.Logic.ByteAt code 4 20 ∧
          EthLib.Execution.Evm.Logic.ByteAt code 5 21 ∧ EvmShakeSlhDsa.SlhDsa.Proofs.JumpIfAt code 6 dst
      else EthLib.Execution.Evm.Logic.ByteAt code 4 16 ∧ EvmShakeSlhDsa.SlhDsa.Proofs.JumpIfAt code 5 dst
-/
#guard_msgs (whitespace := lax) in
#print EvmShakeSlhDsa.SlhDsa.Proofs.CheckAt

/--
info: def EvmShakeSlhDsa.SlhDsa.Proofs.RejectAt : ByteArray → ℕ → Prop :=
fun code o =>
  EthLib.Execution.Evm.isValidJumpDest (EthLib.Execution.Evm.validJumpDestinations code) o = true ∧
    EthLib.Execution.Evm.Logic.ByteAt code o 91 ∧
      EthLib.Execution.Evm.Logic.ByteAt code (o + 1) 95 ∧ EvmShakeSlhDsa.SlhDsa.Proofs.RetAt code (o + 2)
-/
#guard_msgs (whitespace := lax) in
#print EvmShakeSlhDsa.SlhDsa.Proofs.RejectAt

/--
info: def EvmShakeSlhDsa.SlhDsa.Proofs.PushAt : ByteArray → ℕ → Fin 33 → ℕ → Prop :=
fun code pc k x =>
  EthLib.Execution.Evm.Logic.ByteAt code pc (95 + (↑k).toUInt8) ∧
    EthLib.Execution.Evm.pushData code pc ↑k = EvmShakeSlhDsa.SlhDsa.Proofs.w256 x
-/
#guard_msgs (whitespace := lax) in
#print EvmShakeSlhDsa.SlhDsa.Proofs.PushAt

/--
info: def EvmShakeSlhDsa.SlhDsa.Proofs.JumpIfAt : ByteArray → ℕ → ℕ → Prop :=
fun code o dst => EvmShakeSlhDsa.SlhDsa.Proofs.PushAt code o 2 dst ∧ EthLib.Execution.Evm.Logic.ByteAt code (o + 3) 87
-/
#guard_msgs (whitespace := lax) in
#print EvmShakeSlhDsa.SlhDsa.Proofs.JumpIfAt

/--
info: def EvmShakeSlhDsa.SlhDsa.Proofs.RetAt : ByteArray → ℕ → Prop :=
fun code o =>
  EthLib.Execution.Evm.Logic.ByteAt code o 95 ∧
    EthLib.Execution.Evm.Logic.ByteAt code (o + 1) 82 ∧
      EvmShakeSlhDsa.SlhDsa.Proofs.PushAt code (o + 2) 1 32 ∧
        EthLib.Execution.Evm.Logic.ByteAt code (o + 4) 95 ∧ EthLib.Execution.Evm.Logic.ByteAt code (o + 5) 243
-/
#guard_msgs (whitespace := lax) in
#print EvmShakeSlhDsa.SlhDsa.Proofs.RetAt

/--
info: def EvmShakeSlhDsa.SlhDsa.Proofs.badLength : EthLib.Cryptography.SlhDsa.Plan → ℕ → Prop :=
fun p n =>
  if p.plusC = true then n ≠ EvmShakeSlhDsa.SlhDsa.Proofs.requiredBytes p
  else n < EvmShakeSlhDsa.SlhDsa.Proofs.requiredBytes p
-/
#guard_msgs (whitespace := lax) in
#print EvmShakeSlhDsa.SlhDsa.Proofs.badLength

/--
info: def EvmShakeSlhDsa.SlhDsa.Proofs.badGas : EthLib.Cryptography.SlhDsa.Plan → ℕ :=
fun p => if p.plusC = true then 40 else 37
-/
#guard_msgs (whitespace := lax) in
#print EvmShakeSlhDsa.SlhDsa.Proofs.badGas

/--
info: def EvmShakeSlhDsa.SlhDsa.Proofs.requiredBytes : EthLib.Cryptography.SlhDsa.Plan → ℕ :=
fun p => 2 * p.n + p.sigBytes + if p.plusC = true then 40 else 0
-/
#guard_msgs (whitespace := lax) in
#print EvmShakeSlhDsa.SlhDsa.Proofs.requiredBytes

/-! ## The codes -/

/--
info: def EvmShakeSlhDsa.SlhDsa.Proofs.leanSphincsCode : ByteArray :=
EthLib.Execution.Evm.Logic.NatCode.ofNat EvmShakeSlhDsa.SlhDsa.Proofs.leanSphincsNumber 1509
-/
#guard_msgs (whitespace := lax) in
#print EvmShakeSlhDsa.SlhDsa.Proofs.leanSphincsCode

/--
info: def EvmShakeSlhDsa.SlhDsa.Proofs.fipsBytecode : ℕ → ℕ → ByteArray :=
fun prefNum shakeOff =>
  (EthLib.Execution.Evm.Logic.NatCode.ofNat prefNum (shakeOff + 3141)).extract 0 (shakeOff + 3140) ++
    EvmShakeSlhDsa.Shake256.Proofs.permBytesAt (shakeOff + 3140)
-/
#guard_msgs (whitespace := lax) in
#print EvmShakeSlhDsa.SlhDsa.Proofs.fipsBytecode

/--
info: def EvmShakeSlhDsa.SlhDsa.Proofs.fips128sCode : ByteArray :=
EvmShakeSlhDsa.SlhDsa.Proofs.fipsBytecode EvmShakeSlhDsa.SlhDsa.Proofs.fips128sPrefixNumber
  EvmShakeSlhDsa.SlhDsa.Proofs.fips128sShakeOff
-/
#guard_msgs (whitespace := lax) in
#print EvmShakeSlhDsa.SlhDsa.Proofs.fips128sCode

/--
info: def EvmShakeSlhDsa.SlhDsa.Proofs.fips128fCode : ByteArray :=
EvmShakeSlhDsa.SlhDsa.Proofs.fipsBytecode EvmShakeSlhDsa.SlhDsa.Proofs.fips128fPrefixNumber
  EvmShakeSlhDsa.SlhDsa.Proofs.fips128fShakeOff
-/
#guard_msgs (whitespace := lax) in
#print EvmShakeSlhDsa.SlhDsa.Proofs.fips128fCode

/--
info: def EvmShakeSlhDsa.SlhDsa.Proofs.fips192sCode : ByteArray :=
EvmShakeSlhDsa.SlhDsa.Proofs.fipsBytecode EvmShakeSlhDsa.SlhDsa.Proofs.fips192sPrefixNumber
  EvmShakeSlhDsa.SlhDsa.Proofs.fips192sShakeOff
-/
#guard_msgs (whitespace := lax) in
#print EvmShakeSlhDsa.SlhDsa.Proofs.fips192sCode

/--
info: def EvmShakeSlhDsa.SlhDsa.Proofs.fips192fCode : ByteArray :=
EvmShakeSlhDsa.SlhDsa.Proofs.fipsBytecode EvmShakeSlhDsa.SlhDsa.Proofs.fips192fPrefixNumber
  EvmShakeSlhDsa.SlhDsa.Proofs.fips192fShakeOff
-/
#guard_msgs (whitespace := lax) in
#print EvmShakeSlhDsa.SlhDsa.Proofs.fips192fCode

/--
info: def EvmShakeSlhDsa.SlhDsa.Proofs.fips256sCode : ByteArray :=
EvmShakeSlhDsa.SlhDsa.Proofs.fipsBytecode EvmShakeSlhDsa.SlhDsa.Proofs.fips256sPrefixNumber
  EvmShakeSlhDsa.SlhDsa.Proofs.fips256sShakeOff
-/
#guard_msgs (whitespace := lax) in
#print EvmShakeSlhDsa.SlhDsa.Proofs.fips256sCode

/--
info: def EvmShakeSlhDsa.SlhDsa.Proofs.fips256fCode : ByteArray :=
EvmShakeSlhDsa.SlhDsa.Proofs.fipsBytecode EvmShakeSlhDsa.SlhDsa.Proofs.fips256fPrefixNumber
  EvmShakeSlhDsa.SlhDsa.Proofs.fips256fShakeOff
-/
#guard_msgs (whitespace := lax) in
#print EvmShakeSlhDsa.SlhDsa.Proofs.fips256fCode

/--
info: def EvmShakeSlhDsa.SlhDsa.Proofs.profile128s : EthLib.Cryptography.SlhDsa.Profile :=
EthLib.Cryptography.SlhDsa.Profile.fips EthLib.Cryptography.SlhDsa.shake128s
  EvmShakeSlhDsa.SlhDsa.Proofs.profile128s._proof_1
-/
#guard_msgs (whitespace := lax) in
#print EvmShakeSlhDsa.SlhDsa.Proofs.profile128s

/--
info: def EvmShakeSlhDsa.SlhDsa.Proofs.profile128f : EthLib.Cryptography.SlhDsa.Profile :=
EthLib.Cryptography.SlhDsa.Profile.fips EthLib.Cryptography.SlhDsa.shake128f
  EvmShakeSlhDsa.SlhDsa.Proofs.profile128f._proof_1
-/
#guard_msgs (whitespace := lax) in
#print EvmShakeSlhDsa.SlhDsa.Proofs.profile128f

/--
info: def EvmShakeSlhDsa.SlhDsa.Proofs.profile192s : EthLib.Cryptography.SlhDsa.Profile :=
EthLib.Cryptography.SlhDsa.Profile.fips EthLib.Cryptography.SlhDsa.shake192s
  EvmShakeSlhDsa.SlhDsa.Proofs.profile192s._proof_1
-/
#guard_msgs (whitespace := lax) in
#print EvmShakeSlhDsa.SlhDsa.Proofs.profile192s

/--
info: def EvmShakeSlhDsa.SlhDsa.Proofs.profile192f : EthLib.Cryptography.SlhDsa.Profile :=
EthLib.Cryptography.SlhDsa.Profile.fips EthLib.Cryptography.SlhDsa.shake192f
  EvmShakeSlhDsa.SlhDsa.Proofs.profile192f._proof_1
-/
#guard_msgs (whitespace := lax) in
#print EvmShakeSlhDsa.SlhDsa.Proofs.profile192f

/--
info: def EvmShakeSlhDsa.SlhDsa.Proofs.profile256s : EthLib.Cryptography.SlhDsa.Profile :=
EthLib.Cryptography.SlhDsa.Profile.fips EthLib.Cryptography.SlhDsa.shake256s
  EvmShakeSlhDsa.SlhDsa.Proofs.profile256s._proof_1
-/
#guard_msgs (whitespace := lax) in
#print EvmShakeSlhDsa.SlhDsa.Proofs.profile256s

/--
info: def EvmShakeSlhDsa.SlhDsa.Proofs.profile256f : EthLib.Cryptography.SlhDsa.Profile :=
EthLib.Cryptography.SlhDsa.Profile.fips EthLib.Cryptography.SlhDsa.shake256f
  EvmShakeSlhDsa.SlhDsa.Proofs.profile256f._proof_1
-/
#guard_msgs (whitespace := lax) in
#print EvmShakeSlhDsa.SlhDsa.Proofs.profile256f

/--
info: def EvmShakeSlhDsa.SlhDsa.Proofs.verifiedBytecode : EthLib.Cryptography.SlhDsa.Profile → ByteArray :=
fun x =>
  match x with
  | EthLib.Cryptography.SlhDsa.Profile.leanSphincs => EvmShakeSlhDsa.SlhDsa.Proofs.leanSphincsCode
  | EthLib.Cryptography.SlhDsa.Profile.fips p valid =>
    match p.n, p.d with
    | 16, 7 => EvmShakeSlhDsa.SlhDsa.Proofs.fips128sCode
    | 16, 22 => EvmShakeSlhDsa.SlhDsa.Proofs.fips128fCode
    | 24, 7 => EvmShakeSlhDsa.SlhDsa.Proofs.fips192sCode
    | 24, 22 => EvmShakeSlhDsa.SlhDsa.Proofs.fips192fCode
    | 32, 8 => EvmShakeSlhDsa.SlhDsa.Proofs.fips256sCode
    | x, x_1 => EvmShakeSlhDsa.SlhDsa.Proofs.fips256fCode
-/
#guard_msgs (whitespace := lax) in
#print EvmShakeSlhDsa.SlhDsa.Proofs.verifiedBytecode

/--
info: def EvmShakeSlhDsa.Shake256.Proofs.xofBytecode : ByteArray :=
EvmShakeSlhDsa.Shake256.Proofs.runtimePrefix.extract 0 3188 ++ EvmShakeSlhDsa.Shake256.Proofs.permBytesAt 3188
-/
#guard_msgs (whitespace := lax) in
#print EvmShakeSlhDsa.Shake256.Proofs.xofBytecode

/--
info: def EvmShakeSlhDsa.ctorBytes : ℕ → ByteArray :=
fun size =>
  {
    data :=
      #[97, (size / 256).toUInt8, size.toUInt8, 96, 14, 96, 0, 57, 97, (size / 256).toUInt8, size.toUInt8, 96, 0, 243] }
-/
#guard_msgs (whitespace := lax) in
#print EvmShakeSlhDsa.ctorBytes

/--
info: def EvmShakeSlhDsa.initCode : ByteArray → ByteArray :=
fun runtime => EvmShakeSlhDsa.ctorBytes runtime.size ++ runtime
-/
#guard_msgs (whitespace := lax) in
#print EvmShakeSlhDsa.initCode

/-! ## The gas -/

/--
info: def EvmShakeSlhDsa.SlhDsa.Proofs.leanSphincsMaxGas : ℕ :=
284641
-/
#guard_msgs (whitespace := lax) in
#print EvmShakeSlhDsa.SlhDsa.Proofs.leanSphincsMaxGas

/--
info: def EvmShakeSlhDsa.SlhDsa.Proofs.leanSphincsGas : ℕ → ℕ :=
fun size =>
  EvmShakeSlhDsa.SlhDsa.Proofs.verifierGas
    (EthLib.Cryptography.SlhDsa.plan EthLib.Cryptography.SlhDsa.Profile.leanSphincs)
    (EvmShakeSlhDsa.SlhDsa.Proofs.messageSize
      (EthLib.Cryptography.SlhDsa.plan EthLib.Cryptography.SlhDsa.Profile.leanSphincs) size)
-/
#guard_msgs (whitespace := lax) in
#print EvmShakeSlhDsa.SlhDsa.Proofs.leanSphincsGas

/--
info: def EvmShakeSlhDsa.SlhDsa.Proofs.fips128sGas : ℕ → ℕ :=
fun size =>
  EvmShakeSlhDsa.SlhDsa.Proofs.verifierGas (EthLib.Cryptography.SlhDsa.plan EvmShakeSlhDsa.SlhDsa.Proofs.profile128s)
    (EvmShakeSlhDsa.SlhDsa.Proofs.messageSize (EthLib.Cryptography.SlhDsa.plan EvmShakeSlhDsa.SlhDsa.Proofs.profile128s)
      size)
-/
#guard_msgs (whitespace := lax) in
#print EvmShakeSlhDsa.SlhDsa.Proofs.fips128sGas

/--
info: def EvmShakeSlhDsa.SlhDsa.Proofs.fips128fGas : ℕ → ℕ :=
fun size =>
  EvmShakeSlhDsa.SlhDsa.Proofs.verifierGas (EthLib.Cryptography.SlhDsa.plan EvmShakeSlhDsa.SlhDsa.Proofs.profile128f)
    (EvmShakeSlhDsa.SlhDsa.Proofs.messageSize (EthLib.Cryptography.SlhDsa.plan EvmShakeSlhDsa.SlhDsa.Proofs.profile128f)
      size)
-/
#guard_msgs (whitespace := lax) in
#print EvmShakeSlhDsa.SlhDsa.Proofs.fips128fGas

/--
info: def EvmShakeSlhDsa.SlhDsa.Proofs.fips192sGas : ℕ → ℕ :=
fun size =>
  EvmShakeSlhDsa.SlhDsa.Proofs.verifierGas (EthLib.Cryptography.SlhDsa.plan EvmShakeSlhDsa.SlhDsa.Proofs.profile192s)
    (EvmShakeSlhDsa.SlhDsa.Proofs.messageSize (EthLib.Cryptography.SlhDsa.plan EvmShakeSlhDsa.SlhDsa.Proofs.profile192s)
      size)
-/
#guard_msgs (whitespace := lax) in
#print EvmShakeSlhDsa.SlhDsa.Proofs.fips192sGas

/--
info: def EvmShakeSlhDsa.SlhDsa.Proofs.fips192fGas : ℕ → ℕ :=
fun size =>
  EvmShakeSlhDsa.SlhDsa.Proofs.verifierGas (EthLib.Cryptography.SlhDsa.plan EvmShakeSlhDsa.SlhDsa.Proofs.profile192f)
    (EvmShakeSlhDsa.SlhDsa.Proofs.messageSize (EthLib.Cryptography.SlhDsa.plan EvmShakeSlhDsa.SlhDsa.Proofs.profile192f)
      size)
-/
#guard_msgs (whitespace := lax) in
#print EvmShakeSlhDsa.SlhDsa.Proofs.fips192fGas

/--
info: def EvmShakeSlhDsa.SlhDsa.Proofs.fips256sGas : ℕ → ℕ :=
fun size =>
  EvmShakeSlhDsa.SlhDsa.Proofs.verifierGas (EthLib.Cryptography.SlhDsa.plan EvmShakeSlhDsa.SlhDsa.Proofs.profile256s)
    (EvmShakeSlhDsa.SlhDsa.Proofs.messageSize (EthLib.Cryptography.SlhDsa.plan EvmShakeSlhDsa.SlhDsa.Proofs.profile256s)
      size)
-/
#guard_msgs (whitespace := lax) in
#print EvmShakeSlhDsa.SlhDsa.Proofs.fips256sGas

/--
info: def EvmShakeSlhDsa.SlhDsa.Proofs.fips256fGas : ℕ → ℕ :=
fun size =>
  EvmShakeSlhDsa.SlhDsa.Proofs.verifierGas (EthLib.Cryptography.SlhDsa.plan EvmShakeSlhDsa.SlhDsa.Proofs.profile256f)
    (EvmShakeSlhDsa.SlhDsa.Proofs.messageSize (EthLib.Cryptography.SlhDsa.plan EvmShakeSlhDsa.SlhDsa.Proofs.profile256f)
      size)
-/
#guard_msgs (whitespace := lax) in
#print EvmShakeSlhDsa.SlhDsa.Proofs.fips256fGas

/--
info: def EvmShakeSlhDsa.SlhDsa.Proofs.verifierGas : EthLib.Cryptography.SlhDsa.Plan →
  ℕ → optParam (ℕ → ℕ → ℕ) EvmShakeSlhDsa.SlhDsa.Proofs.shakeFee → ℕ :=
fun p n cost =>
  40 + EvmShakeSlhDsa.SlhDsa.Proofs.startGas p cost n + EvmShakeSlhDsa.SlhDsa.Proofs.forsGas p cost +
      EvmShakeSlhDsa.SlhDsa.Proofs.htGas p cost +
    EvmShakeSlhDsa.SlhDsa.Proofs.finishGas p.n
-/
#guard_msgs (whitespace := lax) in
#print EvmShakeSlhDsa.SlhDsa.Proofs.verifierGas

/--
info: def EvmShakeSlhDsa.SlhDsa.Proofs.shakeFee : ℕ → ℕ → ℕ :=
fun m n =>
  have absorb := 54580 * (m / 136) + 54573 + 3 * EthLib.Execution.Evm.wordCount (m % 136);
  have take := fun x => if x < 136 then 19 + 3 * EthLib.Execution.Evm.wordCount x else 30;
  have more := fun x => if x < 136 then 0 else if x = 136 then 58 else 52369;
  have pass := fun x => 2036 + take x + more x;
  have squeeze :=
    if n = 0 then 23
    else
      have j := (n - 1) / 136;
      54435 * j + pass (n - 136 * j);
  110 + absorb + squeeze + 9
-/
#guard_msgs (whitespace := lax) in
#print EvmShakeSlhDsa.SlhDsa.Proofs.shakeFee

/--
info: def EvmShakeSlhDsa.SlhDsa.Proofs.htGas : EthLib.Cryptography.SlhDsa.Plan → (ℕ → ℕ → ℕ) → ℕ :=
fun p cost => 1 + EvmShakeSlhDsa.SlhDsa.Proofs.prefixSum (EvmShakeSlhDsa.SlhDsa.Proofs.layerGas p cost) p.hs.length
-/
#guard_msgs (whitespace := lax) in
#print EvmShakeSlhDsa.SlhDsa.Proofs.htGas

/--
info: def EvmShakeSlhDsa.SlhDsa.Proofs.layerGas : EthLib.Cryptography.SlhDsa.Plan → (ℕ → ℕ → ℕ) → ℕ → ℕ :=
fun p cost l =>
  260 + EvmShakeSlhDsa.SlhDsa.Proofs.wotsGas p cost +
    EvmShakeSlhDsa.SlhDsa.Proofs.layerHeight p l * EvmShakeSlhDsa.SlhDsa.Proofs.climbGas p cost 2
-/
#guard_msgs (whitespace := lax) in
#print EvmShakeSlhDsa.SlhDsa.Proofs.layerGas

/--
info: def EvmShakeSlhDsa.SlhDsa.Proofs.wotsGas : EthLib.Cryptography.SlhDsa.Plan → (ℕ → ℕ → ℕ) → ℕ :=
fun p cost => 1 + EvmShakeSlhDsa.SlhDsa.Proofs.prepGas p cost + EvmShakeSlhDsa.SlhDsa.Proofs.wotsLoopGas p cost
-/
#guard_msgs (whitespace := lax) in
#print EvmShakeSlhDsa.SlhDsa.Proofs.wotsGas

/--
info: def EvmShakeSlhDsa.SlhDsa.Proofs.wotsLoopGas : EthLib.Cryptography.SlhDsa.Plan → (ℕ → ℕ → ℕ) → ℕ :=
fun p cost =>
  8 + p.chains * 202 + EvmShakeSlhDsa.SlhDsa.Proofs.stepBound p * EvmShakeSlhDsa.SlhDsa.Proofs.chainGas p cost +
    EvmShakeSlhDsa.SlhDsa.Proofs.compressGas p cost 1 (p.chains * p.n)
-/
#guard_msgs (whitespace := lax) in
#print EvmShakeSlhDsa.SlhDsa.Proofs.wotsLoopGas

/--
info: def EvmShakeSlhDsa.SlhDsa.Proofs.stepBound : EthLib.Cryptography.SlhDsa.Plan → ℕ :=
fun p => if p.plusC = true then 15 * p.chains - 375 else 15 * p.chains
-/
#guard_msgs (whitespace := lax) in
#print EvmShakeSlhDsa.SlhDsa.Proofs.stepBound

/--
info: def EvmShakeSlhDsa.SlhDsa.Proofs.wotsItemGas : EthLib.Cryptography.SlhDsa.Plan → (ℕ → ℕ → ℕ) → ℕ → ℕ :=
fun p cost d => 97 + (15 - d) * EvmShakeSlhDsa.SlhDsa.Proofs.chainGas p cost + 30
-/
#guard_msgs (whitespace := lax) in
#print EvmShakeSlhDsa.SlhDsa.Proofs.wotsItemGas

/--
info: def EvmShakeSlhDsa.SlhDsa.Proofs.chainSteps : EthLib.Cryptography.SlhDsa.Bytes → ℕ → ℕ :=
fun xs k => EvmShakeSlhDsa.SlhDsa.Proofs.prefixSum (fun i => 15 - EthLib.Cryptography.SlhDsa.baseDigit xs 4 i) k
-/
#guard_msgs (whitespace := lax) in
#print EvmShakeSlhDsa.SlhDsa.Proofs.chainSteps

/--
info: def EvmShakeSlhDsa.SlhDsa.Proofs.prefixSum : (ℕ → ℕ) → ℕ → ℕ :=
fun f x => Nat.brecOn x (EvmShakeSlhDsa.SlhDsa.Proofs.prefixSum._f f)
-/
#guard_msgs (whitespace := lax) in
#print EvmShakeSlhDsa.SlhDsa.Proofs.prefixSum

/--
info: def EvmShakeSlhDsa.SlhDsa.Proofs.chainGas : EthLib.Cryptography.SlhDsa.Plan → (ℕ → ℕ → ℕ) → ℕ :=
fun p cost =>
  29 + EvmShakeSlhDsa.SlhDsa.Proofs.addrGas 0 2240 2272 + 15 + EvmShakeSlhDsa.SlhDsa.Proofs.thGas p cost p.n + 30
-/
#guard_msgs (whitespace := lax) in
#print EvmShakeSlhDsa.SlhDsa.Proofs.chainGas

/--
info: def EvmShakeSlhDsa.SlhDsa.Proofs.climbGas : EthLib.Cryptography.SlhDsa.Plan → (ℕ → ℕ → ℕ) → ℕ → ℕ :=
fun p cost t =>
  88 + 37 + EvmShakeSlhDsa.SlhDsa.Proofs.addrGas t 2208 2176 + EvmShakeSlhDsa.SlhDsa.Proofs.thGas p cost (2 * p.n) + 37
-/
#guard_msgs (whitespace := lax) in
#print EvmShakeSlhDsa.SlhDsa.Proofs.climbGas

/--
info: def EvmShakeSlhDsa.Shake256.Proofs.xofCost : ℕ → ℕ → ℕ :=
fun l n =>
  EvmShakeSlhDsa.Shake256.Proofs.headCost l +
      EvmShakeSlhDsa.Shake256.Proofs.shakeCost (EvmShakeSlhDsa.Shake256.Proofs.high 0 8192 l) l 8192 n +
    9
-/
#guard_msgs (whitespace := lax) in
#print EvmShakeSlhDsa.Shake256.Proofs.xofCost

/--
info: def EvmShakeSlhDsa.initCodeGas : ℕ → ℕ :=
fun size => 18 + 6 * EthLib.Execution.Evm.wordCount size + EthLib.Execution.Evm.wordCount size ^ 2 / 512
-/
#guard_msgs (whitespace := lax) in
#print EvmShakeSlhDsa.initCodeGas

/-! ## The gas bounds at a 32-byte message and the definitions under `verifierGas` -/

/--
info: EvmShakeSlhDsa.SlhDsa.Proofs.fips128sGas_7920 : EvmShakeSlhDsa.SlhDsa.Proofs.fips128sGas 7920 = 225635699
-/
#guard_msgs (whitespace := lax) in
#check @EvmShakeSlhDsa.SlhDsa.Proofs.fips128sGas_7920

/--
info: EvmShakeSlhDsa.SlhDsa.Proofs.fips128fGas_17152 : EvmShakeSlhDsa.SlhDsa.Proofs.fips128fGas 17152 = 681773161
-/
#guard_msgs (whitespace := lax) in
#check @EvmShakeSlhDsa.SlhDsa.Proofs.fips128fGas_17152

/--
info: EvmShakeSlhDsa.SlhDsa.Proofs.fips192sGas_16304 : EvmShakeSlhDsa.SlhDsa.Proofs.fips192sGas 16304 = 327556665
-/
#guard_msgs (whitespace := lax) in
#check @EvmShakeSlhDsa.SlhDsa.Proofs.fips192sGas_16304

/--
info: EvmShakeSlhDsa.SlhDsa.Proofs.fips192fGas_35744 : EvmShakeSlhDsa.SlhDsa.Proofs.fips192fGas 35744 = 992703228
-/
#guard_msgs (whitespace := lax) in
#check @EvmShakeSlhDsa.SlhDsa.Proofs.fips192fGas_35744

/--
info: EvmShakeSlhDsa.SlhDsa.Proofs.fips256sGas_29888 : EvmShakeSlhDsa.SlhDsa.Proofs.fips256sGas 29888 = 488681452
-/
#guard_msgs (whitespace := lax) in
#check @EvmShakeSlhDsa.SlhDsa.Proofs.fips256sGas_29888

/--
info: EvmShakeSlhDsa.SlhDsa.Proofs.fips256fGas_49952 : EvmShakeSlhDsa.SlhDsa.Proofs.fips256fGas 49952 = 1014244651
-/
#guard_msgs (whitespace := lax) in
#check @EvmShakeSlhDsa.SlhDsa.Proofs.fips256fGas_49952

/--
info: EvmShakeSlhDsa.SlhDsa.Proofs.prefixSum.eq_1 : ∀ (f : ℕ → ℕ), EvmShakeSlhDsa.SlhDsa.Proofs.prefixSum f 0 = 0
-/
#guard_msgs (whitespace := lax) in
#check @EvmShakeSlhDsa.SlhDsa.Proofs.prefixSum.eq_1

/--
info: EvmShakeSlhDsa.SlhDsa.Proofs.prefixSum.eq_2 : ∀ (f : ℕ → ℕ) (k : ℕ),
  EvmShakeSlhDsa.SlhDsa.Proofs.prefixSum f k.succ = EvmShakeSlhDsa.SlhDsa.Proofs.prefixSum f k + f k
-/
#guard_msgs (whitespace := lax) in
#check @EvmShakeSlhDsa.SlhDsa.Proofs.prefixSum.eq_2

/--
info: EvmShakeSlhDsa.SlhDsa.Proofs.frameGas.eq_1 : ∀ (a : ℕ), EvmShakeSlhDsa.SlhDsa.Proofs.frameGas a [] = 0
-/
#guard_msgs (whitespace := lax) in
#check @EvmShakeSlhDsa.SlhDsa.Proofs.frameGas.eq_1

/--
info: EvmShakeSlhDsa.SlhDsa.Proofs.frameGas.eq_2 : ∀ (a : ℕ) (v : UInt8) (tail : List UInt8),
  EvmShakeSlhDsa.SlhDsa.Proofs.frameGas a (v :: tail) =
    EvmShakeSlhDsa.SlhDsa.Proofs.byteGas a v + EvmShakeSlhDsa.SlhDsa.Proofs.frameGas (a + 1) tail
-/
#guard_msgs (whitespace := lax) in
#check @EvmShakeSlhDsa.SlhDsa.Proofs.frameGas.eq_2

/--
info: def EvmShakeSlhDsa.SlhDsa.Proofs.startGas : EthLib.Cryptography.SlhDsa.Plan → (ℕ → ℕ → ℕ) → ℕ → ℕ :=
fun p cost n =>
  (if p.plusC = true then 24 else 21) + EvmShakeSlhDsa.SlhDsa.Proofs.bufferGas p n +
      EvmShakeSlhDsa.SlhDsa.Proofs.msgHashGas p cost n +
    65
-/
#guard_msgs (whitespace := lax) in
#print EvmShakeSlhDsa.SlhDsa.Proofs.startGas

/--
info: def EvmShakeSlhDsa.SlhDsa.Proofs.bufferGas : EthLib.Cryptography.SlhDsa.Plan → ℕ → ℕ :=
fun p n =>
  9 + EvmShakeSlhDsa.SlhDsa.Proofs.copyCost 0 9216 p.n +
          (8 +
            EvmShakeSlhDsa.SlhDsa.Proofs.copyCost (EthLib.Execution.Evm.ceil32 (9216 + p.n)) (9216 + p.n) (2 * p.n)) +
        EvmShakeSlhDsa.SlhDsa.Proofs.frameGas (9216 + 3 * p.n) p.frame +
      14 +
    EvmShakeSlhDsa.SlhDsa.Proofs.copyCost
      (EthLib.Execution.Evm.ceil32 (9216 + EvmShakeSlhDsa.SlhDsa.Proofs.headerSize p))
      (9216 + EvmShakeSlhDsa.SlhDsa.Proofs.headerSize p) n
-/
#guard_msgs (whitespace := lax) in
#print EvmShakeSlhDsa.SlhDsa.Proofs.bufferGas

/--
info: def EvmShakeSlhDsa.SlhDsa.Proofs.msgHashGas : EthLib.Cryptography.SlhDsa.Plan → (ℕ → ℕ → ℕ) → ℕ → ℕ :=
fun p cost n =>
  if p.plusC = true then 12 + EthLib.Execution.Evm.keccak256Cost (EvmShakeSlhDsa.SlhDsa.Proofs.w256 120)
  else 38 + cost (EvmShakeSlhDsa.SlhDsa.Proofs.headerSize p + n) p.mb
-/
#guard_msgs (whitespace := lax) in
#print EvmShakeSlhDsa.SlhDsa.Proofs.msgHashGas

/--
info: def EvmShakeSlhDsa.SlhDsa.Proofs.fixedSize : EthLib.Cryptography.SlhDsa.Plan → ℕ :=
fun p => 2 * p.n + p.sigBytes
-/
#guard_msgs (whitespace := lax) in
#print EvmShakeSlhDsa.SlhDsa.Proofs.fixedSize

/--
info: def EvmShakeSlhDsa.SlhDsa.Proofs.headerSize : EthLib.Cryptography.SlhDsa.Plan → ℕ :=
fun p => 3 * p.n + p.frame.length
-/
#guard_msgs (whitespace := lax) in
#print EvmShakeSlhDsa.SlhDsa.Proofs.headerSize

/--
info: def EvmShakeSlhDsa.SlhDsa.Proofs.forsGas : EthLib.Cryptography.SlhDsa.Plan → (ℕ → ℕ → ℕ) → ℕ :=
fun p cost =>
  18 + p.k * (EvmShakeSlhDsa.SlhDsa.Proofs.treeGas p cost + 75) +
    EvmShakeSlhDsa.SlhDsa.Proofs.compressGas p cost 4 (p.k * p.n)
-/
#guard_msgs (whitespace := lax) in
#print EvmShakeSlhDsa.SlhDsa.Proofs.forsGas

/--
info: def EvmShakeSlhDsa.SlhDsa.Proofs.treeGas : EthLib.Cryptography.SlhDsa.Plan → (ℕ → ℕ → ℕ) → ℕ :=
fun p cost =>
  78 + EvmShakeSlhDsa.SlhDsa.Proofs.addrGas 3 0 2176 + 36 + EvmShakeSlhDsa.SlhDsa.Proofs.thGas p cost p.n + 1 + 14 + 9 +
      p.a * EvmShakeSlhDsa.SlhDsa.Proofs.climbGas p cost 3 +
    1
-/
#guard_msgs (whitespace := lax) in
#print EvmShakeSlhDsa.SlhDsa.Proofs.treeGas

/--
info: def EvmShakeSlhDsa.SlhDsa.Proofs.compressGas : EthLib.Cryptography.SlhDsa.Plan → (ℕ → ℕ → ℕ) → ℕ → ℕ → ℕ :=
fun p cost t len =>
  EvmShakeSlhDsa.SlhDsa.Proofs.addrGas t 0 0 + (12 + 3 * EthLib.Execution.Evm.wordCount len) +
      EvmShakeSlhDsa.SlhDsa.Proofs.thGas p cost len +
    9
-/
#guard_msgs (whitespace := lax) in
#print EvmShakeSlhDsa.SlhDsa.Proofs.compressGas

/--
info: def EvmShakeSlhDsa.SlhDsa.Proofs.prepGas : EthLib.Cryptography.SlhDsa.Plan → (ℕ → ℕ → ℕ) → ℕ :=
fun p cost => if p.plusC = true then EvmShakeSlhDsa.SlhDsa.Proofs.encodeGas cost + 4592 else 55 + 226 * p.n
-/
#guard_msgs (whitespace := lax) in
#print EvmShakeSlhDsa.SlhDsa.Proofs.prepGas

/--
info: def EvmShakeSlhDsa.SlhDsa.Proofs.encodeGas : (ℕ → ℕ → ℕ) → ℕ :=
fun cost =>
  EvmShakeSlhDsa.SlhDsa.Proofs.addrGas 7 0 0 + 15 + 36 +
      EvmShakeSlhDsa.SlhDsa.Proofs.thGas
        (EthLib.Cryptography.SlhDsa.plan EthLib.Cryptography.SlhDsa.Profile.leanSphincs) cost 24 +
    1
-/
#guard_msgs (whitespace := lax) in
#print EvmShakeSlhDsa.SlhDsa.Proofs.encodeGas

/--
info: def EvmShakeSlhDsa.SlhDsa.Proofs.layerHeight : EthLib.Cryptography.SlhDsa.Plan → ℕ → ℕ :=
fun p l => if p.plusC = true then if l < 2 then 5 else 20 else p.leafBits
-/
#guard_msgs (whitespace := lax) in
#print EvmShakeSlhDsa.SlhDsa.Proofs.layerHeight

/--
info: def EvmShakeSlhDsa.SlhDsa.Proofs.thGas : EthLib.Cryptography.SlhDsa.Plan → (ℕ → ℕ → ℕ) → ℕ → ℕ :=
fun p cost len =>
  have n := p.n + p.aw + len;
  17 +
    if p.plusC = true then 24 + EthLib.Execution.Evm.keccak256Cost (EvmShakeSlhDsa.SlhDsa.Proofs.w256 n)
    else 48 + cost n p.n
-/
#guard_msgs (whitespace := lax) in
#print EvmShakeSlhDsa.SlhDsa.Proofs.thGas

/--
info: def EvmShakeSlhDsa.SlhDsa.Proofs.frameGas : ℕ → EthLib.Cryptography.SlhDsa.Bytes → ℕ :=
fun a x => List.brecOn (motive := fun x => ℕ → ℕ) x EvmShakeSlhDsa.SlhDsa.Proofs.frameGas._f a
-/
#guard_msgs (whitespace := lax) in
#print EvmShakeSlhDsa.SlhDsa.Proofs.frameGas

/--
info: def EvmShakeSlhDsa.SlhDsa.Proofs.copyCost : ℕ → ℕ → ℕ → ℕ :=
fun old a n =>
  3 + 3 * EthLib.Execution.Evm.wordCount n +
    (EthLib.Execution.Evm.extendMemory old
        [(EvmShakeSlhDsa.SlhDsa.Proofs.w256 a, EvmShakeSlhDsa.SlhDsa.Proofs.w256 n)]).cost
-/
#guard_msgs (whitespace := lax) in
#print EvmShakeSlhDsa.SlhDsa.Proofs.copyCost

/--
info: def EvmShakeSlhDsa.SlhDsa.Proofs.addrGas : ℕ → ℕ → ℕ → ℕ :=
fun t r s =>
  27 + EvmShakeSlhDsa.SlhDsa.Proofs.tagGas t + 3 + EvmShakeSlhDsa.SlhDsa.Proofs.keyGas t +
          EvmShakeSlhDsa.SlhDsa.Proofs.opGas r +
        9 +
      EvmShakeSlhDsa.SlhDsa.Proofs.opGas s +
    23
-/
#guard_msgs (whitespace := lax) in
#print EvmShakeSlhDsa.SlhDsa.Proofs.addrGas

/--
info: def EvmShakeSlhDsa.SlhDsa.Proofs.tagGas : ℕ → ℕ :=
fun t => if t = 0 then 2 else 3
-/
#guard_msgs (whitespace := lax) in
#print EvmShakeSlhDsa.SlhDsa.Proofs.tagGas

/--
info: def EvmShakeSlhDsa.SlhDsa.Proofs.keyGas : ℕ → ℕ :=
fun t => if t = 2 then 0 else 15
-/
#guard_msgs (whitespace := lax) in
#print EvmShakeSlhDsa.SlhDsa.Proofs.keyGas

/--
info: def EvmShakeSlhDsa.SlhDsa.Proofs.opGas : ℕ → ℕ :=
fun r => if r = 0 then 2 else 6
-/
#guard_msgs (whitespace := lax) in
#print EvmShakeSlhDsa.SlhDsa.Proofs.opGas

/--
info: def EvmShakeSlhDsa.SlhDsa.Proofs.byteGas : ℕ → UInt8 → ℕ :=
fun a v =>
  (if v = 0 then 8 else 9) +
    (EthLib.Execution.Evm.extendMemory (EthLib.Execution.Evm.ceil32 a) [(EvmShakeSlhDsa.SlhDsa.Proofs.w256 a, 1)]).cost
-/
#guard_msgs (whitespace := lax) in
#print EvmShakeSlhDsa.SlhDsa.Proofs.byteGas

/--
info: def EvmShakeSlhDsa.SlhDsa.Proofs.finishGas : ℕ → ℕ :=
fun n => 26 + 2 * EvmShakeSlhDsa.SlhDsa.Proofs.shrGas n
-/
#guard_msgs (whitespace := lax) in
#print EvmShakeSlhDsa.SlhDsa.Proofs.finishGas

/--
info: def EvmShakeSlhDsa.SlhDsa.Proofs.shrGas : ℕ → ℕ :=
fun n => if n = 32 then 5 else 6
-/
#guard_msgs (whitespace := lax) in
#print EvmShakeSlhDsa.SlhDsa.Proofs.shrGas

/--
info: @[reducible] def EvmShakeSlhDsa.SlhDsa.Proofs.w256 : ℕ → EthLib.Base.U256 :=
fun n => BitVec.ofNat 256 n
-/
#guard_msgs (whitespace := lax) in
#print EvmShakeSlhDsa.SlhDsa.Proofs.w256

/-! ## The bytes of the codes -/

/--
info: def EvmShakeSlhDsa.SlhDsa.Proofs.leanSphincsNumber : ℕ :=
EthLib.Execution.Evm.Logic.NatCode.ofWords
  (have y :=
    have y :=
      have y :=
        [37251106365311337916236316833546341591033520445974381033528132080835258618935,
          43888483282968956525032132082061513626907057069458069564666065043428599750676,
          623752236512676766914135941454095504653401673314104056118876838973374816257,
          623756550104535197659280893063393369210091871216753172161435436884481277952,
          161356189252177591060942972890222411149317245958306674923166182343794728,
          43884673653290388624119529108911363938107441637301561294154936429773158634070];
      10571207344731997549355428310168054563612466776448388694249533841925070937953 ::
        11686308672794351467910419235899214773130721797624223042745958014584556161248 ::
          37261067360227234364133221824432646527158621026256409605013115724314603249928 ::
            86989612043565025004769293626579857646897525896326658996731943821301124235264 ::
              8747135119312007094059856508009509697541881501736980 ::
                43141283099613151261113536639552293152177727735929662680563467742291972655264 :: y;
    have y :=
      145551028161800819742155945536719347122489424692397005277947864534929658459 ::
        43889808418259767554020508312299782210269184186172354597572324156359804258560 ::
          36639777294378403302959791804791286208832176632801191651230125062536341028945 ::
            43876935008907282620955460356723293824833385260442624864214824950379092922720 ::
              491846108460905024390000109094731955234028339560819617797261417625389457428 ::
                623752236510741500942008390381752556315632185632906143218389109174834325531 :: y;
    43880201321657666932714482613735572090380165556897824091276110501737426067538 ::
      43428003693666461104606547516367967096274932964817566489828763128953015637089 ::
        4184462256169484285190847347190112356153144511340488314372035098516958822481 ::
          12836200873697839056601630808678875302872315480888101611349468258032976658432 ::
            2239266590543873816079323266050434482570721664444666975 ::
              43919995955829942607633968613588361572477252337266017524747906398954079740168 :: y;
  have y :=
    have y :=
      43888483283076767343904248307651761142395544734727533079370856864829676806426 ::
        97846273671499018933432560845314333658445019183900927672777802148405338376 ::
          58041595779928579655321891230869560183047968122375629347074582329933984628736 ::
            8747135119312007094059987884652528722332314083807511 ::
              43920065701211967864687559477699930062207964739079399877709329162160867139842 ::
                6486691587965338868104568551119715642894172288277280330935039593593616532201 :: y;
    43458028689027843557827159065983484082406073638784828527710002454771819186784 ::
      9217681478123493299824767332306838522513464046933129336218877810931128163937 ::
        3958299054818430576125499682731743115434777984584132601726534922572057296977 ::
          43605972537336034948564255703502159410779988763615644213552841214137561258775 ::
            43011028264918355669614458856597403455214349166600089402643355408647158040024 ::
              39060284074641298129179888791679783321274805414547756961794081552235331739668 :: y;
  have y :=
    37261107368263789576371378994261191820711629895452129470047248070251884601426 ::
      43528713972989374477124029659331087903707658998648873405984720150075659014496 ::
        43472168294276791292323707217759066800324424997938909610359216762438692112993 ::
          4184462256169689973261339157066942078606928403170081934909392552881312497430 ::
            43889808418263467869952695942421522551198257715202307212493668019715811835904 ::
              2239266590543873816079323266050434518392132335182667858 :: y;
  417060894228 ::
    9669960572960778447458434454861022949288227641369435802263614502143084286816 ::
      49021421955442026276300680837720828023707295099415688758157847387057227321441 ::
        16402216743061852159085572596913520057114657021611051189533547678876840305736 ::
          37711986670854182634847024815187487768366852464925595397390609103854131565408 ::
            53544550872633753273667390183398959107220593932590829952888508135878061787648 :: y)
-/
#guard_msgs (whitespace := lax) in
#print EvmShakeSlhDsa.SlhDsa.Proofs.leanSphincsNumber

/--
info: def EvmShakeSlhDsa.SlhDsa.Proofs.fips128sPrefixNumber : ℕ :=
EthLib.Execution.Evm.Logic.NatCode.ofWords
  (have y :=
    have y :=
      have y :=
        have y :=
          have y :=
            [58078022991438968658106878280469104222269211309687690553820694653727676563200,
              452306550072352587119688115124629207707093118031147146441386571713016991840,
              14524173047112996777284868059236509344997694267139384226877029425118732944992,
              43887158147491229676657582647616850546100227475757163776190798675443877695765,
              43904909601138167828697306375605816782838164961843819326227628208297038534235];
          43450499015841886248401443285899112676872286247683115314650215345089853521686 ::
            10574138709069090938441104051886740500841822387541246699185940873074499321600 ::
              115341536360915083045055878387269446352059834298844476006220630396621738153495 ::
                58072729325135560724630510068247505157184242594811454666004344698422591357009 :: y;
        have y :=
          115790474862270930723617703192238240718863321071160071718660226277908278591570 ::
            43877219636335128061190813673859807466142309262762417747990025107149319182208 ::
              46135903653852135648697483970072691880293590099063992938429959779295166404192 ::
                14522712468424031251591437025281760652212594707708677556587382309064303247104 ::
                  115379309810389743077857298761597866060136314348064754966062067308376305441680 :: y;
        115341536360915199596455735161843706644614290325676758141093285577503660834582 ::
          43450493256530318500967138537556386915294717141969650929736720243912764843007 ::
            115792082931150658832039118605465244964170642565389348684449756748747881078792 ::
              12846738133112329820774435124712942804733019621356751478839313675882139156480 :: y;
      have y :=
        have y :=
          12467535675396259369253714498293848841584042202544080857999198382606989139045 ::
            115790322417210987830411153780847092606584848746307192158796628639007494946843 ::
              43886109109283204522876562013089134001157786947136263942732636983553553399552 ::
                115378809225939055211976806481685085125821564101741639839489244955507545079807 ::
                  115790476820207258969729390569250303674336761021594849655064929190458557923072 :: y;
        58072729325135560724630510068247505157184242594811454666004344628053847113809 ::
          58078022991438968658106878280469104222269211309687690553820694653727676563200 ::
            452306550072352587119688115124629207707093118031147146441386571713016991840 ::
              14524173047112996777284868059236503769812021589919671380417379217307474485256 :: y;
      have y :=
        450700428946834933897880073287491664297407477922127949086179950423344943131 ::
          65302778707770992293916497205222491576358398742577829441392743408142892662783 ::
            9992187898164161278956893466646420454543246213789609057004354673540155768576 ::
              115341536360915083045055878387269446352059834298844476006220630396621738153495 :: y;
      115339783290383051574654190681439204701875189316297362590253009568070648208225 ::
        2940602064030042865960220648483127689292383161402814663488880072007000063766 ::
          10630055919728822079526546375980171605486336079995616108006519399282603196415 ::
            10120721586056756460837802025860437285525248485690289080838507475039883821311 :: y;
    have y :=
      have y :=
        have y :=
          10630042116341437716667043614328396038212476132439626670209096784242481848401 ::
            58078022991438968658106878280469104222269211309687690553820694653727676563200 ::
              452306550072352587119688115124629207707093118031147146441386571713016991840 ::
                14524173047112996777284868059236500285319915510768985895676802806154927278107 ::
                  65302723493905122092534316328651791407225217878989470582440017733734719317503 :: y;
        115341536937283502609158199442533999977531810536001038898479570710813560168464 ::
          12467535891075422924727863642342953139119718690292472884791982467272646066175 ::
            115378808372710132789212788833607377450824899333597250134436099897679022941951 ::
              450552876409824543144749524950271274812733727729861234399299337486803664662 :: y;
      have y :=
        115792082931150764720077665374368290598197065783479046614541002232109943819114 ::
          39522650312822112889154359529633841256506666002618387197080390662218580451409 ::
            9670073373377320655219316244100588973252555884448435824257528939369312747775 ::
              9992406324768301255461282095965289626474320307515968847562786592083482247167 ::
                115379310457428463240122808512661238046364731789937584920856164439993536806656 :: y;
      115790322417210988285886410461130428174890614130685224252853718700336505839648 ::
        12467536322433746853136358194119142365921840714020630242336418734166539435776 ::
          115341536360915199596455735161843706644614290325676758141093285577503660834582 ::
            43450493256530318500967138537556386915294717141969650929736720243912764843007 :: y;
    have y :=
      have y :=
        452306542430745823139131653094680627808059847934219030151016509179482413153 ::
          735576937980642177235235112454622856025619237196640758297112094975272746752 ::
            115341536929645190068144620943811467128701636055559047884149636433128732459107 ::
              115792089212712662877543552123030567801936687955095022331484771704443880527953 ::
                43761464811048662872594481361414500580324566647983779495750709262746150994021 :: y;
      115379309810389743077857298761597866060136314348064754966062067308376305441680 ::
        43450499015841886248401443285899112676872286247683115314650215345089853521686 ::
          10574590043858474933312612119569418154358126889560497108399042295527542329440 ::
            3668685359498601145348993418727407053245675378697192436697265569293699907328 :: y;
    have y :=
      10120721586056756460837802025860437285611840097295459676511369984241626520704 ::
        46586463431902962258274758688038475682360058078056584727527078341404606267392 ::
          115790476818522262302640157471905077173015838215973669488994962358532349911072 ::
            12841444466808921430660954442348926887099681255880487606420791967036446146304 :: y;
    450552876409824543144749524950271274812733727729861234399299337486803664662 ::
      10630042116341437716667043614328396038212476132439626671408490953129586610785 ::
        3025403824741248921225755488037749045235218877357494005690088634093404225302 ::
          10630055919728822079526546375980171605486336079995616108006519399282603196415 :: y;
  have y :=
    have y :=
      have y :=
        have y :=
          10120611158115182100857534409096446717528259296039304921085170189132818816099 ::
            115792089212682736498444687055784821168499706971642508688061155854526660894728 ::
              12467535675396259369253714498293848841584042202544080857999198382606989139045 ::
                115790322417210987830411153780847092606584848746307192158796628639007494963456 ::
                  36680414561188732792192407810808044803258329544114326942143791400913171408639 :: y;
        2968864718668340622679089968013975652728739392657474199030197235652040392470 ::
          10630055919728822079526546375980171605486336079995616108006519399282603196415 ::
            10120721586056756460837802025860437285525527396252614683088667819105125951231 ::
              450552876409824998423655215475951979080524571584674836488645646787123675135 :: y;
      have y :=
        115379309810389743077857298761597866060136314348064754966062067308376305441680 ::
          43450499015841886248401443285899112676872286247683115314650215345089853521686 ::
            10573698445489114374185214907275731329959117465946808933445029479107224668188 ::
              46586463431902962258267811683251938120093452429392585478051948804259994140927 ::
                115378809225728432235530839997573121445164104478634529915333996178533609656929 :: y;
      115792089212712662877543552123030567801936687955035157265974195726169146482880 ::
        12891627037641767345773806478608322359819643679482904233041535339356622290943 ::
          1766822461220127293436281699705582842605832492309168540786666295753972624 ::
            43478768514958858427500388254116866219613049394716398841661601474709484011264 :: y;
    have y :=
      have y :=
        45231284858230414378617256912454018276555382708911207955090490541997280987163 ::
          65302723493905122092534316328651791407225217878989470582440017733734719317503 ::
            115339783290383051574654190681439204701875189316297362590253009568070637736216 ::
              43479141129059823769138659305415588330542733258292028932399803399925963751168 ::
                115341536929645190068144620943811467128701636055559047884149636433128732459107 :: y;
      43886716436003883808886140796234826665426922273020387867978740785978416717918 ::
        43477475384520439266484589393365048979947169458425569425015338310600400601190 ::
          115341536360906404914097753251683173650636432087148158222258486592439981179135 ::
            115379310026069316465279135592283253708208493550915559121026441766433519050780 :: y;
    have y :=
      43648376866889893420195594240498911970568569701888245071865092466301997175063 ::
        43920065701210322360129663585842304994821245373337930016231691380079071355140 ::
          29102334017635467262570110733678222954935540687851207370724906972315793162322 ::
            43886937318847287652874861377677663669609529198453246716030929969160507580552 :: y;
    1908864358371088529472665511596545723423708881779840278936832070706081566817 ::
      4128024913715381550472723211770755225666507028467499852783141288902331815515 ::
        43450972702138716958490948588512891786021661923236414472753140433684887657313 ::
          3845220842683721133224811710974262585117572128539455315754159562921890824273 :: y;
  have y :=
    have y :=
      have y :=
        14521877381629120598718574697189258115496333603315620520168272539048921511008 ::
          7408423883002694347535087164158899963014077126752774194408109488336130822496 ::
            7241209037417434043385710871533833747275164417699428307508242112607791679520 ::
              36808504782782230109045859291507551696014720278210603903090566923802619433312 ::
                28995888491562162365741613769694764890301611968791340235370448159681636490849 :: y;
      14645455718765595659678760130817290518707752815245062183436370298425480207201 ::
        3958299054829537742864582106017184061722639092988065151129335260536315109458 ::
          43450972702138716852564856803862653896292715406607038032679814303485957333251 ::
            88807703705434614053211735709892634832513337727896893613181184258362923045216 :: y;
    have y :=
      454749384127137283785494113605621465504334331619334577433000913962306371984 ::
        1396478876394004410654056204307809334133652869412856875336578616249436151905 ::
          4749936245694721120356919936140135582938388200415319468858185791682534006785 ::
            10120514528675490820269042919564186191150405930414551569179251170597822026336 :: y;
    623756550104535197659301845150866145034451854367121037583709570874493370368 ::
      161356162924105458559363222459459570277641500915267944556187622363389793 ::
        11675707615467678125821381957946527158536747351672556315522150979132859615585 ::
          4184462407971034618948712746700134641596846827826840130751755977020755956064 :: y;
  have y :=
    have y :=
      133470689686767686371762947204734950218839744594 ::
        43450961300766261768674914002126329335330863486884996050278871814018611349664 ::
          37251106365311337916236315538655890567404391190468632660331991679253538803767 ::
            43888483282967311020474810875999600197478580817662252043100350893285635612688 ::
              623752236512670339161958905470157373721736950566761391795709785619909664769 :: y;
    630297511422286947497503121047455225812334600736844587843718853237200 ::
      25046937034197380723651934078384171186390120384896357178828422124217669146203 ::
        43876488469234556466196862983964967991109110963913228103041852474147198730497 ::
          43889808445225172435503572391868589792091302334324245866281824872684492123140 :: y;
  have y :=
    43141160866058390025564883060086239395880065495050566947232052346731187156320 ::
      57945656941268913714106927840820928883245406458216412548905802078337812357384 ::
        86987844431666282613056556660590493472328341746292743416523890593288560926732 ::
          12253754092827169448552611543650640673749360334287020369350707205136302735360 :: y;
  504277763755782221055050392321155364 ::
    97840028975025526660073214243885644995092077963115879586498292773907740513 ::
      122575834136807090261794071815163635960311177750351380657513727833113650751 ::
        115792089237315820009149816970531513544582121710361183713218574043553487913042 :: y)
-/
#guard_msgs (whitespace := lax) in
#print EvmShakeSlhDsa.SlhDsa.Proofs.fips128sPrefixNumber

/--
info: def EvmShakeSlhDsa.SlhDsa.Proofs.fips128fPrefixNumber : ℕ :=
EthLib.Execution.Evm.Logic.NatCode.ofWords
  (have y :=
    have y :=
      have y :=
        have y :=
          have y :=
            [58078022991438968658106878280469104222269211309687690553820694653727676563200,
              452306550072352587119688115124629207707093118031147146441386571713016991840,
              14524173047112996777284868059236509344997694267139384226877029706593709655648,
              43887158147491229676657582647616850546100227475757163776190798675443877695765,
              43904916502884516226199233850323258806991643082564837559765052827341896242779];
          43450499015841886248401443285899112676872286247683115314650215345089853521686 ::
            10574138709069090938441104051886740500841822387541246699185940873074499321600 ::
              115341536360915083045055878387269446352059834298844476006220630396621738153495 ::
                58072729325135560724630510068247505157184242594811454666004344698422591357009 :: y;
        have y :=
          115790474862270930723617703192238240718863321071160071718660226277908278591570 ::
            43877219636335128061190813673859807466142309262762417747990025107149319182208 ::
              46135903653852135648697483970072691880293590099063992938429959779295166404192 ::
                14522712468424031251591437025281760652212594707708677556587382309064303247104 ::
                  115379309810389743077857298761597866060136314348064754966062067308376305441680 :: y;
        115341536360915199596455735161843706644614290325676758141093285577503660834582 ::
          43450493256530318500967138537556386915294717141969650929736720243912764843007 ::
            115792082931150658832039118605465244964170642565389348684449756748747881078792 ::
              12846738133112329820774435124712942804733019621356751478839313675882139156480 :: y;
      have y :=
        have y :=
          12467535675396259369253714498293848841584042202544080857999198382606989139045 ::
            115790322417210987830411153780847092606584848746307192158796628639007494946843 ::
              43886109109283204522876562013089134001157786947136263942732636983553553399552 ::
                115378809225939055211976806481685085125821564101741639839489244955507545079807 ::
                  115790476820207258969729390569250303674336761021594849655064929190458557923072 :: y;
        58072729325135560724630510068247505157184242594811454666004344628053847113809 ::
          58078022991438968658106878280469104222269211309687690553820694653727676563200 ::
            452306550072352587119688115124629207707093118031147146441386571713016991840 ::
              14524173047112996777284868059236503769812021589919671380417379217307474485256 :: y;
      have y :=
        450700428946834933897880073287491664297407477922127949086179950423344943131 ::
          65302778707770992293916497205222491576358398742577829441392743408142892662783 ::
            9992187898164161278956893466646420454543246213789609057004354673540155768576 ::
              115341536360915083045055878387269446352059834298844476006220630396621738153495 :: y;
      115339783290383051574654190681439204701875189316297362590253009568070648208225 ::
        2940602064030042865960220648483127689292383161402814663488880072007000063766 ::
          10630055919728822079526546375980171605486336079995616108006519399282603196415 ::
            10120721586056756460837802025860437285525248485690289080838507475039883821311 :: y;
    have y :=
      have y :=
        have y :=
          10630042116341437716667043614328396038212476132439626670209096784242481848401 ::
            58078022991438968658106878280469104222269211309687690553820694653727676563200 ::
              452306550072352587119688115124629207707093118031147146441386571713016991840 ::
                14524173047112996777284868059236500285319915510768985895676802806154927278107 ::
                  65302723493905122092534316328651791407225217878989470582440017733734719317503 :: y;
        115341536937283502609158199442533999977531810536001038898479570710813560168464 ::
          12467535891075422924727863642342953139119718690292472884791982467272646066175 ::
            115378808372710132789212788833607377450824899333597250134436099897679022941951 ::
              450552876409824543144749524950271274812733727729861234399299337486803664662 :: y;
      have y :=
        115792082931150764720077665374368290598198395011554059692928170376763768114027 ::
          39522650312822112889154359529633841256506666002618387197080390943693557162065 ::
            9670073400337267322369956038767604060272186558085580246798101420472922996991 ::
              9992406324768301255461282095965289626474320307515968847562786592083482247167 ::
                115379310457428463240122808512661238046364731789937584920856164439993536806656 :: y;
      115790322417210988285886410461130428174890614130685224252853718700336505839648 ::
        12467536322433746853136358194119142365921840714020630242336418734166539435776 ::
          115341536360915199596455735161843706644614290325676758141093285577503660834582 ::
            43450493256530318500967138537556386915294717141969650929736720243912764843007 :: y;
    have y :=
      have y :=
        452306542430745823139131653094680627808059847934219030151016509179482413153 ::
          735576937980642177235235112454622856025619237196640758297112094975272746752 ::
            115341536929645190068144620943811467128701636055559047884149636433128732459107 ::
              115792089212712662877543552123030567801936687955095022331484771704443880527953 ::
                43761464811048662872594481361414500580324566647983779495750709262746150994021 :: y;
      115379309810389743077857298761597866060136314348064754966062067308376305441680 ::
        43450499015841886248401443285899112676872286247683115314650215345089853521686 ::
          10574590043858474933312612119569418154358126889560497108399042295527542329440 ::
            3668685359498601145348993418727407053245675378697192436697265569293699907328 :: y;
    have y :=
      10120721586056756460837802025860437285611840097295459676511369984241626520704 ::
        46586463431902962258274758688038475682360058078056584727527078341404606267392 ::
          115790476818522262302640157471905077173015838215973669488994962358532349911072 ::
            12841444466808921430660954442348926887099681255880487606420791967036446146304 :: y;
    450552876409824543144749524950271274812733727729861234399299337486803664662 ::
      10630042116341437716667043614328396038212476132439626671408490953129586610785 ::
        3025403824741248921225755488037749045235218877357494005690088634093404225302 ::
          10630055919728822079526546375980171605486336079995616108006519399282603196415 :: y;
  have y :=
    have y :=
      have y :=
        have y :=
          10120611158115182100857534409096446717528259296039304921085170189132818816099 ::
            115792089212682736498444687055784821168499706971642508688061155854526660894728 ::
              12467535675396259369253714498293848841584042202544080857999198382606989139045 ::
                115790322417210987830411153780847092606584848746307192158796628639007494963456 ::
                  36680414561188732792192407810808044803258329544114326942143791400913171408639 :: y;
        2968864718668340622679089968013975652728739392657474199030197235652040392470 ::
          10630055919728822079526546375980171605486336079995616108006519399282603196415 ::
            10120721586056756460837802025860437285525527396252614683088667819105125951231 ::
              450552876409824998423655215475951979080524571584674836488645646787123675135 :: y;
      have y :=
        115379309810389743077857298761597866060136314348064754966062067308376305441680 ::
          43450499015841886248401443285899112676872286247683115314650215345089853521686 ::
            10573698445489114374185214907275731329959117465946808933445029479107224668188 ::
              46586463431902962258267811683251938120093452429392585478051948804259994140927 ::
                115378809225728432235530839997573121445164104478634529915333996178533609656929 :: y;
      115792089212712662877543552123030567801936687955035157265974195726169146482880 ::
        12891627037641767345773806478608322359819643679482904233041535339356622290943 ::
          1766822461220127293436281699705582842605832492309168540786666295753972624 ::
            43478768514958858427500388254116866219613049394716398841661601474709484011264 :: y;
    have y :=
      have y :=
        45231284858230414378617256912454018276555382708911207955090490541997280987163 ::
          65302723493905122092534316328651791407225217878989470582440017733734719317503 ::
            115339783290383051574654190681439204701875189316297362590253009568070637736216 ::
              43479141129059823769138659305415588330542733258292028932399803399925963751168 ::
                115341536929645190068144620943811467128701636055559047884149636433128732459107 :: y;
      43886716436003883808886141170379245822138069333163705043347193817897147719774 ::
        43477475384520439266484589393365048979947169458425569425015338310600400601190 ::
          115341536360906404914097753251683173650636432087148158222258486592439981179135 ::
            115379310026069316465279135592283253708208493550915559121026441766433519050780 :: y;
    have y :=
      43648376866889893420195594240498911970568569701888245071865092466301997175063 ::
        43920065701210322360129663585842327295566443924243481155601634452387828621572 ::
          29554646866218733650943530674839714213041023962140562718346461075115549851730 ::
            43886937318847287652874861377677663669609529198453246716030929969160524357768 :: y;
    1910631205435866920079350544483969405775325788884382313997309121375703666785 ::
      4128024913715381550472723211770755225666507028467499852783141288902331881051 ::
        43450972702138716958490948588512891786021661923236414472753140433684887657313 ::
          3845220842683721133224811710974262585117572128539455315754159562921890824273 :: y;
  have y :=
    have y :=
      have y :=
        14521877381629120598718574697189258115496333603315620520168272539048921511264 ::
          7408423909962641014685726958825915050033707800469146779462946307033285022048 ::
            7241209037417434043385710871533833747275164417699428307508242112612086646816 ::
              36808504782782230109045859291507551696014720278210603903090566923802619433312 ::
                28995888491562162365741613769694764890301611968791340235370448159681636490849 :: y;
      14645455718765595659703280059471144740441486367679467130374270124380417842017 ::
        3958299054829537742864582106017184061722639092988065151129335260536315109458 ::
          43450972702138716852564856803862653896292715406607038032679814303485957333251 ::
            89260016554017880441585059870082821972565173605497052066460315445893833707872 :: y;
    have y :=
      454749384127137377942020144405832923042504907730115734841236387983104410000 ::
        1396478876394004410654056204307809334133652869412858084262398230878610858081 ::
          4749936245694721120356919936140135582938388200415319468858185791682534006785 ::
            10120514528675490820269042919564186191150405930414551569179251170597822026336 :: y;
    623756550104535197659301845150866145034451854367121037583709570874493370368 ::
      161356162924105458559363222459459570277641500915267944556187622363389793 ::
        11675707615468089501960712633601485057543533749442119174857084463611465696097 ::
          4184462407971445995112562976864527605626219717887491970581955870164743377248 :: y;
  have y :=
    have y :=
      8747135119312007094059856508009509697541881501736976 ::
        43141282937853469550838887875114771929203451969020319765048177761385164376224 ::
          37251106365311337916236315540117392204735294108672317493048274698909471346743 ::
            43888483282967311020474810875999622498223779348285393578818623541647141593104 ::
              623752236512670339161958905470157373721736950566761391795709785619909664769 :: y;
    41307177708570997391196364540966025678837160393889846908925958765753153376 ::
      7408444965156780710868277825261143307626924447028248344039070069774039605505 ::
        24143976661188295418119112015803373020134723961227155069921518497640352932104 ::
          86989611854845398334714813790942825922543670561272096547558976829704120827904 :: y;
  have y :=
    43888704165909281305366487556726039284648228689388413277762548541932925444224 ::
      12700754588368896594287446138105588892266016101409415469203898577157112268992 ::
        36806999531380746873466658834552847426065716662994642667305613595141902572311 ::
          43889366733561717879169089437746232410735211616855312129602300935182011596800 :: y;
  129282354726941160811446781458088272896 ::
    25047047417606534824978742846434725118743571961414830784816819201572553056512 ::
      31379441146008002495642413456087514959769627383031540423075480759293570416639 ::
        115792089237315820009149816970531625048318748167564110333706872624486063034975 :: y)
-/
#guard_msgs (whitespace := lax) in
#print EvmShakeSlhDsa.SlhDsa.Proofs.fips128fPrefixNumber

/--
info: def EvmShakeSlhDsa.SlhDsa.Proofs.fips192sPrefixNumber : ℕ :=
EthLib.Execution.Evm.Logic.NatCode.ofWords
  (have y :=
    have y :=
      have y :=
        have y :=
          have y :=
            [58078022991438968658106878280469104222269211309687690553820694653727676563200,
              452306550072352587119688115124629207707093118031147146441386571713016991840,
              14524173047112996777284868059236509344997694267139384226877029988068686366304,
              43887158147491229676657582647616850546100227475757163776190798675443877695765,
              43904923404630864623701161325040700831145121203285855793302477446386753951323];
          43450499015841886248401443285899112676872286247683115314650215345089853521686 ::
            10574138709069090938441104051886740500841822387541246699185940873074499321600 ::
              115341536360915083045055878387269446352059834298844476006220630396621738153495 ::
                58072729325135560724630510068247505157184242594811454666004344698422591357009 :: y;
        have y :=
          115790474862270930723617703192238240718863321071160071718660226277908278591570 ::
            43877219636335128061190813673859807466142309262762417747990025107149319182208 ::
              46135903653852135648697483970072691880293590099063992938429959779295166404192 ::
                14522712468424031251591437025281760652212594707708677556587382309064303247104 ::
                  115379309810389743077857298761597866060136314348064754966062067308376305441680 :: y;
        115341536360915199596455735161843706644614290325676758141093285577503660834582 ::
          43450493256530318500967138537556386915294717141969650929736720243912764843007 ::
            115792082931150658832039118605465244964170642565389348684449756748747881078792 ::
              12846738133112329820774435124712942804733019621356751478839313675882139156480 :: y;
      have y :=
        have y :=
          12467535675396259369253714498293848841584042202544080857999198382606989139045 ::
            115790322417210987830411153780847092606584848746307192158796628639007494946843 ::
              43886109109283204522876562013089134001157786947136263942732636983553553399552 ::
                115378809225939055211976806481685085125821564101741639839489244955507545079807 ::
                  115790476820207258969729390569250303674336761021594849655064929190458557923072 :: y;
        58072729325135560724630510068247505157184242594811454666004344628053847113809 ::
          58078022991438968658106878280469104222269211309687690553820694653727676563200 ::
            452306550072352587119688115124629207707093118031147146441386571713016991840 ::
              14524173047112996777284868059236503769812021589919671380417379217307474485256 :: y;
      have y :=
        450700428946834933897880073287491664297407477922127949086179950423344943131 ::
          65302778707770992293916497205222491576358398742577829441392743408142892662783 ::
            9992187898164161278956893466646420454543246213789609057004354673540155768576 ::
              115341536360915083045055878387269446352059834298844476006220630396621738153495 :: y;
      115339783290383051574654190681439204701875189316297362590253009568070648208225 ::
        2940602064030042865960220648483127689292383161402814663488880072007000063766 ::
          10630055919728822079526546375980171605486336079995616108006519399282603196415 ::
            10120721586056756460837802025860437285525248485690289080838507475039883821311 :: y;
    have y :=
      have y :=
        have y :=
          10630042116341437716667043614328396038212476132439626670209096784242481848401 ::
            58078022991438968658106878280469104222269211309687690553820694653727676563200 ::
              452306550072352587119688115124629207707093118031147146441386571713016991840 ::
                14524173047112996777284868059236500285319915510768985895676802806154927278107 ::
                  65302723493905122092534316328651791407225217878989470582440017733734719317503 :: y;
        115341536937283502609158199442533999977531810536001038898479570710813560168464 ::
          12467535891075422924727863642342953139119718690292472884791982467272646066175 ::
            115378808372710132789212788833607377450824899333597250134436099897679022941951 ::
              450552876409824543144749524950271274812733727729861234399299337486803664662 :: y;
      have y :=
        115792082931150764720077665374368290598199724239629072771315338521417592408940 ::
          39522650312822112889154359529633841256506666002618387197080391225168533872721 ::
            9670073427297213989520595833434619147291817231722724669338673901576533246207 ::
              9992406324768301255461282095965289626474320307515968847562786592083482247167 ::
                115379310457428463240122808512661238046364731789937584920856164439993536806656 :: y;
      115790322417210988285886410461130428174890614130685224252853718700336505839648 ::
        12467536322433746853136358194119142365921840714020630242336418734166539435776 ::
          115341536360915199596455735161843706644614290325676758141093285577503660834582 ::
            43450493256530318500967138537556386915294717141969650929736720243912764843007 :: y;
    have y :=
      have y :=
        452306542430745823139131653094680627808059847934219030151016509179482413153 ::
          735576937980642177235235112454622856025619237196640758297112094975272746752 ::
            115341536929645190068144620943811467128701636055559047884149636433128732459107 ::
              115792089212712662877543552123030567801936687955095022331484771704443880527953 ::
                43761464811048662872594481361414500580324566647983779495750709262746150994021 :: y;
      115379309810389743077857298761597866060136314348064754966062067308376305441680 ::
        43450499015841886248401443285899112676872286247683115314650215345089853521686 ::
          10574590043858474933312612119569418154358126889560497108399042295527542329440 ::
            3668685359498601145348993418727407053245675378697192436697265569293699907328 :: y;
    have y :=
      10120721586056756460837802025860437285611840097295459676511369984241626520704 ::
        46586463431902962258274758688038475682360058078056584727527078341404606267392 ::
          115790476818522262302640157471905077173015838215973669488994962358532349911072 ::
            12841444466808921430660954442348926887099681255880487606420791967036446146304 :: y;
    450552876409824543144749524950271274812733727729861234399299337486803664662 ::
      10630042116341437716667043614328396038212476132439626671408490953129586610785 ::
        3025403824741248921225755488037749045235218877357494005690088634093404225302 ::
          10630055919728822079526546375980171605486336079995616108006519399282603196415 :: y;
  have y :=
    have y :=
      have y :=
        have y :=
          10120611158115182100857534409096446717528259296039304921085170189132818816099 ::
            115792089212682736498444687055784821168499706971642508688061155854526660894728 ::
              12467535675396259369253714498293848841584042202544080857999198382606989139045 ::
                115790322417210987830411153780847092606584848746307192158796628639007494963456 ::
                  36680414561188732792192407810808044803258329544114326942143791400913171408639 :: y;
        2968864718668340622679089968013975652728739392657474199030197235652040392470 ::
          10630055919728822079526546375980171605486336079995616108006519399282603196415 ::
            10120721586056756460837802025860437285525527396252614683088667819105125951231 ::
              450552876409824998423655215475951979080524571584674836488645646787123675135 :: y;
      have y :=
        115379309810389743077857298761597866060136314348064754966062067308376305441680 ::
          43450499015841886248401443285899112676872286247683115314650215345089853521686 ::
            10573698445489114374185214907275731329959117465946808933445029479107224668188 ::
              46586463431902962258267811683251938120093452429392585478051948804259994140927 ::
                115378809225728432235530839997573121445164104478634529915333996178533609656929 :: y;
      115792089212712662877543552123030567801936687955035157265974195726169146482880 ::
        12891627037641767345773806478608322359819643679482904233041535339356622290943 ::
          1766822461220127293436281699705582842605832492309168540786666295753972624 ::
            43478768514958858427500388254116866219613049394716398841661601474709484011264 :: y;
    have y :=
      have y :=
        45231284858230414378617256912454018276555382708911207955090490541997280987163 ::
          65302723493905122092534316328651791407225217878989470582440017733734719317503 ::
            115339783290383051574654190681439204701875189316297362590253009568070637736216 ::
              43479141129059823769138659305415588330542733258292028932399803399925963751168 ::
                115341536929645190068144620943811467128701636055559047884149636433128732459107 :: y;
      43886716436003883808886141544523664978849216393307022218715646849815878721630 ::
        43477475384520439266484589393365048979947169458425569425015338310600400601190 ::
          115341536360906404914097753251683173650636432087148158222258486592439981179135 ::
            115379310026069316465279135592283253708208493550915559121026441766433519050780 :: y;
    have y :=
      43648376866889893420195594240498911970568569701888245071865092466301997175063 ::
        43920065701213613369243539750156226595692095873380438027525029033770482688260 ::
          30006959714805291048431593028131187335678212653631272808643095421456453402706 ::
            43886937318847287652874861377677663669609529198453246716030929969160541134984 :: y;
    1912398122428006978608007544788963470084109755735267695022396044907814852705 ::
      4128024913715381600689537094864202033251109868210814025999737781909302761051 ::
        43465107478656944033127614968518835136870540729778927169904042005706670234465 ::
          3845220842683721133224811710974262585117572128539455315754159562921890824273 :: y;
  have y :=
    have y :=
      have y :=
        14521877381629120598718574697189436521457880309928360407371996242520133842528 ::
          11026926725588718788822960035014427257468025494986786990898406578567400935776 ::
            10859711826083565150372304153055330867689851439768346533969521014360370120736 ::
              36808504782782230109045859291507551696014720278210603903090566923802619433312 ::
                28995888491562162365741613769694764893023870903525022655211968383330572852833 :: y;
      21882461296097857873700986551167993203323608680704787139422756597886885190497 ::
        3958299054829537742864582106017184061722639092988065151129335260536315109458 ::
          43465107478656943927201523183868597247141594213149550692051784012550443983107 ::
            89712329402601146829958384030273009112617009483097210519739446633424744370528 :: y;
    have y :=
      454749384127137283785494113605621465506992787610904409178808528082867061136 ::
        1396478876394004410654056204307809334133652869412859293188217845542145302625 ::
          4749936245694721120356919936140135582938388200415319468858185791682534006785 ::
            10120514528675490820269042919564186191150405930414551569179251170597822026336 :: y;
    623756550104535197659301845150866145034451854367121037583709570874493370368 ::
      161356162924105458559363222459459570277641500915267944556187622363914081 ::
        11661572838950273903897004695437391829796331047359339740164732209904283027809 ::
          4184462407971857371276413207028920569655592607948143810412155763308730798432 :: y;
  have y :=
    have y :=
      8747135119312007094059856508009509697541881501736984 ::
        43141282722173895460381561271376959572751680987262914786108458443195205879968 ::
          37251106365311337916236315541578894538964484480957975498903327691416377366583 ::
            43888483282970602029589453288083954737334134118293368864889191593705978552344 ::
              623752236512683194666312977438033635585066396061446720442043892326839967745 :: y;
    41307177708570997391196364540966025678837160393889846908928210565566314336 ::
      11026947753822911817854871106782641124939898921911489147986258533908865573121 ::
        24596289536731508523859889853754021357903139722092068601543296178469392703752 ::
          86989611423486251660304577076270584530229579783077785786909817132046356840448 :: y;
  have y :=
    3675610453105058087435268679138995102759361144294872195695070088331551326236 ::
      9214675977584056277598631111769336528540551322874567049164615393610272653393 ::
        43446786587377597372851542321814348306081286142543282891160787825627644173079 ::
          43889366733561717879169089437746232410735211616855312129602300935182011596800 :: y;
  33091879742360899633901384444251952382007 ::
    43507500407921912056541977361016954872357926137682287637806408251744458965061 ::
      43491610238555041256725524073612653981167044723429532413677665583507529793535 ::
        115792089212713035917902436404384008421461473740004667134147113666735749881697 :: y)
-/
#guard_msgs (whitespace := lax) in
#print EvmShakeSlhDsa.SlhDsa.Proofs.fips192sPrefixNumber

/--
info: def EvmShakeSlhDsa.SlhDsa.Proofs.fips192fPrefixNumber : ℕ :=
EthLib.Execution.Evm.Logic.NatCode.ofWords
  (have y :=
    have y :=
      have y :=
        have y :=
          have y :=
            [58078022991438968658106878280469104222269211309687690553820694653727676563200,
              452306550072352587119688115124629207707093118031147146441386571713016991840,
              14524173047112996777284868059236509344997694267139384226877029706593709655648,
              43887158147491229676657582647616850546100227475757163776190798675443877695765,
              43904916502884516226199233850323258806991643082564837559765052827341896242779];
          43450499015841886248401443285899112676872286247683115314650215345089853521686 ::
            10574138709069090938441104051886740500841822387541246699185940873074499321600 ::
              115341536360915083045055878387269446352059834298844476006220630396621738153495 ::
                58072729325135560724630510068247505157184242594811454666004344698422591357009 :: y;
        have y :=
          115790474862270930723617703192238240718863321071160071718660226277908278591570 ::
            43877219636335128061190813673859807466142309262762417747990025107149319182208 ::
              46135903653852135648697483970072691880293590099063992938429959779295166404192 ::
                14522712468424031251591437025281760652212594707708677556587382309064303247104 ::
                  115379309810389743077857298761597866060136314348064754966062067308376305441680 :: y;
        115341536360915199596455735161843706644614290325676758141093285577503660834582 ::
          43450493256530318500967138537556386915294717141969650929736720243912764843007 ::
            115792082931150658832039118605465244964170642565389348684449756748747881078792 ::
              12846738133112329820774435124712942804733019621356751478839313675882139156480 :: y;
      have y :=
        have y :=
          12467535675396259369253714498293848841584042202544080857999198382606989139045 ::
            115790322417210987830411153780847092606584848746307192158796628639007494946843 ::
              43886109109283204522876562013089134001157786947136263942732636983553553399552 ::
                115378809225939055211976806481685085125821564101741639839489244955507545079807 ::
                  115790476820207258969729390569250303674336761021594849655064929190458557923072 :: y;
        58072729325135560724630510068247505157184242594811454666004344628053847113809 ::
          58078022991438968658106878280469104222269211309687690553820694653727676563200 ::
            452306550072352587119688115124629207707093118031147146441386571713016991840 ::
              14524173047112996777284868059236503769812021589919671380417379217307474485256 :: y;
      have y :=
        450700428946834933897880073287491664297407477922127949086179950423344943131 ::
          65302778707770992293916497205222491576358398742577829441392743408142892662783 ::
            9992187898164161278956893466646420454543246213789609057004354673540155768576 ::
              115341536360915083045055878387269446352059834298844476006220630396621738153495 :: y;
      115339783290383051574654190681439204701875189316297362590253009568070648208225 ::
        2940602064030042865960220648483127689292383161402814663488880072007000063766 ::
          10630055919728822079526546375980171605486336079995616108006519399282603196415 ::
            10120721586056756460837802025860437285525248485690289080838507475039883821311 :: y;
    have y :=
      have y :=
        have y :=
          10630042116341437716667043614328396038212476132439626670209096784242481848401 ::
            58078022991438968658106878280469104222269211309687690553820694653727676563200 ::
              452306550072352587119688115124629207707093118031147146441386571713016991840 ::
                14524173047112996777284868059236500285319915510768985895676802806154927278107 ::
                  65302723493905122092534316328651791407225217878989470582440017733734719317503 :: y;
        115341536937283502609158199442533999977531810536001038898479570710813560168464 ::
          12467535891075422924727863642342953139119718690292472884791982467272646066175 ::
            115378808372710132789212788833607377450824899333597250134436099897679022941951 ::
              450552876409824543144749524950271274812733727729861234399299337486803664662 :: y;
      have y :=
        115792082931150764720077665374368290598198395011554059692928170376763768114027 ::
          39522650312822112889154359529633841256506666002618387197080390943693557162065 ::
            9670073400337267322369956038767604060272186558085580246798101420472922996991 ::
              9992406324768301255461282095965289626474320307515968847562786592083482247167 ::
                115379310457428463240122808512661238046364731789937584920856164439993536806656 :: y;
      115790322417210988285886410461130428174890614130685224252853718700336505839648 ::
        12467536322433746853136358194119142365921840714020630242336418734166539435776 ::
          115341536360915199596455735161843706644614290325676758141093285577503660834582 ::
            43450493256530318500967138537556386915294717141969650929736720243912764843007 :: y;
    have y :=
      have y :=
        452306542430745823139131653094680627808059847934219030151016509179482413153 ::
          735576937980642177235235112454622856025619237196640758297112094975272746752 ::
            115341536929645190068144620943811467128701636055559047884149636433128732459107 ::
              115792089212712662877543552123030567801936687955095022331484771704443880527953 ::
                43761464811048662872594481361414500580324566647983779495750709262746150994021 :: y;
      115379309810389743077857298761597866060136314348064754966062067308376305441680 ::
        43450499015841886248401443285899112676872286247683115314650215345089853521686 ::
          10574590043858474933312612119569418154358126889560497108399042295527542329440 ::
            3668685359498601145348993418727407053245675378697192436697265569293699907328 :: y;
    have y :=
      10120721586056756460837802025860437285611840097295459676511369984241626520704 ::
        46586463431902962258274758688038475682360058078056584727527078341404606267392 ::
          115790476818522262302640157471905077173015838215973669488994962358532349911072 ::
            12841444466808921430660954442348926887099681255880487606420791967036446146304 :: y;
    450552876409824543144749524950271274812733727729861234399299337486803664662 ::
      10630042116341437716667043614328396038212476132439626671408490953129586610785 ::
        3025403824741248921225755488037749045235218877357494005690088634093404225302 ::
          10630055919728822079526546375980171605486336079995616108006519399282603196415 :: y;
  have y :=
    have y :=
      have y :=
        have y :=
          10120611158115182100857534409096446717528259296039304921085170189132818816099 ::
            115792089212682736498444687055784821168499706971642508688061155854526660894728 ::
              12467535675396259369253714498293848841584042202544080857999198382606989139045 ::
                115790322417210987830411153780847092606584848746307192158796628639007494963456 ::
                  36680414561188732792192407810808044803258329544114326942143791400913171408639 :: y;
        2968864718668340622679089968013975652728739392657474199030197235652040392470 ::
          10630055919728822079526546375980171605486336079995616108006519399282603196415 ::
            10120721586056756460837802025860437285525527396252614683088667819105125951231 ::
              450552876409824998423655215475951979080524571584674836488645646787123675135 :: y;
      have y :=
        115379309810389743077857298761597866060136314348064754966062067308376305441680 ::
          43450499015841886248401443285899112676872286247683115314650215345089853521686 ::
            10573698445489114374185214907275731329959117465946808933445029479107224668188 ::
              46586463431902962258267811683251938120093452429392585478051948804259994140927 ::
                115378809225728432235530839997573121445164104478634529915333996178533609656929 :: y;
      115792089212712662877543552123030567801936687955035157265974195726169146482880 ::
        12891627037641767345773806478608322359819643679482904233041535339356622290943 ::
          1766822461220127293436281699705582842605832492309168540786666295753972624 ::
            43478768514958858427500388254116866219613049394716398841661601474709484011264 :: y;
    have y :=
      have y :=
        45231284858230414378617256912454018276555382708911207955090490541997280987163 ::
          65302723493905122092534316328651791407225217878989470582440017733734719317503 ::
            115339783290383051574654190681439204701875189316297362590253009568070637736216 ::
              43479141129059823769138659305415588330542733258292028932399803399925963751168 ::
                115341536929645190068144620943811467128701636055559047884149636433128732459107 :: y;
      43886716436003883808886141170379245822138069333163705043347193817897147719774 ::
        43477475384520439266484589393365048979947169458425569425015338310600400601190 ::
          115341536360906404914097753251683173650636432087148158222258486592439981179135 ::
            115379310026069316465279135592283253708208493550915559121026441766433519050780 :: y;
    have y :=
      43648376866889893420195594240498911970568569701888245071865092466301997175063 ::
        43920065701213613369243539750156204294946897322474886888155085961461725421828 ::
          29554646866222024660058173086969696077572729379341917461021541318656696713298 ::
            43886937318847287652874861377677663669609529198453246716030929969160524357768 :: y;
    1910631275363228588001322511901539787732492848630725659961918994238192752737 ::
      4128024913715381600689537094864202033251109868210814025999737781909302695515 ::
        43465107478656944033127614968518835136870540729778927169904042005706670234465 ::
          3845220842683721133224811710974262585117572128539455315754159562921890824273 :: y;
  have y :=
    have y :=
      have y :=
        14521877381629120598718574697189436521457880309928360407371996242520133842272 ::
          11026926698628772121672320240347412170448394821270414405843569759870246736224 ::
            10859711826083565150372304153055330867689851439768346533969521014356075153440 ::
              36808504782782230109045859291507551696014720278210603903090566923802619433312 ::
                28995888491562162365741613769694764893023870903525022655211968383330572852833 :: y;
      21882461296097857873676466622514138981589875128270382192484856771931947555681 ::
        3958299054829537742864582106017184061722639092988065151129335260536315109458 ::
          43465107478656943927201523183868597247141594213149550692051784012550443983107 ::
            89260016554017880441585059870082821972565173605497052066460315445893833707872 :: y;
    have y :=
      454749384127137377942020144405832923042504907730115734841236387983104410000 ::
        1396478876394004410654056204307809334133652869412858084262398230912970596449 ::
          4749936245694721120356919936140135582938388200415319468858185791682534006785 ::
            10120514528675490820269042919564186191150405930414551569179251170597822026336 :: y;
    623756550104535197659301845150866145034451854367121037583709570874493370368 ::
      161356162924105458559363222459459570277641500915267944556187622363914081 ::
        11661572838949862527757674019782433930789544649589776880829798725425676944225 ::
          4184462407971445995112562976864527605626219717887491970581955870164743377248 :: y;
  have y :=
    have y :=
      8747135119312007094059856508009509697541881501736984 ::
        43141282722173897870788627659862372885694814306828802278338270349204735985824 ::
          37251106365311337916236315540117392901633581562754290666187044671760444823607 ::
            43888483282970602029589453288083932436588935587670227329170918945344472571928 ::
              623752236512683194666312977438033635585066396061446720442043892326839967745 :: y;
    41307177708570997391196364540966025678837160393889846908928210565566314336 ::
      11026947753822911817854871106782641124939898921911489143263892051034925392129 ::
        24143976661188295468335925898896819130831673170854765725723592509834871791880 ::
          86989611854845398334714813790942825922543670561272096547558976829704120827904 :: y;
  have y :=
    43888704165909281305366487556726039284648228689388413277762530527534550179904 ::
      12700754588368896594287446138105588892266016101409415469240792065304531372224 ::
        36807013334873440454594233704064571980116621524647768707469747783267728759575 ::
          43889366733561717879169089437746232410735211616855312129602300935182011596800 :: y;
  129659445286292252667968817550359340032 ::
    25047157845548096329503695909526765182821121423000424957369816605990462120192 ::
      31379496359978777276027226466729119428047226000941686708669214207532914409471 ::
        115792089237315820009149816970531803454280336412549242619453053837766389944927 :: y)
-/
#guard_msgs (whitespace := lax) in
#print EvmShakeSlhDsa.SlhDsa.Proofs.fips192fPrefixNumber

/--
info: def EvmShakeSlhDsa.SlhDsa.Proofs.fips256sPrefixNumber : ℕ :=
EthLib.Execution.Evm.Logic.NatCode.ofWords
  (have y :=
    have y :=
      have y :=
        have y :=
          have y :=
            [58078022991438968658106878280469104222269211309687690553820694653727676563200,
              452306550072352587119688115124629207707093118031147146441386571713016991840,
              14524173047112996777284868059236509344997694267139384226877029143643756234336,
              43887158147491229676657582647616850546100227475757163776190798675443877695765,
              43904902699391819431195378900888374758684686841122801092690203589252180825691];
          43450499015841886248401443285899112676872286247683115314650215345089853521686 ::
            10574138709069090938441104051886740500841822387541246699185940873074499321600 ::
              115341536360915083045055878387269446352059834298844476006220630396621738153495 ::
                58072729325135560724630510068247505157184242594811454666004344698422591357009 :: y;
        have y :=
          115790474862270930723617703192238240718863321071160071718660226277908278591570 ::
            43877219636335128061190813673859807466142309262762417747990025107149319182208 ::
              46135903653852135648697483970072691880293590099063992938429959779295166404192 ::
                14522712468424031251591437025281760652212594707708677556587382309064303247104 ::
                  115379309810389743077857298761597866060136314348064754966062067308376305441680 :: y;
        115341536360915199596455735161843706644614290325676758141093285577503660834582 ::
          43450493256530318500967138537556386915294717141969650929736720243912764843007 ::
            115792082931150658832039118605465244964170642565389348684449756748747881078792 ::
              12846738133112329820774435124712942804733019621356751478839313675882139156480 :: y;
      have y :=
        have y :=
          12467535675396259369253714498293848841584042202544080857999198382606989139045 ::
            115790322417210987830411153780847092606584848746307192158796628639007494946843 ::
              43886109109283204522876562013089134001157786947136263942732636983553553399552 ::
                115378809225939055211976806481685085125821564101741639839489244955507545079807 ::
                  115790476820207258969729390569250303674336761021594849655064929190458557923072 :: y;
        58072729325135560724630510068247505157184242594811454666004344628053847113809 ::
          58078022991438968658106878280469104222269211309687690553820694653727676563200 ::
            452306550072352587119688115124629207707093118031147146441386571713016991840 ::
              14524173047112996777284868059236503769812021589919671380417379217307474485256 :: y;
      have y :=
        450700428946834933897880073287491664297407477922127949086179950423344943131 ::
          65302778707770992293916497205222491576358398742577829441392743408142892662783 ::
            9992187898164161278956893466646420454543246213789609057004354673540155768576 ::
              115341536360915083045055878387269446352059834298844476006220630396621738153495 :: y;
      115339783290383051574654190681439204701875189316297362590253009568070648208225 ::
        2940602064030042865960220648483127689292383161402814663488880072007000063766 ::
          10630055919728822079526546375980171605486336079995616108006519399282603196415 ::
            10120721586056756460837802025860437285525248485690289080838507475039883821311 :: y;
    have y :=
      have y :=
        have y :=
          10630042116341437716667043614328396038212476132439626670209096784242481848401 ::
            58078022991438968658106878280469104222269211309687690553820694653727676563200 ::
              452306550072352587119688115124629207707093118031147146441386571713016991840 ::
                14524173047112996777284868059236500285319915510768985895676802806154927278107 ::
                  65302723493905122092534316328651791407225217878989470582440017733734719317503 :: y;
        115341536937283502609158199442533999977531810536001038898479570710813560168464 ::
          12467535891075422924727863642342953139119718690292472884791982467272646066175 ::
            115378808372710132789212788833607377450824899333597250134436099897679022941951 ::
              450552876409824543144749524950271274812733727729861234399299337486803664662 :: y;
      have y :=
        115792082931150764720077665374368290598195736555404033536153834087456119524201 ::
          39522650312822112889154359529633841256506666002618387197080390380743603740753 ::
            9670073346417373988068676449433573886232925210811291401716956458265702498559 ::
              9992406324768301255461282095965289626474320307515968847562786592083482247167 ::
                115379310457428463240122808512661238046364731789937584920856164439993536806656 :: y;
      115790322417210988285886410461130428174890614130685224252853718700336505839648 ::
        12467536322433746853136358194119142365921840714020630242336418734166539435776 ::
          115341536360915199596455735161843706644614290325676758141093285577503660834582 ::
            43450493256530318500967138537556386915294717141969650929736720243912764843007 :: y;
    have y :=
      have y :=
        452306542430745823139131653094680627808059847934219030151016509179482413153 ::
          735576937980642177235235112454622856025619237196640758297112094975272746752 ::
            115341536929645190068144620943811467128701636055559047884149636433128732459107 ::
              115792089212712662877543552123030567801936687955095022331484771704443880527953 ::
                43761464811048662872594481361414500580324566647983779495750709262746150994021 :: y;
      115379309810389743077857298761597866060136314348064754966062067308376305441680 ::
        43450499015841886248401443285899112676872286247683115314650215345089853521686 ::
          10574590043858474933312612119569418154358126889560497108399042295527542329440 ::
            3668685359498601145348993418727407053245675378697192436697265569293699907328 :: y;
    have y :=
      10120721586056756460837802025860437285611840097295459676511369984241626520704 ::
        46586463431902962258274758688038475682360058078056584727527078341404606267392 ::
          115790476818522262302640157471905077173015838215973669488994962358532349911072 ::
            12841444466808921430660954442348926887099681255880487606420791967036446146304 :: y;
    450552876409824543144749524950271274812733727729861234399299337486803664662 ::
      10630042116341437716667043614328396038212476132439626671408490953129586610785 ::
        3025403824741248921225755488037749045235218877357494005690088634093404225302 ::
          10630055919728822079526546375980171605486336079995616108006519399282603196415 :: y;
  have y :=
    have y :=
      have y :=
        have y :=
          10120611158115182100857534409096446717528259296039304921085170189132818816099 ::
            115792089212682736498444687055784821168499706971642508688061155854526660894728 ::
              12467535675396259369253714498293848841584042202544080857999198382606989139045 ::
                115790322417210987830411153780847092606584848746307192158796628639007494963456 ::
                  36680414561188732792192407810808044803258329544114326942143791400913171408639 :: y;
        2968864718668340622679089968013975652728739392657474199030197235652040392470 ::
          10630055919728822079526546375980171605486336079995616108006519399282603196415 ::
            10120721586056756460837802025860437285525527396252614683088667819105125951231 ::
              450552876409824998423655215475951979080524571584674836488645646787123675135 :: y;
      have y :=
        115379309810389743077857298761597866060136314348064754966062067308376305441680 ::
          43450499015841886248401443285899112676872286247683115314650215345089853521686 ::
            10573698445489114374185214907275731329959117465946808933445029479107224668188 ::
              46586463431902962258267811683251938120093452429392585478051948804259994140927 ::
                115378809225728432235530839997573121445164104478634529915333996178533609656929 :: y;
      115792089212712662877543552123030567801936687955035157265974195726169146482880 ::
        12891627037641767345773806478608322359819643679482904233041535339356622290943 ::
          1766822461220127293436281699705582842605832492309168540786666295753972624 ::
            43478768514958858427500388254116866219613049394716398841661601474709484011264 :: y;
    have y :=
      have y :=
        45231284858230414378617256912454018276555382708911207955090490541997280987163 ::
          65302723493905122092534316328651791407225217878989470582440017733734719317503 ::
            115339783290383051574654190681439204701875189316297362590253009568070637736216 ::
              43479141129059823769138659305415588330542733258292028932399803399925963751168 ::
                115341536929645190068144620943811467128701636055559047884149636433128732459107 :: y;
      43886716436003883808886140422090407508715775212877070692610287754059685716062 ::
        43477475384520439266484589393365048979947169458425569425015338310600400601190 ::
          115341536360906404914097753251683173650636432087148158222258486592439981179135 ::
            115379310026069316465279135592283253708208493550915559121026441766433519050780 :: y;
    have y :=
      43648376866889893420195594240498911970568569701888245071865092466301997175063 ::
        43920065701216904378357415914470036692836953618895190341968651325918107689220 ::
          28650021169058782892425975616776695425893468247964561508453513356598330196050 ::
            43886937318847287652874861377677663669609529198453246716030929969160490803336 :: y;
    1907097678120980141860564208211277892006056767805129358346147246865047887969 ::
      4128024913715381650906350977957648840835712707954128199216334274916273378907 ::
        43479242255175171107764281348524778487719419536321439867054943577728452811617 ::
          3845220842683721133224811710974262585117572128539455315754159562921890824273 :: y;
  have y :=
    have y :=
      have y :=
        14521877381629120598718574697189614927419427016541100294575719945991346172768 ::
          14645429433375009894357633932534879116823820494638936862114519575312900051296 ::
            14478214614749696257358897434576827988104538461837264760430799916091473725472 ::
              36808504782782230109045859291507551696014720278210603903090566923802619433312 ::
                28995888491562162365741613769694764895746129838258705079775855089849154428513 :: y;
      29119466873430120087600613328249424779270796783992487360719643767573601999713 ::
        3958299054829537742864582106017184061722639092988065151129335260536315109458 ::
          43479242255175171001838189563874540597990473019692063351423753721614930632963 ::
            88355390856851347664838411549702447692461501850296735159902053070832012382560 :: y;
    have y :=
      454749384127137290062595848992302229338794526831216077662452551366060540304 ::
        1396478876394004410654056204307809334133652869412855666410759001688980922465 ::
          4749936245694721120356919936140135582938388200415319468858185791682534006785 ::
            10120514528675490820269042919564186191150405930414551569179251170597822026336 :: y;
    623756550104535197659301845150866145034451854367121037583709570874493370368 ::
      161356162924105458559363222459459570277641500915267944556187622364438369 ::
        11647438062430812801275974054653467006021982754198308868132646018282676029537 ::
          4184462407970623242784862516535741677567473937766188290921556083876768534880 :: y;
  have y :=
    have y :=
      8747135119312007094059856508009509697541881501736992 ::
        43141282506494323981198556588498344971988289290836050530449982472352958580896 ::
          37251106365311337916236315537194390323870063180428894173893248605299553214519 ::
            43888483282973893038704095700168197773463694765808778008086669052318791589920 ::
              623752236512696050170667049405909897448395841556132049088377999033770270721 :: y;
    41307177708570997391196364540966025678837160393889846908930462365379475296 ::
      14645450542489042924841464388304138942252873396794729933043981066547930816769 ::
        23239350910101869407504811872275860787385689278007770629886259184760348827912 ::
          86989611558285984996057776045221155053335024396652453401463830478596610457600 :: y;
  have y :=
    43141160866058390019287780202266301161570552504209600937909292383996787121948 ::
      9214675977584056277598631111769336528540551322874567049164615393610272653393 ::
        43446786587377597372851542321814348306081286142543282891160787825627644173079 ::
          43889366733561717879169089437746232410735211616855312129602300935182011596800 :: y;
  1976633781366779608621611923554401 ::
    16283644739980767008689334510635992089553574788656928373981489531024130204215 ::
      43874825126219245533282470050005825850471789395058220223163315212233434733670 ::
        115792089237316193957108402321038861006022861011029911580715882401746129518674 :: y)
-/
#guard_msgs (whitespace := lax) in
#print EvmShakeSlhDsa.SlhDsa.Proofs.fips256sPrefixNumber

/--
info: def EvmShakeSlhDsa.SlhDsa.Proofs.fips256fPrefixNumber : ℕ :=
EthLib.Execution.Evm.Logic.NatCode.ofWords
  (have y :=
    have y :=
      have y :=
        have y :=
          have y :=
            [58078022991438968658106878280469104222269211309687690553820694653727676563200,
              452306550072352587119688115124629207707093118031147146441386571713016991840,
              14524173047112996777284868059236509344997694267139384226877029425118732944992,
              43887158147491229676657582647616850546100227475757163776190798675443877695765,
              43904909601138167828697306375605816782838164961843819326227628208297038534235];
          43450499015841886248401443285899112676872286247683115314650215345089853521686 ::
            10574138709069090938441104051886740500841822387541246699185940873074499321600 ::
              115341536360915083045055878387269446352059834298844476006220630396621738153495 ::
                58072729325135560724630510068247505157184242594811454666004344698422591357009 :: y;
        have y :=
          115790474862270930723617703192238240718863321071160071718660226277908278591570 ::
            43877219636335128061190813673859807466142309262762417747990025107149319182208 ::
              46135903653852135648697483970072691880293590099063992938429959779295166404192 ::
                14522712468424031251591437025281760652212594707708677556587382309064303247104 ::
                  115379309810389743077857298761597866060136314348064754966062067308376305441680 :: y;
        115341536360915199596455735161843706644614290325676758141093285577503660834582 ::
          43450493256530318500967138537556386915294717141969650929736720243912764843007 ::
            115792082931150658832039118605465244964170642565389348684449756748747881078792 ::
              12846738133112329820774435124712942804733019621356751478839313675882139156480 :: y;
      have y :=
        have y :=
          12467535675396259369253714498293848841584042202544080857999198382606989139045 ::
            115790322417210987830411153780847092606584848746307192158796628639007494946843 ::
              43886109109283204522876562013089134001157786947136263942732636983553553399552 ::
                115378809225939055211976806481685085125821564101741639839489244955507545079807 ::
                  115790476820207258969729390569250303674336761021594849655064929190458557923072 :: y;
        58072729325135560724630510068247505157184242594811454666004344628053847113809 ::
          58078022991438968658106878280469104222269211309687690553820694653727676563200 ::
            452306550072352587119688115124629207707093118031147146441386571713016991840 ::
              14524173047112996777284868059236503769812021589919671380417379217307474485256 :: y;
      have y :=
        450700428946834933897880073287491664297407477922127949086179950423344943131 ::
          65302778707770992293916497205222491576358398742577829441392743408142892662783 ::
            9992187898164161278956893466646420454543246213789609057004354673540155768576 ::
              115341536360915083045055878387269446352059834298844476006220630396621738153495 :: y;
      115339783290383051574654190681439204701875189316297362590253009568070648208225 ::
        2940602064030042865960220648483127689292383161402814663488880072007000063766 ::
          10630055919728822079526546375980171605486336079995616108006519399282603196415 ::
            10120721586056756460837802025860437285525248485690289080838507475039883821311 :: y;
    have y :=
      have y :=
        have y :=
          10630042116341437716667043614328396038212476132439626670209096784242481848401 ::
            58078022991438968658106878280469104222269211309687690553820694653727676563200 ::
              452306550072352587119688115124629207707093118031147146441386571713016991840 ::
                14524173047112996777284868059236500285319915510768985895676802806154927278107 ::
                  65302723493905122092534316328651791407225217878989470582440017733734719317503 :: y;
        115341536937283502609158199442533999977531810536001038898479570710813560168464 ::
          12467535891075422924727863642342953139119718690292472884791982467272646066175 ::
            115378808372710132789212788833607377450824899333597250134436099897679022941951 ::
              450552876409824543144749524950271274812733727729861234399299337486803664662 :: y;
      have y :=
        115792082931150764720077665374368290598197065783479046614541002232109943819114 ::
          39522650312822112889154359529633841256506666002618387197080390662218580451409 ::
            9670073373377320655219316244100588973252555884448435824257528939369312747775 ::
              9992406324768301255461282095965289626474320307515968847562786592083482247167 ::
                115379310457428463240122808512661238046364731789937584920856164439993536806656 :: y;
      115790322417210988285886410461130428174890614130685224252853718700336505839648 ::
        12467536322433746853136358194119142365921840714020630242336418734166539435776 ::
          115341536360915199596455735161843706644614290325676758141093285577503660834582 ::
            43450493256530318500967138537556386915294717141969650929736720243912764843007 :: y;
    have y :=
      have y :=
        452306542430745823139131653094680627808059847934219030151016509179482413153 ::
          735576937980642177235235112454622856025619237196640758297112094975272746752 ::
            115341536929645190068144620943811467128701636055559047884149636433128732459107 ::
              115792089212712662877543552123030567801936687955095022331484771704443880527953 ::
                43761464811048662872594481361414500580324566647983779495750709262746150994021 :: y;
      115379309810389743077857298761597866060136314348064754966062067308376305441680 ::
        43450499015841886248401443285899112676872286247683115314650215345089853521686 ::
          10574590043858474933312612119569418154358126889560497108399042295527542329440 ::
            3668685359498601145348993418727407053245675378697192436697265569293699907328 :: y;
    have y :=
      10120721586056756460837802025860437285611840097295459676511369984241626520704 ::
        46586463431902962258274758688038475682360058078056584727527078341404606267392 ::
          115790476818522262302640157471905077173015838215973669488994962358532349911072 ::
            12841444466808921430660954442348926887099681255880487606420791967036446146304 :: y;
    450552876409824543144749524950271274812733727729861234399299337486803664662 ::
      10630042116341437716667043614328396038212476132439626671408490953129586610785 ::
        3025403824741248921225755488037749045235218877357494005690088634093404225302 ::
          10630055919728822079526546375980171605486336079995616108006519399282603196415 :: y;
  have y :=
    have y :=
      have y :=
        have y :=
          10120611158115182100857534409096446717528259296039304921085170189132818816099 ::
            115792089212682736498444687055784821168499706971642508688061155854526660894728 ::
              12467535675396259369253714498293848841584042202544080857999198382606989139045 ::
                115790322417210987830411153780847092606584848746307192158796628639007494963456 ::
                  36680414561188732792192407810808044803258329544114326942143791400913171408639 :: y;
        2968864718668340622679089968013975652728739392657474199030197235652040392470 ::
          10630055919728822079526546375980171605486336079995616108006519399282603196415 ::
            10120721586056756460837802025860437285525527396252614683088667819105125951231 ::
              450552876409824998423655215475951979080524571584674836488645646787123675135 :: y;
      have y :=
        115379309810389743077857298761597866060136314348064754966062067308376305441680 ::
          43450499015841886248401443285899112676872286247683115314650215345089853521686 ::
            10573698445489114374185214907275731329959117465946808933445029479107224668188 ::
              46586463431902962258267811683251938120093452429392585478051948804259994140927 ::
                115378809225728432235530839997573121445164104478634529915333996178533609656929 :: y;
      115792089212712662877543552123030567801936687955035157265974195726169146482880 ::
        12891627037641767345773806478608322359819643679482904233041535339356622290943 ::
          1766822461220127293436281699705582842605832492309168540786666295753972624 ::
            43478768514958858427500388254116866219613049394716398841661601474709484011264 :: y;
    have y :=
      have y :=
        45231284858230414378617256912454018276555382708911207955090490541997280987163 ::
          65302723493905122092534316328651791407225217878989470582440017733734719317503 ::
            115339783290383051574654190681439204701875189316297362590253009568070637736216 ::
              43479141129059823769138659305415588330542733258292028932399803399925963751168 ::
                115341536929645190068144620943811467128701636055559047884149636433128732459107 :: y;
      43886716436003883808886140796234826665426922273020387867978740785978416717918 ::
        43477475384520439266484589393365048979947169458425569425015338310600400601190 ::
          115341536360906404914097753251683173650636432087148158222258486592439981179135 ::
            115379310026069316465279135592283253708208493550915559121026441766433519050780 :: y;
    have y :=
      43648376866889893420195594240498911970568569701888245071865092466301997175063 ::
        43920065701216904378357415914470058993582152169800741481338594398226864955652 ::
          29102334017642049280799395557938186683998951522253916856075067459398086885458 ::
            43886937318847287652874861377677663669609529198453246716030929969160507580552 :: y;
    1908864525185758532467249241098701574357673674909671393406624297534669987937 ::
      4128024913715381650906350977957648840835712707954128199216334274916273444443 ::
        43479242255175171107764281348524778487719419536321439867054943577728452811617 ::
          3845220842683721133224811710974262585117572128539455315754159562921890824273 :: y;
  have y :=
    have y :=
      have y :=
        14521877381629120598718574697189614927419427016541100294575719945991346173024 ::
          14645429460334956561508273727201894203843451168355309447169356394010054250848 ::
            14478214614749696257358897434576827988104538461837264760430799916095768692768 ::
              36808504782782230109045859291507551696014720278210603903090566923802619433312 ::
                28995888491562162365741613769694764895746129838258705079775855089849154428513 :: y;
      29119466873430120087625133256903279001004530336426892307657543593528539634529 ::
        3958299054829537742864582106017184061722639092988065151129335260536315109458 ::
          43479242255175171001838189563874540597990473019692063351423753721614930632963 ::
            88807703705434614053211735709892634832513337727896893613181184258362923045216 :: y;
    have y :=
      454749384127137346556511467472429103862228563695998738456555358602651500944 ::
        1396478876394004410654056204307809334133652869412856875336578616318155628641 ::
          4749936245694721120356919936140135582938388200415319468858185791682534006785 ::
            10120514528675490820269042919564186191150405930414551569179251170597822026336 :: y;
    623756550104535197659301845150866145034451854367121037583709570874493370368 ::
      161356162924105458559363222459459570277641500915267944556187622364438369 ::
        11647438062431224177415304730308424905028769151967871727467579502761282110561 ::
          4184462407971034618948712746700134641596846827826840130751755977020755956064 :: y;
  have y :=
    have y :=
      8747135119312007094059856508009509697541881501736992 ::
        43141282506494326592472878509357542727676694537650883927961602192550863636640 ::
          37251106365311337916236315538655891961200966098632579006609531624955485757495 ::
            43888483282973893038704095700168220074208893296431919543804941700680297570336 ::
              623752236512696050170667049405909897448395841556132049088377999033770270721 :: y;
    41307177708570997391196364540966025678837160393889846908930462365379475296 ::
      14645450542489042924841464388304138942252873396794729937766347549421870997761 ::
        23691663785645082463028775827133063014457155829245073505705962853394869739784 ::
          86989611908765291669016093377353852821921126072139015727207555752599476240384 :: y;
  have y :=
    43141160866058390025564882311797401082457771374763932596495145891758572134172 ::
      9214675977584056277598631111769336528540551322874567025552782979262046584913 ::
        43437952352053705451203625834310633713502174684543122517107506340093995064087 ::
          43889366733561717879169089437746232410735211616855312129602300935182011596800 :: y;
  507607881882581779548667112287396132 ::
    97840891693318975914174410049292207995697933137614206433065637667269654369 ::
      122576346375793770149815956344210756010201087090751348771911012154741647359 ::
        115792089237316193957108402321038861180247432874476128471606558590317506330706 :: y)
-/
#guard_msgs (whitespace := lax) in
#print EvmShakeSlhDsa.SlhDsa.Proofs.fips256fPrefixNumber

/--
info: def EvmShakeSlhDsa.SlhDsa.Proofs.fips128sShakeOff : ℕ :=
1290
-/
#guard_msgs (whitespace := lax) in
#print EvmShakeSlhDsa.SlhDsa.Proofs.fips128sShakeOff

/--
info: def EvmShakeSlhDsa.SlhDsa.Proofs.fips128fShakeOff : ℕ :=
1291
-/
#guard_msgs (whitespace := lax) in
#print EvmShakeSlhDsa.SlhDsa.Proofs.fips128fShakeOff

/--
info: def EvmShakeSlhDsa.SlhDsa.Proofs.fips192sShakeOff : ℕ :=
1292
-/
#guard_msgs (whitespace := lax) in
#print EvmShakeSlhDsa.SlhDsa.Proofs.fips192sShakeOff

/--
info: def EvmShakeSlhDsa.SlhDsa.Proofs.fips192fShakeOff : ℕ :=
1291
-/
#guard_msgs (whitespace := lax) in
#print EvmShakeSlhDsa.SlhDsa.Proofs.fips192fShakeOff

/--
info: def EvmShakeSlhDsa.SlhDsa.Proofs.fips256sShakeOff : ℕ :=
1289
-/
#guard_msgs (whitespace := lax) in
#print EvmShakeSlhDsa.SlhDsa.Proofs.fips256sShakeOff

/--
info: def EvmShakeSlhDsa.SlhDsa.Proofs.fips256fShakeOff : ℕ :=
1290
-/
#guard_msgs (whitespace := lax) in
#print EvmShakeSlhDsa.SlhDsa.Proofs.fips256fShakeOff

/--
info: def EvmShakeSlhDsa.Shake256.Proofs.prefixNumber : ℕ :=
EthLib.Execution.Evm.Logic.NatCode.ofWords
  (have y :=
    have y :=
      have y :=
        have y :=
          [115341536360915083045055878387269446352059834298844476006220630396621738153495,
            58072729325135560724630510068247505157184242594811454666004344698422591357009,
            58078022991438968658106878280469104222269211309687690553820694653727676563200,
            452306550072352587119688115124629207707093118031147146441386571713016991840,
            14524173047112996777284868059236509344997694267139384226876679833197658310240,
            43887158147491229676657582647616850546100227475757163776190798675443877695765,
            43896337632173458131303382776542822784218339026339173272746251354583764522587];
        43877219636335128061190813673859807466142309262762417747990025107149319182208 ::
          46135903653852135648697483970072691880293590099063992938429959779295166404192 ::
            14522712468424031251591437025281760652212594707708677556587382309064303247104 ::
              115379309810389743077857298761597866060136314348064754966062067308376305441680 ::
                43450499015841886248401443285899112676872286247683115314650215345089853521686 ::
                  10574138709069090938441104051886740500841822387541246699185940873074499321600 :: y;
      have y :=
        115790476820207258969729390569250303674336761021594849655064929190458557923072 ::
          115341536360915199596455735161843706644614290325676758141093285577503660834582 ::
            43450493256530318500967138537556386915294717141969650929736720243912764843007 ::
              115792082931150658832039118605465244964170642565389348684449756748747881078792 ::
                12846738133112329820774435124712942804733019621356751478839313675882139156480 ::
                  115790474862270930723617703192238240718863321071160071718660226277908278591570 :: y;
      452306550072352587119688115124629207707093118031147146441386571713016991840 ::
        14524173047112996777284868059236503769812021589919671380417379217307474485256 ::
          12467535675396259369253714498293848841584042202544080857999198382606989139045 ::
            115790322417210987830411153780847092606584848746307192158796628639007494946843 ::
              43886109109283204522876562013089134001157786947136263942732636983553553399552 ::
                115378809225939055211976806481685085125821564101741639839489244955507545079807 :: y;
    have y :=
      have y :=
        10120721586056756460837802025860437285525248485690289080838507475039883821311 ::
          450700428946834933897880073287491664297407477922127949086179950423344943131 ::
            65302778707770992293916497205222491576358398742577829441392743408142892662783 ::
              9992187898164161278956893466646420454543246213789609057004354673540155768576 ::
                115341536360915083045055878387269446352059834298844476006220630396621738153495 ::
                  58072729325135560724630510068247505157184242594811454666004344628053847113809 ::
                    58078022991438968658106878280469104222269211309687690553820694653727676563200 :: y;
      452306550072352587119688115124629207707093118031147146441386571713016991840 ::
        14524173047112996777284868059236500285319915510768985895676802806154927278107 ::
          65302723493905122092534316328651791407225217878989470582440017733734719317503 ::
            115339783290383051574654190681439204701875189316297362590253009568070648208225 ::
              2940602064030042865960220648483127689292383161402814663488880072007000063766 ::
                10630055919728822079526546375980171605486336079995616108006519399282603196415 :: y;
    have y :=
      115341536937283502609158199442533999977531810536001038898479570710813560168464 ::
        12467535891075422924727863642342953139119718690292472884791982467272646066175 ::
          115378808372710132789212788833607377450824899333597250134436099897679022941951 ::
            450552876409824543144749524950271274812733727729861234399299337486803664662 ::
              10630042116341437716667043614328396038212476132439626670209096784242481848401 ::
                58078022991438968658106878280469104222269211309687690553820694653727676563200 :: y;
    43450493256530318500967138537556386915294717141969650929736720243912764843007 ::
      115792082931150764720077665374368290596546164514312803257678166572060169537168 ::
        39522650312822112889154359529633841256506666002618387197080041070297505816657 ::
          9670039889123560054124691267667850894871259227115063028866507408685383221503 ::
            9992406324768301255461282095965289626474320307515968847562786592083482247167 ::
              115379310457428463240122808512661238046364731789937584920856164439993536806656 :: y;
  have y :=
    have y :=
      have y :=
        735576937980642177235235112454622856025619237196640758297112094975272746752 ::
          115341536929645190068144620943811467128701636055559047884149636433128732459107 ::
            115792089212712662877543552123030567801936687955095022331484771704443880527953 ::
              43761464811048662872594481361414500580324566647983779495750709262746150994021 ::
                115790322417210988285886410461130428174890614130685224252853718700336505839648 ::
                  12467536322433746853136358194119142365921840714020630242336418734166539435776 ::
                    115341536360915199596455735161843706644614290325676758141093285577503660834582 :: y;
      12841444466808921430660954442348926887099681255880487606420791967036446146304 ::
        115379309810389743077857298761597866060136314348064754966062067308376305441680 ::
          43450499015841886248401443285899112676872286247683115314650215345089853521686 ::
            10574590043858474933312612119569418154358126889560497108399042295527542329440 ::
              3668685359498601145348993418727407053245675378697192436697265569293699907328 ::
                452306542430745823139131653094680627808059847934219030151016509179482413153 :: y;
    have y :=
      10630042116341437716667043614328396038212476132439626671408490953129586610785 ::
        3025403824741248921225755488037749045235218877357494005690088634093404225302 ::
          10630055919728822079526546375980171605486336079995616108006519399282603196415 ::
            10120721586056756460837802025860437285611840097295459676511369984241626520704 ::
              46586463431902962258274758688038475682360058078056584727527078341404606267392 ::
                115790476818522262302640157471905077173015838215973669488994962358532349911072 :: y;
    10120611158115182100857534409096446717528259296039304921085170189132818816099 ::
      115792089212682736498444687055784821168499706971642508688061155854526660894728 ::
        12467535675396259369253714498293848841584042202544080857999198382606989139045 ::
          115790322417210987830411153780847092606584848746307192158796628639007494963456 ::
            36680414561188732792192407810808044803258329544114326942143791400913171408639 ::
              450552876409824543144749524950271274812733727729861234399299337486803664662 :: y;
  have y :=
    have y :=
      10573698445489114374185214907275731329959117465946808933445029479107224668188 ::
        46586463431902962258267811683251938120093452429392585478051948804259994140927 ::
          115378809225728432235530839997573121445164104478634529915333996178533609656929 ::
            2968864718668340622679089968013975652728739392657474199030197235652040392470 ::
              10630055919728822079526546375980171605486336079995616108006519399282603196415 ::
                10120721586056756460837802025860437285525527396252614683088667819105125951231 ::
                  450552876409824998423655215475951979080524571584674836488645646787123675135 :: y;
    115792089212712662877543552123030567801936687955035157265974195726169146482880 ::
      12891627037641767345773806478608322359819643679482904233041535339356622290943 ::
        1766822461220127293436281699705582842605832492309168540786666295753972624 ::
          43478768514958858427500388254116866219613049394716398841661601474709484011264 ::
            115379309810389743077857298761597866060136314348064754966062067308376305441680 ::
              43450499015841886248401443285899112676872286247683115314650215345089853521686 :: y;
  have y :=
    115379310026069316465279135592283253708208493550915559121026441766433519050780 ::
      45231284858230414378617256912454018276555382708911207955090490541997280987163 ::
        65302723493905122092534316328651791407225217878989470582440017733734719317503 ::
          115339783290383051574654190681439204701875189316297362590253009568070637736216 ::
            43479141129059823769138659305415588330542733258292028932399803399925963751168 ::
              115341536929645190068144620943811467128701636055559047884149636433128732459107 :: y;
  140488050555477958398721108245298378164708451614757 ::
    43064033841997037168881046043204825939368373387810594389879955285998735654994 ::
      43886937318847287652874861377677663669609529198453246716030929969139670278280 ::
        43886716436003883808885676108866234030182273575020456060360075142914512412766 ::
          43477475384520439266484589393365048979947169458425569425015338310600400601190 ::
            115341536360906404914097753251683173650636432087148158222258486592439981179135 :: y)
-/
#guard_msgs (whitespace := lax) in
#print EvmShakeSlhDsa.Shake256.Proofs.prefixNumber

/--
info: def EvmShakeSlhDsa.Shake256.Proofs.runtimePrefix : ByteArray :=
EthLib.Execution.Evm.Logic.NatCode.ofNat EvmShakeSlhDsa.Shake256.Proofs.prefixNumber 3189
-/
#guard_msgs (whitespace := lax) in
#print EvmShakeSlhDsa.Shake256.Proofs.runtimePrefix

/--
info: def EvmShakeSlhDsa.Shake256.Proofs.permBytesAt : ℕ → ByteArray :=
fun o =>
  EvmShakeSlhDsa.Shake256.Proofs.flatBytes
      (EvmShakeSlhDsa.Asm.raw [91, 95, 91] ++ EvmShakeSlhDsa.Asm.many 5 EvmShakeSlhDsa.Shake256.parity ++
                  EvmShakeSlhDsa.Asm.many 5 EvmShakeSlhDsa.Shake256.delta ++
                EvmShakeSlhDsa.Asm.many 5 EvmShakeSlhDsa.Shake256.row ++
              EvmShakeSlhDsa.Asm.raw (List.replicate 10 80) ++
            EvmShakeSlhDsa.Shake256.Proofs.iotaCopyCode o ++
          EvmShakeSlhDsa.Shake256.Proofs.loopStepCode o ++
        EvmShakeSlhDsa.Asm.raw [80, 86]) ++
    EvmShakeSlhDsa.Shake256.Proofs.rcTableBytes
-/
#guard_msgs (whitespace := lax) in
#print EvmShakeSlhDsa.Shake256.Proofs.permBytesAt

/--
info: def EvmShakeSlhDsa.Shake256.Proofs.iotaCopyCode : ℕ → EvmShakeSlhDsa.Asm.Code :=
fun o =>
  EvmShakeSlhDsa.Asm.push 8 ++ EvmShakeSlhDsa.Asm.dup 2 ++
                        EvmShakeSlhDsa.Asm.raw (97 :: EvmShakeSlhDsa.Asm.be 2 (o + 1158)) ++
                      EvmShakeSlhDsa.Asm.raw [1] ++
                    EvmShakeSlhDsa.Asm.add 1 ++
                  EvmShakeSlhDsa.Asm.push 1600 ++
                EvmShakeSlhDsa.Asm.raw [57] ++
              EvmShakeSlhDsa.Asm.rd 1600 ++
            EvmShakeSlhDsa.Asm.shr 192 ++
          EvmShakeSlhDsa.Asm.rd 800 ++
        EvmShakeSlhDsa.Asm.raw [24] ++
      EvmShakeSlhDsa.Asm.wr 800 ++
    EvmShakeSlhDsa.Asm.copy 0 800 800
-/
#guard_msgs (whitespace := lax) in
#print EvmShakeSlhDsa.Shake256.Proofs.iotaCopyCode

/--
info: def EvmShakeSlhDsa.Shake256.Proofs.loopStepCode : ℕ → EvmShakeSlhDsa.Asm.Code :=
fun o =>
  EvmShakeSlhDsa.Asm.add 9 ++ EvmShakeSlhDsa.Asm.dup 1 ++ EvmShakeSlhDsa.Asm.push 216 ++
        EvmShakeSlhDsa.Asm.raw [20, 21] ++
      EvmShakeSlhDsa.Asm.raw (97 :: EvmShakeSlhDsa.Asm.be 2 (o + 2)) ++
    EvmShakeSlhDsa.Asm.raw [87]
-/
#guard_msgs (whitespace := lax) in
#print EvmShakeSlhDsa.Shake256.Proofs.loopStepCode

/-! ## The assembly under `permBytesAt` -/

/--
info: inductive EvmShakeSlhDsa.Asm.Piece : Type
number of parameters: 0
constructors:
EvmShakeSlhDsa.Asm.Piece.bytes : List UInt8 → EvmShakeSlhDsa.Asm.Piece
EvmShakeSlhDsa.Asm.Piece.mark : String → EvmShakeSlhDsa.Asm.Piece
EvmShakeSlhDsa.Asm.Piece.addr : String → EvmShakeSlhDsa.Asm.Piece
-/
#guard_msgs (whitespace := lax) in
#print EvmShakeSlhDsa.Asm.Piece

/--
info: @[reducible] def EvmShakeSlhDsa.Asm.Code : Type :=
List EvmShakeSlhDsa.Asm.Piece
-/
#guard_msgs (whitespace := lax) in
#print EvmShakeSlhDsa.Asm.Code

/--
info: def EvmShakeSlhDsa.Asm.raw : List UInt8 → EvmShakeSlhDsa.Asm.Code :=
fun b => [EvmShakeSlhDsa.Asm.Piece.bytes b]
-/
#guard_msgs (whitespace := lax) in
#print EvmShakeSlhDsa.Asm.raw

/--
info: def EvmShakeSlhDsa.Asm.be : ℕ → ℕ → List UInt8 :=
fun n x => List.map (fun i => (x >>> (8 * i)).toUInt8) (List.range n).reverse
-/
#guard_msgs (whitespace := lax) in
#print EvmShakeSlhDsa.Asm.be

/--
info: def EvmShakeSlhDsa.Asm.push : ℕ → EvmShakeSlhDsa.Asm.Code :=
fun x =>
  have n := if x = 0 then 0 else x.log2 / 8 + 1;
  EvmShakeSlhDsa.Asm.raw ((95 + n).toUInt8 :: EvmShakeSlhDsa.Asm.be n x)
-/
#guard_msgs (whitespace := lax) in
#print EvmShakeSlhDsa.Asm.push

/--
info: def EvmShakeSlhDsa.Asm.dup : ℕ → EvmShakeSlhDsa.Asm.Code :=
fun n => EvmShakeSlhDsa.Asm.raw [(127 + n).toUInt8]
-/
#guard_msgs (whitespace := lax) in
#print EvmShakeSlhDsa.Asm.dup

/--
info: def EvmShakeSlhDsa.Asm.add : ℕ → EvmShakeSlhDsa.Asm.Code :=
fun x => EvmShakeSlhDsa.Asm.push x ++ EvmShakeSlhDsa.Asm.raw [1]
-/
#guard_msgs (whitespace := lax) in
#print EvmShakeSlhDsa.Asm.add

/--
info: def EvmShakeSlhDsa.Asm.shl : ℕ → EvmShakeSlhDsa.Asm.Code :=
fun n => EvmShakeSlhDsa.Asm.push n ++ EvmShakeSlhDsa.Asm.raw [27]
-/
#guard_msgs (whitespace := lax) in
#print EvmShakeSlhDsa.Asm.shl

/--
info: def EvmShakeSlhDsa.Asm.shr : ℕ → EvmShakeSlhDsa.Asm.Code :=
fun n => EvmShakeSlhDsa.Asm.push n ++ EvmShakeSlhDsa.Asm.raw [28]
-/
#guard_msgs (whitespace := lax) in
#print EvmShakeSlhDsa.Asm.shr

/--
info: def EvmShakeSlhDsa.Asm.mask : ℕ → EvmShakeSlhDsa.Asm.Code :=
fun n => EvmShakeSlhDsa.Asm.push (2 ^ n - 1) ++ EvmShakeSlhDsa.Asm.raw [22]
-/
#guard_msgs (whitespace := lax) in
#print EvmShakeSlhDsa.Asm.mask

/--
info: def EvmShakeSlhDsa.Asm.rd : ℕ → EvmShakeSlhDsa.Asm.Code :=
fun a => EvmShakeSlhDsa.Asm.push a ++ EvmShakeSlhDsa.Asm.raw [81]
-/
#guard_msgs (whitespace := lax) in
#print EvmShakeSlhDsa.Asm.rd

/--
info: def EvmShakeSlhDsa.Asm.wr : ℕ → EvmShakeSlhDsa.Asm.Code :=
fun a => EvmShakeSlhDsa.Asm.push a ++ EvmShakeSlhDsa.Asm.raw [82]
-/
#guard_msgs (whitespace := lax) in
#print EvmShakeSlhDsa.Asm.wr

/--
info: def EvmShakeSlhDsa.Asm.copy : ℕ → ℕ → ℕ → EvmShakeSlhDsa.Asm.Code :=
fun dst src n =>
  EvmShakeSlhDsa.Asm.push n ++ EvmShakeSlhDsa.Asm.push src ++ EvmShakeSlhDsa.Asm.push dst ++ EvmShakeSlhDsa.Asm.raw [94]
-/
#guard_msgs (whitespace := lax) in
#print EvmShakeSlhDsa.Asm.copy

/--
info: def EvmShakeSlhDsa.Asm.many : ℕ → (ℕ → EvmShakeSlhDsa.Asm.Code) → EvmShakeSlhDsa.Asm.Code :=
fun n f => List.flatMap f (List.range n)
-/
#guard_msgs (whitespace := lax) in
#print EvmShakeSlhDsa.Asm.many

/--
info: def EvmShakeSlhDsa.Shake256.rol : ℕ → EvmShakeSlhDsa.Asm.Code :=
fun n =>
  if n = 0 then []
  else
    EvmShakeSlhDsa.Asm.dup 1 ++ EvmShakeSlhDsa.Asm.shl n ++ EvmShakeSlhDsa.Asm.raw [144] ++
          EvmShakeSlhDsa.Asm.shr (64 - n) ++
        EvmShakeSlhDsa.Asm.raw [23] ++
      EvmShakeSlhDsa.Asm.mask 64
-/
#guard_msgs (whitespace := lax) in
#print EvmShakeSlhDsa.Shake256.rol

/--
info: def EvmShakeSlhDsa.Shake256.parity : ℕ → EvmShakeSlhDsa.Asm.Code :=
fun x =>
  EvmShakeSlhDsa.Asm.rd (32 * x) ++
    EvmShakeSlhDsa.Asm.many 4 fun y => EvmShakeSlhDsa.Asm.rd (32 * (x + 5 * (y + 1))) ++ EvmShakeSlhDsa.Asm.raw [24]
-/
#guard_msgs (whitespace := lax) in
#print EvmShakeSlhDsa.Shake256.parity

/--
info: def EvmShakeSlhDsa.Shake256.delta : ℕ → EvmShakeSlhDsa.Asm.Code :=
fun x =>
  EvmShakeSlhDsa.Asm.dup (x + 5 - (x + 1) % 5) ++ EvmShakeSlhDsa.Shake256.rol 1 ++
      EvmShakeSlhDsa.Asm.dup (x + 6 - (x + 4) % 5) ++
    EvmShakeSlhDsa.Asm.raw [24]
-/
#guard_msgs (whitespace := lax) in
#print EvmShakeSlhDsa.Shake256.delta

/--
info: def EvmShakeSlhDsa.Shake256.row : ℕ → EvmShakeSlhDsa.Asm.Code :=
fun y =>
  have lanes :=
    EvmShakeSlhDsa.Asm.many 5 fun x =>
      let col := (x + 3 * y) % 5;
      let i := ⟨col + 5 * (x % 5), ⋯⟩;
      EvmShakeSlhDsa.Asm.rd (32 * ↑i) ++ EvmShakeSlhDsa.Asm.dup (6 + x - col) ++ EvmShakeSlhDsa.Asm.raw [24] ++
        EvmShakeSlhDsa.Shake256.rol EthLib.Cryptography.Hash.Keccak.RHO[i].toNat;
  have chiRow :=
    EvmShakeSlhDsa.Asm.many 5 fun x =>
      EvmShakeSlhDsa.Asm.dup (5 - (x + 1) % 5) ++ EvmShakeSlhDsa.Asm.raw [25] ++
                EvmShakeSlhDsa.Asm.dup (6 - (x + 2) % 5) ++
              EvmShakeSlhDsa.Asm.raw [22] ++
            EvmShakeSlhDsa.Asm.dup (6 - x) ++
          EvmShakeSlhDsa.Asm.raw [24] ++
        EvmShakeSlhDsa.Asm.wr (800 + 32 * (x + 5 * y));
  lanes ++ chiRow ++ EvmShakeSlhDsa.Asm.raw (List.replicate 5 80)
-/
#guard_msgs (whitespace := lax) in
#print EvmShakeSlhDsa.Shake256.row

/--
info: def EvmShakeSlhDsa.Shake256.Proofs.flatBytes : EvmShakeSlhDsa.Asm.Code → ByteArray :=
fun x => List.brecOn x EvmShakeSlhDsa.Shake256.Proofs.flatBytes._f
-/
#guard_msgs (whitespace := lax) in
#print EvmShakeSlhDsa.Shake256.Proofs.flatBytes

/--
info: def EvmShakeSlhDsa.Shake256.Proofs.rcTableBytes : ByteArray :=
EvmShakeSlhDsa.Shake256.Proofs.rcTableList.toByteArray
-/
#guard_msgs (whitespace := lax) in
#print EvmShakeSlhDsa.Shake256.Proofs.rcTableBytes

/--
info: def EvmShakeSlhDsa.Shake256.Proofs.rcTableList : List UInt8 :=
List.flatMap (fun c => 103 :: EvmShakeSlhDsa.Asm.be 8 c.toNat) EthLib.Cryptography.Hash.Keccak.RC.toList
-/
#guard_msgs (whitespace := lax) in
#print EvmShakeSlhDsa.Shake256.Proofs.rcTableList

/-! ## The sizes and the Keccak-256 digests of the runtimes

`Checks.Bytecode` proves each from the literal bytes of the runtime.
-/

/--
info: EvmShakeSlhDsa.Shake256.Proofs.xofBytecode_size : EvmShakeSlhDsa.Shake256.Proofs.xofBytecode.size = 4562
-/
#guard_msgs (whitespace := lax) in
#check @EvmShakeSlhDsa.Shake256.Proofs.xofBytecode_size

/--
info: EvmShakeSlhDsa.Shake256.Proofs.xofBytecode_keccak256 : (EthLib.Cryptography.Hash.Keccak.keccak256
      EvmShakeSlhDsa.Shake256.Proofs.xofBytecode).toList =
  [0, 82, 221, 127, 246, 52, 79, 48, 241, 233, 42, 137, 34, 170, 213, 120, 155, 146, 126, 159, 138, 104, 164, 249, 181,
    81, 155, 32, 90, 89, 162, 190]
-/
#guard_msgs (whitespace := lax) in
#check @EvmShakeSlhDsa.Shake256.Proofs.xofBytecode_keccak256

/--
info: EvmShakeSlhDsa.SlhDsa.Proofs.leanSphincsCode_size : EvmShakeSlhDsa.SlhDsa.Proofs.leanSphincsCode.size = 1509
-/
#guard_msgs (whitespace := lax) in
#check @EvmShakeSlhDsa.SlhDsa.Proofs.leanSphincsCode_size

/--
info: EvmShakeSlhDsa.SlhDsa.Proofs.leanSphincsCode_keccak256 : (EthLib.Cryptography.Hash.Keccak.keccak256
      EvmShakeSlhDsa.SlhDsa.Proofs.leanSphincsCode).toList =
  [124, 194, 212, 72, 180, 234, 146, 155, 121, 91, 34, 181, 244, 230, 2, 123, 24, 204, 47, 208, 68, 165, 136, 8, 71, 34,
    21, 251, 70, 48, 216, 177]
-/
#guard_msgs (whitespace := lax) in
#check @EvmShakeSlhDsa.SlhDsa.Proofs.leanSphincsCode_keccak256

/--
info: EvmShakeSlhDsa.SlhDsa.Proofs.fips128sCode_size : EvmShakeSlhDsa.SlhDsa.Proofs.fips128sCode.size = 5804
-/
#guard_msgs (whitespace := lax) in
#check @EvmShakeSlhDsa.SlhDsa.Proofs.fips128sCode_size

/--
info: EvmShakeSlhDsa.SlhDsa.Proofs.fips128sCode_keccak256 : (EthLib.Cryptography.Hash.Keccak.keccak256
      EvmShakeSlhDsa.SlhDsa.Proofs.fips128sCode).toList =
  [199, 10, 146, 67, 129, 232, 132, 162, 94, 120, 73, 127, 19, 61, 241, 127, 214, 240, 111, 88, 166, 37, 1, 230, 101,
    27, 87, 129, 88, 92, 111, 236]
-/
#guard_msgs (whitespace := lax) in
#check @EvmShakeSlhDsa.SlhDsa.Proofs.fips128sCode_keccak256

/--
info: EvmShakeSlhDsa.SlhDsa.Proofs.fips128fCode_size : EvmShakeSlhDsa.SlhDsa.Proofs.fips128fCode.size = 5805
-/
#guard_msgs (whitespace := lax) in
#check @EvmShakeSlhDsa.SlhDsa.Proofs.fips128fCode_size

/--
info: EvmShakeSlhDsa.SlhDsa.Proofs.fips128fCode_keccak256 : (EthLib.Cryptography.Hash.Keccak.keccak256
      EvmShakeSlhDsa.SlhDsa.Proofs.fips128fCode).toList =
  [161, 84, 216, 212, 69, 60, 91, 6, 253, 7, 164, 72, 28, 57, 221, 19, 14, 193, 156, 187, 72, 191, 52, 218, 103, 104,
    120, 201, 223, 2, 187, 114]
-/
#guard_msgs (whitespace := lax) in
#check @EvmShakeSlhDsa.SlhDsa.Proofs.fips128fCode_keccak256

/--
info: EvmShakeSlhDsa.SlhDsa.Proofs.fips192sCode_size : EvmShakeSlhDsa.SlhDsa.Proofs.fips192sCode.size = 5806
-/
#guard_msgs (whitespace := lax) in
#check @EvmShakeSlhDsa.SlhDsa.Proofs.fips192sCode_size

/--
info: EvmShakeSlhDsa.SlhDsa.Proofs.fips192sCode_keccak256 : (EthLib.Cryptography.Hash.Keccak.keccak256
      EvmShakeSlhDsa.SlhDsa.Proofs.fips192sCode).toList =
  [35, 83, 7, 13, 32, 57, 119, 37, 136, 133, 20, 87, 189, 34, 89, 144, 155, 243, 70, 183, 212, 81, 104, 152, 144, 200,
    95, 117, 250, 143, 248, 249]
-/
#guard_msgs (whitespace := lax) in
#check @EvmShakeSlhDsa.SlhDsa.Proofs.fips192sCode_keccak256

/--
info: EvmShakeSlhDsa.SlhDsa.Proofs.fips192fCode_size : EvmShakeSlhDsa.SlhDsa.Proofs.fips192fCode.size = 5805
-/
#guard_msgs (whitespace := lax) in
#check @EvmShakeSlhDsa.SlhDsa.Proofs.fips192fCode_size

/--
info: EvmShakeSlhDsa.SlhDsa.Proofs.fips192fCode_keccak256 : (EthLib.Cryptography.Hash.Keccak.keccak256
      EvmShakeSlhDsa.SlhDsa.Proofs.fips192fCode).toList =
  [251, 153, 102, 114, 59, 19, 58, 235, 61, 27, 211, 124, 198, 28, 47, 189, 36, 145, 58, 167, 143, 80, 137, 148, 185,
    77, 49, 19, 206, 248, 169, 82]
-/
#guard_msgs (whitespace := lax) in
#check @EvmShakeSlhDsa.SlhDsa.Proofs.fips192fCode_keccak256

/--
info: EvmShakeSlhDsa.SlhDsa.Proofs.fips256sCode_size : EvmShakeSlhDsa.SlhDsa.Proofs.fips256sCode.size = 5803
-/
#guard_msgs (whitespace := lax) in
#check @EvmShakeSlhDsa.SlhDsa.Proofs.fips256sCode_size

/--
info: EvmShakeSlhDsa.SlhDsa.Proofs.fips256sCode_keccak256 : (EthLib.Cryptography.Hash.Keccak.keccak256
      EvmShakeSlhDsa.SlhDsa.Proofs.fips256sCode).toList =
  [83, 0, 47, 34, 144, 112, 30, 164, 136, 45, 2, 18, 232, 137, 7, 141, 225, 83, 111, 64, 141, 16, 236, 55, 1, 117, 126,
    96, 152, 73, 10, 124]
-/
#guard_msgs (whitespace := lax) in
#check @EvmShakeSlhDsa.SlhDsa.Proofs.fips256sCode_keccak256

/--
info: EvmShakeSlhDsa.SlhDsa.Proofs.fips256fCode_size : EvmShakeSlhDsa.SlhDsa.Proofs.fips256fCode.size = 5804
-/
#guard_msgs (whitespace := lax) in
#check @EvmShakeSlhDsa.SlhDsa.Proofs.fips256fCode_size

/--
info: EvmShakeSlhDsa.SlhDsa.Proofs.fips256fCode_keccak256 : (EthLib.Cryptography.Hash.Keccak.keccak256
      EvmShakeSlhDsa.SlhDsa.Proofs.fips256fCode).toList =
  [38, 78, 47, 201, 98, 87, 250, 72, 223, 187, 131, 234, 4, 69, 58, 226, 131, 241, 89, 198, 92, 246, 64, 53, 254, 119,
    34, 3, 241, 80, 215, 10]
-/
#guard_msgs (whitespace := lax) in
#check @EvmShakeSlhDsa.SlhDsa.Proofs.fips256fCode_keccak256
