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

/-!
# The statements that the proofs are about

- A check, not an assumption: this file adds no axiom and no declaration.
- It fails to build if a theorem or a definition of its statement is not the one written here.
-/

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
