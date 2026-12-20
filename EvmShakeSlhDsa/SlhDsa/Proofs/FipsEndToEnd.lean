import EvmShakeSlhDsa.SlhDsa.Proofs.FipsLayout
import EvmShakeSlhDsa.SlhDsa.Proofs.FipsBytecodes
import EvmShakeSlhDsa.SlhDsa.Code
import EvmShakeSlhDsa.Shake256.Code

namespace EvmShakeSlhDsa.SlhDsa.Proofs

open EthLib.Base EthLib.Execution EthLib.Execution.Evm EthLib.Execution.Evm.Logic
open EthLib.Cryptography.SlhDsa
open EvmShakeSlhDsa.Shake256.Proofs

variable {fork : Fork} {msg : Message fork} {st : State.TransactionState} {ss : Substate}
  {code rd : ByteArray} {gas : Nat}
  {bound : Nat} {runChild : MessageRunner fork Nat bound} {evm : Evm fork Nat}

/-- The two cost expressions for the embedded `SHAKE256` subroutine are identical. -/
theorem shakeSubCost_eq_shakeFee : shakeSubCost = shakeFee := by
  funext m n
  simp only [shakeSubCost, shakeFee, absorbCost, squeezeCost, passCost, takeCost, moreCost]

private theorem byteAtOrZero_extract_lt_front (a : ByteArray) (n i : Nat)
    (hn : n ≤ a.size) (hi : i < n) :
    byteAtOrZero (a.extract 0 n) i = byteAtOrZero a i := by
  have hsz : (a.extract 0 n).size = n := by rw [ByteArray.size_extract]; omega
  have hlt1 : i < (a.extract 0 n).size := by omega
  have hlt2 : i < a.size := by omega
  simp only [byteAtOrZero, hlt1, hlt2, ↓reduceDIte]
  simpa using ByteArray.getElem_extract hlt1

/-- If the high bytes of `prefNum` equal `frontNum`, then `fipsBytecode prefNum shakeOff`
    holds `NatCode.ofNat frontNum (shakeOff + 1)` at offset 0. -/
theorem fipsBytecode_holds_front {prefNum frontNum shakeOff : Nat}
    (hshift : prefNum >>> (8 * 3140) = frontNum) :
    Holds (fipsBytecode prefNum shakeOff) 0 (NatCode.ofNat frontNum (shakeOff + 1)) := by
  apply Holds.of_byteAtOrZero (by rw [size_fipsBytecode, NatCode.size_ofNat]; omega)
  intro i hi
  rw [NatCode.size_ofNat] at hi
  rw [Nat.zero_add, fipsBytecode, EthLib.Base.byteAtOrZero_append]
  have hpref_sz : (NatCode.ofNat prefNum (shakeOff + 3141)).size = shakeOff + 3141 :=
    NatCode.size_ofNat _ _
  have hsz_ext : ((NatCode.ofNat prefNum (shakeOff + 3141)).extract 0 (shakeOff + 3140)).size =
      shakeOff + 3140 := by
    rw [ByteArray.size_extract, hpref_sz]; omega
  rw [hsz_ext]
  have hlt : i < shakeOff + 3140 := by omega
  simp only [hlt, ↓reduceIte]
  rw [byteAtOrZero_extract_lt_front _ _ _ (by omega) hlt,
    NatCode.byteAtOrZero_ofNat, NatCode.byteAtOrZero_ofNat]
  unfold NatCode.natByte
  have hlt1 : i < shakeOff + 3141 := by omega
  simp only [hlt1, hi, ↓reduceIte]
  have hbits : 8 * (shakeOff + 3141 - 1 - i) = 8 * 3140 + 8 * (shakeOff + 1 - 1 - i) := by omega
  rw [hbits, Nat.shiftRight_add, hshift]

/-- Concrete profile abbreviations for the six NIST FIPS 205 SHAKE parameter sets. -/
def profile128s : Profile := .fips shake128s (by simp [Params.valid, standard, shake128s])
def profile128f : Profile := .fips shake128f (by simp [Params.valid, standard, shake128f])
def profile192s : Profile := .fips shake192s (by simp [Params.valid, standard, shake192s])
def profile192f : Profile := .fips shake192f (by simp [Params.valid, standard, shake192f])
def profile256s : Profile := .fips shake256s (by simp [Params.valid, standard, shake256s])
def profile256f : Profile := .fips shake256f (by simp [Params.valid, standard, shake256f])

/-- Gas upper bounds for the six concrete FIPS 205 verifier bytecodes. -/
def fips128sGas (size : Nat) : Nat := verifierGas (plan profile128s) (messageSize (plan profile128s) size)
def fips128fGas (size : Nat) : Nat := verifierGas (plan profile128f) (messageSize (plan profile128f) size)
def fips192sGas (size : Nat) : Nat := verifierGas (plan profile192s) (messageSize (plan profile192s) size)
def fips192fGas (size : Nat) : Nat := verifierGas (plan profile192f) (messageSize (plan profile192f) size)
def fips256sGas (size : Nat) : Nat := verifierGas (plan profile256s) (messageSize (plan profile256s) size)
def fips256fGas (size : Nat) : Nat := verifierGas (plan profile256f) (messageSize (plan profile256f) size)

/-! The gas bounds on calldata with a 32-byte message.

The key and the signature take 7,888, 17,120, 16,272, 35,712, 29,856 and 49,920 bytes, the size
that each verifier checks first. -/

theorem fips128sGas_7920 : fips128sGas 7920 = 225635699 := by decide +kernel
theorem fips128fGas_17152 : fips128fGas 17152 = 681773161 := by decide +kernel
theorem fips192sGas_16304 : fips192sGas 16304 = 327556665 := by decide +kernel
theorem fips192fGas_35744 : fips192fGas 35744 = 992703228 := by decide +kernel
theorem fips256sGas_29888 : fips256sGas 29888 = 488681452 := by decide +kernel
theorem fips256fGas_49952 : fips256fGas 49952 = 1014244651 := by decide +kernel

private theorem fips128s_holds_front : Holds fips128sCode 0 (fipsFront profile128s) := by
  unfold fips128sCode fips128sShakeOff fipsFront profile128s plan shake128s
  dsimp only [List.length_replicate]
  exact fipsBytecode_holds_front (by decide +kernel)

private theorem fips128f_holds_front : Holds fips128fCode 0 (fipsFront profile128f) := by
  unfold fips128fCode fips128fShakeOff fipsFront profile128f plan shake128f
  dsimp only [List.length_replicate]
  exact fipsBytecode_holds_front (by decide +kernel)

private theorem fips192s_holds_front : Holds fips192sCode 0 (fipsFront profile192s) := by
  unfold fips192sCode fips192sShakeOff fipsFront profile192s plan shake192s
  dsimp only [List.length_replicate]
  exact fipsBytecode_holds_front (by decide +kernel)

private theorem fips192f_holds_front : Holds fips192fCode 0 (fipsFront profile192f) := by
  unfold fips192fCode fips192fShakeOff fipsFront profile192f plan shake192f
  dsimp only [List.length_replicate]
  exact fipsBytecode_holds_front (by decide +kernel)

private theorem fips256s_holds_front : Holds fips256sCode 0 (fipsFront profile256s) := by
  unfold fips256sCode fips256sShakeOff fipsFront profile256s plan shake256s
  dsimp only [List.length_replicate]
  exact fipsBytecode_holds_front (by decide +kernel)

private theorem fips256f_holds_front : Holds fips256fCode 0 (fipsFront profile256f) := by
  unfold fips256fCode fips256fShakeOff fipsFront profile256f plan shake256f
  dsimp only [List.length_replicate]
  exact fipsBytecode_holds_front (by decide +kernel)

private theorem shakeSub_cast {c : ByteArray} {o₁ o₂ : Nat}
    (ho : o₁ = o₂) (h : ShakeSubroutine c o₁ shakeSubCost msg st ss rd) :
    ShakeSubroutine c o₂ shakeFee msg st ss rd := by
  subst ho
  rwa [shakeSubCost_eq_shakeFee] at h

/-! ### End-to-End Theorems for All Six Concrete FIPS 205 Verifier Bytecodes (Dencun+, Bounded Calldata, Funded Gas) -/

theorem fips128s_verify_spec (hf : .dencun ≤ fork) (fit : InputFits (plan profile128s) msg.data.size)
    (hg : fips128sGas msg.data.size ≤ gas) :
    Spec fork (At fips128sCode msg 0 [] .empty gas st ss rd) (Answer profile128s msg gas st ss) :=
  fips_verify_spec (par := shake128s) (hp := by simp [Params.valid, standard, shake128s])
    hf fit fips128s_holds_front
    (shakeSub_cast (by rfl) (fips128s_shakeSubroutine (fork := fork) (msg := msg) (st := st) (ss := ss) (rd := rd))) hg

theorem fips128s_verify_runFrame (hf : .dencun ≤ fork) (fit : InputFits (plan profile128s) msg.data.size)
    (hg : fips128sGas msg.data.size ≤ gas)
    (hp : At fips128sCode msg 0 [] .empty gas st ss rd evm)
    (within : GasMeter.gasHeld evm.gas ≤ bound) :
    ∃ stopped, runFrame (step fork) (step_decreases fork) bound runChild evm within =
      .ok stopped ∧ Answer profile128s msg gas st ss stopped :=
  (fips128s_verify_spec hf fit hg).runFrame hp within

theorem fips128s_verify_runsOk (hf : .dencun ≤ fork) (fit : InputFits (plan profile128s) msg.data.size)
    (hg : fips128sGas msg.data.size ≤ gas)
    (hp : At fips128sCode msg 0 [] .empty gas st ss rd evm)
    (within : GasMeter.gasHeld evm.gas ≤ bound) :
    RunsOk bound runChild evm within :=
  (fips128s_verify_spec hf fit hg).runsOk (fun _ ⟨_, _, _, h⟩ => h.2.1) hp within

theorem fips128f_verify_spec (hf : .dencun ≤ fork) (fit : InputFits (plan profile128f) msg.data.size)
    (hg : fips128fGas msg.data.size ≤ gas) :
    Spec fork (At fips128fCode msg 0 [] .empty gas st ss rd) (Answer profile128f msg gas st ss) :=
  fips_verify_spec (par := shake128f) (hp := by simp [Params.valid, standard, shake128f])
    hf fit fips128f_holds_front
    (shakeSub_cast (by rfl) (fips128f_shakeSubroutine (fork := fork) (msg := msg) (st := st) (ss := ss) (rd := rd))) hg

theorem fips128f_verify_runFrame (hf : .dencun ≤ fork) (fit : InputFits (plan profile128f) msg.data.size)
    (hg : fips128fGas msg.data.size ≤ gas)
    (hp : At fips128fCode msg 0 [] .empty gas st ss rd evm)
    (within : GasMeter.gasHeld evm.gas ≤ bound) :
    ∃ stopped, runFrame (step fork) (step_decreases fork) bound runChild evm within =
      .ok stopped ∧ Answer profile128f msg gas st ss stopped :=
  (fips128f_verify_spec hf fit hg).runFrame hp within

theorem fips128f_verify_runsOk (hf : .dencun ≤ fork) (fit : InputFits (plan profile128f) msg.data.size)
    (hg : fips128fGas msg.data.size ≤ gas)
    (hp : At fips128fCode msg 0 [] .empty gas st ss rd evm)
    (within : GasMeter.gasHeld evm.gas ≤ bound) :
    RunsOk bound runChild evm within :=
  (fips128f_verify_spec hf fit hg).runsOk (fun _ ⟨_, _, _, h⟩ => h.2.1) hp within

theorem fips192s_verify_spec (hf : .dencun ≤ fork) (fit : InputFits (plan profile192s) msg.data.size)
    (hg : fips192sGas msg.data.size ≤ gas) :
    Spec fork (At fips192sCode msg 0 [] .empty gas st ss rd) (Answer profile192s msg gas st ss) :=
  fips_verify_spec (par := shake192s) (hp := by simp [Params.valid, standard, shake192s])
    hf fit fips192s_holds_front
    (shakeSub_cast (by rfl) (fips192s_shakeSubroutine (fork := fork) (msg := msg) (st := st) (ss := ss) (rd := rd))) hg

theorem fips192s_verify_runFrame (hf : .dencun ≤ fork) (fit : InputFits (plan profile192s) msg.data.size)
    (hg : fips192sGas msg.data.size ≤ gas)
    (hp : At fips192sCode msg 0 [] .empty gas st ss rd evm)
    (within : GasMeter.gasHeld evm.gas ≤ bound) :
    ∃ stopped, runFrame (step fork) (step_decreases fork) bound runChild evm within =
      .ok stopped ∧ Answer profile192s msg gas st ss stopped :=
  (fips192s_verify_spec hf fit hg).runFrame hp within

theorem fips192s_verify_runsOk (hf : .dencun ≤ fork) (fit : InputFits (plan profile192s) msg.data.size)
    (hg : fips192sGas msg.data.size ≤ gas)
    (hp : At fips192sCode msg 0 [] .empty gas st ss rd evm)
    (within : GasMeter.gasHeld evm.gas ≤ bound) :
    RunsOk bound runChild evm within :=
  (fips192s_verify_spec hf fit hg).runsOk (fun _ ⟨_, _, _, h⟩ => h.2.1) hp within

theorem fips192f_verify_spec (hf : .dencun ≤ fork) (fit : InputFits (plan profile192f) msg.data.size)
    (hg : fips192fGas msg.data.size ≤ gas) :
    Spec fork (At fips192fCode msg 0 [] .empty gas st ss rd) (Answer profile192f msg gas st ss) :=
  fips_verify_spec (par := shake192f) (hp := by simp [Params.valid, standard, shake192f])
    hf fit fips192f_holds_front
    (shakeSub_cast (by rfl) (fips192f_shakeSubroutine (fork := fork) (msg := msg) (st := st) (ss := ss) (rd := rd))) hg

theorem fips192f_verify_runFrame (hf : .dencun ≤ fork) (fit : InputFits (plan profile192f) msg.data.size)
    (hg : fips192fGas msg.data.size ≤ gas)
    (hp : At fips192fCode msg 0 [] .empty gas st ss rd evm)
    (within : GasMeter.gasHeld evm.gas ≤ bound) :
    ∃ stopped, runFrame (step fork) (step_decreases fork) bound runChild evm within =
      .ok stopped ∧ Answer profile192f msg gas st ss stopped :=
  (fips192f_verify_spec hf fit hg).runFrame hp within

theorem fips192f_verify_runsOk (hf : .dencun ≤ fork) (fit : InputFits (plan profile192f) msg.data.size)
    (hg : fips192fGas msg.data.size ≤ gas)
    (hp : At fips192fCode msg 0 [] .empty gas st ss rd evm)
    (within : GasMeter.gasHeld evm.gas ≤ bound) :
    RunsOk bound runChild evm within :=
  (fips192f_verify_spec hf fit hg).runsOk (fun _ ⟨_, _, _, h⟩ => h.2.1) hp within

theorem fips256s_verify_spec (hf : .dencun ≤ fork) (fit : InputFits (plan profile256s) msg.data.size)
    (hg : fips256sGas msg.data.size ≤ gas) :
    Spec fork (At fips256sCode msg 0 [] .empty gas st ss rd) (Answer profile256s msg gas st ss) :=
  fips_verify_spec (par := shake256s) (hp := by simp [Params.valid, standard, shake256s])
    hf fit fips256s_holds_front
    (shakeSub_cast (by rfl) (fips256s_shakeSubroutine (fork := fork) (msg := msg) (st := st) (ss := ss) (rd := rd))) hg

theorem fips256s_verify_runFrame (hf : .dencun ≤ fork) (fit : InputFits (plan profile256s) msg.data.size)
    (hg : fips256sGas msg.data.size ≤ gas)
    (hp : At fips256sCode msg 0 [] .empty gas st ss rd evm)
    (within : GasMeter.gasHeld evm.gas ≤ bound) :
    ∃ stopped, runFrame (step fork) (step_decreases fork) bound runChild evm within =
      .ok stopped ∧ Answer profile256s msg gas st ss stopped :=
  (fips256s_verify_spec hf fit hg).runFrame hp within

theorem fips256s_verify_runsOk (hf : .dencun ≤ fork) (fit : InputFits (plan profile256s) msg.data.size)
    (hg : fips256sGas msg.data.size ≤ gas)
    (hp : At fips256sCode msg 0 [] .empty gas st ss rd evm)
    (within : GasMeter.gasHeld evm.gas ≤ bound) :
    RunsOk bound runChild evm within :=
  (fips256s_verify_spec hf fit hg).runsOk (fun _ ⟨_, _, _, h⟩ => h.2.1) hp within

theorem fips256f_verify_spec (hf : .dencun ≤ fork) (fit : InputFits (plan profile256f) msg.data.size)
    (hg : fips256fGas msg.data.size ≤ gas) :
    Spec fork (At fips256fCode msg 0 [] .empty gas st ss rd) (Answer profile256f msg gas st ss) :=
  fips_verify_spec (par := shake256f) (hp := by simp [Params.valid, standard, shake256f])
    hf fit fips256f_holds_front
    (shakeSub_cast (by rfl) (fips256f_shakeSubroutine (fork := fork) (msg := msg) (st := st) (ss := ss) (rd := rd))) hg

theorem fips256f_verify_runFrame (hf : .dencun ≤ fork) (fit : InputFits (plan profile256f) msg.data.size)
    (hg : fips256fGas msg.data.size ≤ gas)
    (hp : At fips256fCode msg 0 [] .empty gas st ss rd evm)
    (within : GasMeter.gasHeld evm.gas ≤ bound) :
    ∃ stopped, runFrame (step fork) (step_decreases fork) bound runChild evm within =
      .ok stopped ∧ Answer profile256f msg gas st ss stopped :=
  (fips256f_verify_spec hf fit hg).runFrame hp within

theorem fips256f_verify_runsOk (hf : .dencun ≤ fork) (fit : InputFits (plan profile256f) msg.data.size)
    (hg : fips256fGas msg.data.size ≤ gas)
    (hp : At fips256fCode msg 0 [] .empty gas st ss rd evm)
    (within : GasMeter.gasHeld evm.gas ≤ bound) :
    RunsOk bound runChild evm within :=
  (fips256f_verify_spec hf fit hg).runsOk (fun _ ⟨_, _, _, h⟩ => h.2.1) hp within

/-- Uniform dispatcher returning the verified concrete runtime bytecode for every supported profile. -/
def verifiedBytecode : Profile → ByteArray
  | .leanSphincs => leanSphincsCode
  | .fips p _ =>
    match p.n, p.d with
    | 16, 7  => fips128sCode
    | 16, 22 => fips128fCode
    | 24, 7  => fips192sCode
    | 24, 22 => fips192fCode
    | 32, 8  => fips256sCode
    | _,  _  => fips256fCode

/-- Unified end-to-end verification theorem covering all seven concrete verifier bytecodes (zero layout or subroutine hypotheses)
    (`leanSPHINCS` and all six NIST FIPS 205 `SLH-DSA-SHAKE` parameter sets). -/
theorem all_profiles_verify_spec (v : Profile) (hf : .dencun ≤ fork)
    (fit : InputFits (plan v) msg.data.size)
    (hg : verifierGas (plan v) (messageSize (plan v) msg.data.size) ≤ gas) :
    Spec fork (At (verifiedBytecode v) msg 0 [] .empty gas st ss rd) (Answer v msg gas st ss) := by
  cases v with
  | leanSphincs =>
    exact leanSphincs_verify_spec hf fit.1 hg
  | fips par hp =>
    have hmem : par ∈ standard := hp
    simp only [standard, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact fips128s_verify_spec hf fit hg
    · exact fips128f_verify_spec hf fit hg
    · exact fips192s_verify_spec hf fit hg
    · exact fips192f_verify_spec hf fit hg
    · exact fips256s_verify_spec hf fit hg
    · exact fips256f_verify_spec hf fit hg

theorem all_profiles_verify_runFrame (v : Profile) (hf : .dencun ≤ fork)
    (fit : InputFits (plan v) msg.data.size)
    (hg : verifierGas (plan v) (messageSize (plan v) msg.data.size) ≤ gas)
    (hp : At (verifiedBytecode v) msg 0 [] .empty gas st ss rd evm)
    (within : GasMeter.gasHeld evm.gas ≤ bound) :
    ∃ stopped, runFrame (step fork) (step_decreases fork) bound runChild evm within =
      .ok stopped ∧ Answer v msg gas st ss stopped :=
  (all_profiles_verify_spec v hf fit hg).runFrame hp within

theorem all_profiles_verify_runsOk (v : Profile) (hf : .dencun ≤ fork)
    (fit : InputFits (plan v) msg.data.size)
    (hg : verifierGas (plan v) (messageSize (plan v) msg.data.size) ≤ gas)
    (hp : At (verifiedBytecode v) msg 0 [] .empty gas st ss rd evm)
    (within : GasMeter.gasHeld evm.gas ≤ bound) :
    RunsOk bound runChild evm within :=
  (all_profiles_verify_spec v hf fit hg).runsOk (fun _ ⟨_, _, _, h⟩ => h.2.1) hp within

end EvmShakeSlhDsa.SlhDsa.Proofs
