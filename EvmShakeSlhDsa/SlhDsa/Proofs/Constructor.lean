import EvmShakeSlhDsa.SlhDsa.Proofs.Verifier
import EvmShakeSlhDsa.SlhDsa.Proofs.FipsBytecodes
import EvmShakeSlhDsa.Shake256.Proofs.EndToEnd

/-!
# Deployment of a runtime by the 14-byte constructor

The constructor has 14 bytes:
`PUSH2 n, PUSH1 0x0e, PUSH1 0, CODECOPY, PUSH2 n, PUSH1 0, RETURN`, where `n` is the size of
the runtime as a big-endian 16-bit word.

It copies the `n` bytes after itself to memory and returns them, so the init frame returns the
runtime byte for byte.

The proofs cover the init frame up to its RETURN: the bytes it returns and the gas it executes.
They do not cover what CREATE charges and checks around that frame: the EIP-3860 cost of the
init code words, the base fee of CREATE, the fork-specific code-deposit charges, and the checks
on the returned code.

The FIPS 205 Foundry tests deploy their runtimes through CREATE behind this constructor.
The `leanSPHINCS` and `SHAKE256` Foundry tests place their runtimes with `vm.etch` instead.
-/

namespace EvmShakeSlhDsa

open EthLib.Base EthLib.Execution EthLib.Execution.Evm EthLib.Execution.Evm.Logic
open EvmShakeSlhDsa.SlhDsa.Proofs (w256 toNat_w256 PushAt PushAt.run leanSphincsCode
  leanSphincs_size fips128sCode fips128fCode fips192sCode fips192fCode fips256sCode fips256fCode
  size_fipsBytecode)
open EvmShakeSlhDsa.Shake256.Proofs (xofBytecode size_xofBytecode)

/-- The constructor for a runtime of `size` bytes, which names `size` as a big-endian 16-bit word.

The bytes are `61 LL LL 60 0e 60 00 39 61 LL LL 60 00 f3`. -/
def ctorBytes (size : Nat) : ByteArray :=
  ⟨#[0x61, (size / 256).toUInt8, size.toUInt8, 0x60, 0x0e, 0x60, 0x00, 0x39,
    0x61, (size / 256).toUInt8, size.toUInt8, 0x60, 0x00, 0xf3]⟩

/-- The constructor of the 1,509-byte runtime names its size as `05 e5`. -/
example : ctorBytes 1509 =
    ⟨#[0x61, 0x05, 0xe5, 0x60, 0x0e, 0x60, 0x00, 0x39, 0x61, 0x05, 0xe5, 0x60, 0x00, 0xf3]⟩ := by
  decide

/-- The init code of a creation that deploys `runtime`: the constructor, then the runtime. -/
def initCode (runtime : ByteArray) : ByteArray := ctorBytes runtime.size ++ runtime

/-- The gas that the init frame executes for a runtime of `size` bytes.

Five pushes cost 3 each, CODECOPY costs 3 and 3 a word, and memory grows from nothing to the
words of the runtime, at 3 a word plus the square of the words over 512.

RETURN reads only memory that CODECOPY grew, so it pays nothing.

The charges of CREATE outside the frame are not part of it. -/
def initCodeGas (size : Nat) : Nat := 18 + 6 * wordCount size + wordCount size ^ 2 / 512

theorem size_ctorBytes (size : Nat) : (ctorBytes size).size = 14 := rfl

theorem size_initCode (runtime : ByteArray) : (initCode runtime).size = 14 + runtime.size := by
  rw [initCode, ByteArray.size_append, size_ctorBytes]

theorem byte_initCode {runtime : ByteArray} {i : Nat} (hi : i < 14) :
    byteAtOrZero (initCode runtime) i = byteAtOrZero (ctorBytes runtime.size) i := by
  rw [initCode, byteAtOrZero_append, size_ctorBytes, ite_eq_left hi]

theorem byteAt_initCode {runtime : ByteArray} {i : Nat} {b : UInt8} (hi : i < 14)
    (hb : byteAtOrZero (ctorBytes runtime.size) i = b) : ByteAt (initCode runtime) i b := by
  have hlt : i < (initCode runtime).size := by rw [size_initCode]; omega
  refine ⟨hlt, ?_⟩
  rw [← hb, ← byte_initCode hi]
  unfold byteAtOrZero
  rw [dite_eq_left hlt]

theorem pushData_initCode {runtime : ByteArray} {pc k : Nat} (h : pc + k < 14) :
    pushData (initCode runtime) pc k = pushData (ctorBytes runtime.size) pc k := by
  unfold pushData
  rw [bufferRead_eq, bufferRead_eq]
  congr 2
  exact List.map_congr_left fun i hi => byte_initCode (by have := List.mem_range.mp hi; omega)

theorem pushAt_initCode {runtime : ByteArray} {pc x : Nat} {k : Fin 33} (h : pc + k.val < 14)
    (hb : byteAtOrZero (ctorBytes runtime.size) pc = 0x5f + k.val.toUInt8)
    (hv : pushData (ctorBytes runtime.size) pc k.val = w256 x) :
    PushAt (initCode runtime) pc k x :=
  ⟨byteAt_initCode (by omega) hb, by rw [pushData_initCode h, hv]⟩

/-- The two bytes after a PUSH2 of the constructor read back a size below `2 ^ 16`. -/
theorem pushData_size {n pc : Nat} (hn : n < 2 ^ 16) (hpc : pc = 0 ∨ pc = 8) :
    pushData (ctorBytes n) pc 2 = w256 n := by
  have hv : ByteOrder.ofBE [(n / 256).toUInt8, n.toUInt8] = n := by
    simp only [ByteOrder.ofBE_cons, List.length_cons, List.length_nil]
    simp
    omega
  rw [pushData, bufferRead_eq]
  rcases hpc with rfl | rfl
  · exact congrArg (BitVec.ofNat 256) hv
  · exact congrArg (BitVec.ofNat 256) hv

/-- The copy of CODECOPY reads the runtime back from the end of the init code. -/
theorem copy_initCode (runtime : ByteArray) :
    (⟨(bufferRead (initCode runtime) 14 runtime.size).toArray⟩ : ByteArray) = runtime := by
  apply eq_of_byteAtOrZero (size_bufferRead _ _ _)
  intro i
  rw [← bufferBytes_eq, byteAtOrZero_bufferBytes, initCode, byteAtOrZero_append, size_ctorBytes]
  split
  · rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]
  · rw [byteAtOrZero_of_size_le (by omega)]

/-- The growth of memory from nothing to a runtime of `n` bytes, in closed form. -/
theorem ctorGrowth_cost {n : Nat} (hn : n < 2 ^ 256) :
    (extendMemory 0 [(w256 0, w256 n)]).cost = 3 * wordCount n + wordCount n ^ 2 / 512 := by
  by_cases h0 : n = 0
  · subst h0
    rfl
  · have hz : w256 n ≠ 0 := fun h => h0 (by
      have := congrArg BitVec.toNat h
      rwa [toNat_w256 hn] at this)
    rw [extendMemory_of_lt (by decide) hz (by rw [toNat_w256 (by decide), toNat_w256 hn]; omega)]
    dsimp only
    rw [toNat_w256 (by decide), toNat_w256 hn, Nat.zero_add, memoryGasCost_ceil32,
      memoryGasCost_eq, Nat.pow_two]
    rfl

theorem initCodeGas_eq {n : Nat} (hn : n < 2 ^ 256) :
    initCodeGas n = 15 + (3 + 3 * wordCount n + (extendMemory 0 [(w256 0, w256 n)]).cost) := by
  rw [initCodeGas, ctorGrowth_cost hn]
  omega

variable {fork : Fork} {msg : Message fork} {st : State.TransactionState} {ss : Substate}
  {rd : ByteArray} {gas : Nat}

/-- The init code returns the runtime, byte for byte, and keeps the state and the substate.

The constructor never reads CALLVALUE, the call data, the state or the substate, so this holds
for every message, whatever value it sends, and on every fork.

The init frame spends exactly `initCodeGas runtime.size` up to its RETURN. That excludes the
EIP-3860 cost of the init code words, the base fee of CREATE and the fork-specific code-deposit
charges. -/
theorem initCode_returns {runtime : ByteArray} (hs : runtime.size < 2 ^ 16)
    (hg : initCodeGas runtime.size ≤ gas) :
    Spec fork (At (initCode runtime) msg 0 [] .empty gas st ss rd)
      (Halted false runtime (gas - initCodeGas runtime.size) st ss) := by
  have hn : runtime.size < 2 ^ 256 := by omega
  have p0 : PushAt (initCode runtime) 0 2 runtime.size :=
    pushAt_initCode (by decide) rfl (pushData_size hs (.inl rfl))
  have p3 : PushAt (initCode runtime) 3 1 0x0e :=
    pushAt_initCode (by decide) rfl (by rw [pushData, bufferRead_eq]; rfl)
  have p5 : PushAt (initCode runtime) 5 1 0 :=
    pushAt_initCode (by decide) rfl (by rw [pushData, bufferRead_eq]; rfl)
  obtain ⟨c, c'⟩ : ByteAt (initCode runtime) 7 0x39 := byteAt_initCode (by decide) rfl
  have p8 : PushAt (initCode runtime) 8 2 runtime.size :=
    pushAt_initCode (by decide) rfl (pushData_size hs (.inr rfl))
  have p11 : PushAt (initCode runtime) 11 1 0 :=
    pushAt_initCode (by decide) rfl (by rw [pushData, bufferRead_eq]; rfl)
  obtain ⟨r, r'⟩ : ByteAt (initCode runtime) 13 0xf3 := byteAt_initCode (by decide) rfl
  rw [initCodeGas_eq hn] at hg ⊢
  refine Spec.seq (p0.run (by decide) (by omega) (by simp [STACK_LIMIT])) ?_
  refine Spec.seq (p3.run (by decide) (by omega) (by simp [STACK_LIMIT])) ?_
  refine Spec.seq (p5.run (by decide) (by omega) (by simp [STACK_LIMIT])) ?_
  refine Spec.seq (codecopy c c' (by
    show 3 + 3 * wordCount (w256 runtime.size).toNat +
      (extendMemory 0 [(w256 0, w256 runtime.size)]).cost ≤ _
    rw [toNat_w256 hn]
    omega)) ?_
  rw [toNat_w256 (x := 0) (by decide), toNat_w256 (x := 14) (by decide), toNat_w256 hn,
    copy_initCode, ByteArray.size_empty]
  refine Spec.seq (p8.run (by decide) (by omega) (by simp [STACK_LIMIT])) ?_
  refine Spec.seq (p11.run (by decide) (by omega) (by simp [STACK_LIMIT])) ?_
  let grown := memoryExtend ByteArray.empty (extendMemory 0 [(w256 0, w256 runtime.size)]).expandBy
  have fit : 0 + runtime.size ≤ grown.size := by
    by_cases h0 : runtime.size = 0
    · omega
    · have hz : w256 runtime.size ≠ 0 := fun h => h0 (by
        have := congrArg BitVec.toNat h
        rwa [toNat_w256 hn] at this)
      have := size_memoryExtend_extendMemory (memory := ByteArray.empty) (start := w256 0)
        (length := w256 runtime.size) rfl hz
      rw [ByteArray.size_empty, toNat_w256 (by decide), toNat_w256 hn] at this
      have := le_ceil32 (0 + runtime.size)
      unfold grown
      omega
  have wr := holds_memoryWrite fit
  have noexp := extendMemory_of_le (start := w256 0) (length := w256 runtime.size)
    (size := (memoryWrite grown 0 runtime).size)
    (by rw [toNat_w256 (by decide), toNat_w256 hn]; exact wr.1)
  refine Spec.consequence («return» (start := w256 0) (size := w256 runtime.size)
    (memory := memoryWrite grown 0 runtime) r r' (by rw [noexp]; exact Nat.zero_le _))
    (fun _ hx => hx) ?_
  intro ev hx
  rw [noexp, memoryExtend_zero, toNat_w256 (by decide), toNat_w256 hn, wr.2] at hx
  rw [show gas - (15 + (3 + 3 * wordCount runtime.size +
      (extendMemory 0 [(w256 0, w256 runtime.size)]).cost)) =
    gas - 3 - 3 - 3 - (3 + 3 * wordCount runtime.size +
      (extendMemory 0 [(w256 0, w256 runtime.size)]).cost) - 3 - 3 - 0 by omega]
  exact hx

/-- The init code of a runtime of known size returns it, for a gas number that matches the size. -/
theorem initCode_returns_of {runtime : ByteArray} {n cost : Nat} (hsize : runtime.size = n)
    (hs : n < 2 ^ 16) (hcost : initCodeGas n = cost) (hg : cost ≤ gas) :
    Spec fork (At (initCode runtime) msg 0 [] .empty gas st ss rd)
      (Halted false runtime (gas - cost) st ss) := by
  subst hsize hcost
  exact initCode_returns hs hg

/-! ## The verified runtimes

Each size comes from a lemma about the runtime, so no proof reads its bytes.

The runtimes of 5,803 to 5,806 bytes all fill 182 words, so their init frames cost the same. -/

theorem initCodeGas_1509 : initCodeGas 1509 = 310 := by decide
theorem initCodeGas_4562 : initCodeGas 4562 = 915 := by decide
theorem initCodeGas_5803 : initCodeGas 5803 = 1174 := by decide
theorem initCodeGas_5804 : initCodeGas 5804 = 1174 := by decide
theorem initCodeGas_5805 : initCodeGas 5805 = 1174 := by decide
theorem initCodeGas_5806 : initCodeGas 5806 = 1174 := by decide

/-- The init code of the 1,509-byte `leanSPHINCS` verifier returns it, after 310 gas
of its init frame. -/
theorem leanSphincs_initCode_returns (hg : 310 ≤ gas) :
    Spec fork (At (initCode leanSphincsCode) msg 0 [] .empty gas st ss rd)
      (Halted false leanSphincsCode (gas - 310) st ss) :=
  initCode_returns_of leanSphincs_size (by decide) initCodeGas_1509 hg

/-- The init code of the 5,804-byte `SLH-DSA-SHAKE-128s` verifier returns it, after 1,174 gas
of its init frame. -/
theorem fips128s_initCode_returns (hg : 1174 ≤ gas) :
    Spec fork (At (initCode fips128sCode) msg 0 [] .empty gas st ss rd)
      (Halted false fips128sCode (gas - 1174) st ss) :=
  initCode_returns_of (by rw [fips128sCode, size_fipsBytecode]; rfl) (by decide)
    initCodeGas_5804 hg

/-- The init code of the 5,805-byte `SLH-DSA-SHAKE-128f` verifier returns it, after 1,174 gas
of its init frame. -/
theorem fips128f_initCode_returns (hg : 1174 ≤ gas) :
    Spec fork (At (initCode fips128fCode) msg 0 [] .empty gas st ss rd)
      (Halted false fips128fCode (gas - 1174) st ss) :=
  initCode_returns_of (by rw [fips128fCode, size_fipsBytecode]; rfl) (by decide)
    initCodeGas_5805 hg

/-- The init code of the 5,806-byte `SLH-DSA-SHAKE-192s` verifier returns it, after 1,174 gas
of its init frame. -/
theorem fips192s_initCode_returns (hg : 1174 ≤ gas) :
    Spec fork (At (initCode fips192sCode) msg 0 [] .empty gas st ss rd)
      (Halted false fips192sCode (gas - 1174) st ss) :=
  initCode_returns_of (by rw [fips192sCode, size_fipsBytecode]; rfl) (by decide)
    initCodeGas_5806 hg

/-- The init code of the 5,805-byte `SLH-DSA-SHAKE-192f` verifier returns it, after 1,174 gas
of its init frame. -/
theorem fips192f_initCode_returns (hg : 1174 ≤ gas) :
    Spec fork (At (initCode fips192fCode) msg 0 [] .empty gas st ss rd)
      (Halted false fips192fCode (gas - 1174) st ss) :=
  initCode_returns_of (by rw [fips192fCode, size_fipsBytecode]; rfl) (by decide)
    initCodeGas_5805 hg

/-- The init code of the 5,803-byte `SLH-DSA-SHAKE-256s` verifier returns it, after 1,174 gas
of its init frame. -/
theorem fips256s_initCode_returns (hg : 1174 ≤ gas) :
    Spec fork (At (initCode fips256sCode) msg 0 [] .empty gas st ss rd)
      (Halted false fips256sCode (gas - 1174) st ss) :=
  initCode_returns_of (by rw [fips256sCode, size_fipsBytecode]; rfl) (by decide)
    initCodeGas_5803 hg

/-- The init code of the 5,804-byte `SLH-DSA-SHAKE-256f` verifier returns it, after 1,174 gas
of its init frame. -/
theorem fips256f_initCode_returns (hg : 1174 ≤ gas) :
    Spec fork (At (initCode fips256fCode) msg 0 [] .empty gas st ss rd)
      (Halted false fips256fCode (gas - 1174) st ss) :=
  initCode_returns_of (by rw [fips256fCode, size_fipsBytecode]; rfl) (by decide)
    initCodeGas_5804 hg

/-- The init code of the 4,562-byte `SHAKE256` contract returns it, after 915 gas
of its init frame. -/
theorem xof_initCode_returns (hg : 915 ≤ gas) :
    Spec fork (At (initCode xofBytecode) msg 0 [] .empty gas st ss rd)
      (Halted false xofBytecode (gas - 915) st ss) :=
  initCode_returns_of size_xofBytecode (by decide) initCodeGas_4562 hg

end EvmShakeSlhDsa
