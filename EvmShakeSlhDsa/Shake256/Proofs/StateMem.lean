import EvmShakeSlhDsa.Shake256.Code
import EthLib.Execution.Proofs.Evm.Logic.Template
import EthLib.Execution.Proofs.Evm.Logic.Stack
import EthLib.Execution.Proofs.Evm.Logic.Copy
import EthLib.Execution.Proofs.Evm.Logic.Region
import EthLib.Execution.Proofs.Evm.Logic.Loop
import EthLib.Base.Proofs.ByteOrder
import EthLib.Cryptography.Proofs.Hash.Keccak.State

/-!
# Memory Representation and Generic Instruction-Block Hoare Rules

Provides:
- `lane`: embeds a 64-bit Keccak lane into the low 64 bits of a 256-bit EVM word.
- `StateMem`: 25 consecutive 32-byte big-endian words holding a Keccak `State`.
- Zero-expansion Hoare rules (`mload_within`, `mstore_within`, `mcopy_within`, `codecopy_within`,
  `push_spec`, `rd_spec`, `wr_spec`, `popN_spec`) and memory-bank framing lemmas.
-/

namespace EvmShakeSlhDsa.Shake256.Proofs

open EthLib.Base (Fork U256 byteAtOrZero)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Cryptography.Hash.Keccak
open EvmShakeSlhDsa.Asm

/-- Embed a 64-bit lane in the low 64 bits of a 256-bit EVM word. -/
def lane (x : UInt64) : U256 := x.toBitVec.setWidth 256

/-- Memory holds Keccak state `A` at `base` (25 lanes × 32 bytes = 800 bytes). -/
def StateMem (mem : ByteArray) (base : Nat) (A : State) : Prop :=
  ∀ i : Fin 25, Holds mem (base + 32 * i.val) (wordBytes (lane (A.get i)))

/-- Flatten a label-free `Code` fragment to raw `ByteArray`. -/
def flatBytes : Code → ByteArray
  | [] => ByteArray.empty
  | .bytes bs :: rest => bs.toByteArray ++ flatBytes rest
  | _ :: rest => flatBytes rest

theorem flatBytes_append (a b : Code) : flatBytes (a ++ b) = flatBytes a ++ flatBytes b := by
  induction a with
  | nil => simp [flatBytes]
  | cons p ps ih =>
    cases p <;> simp [flatBytes, ih, ByteArray.append_assoc]

theorem flatBytes_raw (bs : List UInt8) : flatBytes (raw bs) = bs.toByteArray := by
  simp [raw, flatBytes]

theorem flatBytes_nil : flatBytes [] = ByteArray.empty := rfl

theorem size_be (n x : Nat) : (be n x).length = n := by
  simp [be]

/-- Exact gas cost of `Asm.push x` (2 for `PUSH0`, 3 for `PUSHn`). -/
def pushCost (x : Nat) : Nat := if x = 0 then 2 else 3

/-- Exact byte length of `Asm.push x`. -/
def pushLen (x : Nat) : Nat := if x = 0 then 1 else x.log2 / 8 + 2

theorem size_flatBytes_push (x : Nat) : (flatBytes (Asm.push x)).size = pushLen x := by
  unfold Asm.push pushLen
  by_cases hx : x = 0
  · subst hx; decide
  · simp [hx, flatBytes_raw, size_be]

theorem be_succ (k x : Nat) : be (k + 1) x = be k (x / 256) ++ [x.toUInt8] := by
  unfold be
  rw [List.range_succ_eq_map, List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
    Nat.mul_zero, Nat.shiftRight_zero, ← List.map_reverse, List.map_map]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  dsimp [Function.comp]
  congr 1
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]
  congr 1
  rw [show 8 * (i + 1) = 8 + 8 * i by omega, Nat.pow_add]

theorem ofBE_nil : EthLib.Base.ByteOrder.ofBE [] = 0 := rfl

theorem ofBE_singleton (b : UInt8) : EthLib.Base.ByteOrder.ofBE [b] = b.toNat := by
  simp [EthLib.Base.ByteOrder.ofBE, EthLib.Base.ByteOrder.ofBE.split,
    EthLib.Base.ByteOrder.ofBE.go, EthLib.Base.ByteOrder.ofBE.horner]

/-- `ofBE (be n x) = x` when `x < 256 ^ n`. -/
theorem ofBE_be (n x : Nat) (hx : x < 256 ^ n) :
    EthLib.Base.ByteOrder.ofBE (be n x) = x := by
  induction n generalizing x with
  | zero =>
    simp only [Nat.pow_zero] at hx
    have hbe : be 0 x = [] := rfl
    rw [hbe, ofBE_nil]
    omega
  | succ k ih =>
    rw [be_succ, EthLib.Base.ByteOrder.ofBE_append, ofBE_singleton]
    have hdiv : x / 256 < 256 ^ k := by
      have : 256 ^ (k + 1) = 256 ^ k * 256 := Nat.pow_succ 256 k
      omega
    rw [ih (x / 256) hdiv]
    have hmod : x.toUInt8.toNat = x % 256 := by simp [Nat.toUInt8]
    simp only [List.length_singleton, Nat.pow_one]
    omega


theorem toByteArray_loop_data (l : List UInt8) (acc : ByteArray) :
    (List.toByteArray.loop l acc).data.toList = acc.data.toList ++ l := by
  induction l generalizing acc with
  | nil => simp [List.toByteArray.loop]
  | cons b bs ih =>
    simp [List.toByteArray.loop, ih, ByteArray.push, List.append_assoc]

theorem toByteArray_data_toList (l : List UInt8) :
    l.toByteArray.data.toList = l := by
  have h := toByteArray_loop_data l (ByteArray.emptyWithCapacity l.length)
  exact h

theorem op_decode_push (n : Fin 33) : Op.decode (0x5f + UInt8.ofNat n.val) = some (.push n) := by
  revert n
  decide

/-- Universal Hoare triple for `Asm.push x` (covers `PUSH0` through `PUSH32`, `0 ≤ x < 2^256`). -/
theorem push_spec {fork : Fork} (hfork : .shapella ≤ fork)
    {code mem rd : ByteArray} {msg : Message fork}
    {st : EthLib.Execution.State.TransactionState} {ss : Substate}
    {pc gas x : Nat} {stack : List U256}
    (hx : x < 2 ^ 256)
    (hcode : Holds code pc (flatBytes (Asm.push x)))
    (hroom : stack.length < STACK_LIMIT)
    (hgas : pushCost x ≤ gas) :
    Hoare fork (At code msg pc stack mem gas st ss rd)
      (At code msg (pc + pushLen x) (BitVec.ofNat 256 x :: stack) mem (gas - pushCost x) st ss rd) := by
  by_cases hz : x = 0
  · subst hz
    simp only [pushCost, pushLen, ↓reduceIte] at hgas ⊢
    have hlt : pc < code.size := hcode.lt (i := 0) (by decide)
    have hb : code[pc]'hlt = 0x5f := hcode.getElem (i := 0) (by decide)
    exact push0 hfork hlt hb hgas hroom
  · let k : Nat := x.log2 / 8 + 1
    have hk_le : k ≤ 32 := by
      have hlog : x.log2 < 256 := by
        rw [Nat.log2_lt hz]
        exact hx
      omega
    have hk_lt33 : k < 33 := by omega
    have hk_ne : k ≠ 0 := by omega
    have hx_lt_pow : x < 256 ^ k := by
      have h1 : x < 2 ^ (x.log2 + 1) := Nat.lt_log2_self
      have h2 : x.log2 + 1 ≤ 8 * k := by omega
      have h3 : 2 ^ (x.log2 + 1) ≤ 2 ^ (8 * k) := Nat.pow_le_pow_right (by omega) h2
      have h4 : 2 ^ (8 * k) = 256 ^ k := by rw [Nat.pow_mul]
      omega
    simp only [pushCost, pushLen, hz, ↓reduceIte] at hgas ⊢
    have hcode' : Holds code pc ((0x5f + UInt8.ofNat k) :: be k x).toByteArray := by
      simpa [Asm.push, hz, flatBytes_raw, k] using hcode
    have hsz : (((0x5f + UInt8.ofNat k) :: be k x).toByteArray).size = 1 + k := by
      simp [size_be]; omega
    have hlt : pc < code.size := hcode'.lt (i := 0) (by rw [hsz]; omega)
    have hb : code[pc]'hlt = 0x5f + UInt8.ofNat k := by
      have := hcode'.getElem (i := 0) (by rw [hsz]; omega)
      simpa using this
    have hpd : pushData code pc k = BitVec.ofNat 256 x := by
      have h := hcode'.pushData (i := 0) (k := k) (by rw [hsz]; omega)
      simp only [Nat.add_zero] at h
      rw [h]
      have hdata : (((0x5f + UInt8.ofNat k) :: be k x).toByteArray).data.toList =
          (0x5f + UInt8.ofNat k) :: be k x := by
        exact toByteArray_data_toList _
      rw [hdata, List.drop_succ_cons, List.drop_zero,
        List.take_of_length_le (by rw [size_be]), ofBE_be k x hx_lt_pow]
    have hstep := Logic.push (fork := fork) (code := code) (message := msg) (pc := pc)
      (stack := stack) (memory := mem) (gas := gas) (state := st) (substate := ss)
      (returnData := rd) (n := ⟨k, hk_lt33⟩) (word := BitVec.ofNat 256 x)
      hk_ne hlt hb (op_decode_push ⟨k, hk_lt33⟩) hpd hgas hroom
    simpa [k, show pc + (1 + (x.log2 / 8 + 1)) = pc + (x.log2 / 8 + 2) by omega] using hstep

/-- Generic `mload` within already-allocated memory (zero expansion cost, 3 gas). -/
theorem mload_within {fork : Fork} {code mem rd : ByteArray} {msg : Message fork}
    {st : EthLib.Execution.State.TransactionState} {ss : Substate}
    {pc gas : Nat} {start w : U256} {rest : List U256}
    (hlt : pc < code.size) (hbyte : code[pc] = 0x51)
    (hmem : Holds mem start.toNat (wordBytes w))
    (hgas : 3 ≤ gas) :
    Hoare fork (At code msg pc (start :: rest) mem gas st ss rd)
      (At code msg (pc + 1) (w :: rest) mem (gas - 3) st ss rd) := by
  have hfit : start.toNat + 32 ≤ mem.size := by
    have h1 := hmem.1
    have h2 := size_wordBytes w
    omega
  have hex : extendMemory mem.size [(start, 32)] = ⟨0, 0⟩ :=
    extendMemory_of_le (by simpa using hfit)
  have hstep := mload (fork := fork) (code := code) (message := msg) (pc := pc)
    (start := start) (rest := rest) (memory := mem) (gas := gas) (state := st)
    (substate := ss) (returnData := rd) hlt hbyte (by rw [hex]; omega)
  rw [hex] at hstep
  dsimp only at hstep
  rw [memoryExtend_zero, Nat.add_zero, hmem.loadWord] at hstep
  exact hstep

/-- Generic `mstore` within already-allocated memory (zero expansion cost, 3 gas). -/
theorem mstore_within {fork : Fork} {code mem rd : ByteArray} {msg : Message fork}
    {st : EthLib.Execution.State.TransactionState} {ss : Substate}
    {pc gas : Nat} {start v : U256} {rest : List U256}
    (hlt : pc < code.size) (hbyte : code[pc] = 0x52)
    (hfit : start.toNat + 32 ≤ mem.size)
    (hgas : 3 ≤ gas) :
    Hoare fork (At code msg pc (start :: v :: rest) mem gas st ss rd)
      (At code msg (pc + 1) rest (memoryWrite mem start.toNat (wordBytes v))
        (gas - 3) st ss rd) := by
  have hex : extendMemory mem.size [(start, 32)] = ⟨0, 0⟩ :=
    extendMemory_of_le (by simpa using hfit)
  have hstep := mstore (fork := fork) (code := code) (message := msg) (pc := pc)
    (start := start) (value := v) (rest := rest) (memory := mem) (gas := gas) (state := st)
    (substate := ss) (returnData := rd) hlt hbyte (by rw [hex]; omega)
  rw [hex] at hstep
  dsimp only at hstep
  rw [memoryExtend_zero, Nat.add_zero] at hstep
  exact hstep

/-- Generic `mcopy` within already-allocated memory (Dencun+, zero expansion cost). -/
theorem mcopy_within {fork : Fork} (hfork : .dencun ≤ fork)
    {code mem rd : ByteArray} {msg : Message fork}
    {st : EthLib.Execution.State.TransactionState} {ss : Substate}
    {pc gas : Nat} {dst src len : U256} {rest : List U256}
    (hlt : pc < code.size) (hbyte : code[pc] = 0x5e)
    (hsrc : src.toNat + len.toNat ≤ mem.size)
    (hdst : dst.toNat + len.toNat ≤ mem.size)
    (hgas : 3 + 3 * wordCount len.toNat ≤ gas) :
    Hoare fork (At code msg pc (dst :: src :: len :: rest) mem gas st ss rd)
      (At code msg (pc + 1) rest
        (memoryWrite mem dst.toNat (memoryReadBytes mem src.toNat len.toNat))
        (gas - (3 + 3 * wordCount len.toNat)) st ss rd) := by
  have hex : extendMemory mem.size [(src, len), (dst, len)] = ⟨0, 0⟩ := by
    refine extendMemory_eq_zero mem.size _ fun p hp => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact .inr (ceil32_le (ceil32_mod mem.size) (Nat.le_trans hsrc (le_ceil32 mem.size)))
    · exact .inr (ceil32_le (ceil32_mod mem.size) (Nat.le_trans hdst (le_ceil32 mem.size)))
  have hstep := mcopy (fork := fork) hfork (code := code) (message := msg) (pc := pc)
    (destination := dst) (source := src) (length := len) (rest := rest)
    (memory := mem) (gas := gas) (state := st) (substate := ss) (returnData := rd)
    hlt hbyte (by rw [hex]; omega)
  rw [hex] at hstep
  dsimp only at hstep
  rw [memoryExtend_zero, Nat.add_zero] at hstep
  exact hstep

/-- Generic `codecopy` within already-allocated memory (zero expansion cost). -/
theorem codecopy_within {fork : Fork} {code mem rd : ByteArray} {msg : Message fork}
    {st : EthLib.Execution.State.TransactionState} {ss : Substate}
    {pc gas : Nat} {dst off len : U256} {rest : List U256}
    (hlt : pc < code.size) (hbyte : code[pc] = 0x39)
    (hdst : dst.toNat + len.toNat ≤ mem.size)
    (hgas : 3 + 3 * wordCount len.toNat ≤ gas) :
    Hoare fork (At code msg pc (dst :: off :: len :: rest) mem gas st ss rd)
      (At code msg (pc + 1) rest
        (memoryWrite mem dst.toNat ⟨(bufferRead code off.toNat len.toNat).toArray⟩)
        (gas - (3 + 3 * wordCount len.toNat)) st ss rd) := by
  have hex : extendMemory mem.size [(dst, len)] = ⟨0, 0⟩ :=
    extendMemory_of_le hdst
  have hstep := codecopy (fork := fork) (code := code) (message := msg) (pc := pc)
    (start := dst) (offset := off) (size := len) (rest := rest)
    (memory := mem) (gas := gas) (state := st) (substate := ss) (returnData := rd)
    hlt hbyte (by rw [hex]; omega)
  rw [hex] at hstep
  dsimp only at hstep
  rw [memoryExtend_zero, Nat.add_zero] at hstep
  exact hstep

/-- Combined `rd a = push a ++ [MLOAD]` within allocated memory. -/
theorem rd_spec {fork : Fork} (hfork : .shapella ≤ fork)
    {code mem rd : ByteArray} {msg : Message fork}
    {st : EthLib.Execution.State.TransactionState} {ss : Substate}
    {pc gas a : Nat} {w : U256} {stack : List U256}
    (ha : a < 2 ^ 256)
    (hcode : Holds code pc (flatBytes (Asm.rd a)))
    (hmem : Holds mem a (wordBytes w))
    (hroom : stack.length < STACK_LIMIT)
    (hgas : pushCost a + 3 ≤ gas) :
    Hoare fork (At code msg pc stack mem gas st ss rd)
      (At code msg (pc + (pushLen a + 1)) (w :: stack) mem (gas - (pushCost a + 3)) st ss rd) := by
  rw [Asm.rd, flatBytes_append, flatBytes_raw] at hcode
  have h1 := push_spec (fork := fork) hfork (mem := mem) (rd := rd) (msg := msg)
    (st := st) (ss := ss) (gas := gas) (stack := stack) ha hcode.left hroom (by omega)
  have h2_code := hcode.right
  rw [size_flatBytes_push] at h2_code
  have hlt : pc + pushLen a < code.size := h2_code.lt (i := 0) (by decide)
  have hb : code[pc + pushLen a]'hlt = 0x51 := h2_code.getElem (i := 0) (by decide)
  have ha_nat : (BitVec.ofNat 256 a).toNat = a := by
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt ha
  have h2 := mload_within (fork := fork) (code := code) (mem := mem) (rd := rd) (msg := msg)
    (st := st) (ss := ss) (pc := pc + pushLen a) (gas := gas - pushCost a)
    (start := BitVec.ofNat 256 a) (w := w) (rest := stack) hlt hb (by rw [ha_nat]; exact hmem)
    (by omega)
  rw [Nat.add_assoc, show gas - pushCost a - 3 = gas - (pushCost a + 3) by omega] at h2
  exact h1.seq h2

/-- Combined `wr a = push a ++ [MSTORE]` within allocated memory. -/
theorem wr_spec {fork : Fork} (hfork : .shapella ≤ fork)
    {code mem rd : ByteArray} {msg : Message fork}
    {st : EthLib.Execution.State.TransactionState} {ss : Substate}
    {pc gas a : Nat} {v : U256} {stack : List U256}
    (ha : a < 2 ^ 256)
    (hcode : Holds code pc (flatBytes (Asm.wr a)))
    (hfit : a + 32 ≤ mem.size)
    (hroom : stack.length + 1 < STACK_LIMIT)
    (hgas : pushCost a + 3 ≤ gas) :
    Hoare fork (At code msg pc (v :: stack) mem gas st ss rd)
      (At code msg (pc + (pushLen a + 1)) stack (memoryWrite mem a (wordBytes v))
        (gas - (pushCost a + 3)) st ss rd) := by
  rw [Asm.wr, flatBytes_append, flatBytes_raw] at hcode
  have h1 := push_spec (fork := fork) hfork (mem := mem) (rd := rd) (msg := msg)
    (st := st) (ss := ss) (gas := gas) (stack := v :: stack) ha hcode.left
    (by simp only [List.length_cons]; omega) (by omega)
  have h2_code := hcode.right
  rw [size_flatBytes_push] at h2_code
  have hlt : pc + pushLen a < code.size := h2_code.lt (i := 0) (by decide)
  have hb : code[pc + pushLen a]'hlt = 0x52 := h2_code.getElem (i := 0) (by decide)
  have ha_nat : (BitVec.ofNat 256 a).toNat = a := by
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt ha
  have h2 := mstore_within (fork := fork) (code := code) (mem := mem) (rd := rd) (msg := msg)
    (st := st) (ss := ss) (pc := pc + pushLen a) (gas := gas - pushCost a)
    (start := BitVec.ofNat 256 a) (v := v) (rest := stack) hlt hb (by rw [ha_nat]; exact hfit)
    (by omega)
  rw [ha_nat, Nat.add_assoc, show gas - pushCost a - 3 = gas - (pushCost a + 3) by omega] at h2
  exact h1.seq h2

/-- Pop `k` consecutive words (`List.replicate k 0x50`) for `2 * k` gas. -/
theorem popN_spec {fork : Fork} {code mem rd : ByteArray} {msg : Message fork}
    {st : EthLib.Execution.State.TransactionState} {ss : Substate} :
    ∀ (k : Nat) (pc gas : Nat) (dropped rest : List U256),
      dropped.length = k →
      Holds code pc (List.replicate k (0x50 : UInt8)).toByteArray →
      2 * k ≤ gas →
      Hoare fork (At code msg pc (dropped ++ rest) mem gas st ss rd)
        (At code msg (pc + k) rest mem (gas - 2 * k) st ss rd)
  | 0, pc, gas, [], rest, _, _, _ => by
    simpa using Triple.of_imp (fun _ h => h)
  | k + 1, pc, gas, x :: xs, rest, hlen, hcode, hgas => by
    have hsplit : (List.replicate (k + 1) (0x50 : UInt8)).toByteArray =
        ([0x50].toByteArray) ++ (List.replicate k (0x50 : UInt8)).toByteArray := by
      apply ByteArray.ext
      simp [List.replicate_succ]
    rw [hsplit] at hcode
    have hlt : pc < code.size := hcode.left.lt (i := 0) (by decide)
    have hb : code[pc]'hlt = 0x50 := hcode.left.getElem (i := 0) (by decide)
    have h1 := pop (fork := fork) (code := code) (message := msg) (pc := pc)
      (x := x) (rest := xs ++ rest) (memory := mem) (gas := gas) (state := st)
      (substate := ss) (returnData := rd) hlt hb (by omega)
    have h2 := popN_spec (fork := fork) (code := code) (mem := mem) (rd := rd) (msg := msg)
      (st := st) (ss := ss) k (pc + 1) (gas - 2) xs rest (by simp at hlen; omega)
      (by simpa using hcode.right) (by omega)
    rw [show pc + 1 + k = pc + (k + 1) by omega,
        show gas - 2 - 2 * k = gas - 2 * (k + 1) by omega] at h2
    exact h1.seq h2

/-- Updating one lane at `base + 32 * k` updates `StateMem` cleanly. -/
theorem stateMem_write_lane {mem : ByteArray} {base : Nat} {A : State} (k : Fin 25) (v : UInt64)
    (hA : StateMem mem base A) :
    StateMem (memoryWrite mem (base + 32 * k.val) (wordBytes (lane v))) base
      (State.ofFn fun j => if j = k then v else A.get j) := by
  have hk_fit : base + 32 * k.val + (wordBytes (lane v)).size ≤ mem.size := by
    have h1 := (hA k).1
    have h2 := size_wordBytes (lane (A.get k))
    have h3 := size_wordBytes (lane v)
    omega
  intro j
  rw [State.get_ofFn]
  by_cases hjk : j = k
  · subst hjk
    simp only [↓reduceIte]
    exact holds_memoryWrite hk_fit
  · simp only [hjk, ↓reduceIte]
    have hne : j.val ≠ k.val := fun h => hjk (Fin.ext h)
    have hdisj : base + 32 * j.val + (wordBytes (lane (A.get j))).size ≤ base + 32 * k.val ∨
        base + 32 * k.val + (wordBytes (lane v)).size ≤ base + 32 * j.val := by
      have h2 := size_wordBytes (lane (A.get j))
      have h3 := size_wordBytes (lane v)
      omega
    exact (hA j).memoryWrite_of_disjoint hk_fit hdisj

/-- Writing a lane at `t` disjoint from `[base, base + 800)` preserves `StateMem mem base A`. -/
theorem stateMem_write_disjoint {mem value : ByteArray} {base t : Nat} {A : State}
    (hA : StateMem mem base A) (hfit : t + value.size ≤ mem.size)
    (hdisj : base + 800 ≤ t ∨ t + value.size ≤ base) :
    StateMem (memoryWrite mem t value) base A := by
  intro j
  have h2 := size_wordBytes (lane (A.get j))
  refine (hA j).memoryWrite_of_disjoint hfit ?_
  rcases hdisj with h | h
  · exact .inl (by omega)
  · exact .inr (by omega)

/-- Copying 800 bytes from bank 1 (`800`) to bank 0 (`0`) transfers `StateMem mem 800 B`
    to `StateMem mem' 0 B`. -/
theorem stateMem_mcopy_bank {mem : ByteArray} {B : State}
    (hB : StateMem mem 800 B) :
    StateMem (memoryWrite mem 0 (memoryReadBytes mem 800 800)) 0 B := by
  have h800 : 800 + 800 ≤ mem.size := by
    have h24 : 800 + 32 * 24 + (wordBytes (lane (B.get ⟨24, by omega⟩))).size ≤ mem.size :=
      (hB ⟨24, by omega⟩).1
    have hsz := size_wordBytes (lane (B.get ⟨24, by omega⟩))
    omega
  have hsz_read : (memoryReadBytes mem 800 800).size = 800 :=
    size_memoryReadBytes h800
  have hfit : 0 + (memoryReadBytes mem 800 800).size ≤ mem.size := by omega
  have hcopy : Holds (memoryWrite mem 0 (memoryReadBytes mem 800 800)) 0
      (memoryReadBytes mem 800 800) := holds_memoryWrite hfit
  intro i
  have hi_fit : 32 * i.val + 32 ≤ 800 := by omega
  have hsub := hcopy.read (offset := 32 * i.val) (length := 32) (by omega)
  have hbi := hB i
  have hsz_w : (wordBytes (lane (B.get i))).size = 32 := size_wordBytes _
  have heq : memoryReadBytes (memoryReadBytes mem 800 800) (32 * i.val) 32 =
      wordBytes (lane (B.get i)) := by
    have h2 : memoryReadBytes mem (800 + 32 * i.val) 32 = wordBytes (lane (B.get i)) := by
      simpa [hsz_w] using hbi.2
    rw [← h2]
    have hs1 : (memoryReadBytes (memoryReadBytes mem 800 800) (32 * i.val) 32).size = 32 :=
      size_memoryReadBytes (by rw [hsz_read]; omega)
    have hs2 : (memoryReadBytes mem (800 + 32 * i.val) 32).size = 32 :=
      size_memoryReadBytes (by omega)
    apply ByteArray.ext
    apply Array.ext
    · exact hs1.trans hs2.symm
    · intro k hk1 hk2
      have hk1' : k < (memoryReadBytes (memoryReadBytes mem 800 800) (32 * i.val) 32).size := hk1
      have hk2' : k < (memoryReadBytes mem (800 + 32 * i.val) 32).size := hk2
      have hk32 : k < 32 := by omega
      have hb1 := byteAtOrZero_memoryReadBytes (memory := memoryReadBytes mem 800 800)
        (start := 32 * i.val) (size := 32) (by rw [hsz_read]; omega) k
      have hb2 := byteAtOrZero_memoryReadBytes (memory := mem)
        (start := 800) (size := 800) h800 (32 * i.val + k)
      have hb3 := byteAtOrZero_memoryReadBytes (memory := mem)
        (start := 800 + 32 * i.val) (size := 32) (by omega) k
      simp only [hk32, show 32 * i.val + k < 800 by omega, ↓reduceIte] at hb1 hb2 hb3
      rw [Nat.add_assoc] at hb3
      have htot : byteAtOrZero (memoryReadBytes (memoryReadBytes mem 800 800) (32 * i.val) 32) k =
          byteAtOrZero (memoryReadBytes mem (800 + 32 * i.val) 32) k := by
        rw [hb1, hb2, hb3]
      simp only [byteAtOrZero, hk1', hk2', ↓reduceDIte] at htot
      exact htot
  simpa [heq] using hsub

end EvmShakeSlhDsa.Shake256.Proofs
