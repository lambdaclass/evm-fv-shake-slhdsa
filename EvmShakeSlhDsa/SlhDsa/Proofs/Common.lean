import EthLib.Execution.Proofs.Evm.Logic
import EthLib.Cryptography.Hash.Keccak.Shake
import EthLib.Base.Proofs.ByteList
import EthLib.Cryptography.Proofs.Hash.Keccak.Shake
import EthLib.Cryptography.SlhDsa

/-!
# EVM blocks for SLH-DSA verification

Memory, branch, copy and hash contracts for the verifier on Dencun and later forks.
-/

namespace EvmShakeSlhDsa.SlhDsa.Proofs

open EthLib.Base EthLib.Execution EthLib.Execution.Evm EthLib.Execution.Evm.Logic
open EthLib.Cryptography.SlhDsa

variable {fork : Fork} {msg : Message fork} {st : State.TransactionState} {ss : Substate}
  {code mem rd : ByteArray} {pc gas : Nat} {rest : List U256}

abbrev w256 (n : Nat) : U256 := BitVec.ofNat 256 n

theorem toNat_w256 {x : Nat} (h : x < 2 ^ 256) : (w256 x).toNat = x :=
  Nat.mod_eq_of_lt h

def PushAt (code : ByteArray) (pc : Nat) (k : Fin 33) (x : Nat) : Prop :=
  ByteAt code pc (0x5f + k.val.toUInt8) ∧ pushData code pc k.val = w256 x

theorem PushAt.run {k : Fin 33} {x : Nat} (h : PushAt code pc k x) (hk : k.val ≠ 0)
    (hg : 3 ≤ gas) (hr : rest.length < STACK_LIMIT) :
    Hoare fork (At code msg pc rest mem gas st ss rd)
      (At code msg (pc + (1 + k.val)) (w256 x :: rest) mem (gas - 3) st ss rd) :=
  push hk h.1.choose h.1.choose_spec (decode_push k hk) h.2 hg hr

def RetAt (code : ByteArray) (o : Nat) : Prop :=
  ByteAt code o 0x5f ∧ ByteAt code (o+1) 0x52 ∧ PushAt code (o+2) 1 32 ∧
  ByteAt code (o+4) 0x5f ∧ ByteAt code (o+5) 0xf3

def RejectAt (code : ByteArray) (o : Nat) : Prop :=
  isValidJumpDest (validJumpDestinations code) o = true ∧
  ByteAt code o 0x5b ∧ ByteAt code (o+1) 0x5f ∧ RetAt code (o+2)

def outCost (mem : ByteArray) := (extendMemory mem.size [(0, 32)]).cost

/-- Return a word from offset zero, including the cost of the first memory word. -/
theorem retBool_spec {x : U256} (hf : .dencun ≤ fork) (h : RetAt code pc)
    (ha : mem.size % 32 = 0) (hr : rest.length + 2 ≤ STACK_LIMIT)
    (hg : 10 + outCost mem ≤ gas) :
    Spec fork (At code msg pc (x :: rest) mem gas st ss rd)
      (Halted false (wordBytes x) (gas - (10 + outCost mem)) st ss) := by
  obtain ⟨⟨a, a'⟩, ⟨b, b'⟩, c, ⟨d, d'⟩, ⟨e, e'⟩⟩ := h
  have hf' : .shapella ≤ fork := Nat.le_trans (by decide : Fork.shapella ≤ .dencun) hf
  unfold outCost at *
  refine Spec.seq (push0 hf' a a' (by omega) (by simp only [List.length_cons]; omega)) ?_
  refine Spec.seq (mstore b b' (by omega)) ?_
  refine Spec.seq (c.run (by decide) (by omega) (by omega)) ?_
  refine Spec.seq (push0 hf' d d' (by omega) (by simp only [List.length_cons]; omega)) ?_
  let ext := memoryExtend mem (extendMemory mem.size [(0, 32)]).expandBy
  have fit : (0 : U256).toNat + (wordBytes x).size ≤ ext.size := by
    unfold ext
    rw [size_memoryExtend_extendMemory ha (by decide), size_wordBytes]
    exact Nat.le_max_right _ _
  have wr := holds_memoryWrite fit
  have done := wr.2
  rw [size_wordBytes] at done
  have room := wr.1
  rw [size_wordBytes] at room
  have noexp := extendMemory_of_le (start := 0) (length := w256 32)
    (size := (memoryWrite ext 0 (wordBytes x)).size) room
  refine Spec.consequence («return» (start := 0) (size := w256 32) (memory :=
    memoryWrite ext 0 (wordBytes x)) e e' (by rw [noexp]; exact Nat.zero_le _))
    (fun _ hx => hx) ?_
  intro ev hx
  rw [noexp, memoryExtend_zero] at hx
  change Halted false (memoryReadBytes (memoryWrite ext 0 (wordBytes x)) 0 32) _ _ _ _ at hx
  change memoryReadBytes (memoryWrite ext 0 (wordBytes x)) 0 32 = _ at done
  rw [done] at hx
  rw [show gas - (10 + (extendMemory mem.size [(0, 32)]).cost) =
    gas - 2 - (3 + (extendMemory mem.size [(0, 32)]).cost) - 3 - 2 - 0 by omega]
  exact hx

theorem reject_spec (hf : .dencun ≤ fork) (h : RejectAt code pc)
    (ha : mem.size % 32 = 0) (hr : rest.length + 2 ≤ STACK_LIMIT)
    (hg : 13 + outCost mem ≤ gas) :
    Spec fork (At code msg pc rest mem gas st ss rd)
      (Halted false (wordBytes 0) (gas - (13 + outCost mem)) st ss) := by
  obtain ⟨-, ⟨a, a'⟩, ⟨b, b'⟩, c⟩ := h
  refine Spec.seq (jumpdest a a' (by omega)) ?_
  refine Spec.seq (push0 (by evm_fork) b b' (by omega) (by omega)) ?_
  rw [show gas - (13 + outCost mem) = gas - 1 - 2 - (10 + outCost mem) by omega]
  exact retBool_spec hf c ha hr (by omega)

/-- The suffix contributes less than one unit after shifting it out. -/
theorem shr_append (xs ys : Bytes) :
    ByteOrder.ofBE (xs ++ ys) >>> (8 * ys.length) = ByteOrder.ofBE xs := by
  rw [ByteOrder.ofBE_append, Nat.shiftRight_eq_div_pow, Nat.pow_mul,
    show 2 ^ 8 = 256 by decide, Nat.mul_comm, Nat.mul_add_div (Nat.pow_pos (by decide)),
    Nat.div_eq_of_lt (ByteOrder.ofBE_lt _), Nat.add_zero]

theorem load_toNat (b : ByteArray) (a : Nat) :
    (loadWord b a 32).toNat = ByteOrder.ofBE (bufferRead b a 32) := by
  apply toNat_w256
  have h := ByteOrder.ofBE_lt (bufferRead b a 32)
  rw [bufferRead_length] at h
  exact h

theorem buffer_of_holds {a : Nat} {xs : Bytes} (h : Holds mem a xs.toByteArray) :
    bufferRead mem a xs.length = xs := by
  have eq : bufferRead mem a xs.length = bufferRead ⟨xs.toArray⟩ 0 xs.length := by
    rw [bufferRead_eq, bufferRead_eq]
    refine List.map_congr_left fun j hj => ?_
    have hj' := List.mem_range.mp hj
    rw [Nat.zero_add, h.byteAtOrZero_eq (by simpa using hj')]
    rw [show xs.toByteArray = ⟨xs.toArray⟩ from
      toByteArray_eq_iff.mpr List.toList_toArray.symm]
  rw [eq, bufferRead_of_le (by omega), List.drop_zero, List.take_length]

theorem load_high {a n : Nat} {xs : Bytes} (h : Holds mem a xs.toByteArray)
    (len : xs.length = n) (hn : 0 < n) (bound : n ≤ 32) :
    (bitwiseShr (w256 (256 - 8*n)) (loadWord mem a 32)).toNat = ByteOrder.ofBE xs := by
  rw [bitwiseShr, toNat_w256 (by omega), ite_eq_left (by omega), BitVec.toNat_ushiftRight,
    load_toNat]
  have b : bufferRead mem a 32 = xs ++ bufferRead mem (a+n) (32-n) := by
    have q := buffer_of_holds h
    rw [len] at q
    rw [← q, ← bufferRead_add, Nat.add_sub_of_le bound]
  rw [b, show 256 - 8*n = 8 * (bufferRead mem (a+n) (32-n)).length by
    rw [bufferRead_length]; omega, shr_append]

def ReadAt (code : ByteArray) (o a : Nat) : Prop :=
  PushAt code o 2 a ∧ ByteAt code (o+3) 0x51

theorem rd_spec {a : Nat} (h : ReadAt code pc a) (ha : a < 2 ^ 256)
    (space : a + 32 ≤ mem.size) (hr : rest.length < STACK_LIMIT) (hg : 6 ≤ gas) :
    Hoare fork (At code msg pc rest mem gas st ss rd)
      (At code msg (pc+4) (loadWord mem a 32 :: rest) mem (gas-6) st ss rd) := by
  obtain ⟨p, ⟨m, m'⟩⟩ := h
  refine Triple.seq (p.run (by decide) (by omega) hr) ?_
  have noexp := extendMemory_of_le (size := mem.size) (start := w256 a) (length := 32)
    (by rw [toNat_w256 ha]; exact space)
  refine Triple.seq (mload m m' (by rw [noexp]; exact Nat.le_sub_of_add_le hg)) ?_
  rw [noexp, memoryExtend_zero, toNat_w256 ha]
  have r : loadWord (memoryReadBytes mem a 32) 0 32 = loadWord mem a 32 := by
    unfold loadWord
    rw [bufferRead_eq, bufferRead_eq]
    congr 2
    exact List.map_congr_left fun j hj => by
      rw [Nat.zero_add, byteAtOrZero_memoryReadBytes space, ite_eq_left (List.mem_range.mp hj)]
  rw [r, Nat.sub_sub]
  exact Triple.of_imp fun _ x => x

def shrSize (n : Nat) := if n = 32 then 2 else 3
def shrGas (n : Nat) := if n = 32 then 5 else 6
def ShrAt (code : ByteArray) (o n : Nat) : Prop :=
  if n = 32 then ByteAt code o 0x5f ∧ ByteAt code (o+1) 0x1c
  else PushAt code o 1 (256 - 8*n) ∧ ByteAt code (o+2) 0x1c

theorem shr_spec {n : Nat} {x : U256} (hf : .dencun ≤ fork) (h : ShrAt code pc n)
    (hr : rest.length + 2 ≤ STACK_LIMIT) (hg : shrGas n ≤ gas) :
    Hoare fork (At code msg pc (x :: rest) mem gas st ss rd)
      (At code msg (pc + shrSize n) (bitwiseShr (w256 (256 - 8*n)) x :: rest)
        mem (gas - shrGas n) st ss rd) := by
  by_cases hn : n = 32
  · subst n
    simp only [ShrAt, shrGas, shrSize, ↓reduceIte] at h hg ⊢
    obtain ⟨⟨a, a'⟩, ⟨b, b'⟩⟩ := h
    refine Triple.seq (push0 (by evm_fork) a a' (by omega)
      (by simp only [List.length_cons]; omega)) ?_
    refine Triple.seq (shr_rule (by evm_fork) b b' (by omega)) ?_
    rw [Nat.sub_sub]
    exact Triple.of_imp fun _ hx => hx
  · simp only [ShrAt, shrGas, shrSize, hn, ↓reduceIte] at h hg ⊢
    obtain ⟨a, ⟨b, b'⟩⟩ := h
    refine Triple.seq (a.run (by decide) (by omega) (by simp only [List.length_cons]; omega)) ?_
    refine Triple.seq (shr_rule (by evm_fork) b b' (by omega)) ?_
    rw [Nat.sub_sub]
    exact Triple.of_imp fun _ hx => hx

def requiredBytes (p : Plan) := 2 * p.n + p.sigBytes + if p.plusC then 40 else 0

def badLength (p : Plan) (n : Nat) : Prop :=
  if p.plusC then n ≠ requiredBytes p else n < requiredBytes p

theorem requiredBytes_lt (v : Profile) : requiredBytes (plan v) < 2 ^ 256 := by
  cases v with
  | leanSphincs => decide
  | fips p hv =>
    simp only [Params.valid, standard, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [plan] <;> decide +kernel

def JumpIfAt (code : ByteArray) (o dst : Nat) : Prop :=
  PushAt code o 2 dst ∧ ByteAt code (o+3) 0x57

theorem jump_to_reject {dst : Nat} {test : U256}
    (hf : .dencun ≤ fork) (h : JumpIfAt code pc dst) (r : RejectAt code dst)
    (hd : dst < 2 ^ 256) (nz : test ≠ 0) (ha : mem.size % 32 = 0)
    (hr : rest.length + 2 ≤ STACK_LIMIT) (hg : 26 + outCost mem ≤ gas) :
    Spec fork (At code msg pc (test :: rest) mem gas st ss rd)
      (Halted false (wordBytes 0) (gas - (26 + outCost mem)) st ss) := by
  obtain ⟨p, ⟨j, j'⟩⟩ := h
  refine Spec.seq (p.run (by decide) (by omega) (by simp only [List.length_cons]; omega)) ?_
  refine Spec.seq (jumpi_taken j j' (by omega) nz (by rw [toNat_w256 hd]; exact r.1)) ?_
  rw [toNat_w256 hd, show gas - (26 + outCost mem) =
    gas - 3 - 10 - (13 + outCost mem) by omega]
  exact reject_spec hf r ha hr (by omega)

def CheckAt (code : ByteArray) (p : Plan) (dst : Nat) : Prop :=
  PushAt code 0 2 (requiredBytes p) ∧ ByteAt code 3 0x36 ∧
  (if p.plusC then ByteAt code 4 0x14 ∧ ByteAt code 5 0x15 ∧ JumpIfAt code 6 dst
   else ByteAt code 4 0x10 ∧ JumpIfAt code 5 dst)

def badGas (p : Plan) := if p.plusC then 40 else 37

theorem wrong_length_spec {v : Profile} {dst : Nat} (hf : .dencun ≤ fork)
    (h : CheckAt code (plan v) dst) (r : RejectAt code dst) (hd : dst < 2 ^ 256)
    (fit : msg.data.size < 2 ^ 256) (bad : badLength (plan v) msg.data.size)
    (hg : badGas (plan v) ≤ gas) :
    Spec fork (At code msg 0 [] .empty gas st ss rd)
      (Halted false (wordBytes 0) (gas - badGas (plan v)) st ss) := by
  obtain ⟨p, ⟨s, s'⟩, h⟩ := h
  have gasmin : 37 ≤ gas := by unfold badGas at hg; split at hg <;> omega
  have cost : outCost .empty = 3 := by decide +kernel
  refine Spec.seq (p.run (by decide) (by omega) (by decide)) ?_
  refine Spec.seq (calldatasize s s' (by omega) (by evm_room)) ?_
  unfold badLength at bad
  unfold badGas at *
  split at h
  · next hp =>
    rw [ite_eq_left hp] at bad hg ⊢
    obtain ⟨⟨a, a'⟩, ⟨b, b'⟩, j⟩ := h
    refine Spec.seq (eq_rule a a' (by omega)) ?_
    refine Spec.seq (iszero_rule b b' (by omega)) ?_
    have ne : w256 msg.data.size ≠ w256 (requiredBytes (plan v)) := by
      intro eq
      apply bad
      rw [← toNat_w256 fit, eq, toNat_w256 (requiredBytes_lt v)]
    rw [show gas - 40 = gas - 3 - 2 - 3 - 3 - (26 + outCost .empty) by omega]
    apply jump_to_reject hf j r hd _ (by decide) (by decide) (by omega)
    change isZero (equal (w256 _) _) ≠ 0
    rw [equal, ite_eq_right ne]
    decide
  · next hp =>
    rw [ite_eq_right hp] at bad hg ⊢
    obtain ⟨⟨a, a'⟩, j⟩ := h
    refine Spec.seq (lt_rule a a' (by omega)) ?_
    rw [show gas - 37 = gas - 3 - 2 - 3 - (26 + outCost .empty) by omega]
    apply jump_to_reject hf j r hd _ (by decide) (by decide) (by omega)
    change lessThan (w256 _) _ ≠ 0
    rw [lessThan, toNat_w256 fit, toNat_w256 (requiredBytes_lt v), ite_eq_left bad]
    decide

theorem getBits_spec {a n : Nat} {xs : Bytes} (hf : .dencun ≤ fork)
    (r : ReadAt code pc a) (s : ShrAt code (pc+4) n)
    (ha : a < 2 ^ 256) (space : a + 32 ≤ mem.size) (data : Holds mem a xs.toByteArray)
    (len : xs.length = n) (pos : 0 < n) (bound : n ≤ 32)
    (hr : rest.length + 2 ≤ STACK_LIMIT) (hg : 6 + shrGas n ≤ gas) :
    Hoare fork (At code msg pc rest mem gas st ss rd)
      (At code msg (pc+4+shrSize n) (w256 (num xs) :: rest) mem (gas-(6+shrGas n)) st ss rd) := by
  refine Triple.seq (rd_spec r ha space (by omega) (by omega)) ?_
  refine Triple.seq (shr_spec hf s hr (by omega)) ?_
  rw [Nat.sub_sub]
  refine reshape (congrArg (· :: rest) ?_) rfl rfl
  apply BitVec.eq_of_toNat_eq
  rw [num, ← ByteOrder.ofBE_eq_foldl, load_high data len pos bound, toNat_w256]
  exact Nat.lt_of_lt_of_le (ByteOrder.ofBE_lt xs)
    (Nat.pow_le_pow_right (by decide : 0 < 256) (show xs.length ≤ 32 by omega))

theorem length_continue_spec {v : Profile} {dst : Nat}
    (h : CheckAt code (plan v) dst) (fit : msg.data.size < 2 ^ 256)
    (ok : ¬badLength (plan v) msg.data.size) (hg : 24 ≤ gas) :
    Hoare fork (At code msg 0 [] .empty gas st ss rd)
      (At code msg (if (plan v).plusC then 10 else 9) [] .empty
        (gas - (if (plan v).plusC then 24 else 21)) st ss rd) := by
  obtain ⟨p, ⟨s, s'⟩, h⟩ := h
  refine Triple.seq (p.run (by decide) (by omega) (by decide)) ?_
  refine Triple.seq (calldatasize s s' (by omega) (by evm_room)) ?_
  unfold badLength at ok
  split at h
  · next hp =>
    simp only [ite_eq_left hp] at ok ⊢
    obtain ⟨⟨a, a'⟩, ⟨b, b'⟩, push, ⟨j, j'⟩⟩ := h
    refine Triple.seq (eq_rule a a' (by omega)) ?_
    refine Triple.seq (iszero_rule b b' (by omega)) ?_
    refine Triple.seq (push.run (by decide) (by omega) (by evm_room)) ?_
    refine Triple.seq (jumpi_of_eq_zero j j' (by omega) ?_) ?_
    · rw [show msg.data.size = requiredBytes (plan v) by omega]
      simp [isZero, equal, w256]
    · simp only [Nat.sub_sub]
      exact Triple.of_imp fun _ x => x
  · next hp =>
    simp only [ite_eq_right hp] at ok ⊢
    obtain ⟨⟨a, a'⟩, push, ⟨j, j'⟩⟩ := h
    refine Triple.seq (lt_rule a a' (by omega)) ?_
    refine Triple.seq (push.run (by decide) (by omega) (by evm_room)) ?_
    refine Triple.seq (jumpi_of_eq_zero j j' (by omega) ?_) ?_
    · change lessThan (w256 _) _ = 0
      rw [lessThan, toNat_w256 fit, toNat_w256 (requiredBytes_lt v), ite_eq_right ok]
    · simp only [Nat.sub_sub]
      exact Triple.of_imp fun _ x => x

def SumAt (code : ByteArray) (o dst : Nat) : Prop :=
  ReadAt code o 0x900 ∧ PushAt code (o+4) 2 375 ∧ ByteAt code (o+7) 0x14 ∧
  ByteAt code (o+8) 0x15 ∧ JumpIfAt code (o+9) dst

theorem read_reg {x : U256} {a : Nat} (h : ReadAt code pc a) (ha : a < 2 ^ 256)
    (data : Holds mem a (wordBytes x)) (hr : rest.length < STACK_LIMIT) (hg : 6 ≤ gas) :
    Hoare fork (At code msg pc rest mem gas st ss rd)
      (At code msg (pc+4) (x :: rest) mem (gas-6) st ss rd) := by
  have space := data.1
  rw [size_wordBytes] at space
  refine Triple.seq (rd_spec h ha space hr hg) ?_
  have eq : loadWord mem a 32 = x := by
    have := data.loadWord
    unfold loadWord at *
    rw [bufferRead_eq] at this ⊢
    refine Eq.trans ?_ this
    congr 2
    exact List.map_congr_left fun j hj => by
      rw [Nat.zero_add, byteAtOrZero_memoryReadBytes space, ite_eq_left (List.mem_range.mp hj)]
  rw [eq]
  exact Triple.of_imp fun _ hx => hx

theorem sum_compare {dst total : Nat} (h : SumAt code pc dst)
    (data : Holds mem 0x900 (wordBytes (w256 total)))
    (hr : rest.length + 2 ≤ STACK_LIMIT) (hg : 15 ≤ gas) :
    Hoare fork (At code msg pc rest mem gas st ss rd)
      (At code msg (pc+9) (isZero (equal (w256 375) (w256 total)) :: rest)
        mem (gas-15) st ss rd) := by
  obtain ⟨a, b, ⟨c, c'⟩, ⟨d, d'⟩, -⟩ := h
  refine Triple.seq (read_reg a (by decide) data (by omega) (by omega)) ?_
  refine Triple.seq (b.run (by decide) (by omega) (by simp only [List.length_cons]; omega)) ?_
  refine Triple.seq (eq_rule c c' (by omega)) ?_
  refine Triple.seq (iszero_rule d d' (by omega)) ?_
  simp only [Nat.sub_sub]
  exact Triple.of_imp fun _ hx => hx

theorem sum_reject_spec {dst total : Nat} (hf : .dencun ≤ fork) (h : SumAt code pc dst)
    (r : RejectAt code dst) (hd : dst < 2 ^ 256)
    (data : Holds mem 0x900 (wordBytes (w256 total)))
    (bound : total < 2 ^ 256) (bad : total ≠ 375)
    (ha : mem.size % 32 = 0) (hr : rest.length + 2 ≤ STACK_LIMIT) (hg : 41 ≤ gas) :
    Spec fork (At code msg pc rest mem gas st ss rd)
      (Halted false (wordBytes 0) (gas-41) st ss) := by
  have space := data.1
  rw [size_wordBytes] at space
  have cost : outCost mem = 0 := by
    unfold outCost
    rw [extendMemory_of_le (by change 0 + 32 ≤ _; omega)]
  have ne : w256 375 ≠ w256 total := by
    intro eq
    apply bad
    rw [← toNat_w256 bound, ← eq]
    rfl
  refine Spec.seq (sum_compare h data hr (by omega)) ?_
  rw [show gas - 41 = gas - 15 - (26 + outCost mem) by omega]
  exact jump_to_reject hf h.2.2.2.2 r hd (by rw [equal, ite_eq_right ne]; decide) ha hr (by omega)

theorem sum_continue_spec {dst : Nat} (h : SumAt code pc dst)
    (data : Holds mem 0x900 (wordBytes (w256 375)))
    (hr : rest.length + 2 ≤ STACK_LIMIT) (hg : 28 ≤ gas) :
    Hoare fork (At code msg pc rest mem gas st ss rd)
      (At code msg (pc+13) rest mem (gas-28) st ss rd) := by
  refine Triple.seq (sum_compare h data hr (by omega)) ?_
  obtain ⟨p, ⟨j, j'⟩⟩ := h.2.2.2.2
  refine Triple.seq (p.run (by decide) (by omega) (by simp only [List.length_cons]; omega)) ?_
  refine Triple.seq (jumpi_of_eq_zero j j' (by omega) (by decide)) ?_
  simp only [Nat.sub_sub]
  exact Triple.of_imp fun _ hx => hx

open EthLib.Cryptography.Hash.Keccak (shake256)

/-- Memory above the scratch area survives outside the output range. -/
def Frame (lo : Nat) (before after : ByteArray) (dst len : Nat) : Prop :=
  ∀ a b, lo ≤ a → (a + b.size ≤ dst ∨ dst + len ≤ a) →
    Holds before a b → Holds after a b

def ShakeSubroutine (code : ByteArray) (o : Nat) (cost : Nat → Nat → Nat)
    (msg : Message fork) (st : State.TransactionState) (ss : Substate) (rd : ByteArray) : Prop :=
  ∀ {mem m : ByteArray} {s d n gas : Nat} {ret : U256} {rest : List U256},
    .dencun ≤ fork → msg.data.size < 2 ^ 256 →
    isValidJumpDest (validJumpDestinations code) ret.toNat = true →
    1920 ≤ s → 1920 ≤ d → s + m.size < 2 ^ 256 → d + n < 2 ^ 256 →
    Holds mem s m → d + n ≤ mem.size → 1920 ≤ mem.size → mem.size % 32 = 0 →
    rest.length + 21 ≤ STACK_LIMIT → cost m.size n ≤ gas →
    Hoare fork (At code msg o (w256 s :: w256 m.size :: w256 d :: w256 n :: ret :: rest)
      mem gas st ss rd) (fun e => ∃ b,
        At code msg ret.toNat rest b (gas - cost m.size n) st ss rd e ∧
        b.size = mem.size ∧ Holds b d (shake256 m n) ∧ Frame 1920 mem b d n)

theorem holds_take {a : Nat} {xs : Bytes} (h : Holds mem a xs.toByteArray) (n : Nat) :
    Holds mem a (xs.take n).toByteArray := by
  apply Holds.left (more := (xs.drop n).toByteArray)
  rwa [← List.toByteArray_append, List.take_append_drop]

theorem holds_keccak {a : Nat} {xs : Bytes}
    (h : Holds mem a (wordBytes (keccak xs.toByteArray))) (n : Nat) :
    Holds mem a (hashBytes (plan .leanSphincs) xs n).toByteArray := by
  let digest : Vector UInt8 32 := EthLib.Cryptography.Hash.Keccak.keccak256 xs.toByteArray
  change Holds mem a ⟨(U256.fromBeBytes digest).toBeBytes.toArray⟩ at h
  rw [U256.toBeBytes_fromBeBytes] at h
  change Holds mem a (digest.toList.take n).toByteArray
  apply holds_take
  rw [show digest.toList.toByteArray = ⟨digest.toArray⟩ from
    toByteArray_eq_iff.mpr Vector.toList_toArray.symm]
  exact h

theorem keccak_spec {a : Nat} {xs : Bytes}
    (h : ByteAt code pc 0x20) (data : Holds mem a xs.toByteArray)
    (ha : a < 2 ^ 256) (hx : xs.length < 2 ^ 256) (hg : keccak256Cost (w256 xs.length) ≤ gas) :
    Hoare fork (At code msg pc (w256 a :: w256 xs.length :: rest) mem gas st ss rd)
      (At code msg (pc+1) (keccak xs.toByteArray :: rest)
        mem (gas-keccak256Cost (w256 xs.length)) st ss rd) := by
  have fit := data.1
  have read := data.2
  rw [List.size_toByteArray] at fit read
  have ex := extendMemory_of_le (start := w256 a) (length := w256 xs.length)
    (size := mem.size) (by rw [toNat_w256 ha, toNat_w256 hx]; exact fit)
  refine Triple.seq (Logic.keccak256 h.choose h.choose_spec (by rw [ex]; exact hg)) ?_
  rw [ex, memoryExtend_zero, toNat_w256 ha, toNat_w256 hx, read]
  exact Triple.of_imp fun _ x => x

def WriteAt (code : ByteArray) (o a : Nat) : Prop :=
  PushAt code o 2 a ∧ ByteAt code (o+3) 0x52

theorem wr_spec {a : Nat} {x : U256} (h : WriteAt code pc a) (ha : a < 2 ^ 256)
    (space : a + 32 ≤ mem.size) (hr : rest.length + 2 ≤ STACK_LIMIT) (hg : 6 ≤ gas) :
    Hoare fork (At code msg pc (x :: rest) mem gas st ss rd)
      (At code msg (pc+4) rest (memoryWrite mem a (wordBytes x)) (gas-6) st ss rd) := by
  obtain ⟨p, ⟨m, m'⟩⟩ := h
  refine Triple.seq (p.run (by decide) (by omega) (by simp only [List.length_cons]; omega)) ?_
  have ex := extendMemory_of_le (size := mem.size) (start := w256 a) (length := 32)
    (by rw [toNat_w256 ha]; exact space)
  refine Triple.seq (mstore m m' (by rw [ex]; exact Nat.le_sub_of_add_le hg)) ?_
  rw [ex, memoryExtend_zero, toNat_w256 ha, Nat.sub_sub]
  exact Triple.of_imp fun _ y => y

def HashEntryAt (code : ByteArray) (o hdr : Nat) : Prop :=
  ByteAt code o 0x5b ∧ PushAt code (o+1) 1 hdr ∧ ByteAt code (o+3) 0x01

theorem hash_entry {hdr len : Nat} (h : HashEntryAt code pc hdr)
    (hr : rest.length + 2 ≤ STACK_LIMIT) (hg : 7 ≤ gas) :
    Hoare fork (At code msg pc (w256 len :: rest) mem gas st ss rd)
      (At code msg (pc+4) (w256 (hdr + len) :: rest) mem (gas-7) st ss rd) := by
  obtain ⟨⟨a, a'⟩, p, ⟨d, d'⟩⟩ := h
  refine Triple.seq (jumpdest a a' (by omega)) ?_
  refine Triple.seq (p.run (by decide) (by omega) (by simp only [List.length_cons]; omega)) ?_
  refine Triple.seq (add_rule d d' (by omega)) ?_
  simp only [add, w256, BitVec.ofNat_add, Nat.sub_sub]
  exact Triple.of_imp fun _ y => y

def KeccakBodyAt (code : ByteArray) (o : Nat) : Prop :=
  HashEntryAt code o 42 ∧ PushAt code (o+4) 2 0x19d6 ∧ ByteAt code (o+7) 0x20 ∧
  WriteAt code (o+8) 0x920 ∧ ByteAt code (o+12) 0x56

theorem thBody_keccak_spec {xs : Bytes} {len : Nat} {ret : U256}
    (h : KeccakBodyAt code pc) (valid : isValidJumpDest (validJumpDestinations code) ret.toNat)
    (data : Holds mem 0x19d6 xs.toByteArray) (size : xs.length = 42 + len)
    (bound : xs.length < 2 ^ 256) (hr : rest.length + 3 ≤ STACK_LIMIT)
    (hg : 24 + keccak256Cost (w256 xs.length) ≤ gas) :
    Hoare fork (At code msg pc (w256 len :: ret :: rest) mem gas st ss rd)
      (fun e => ∃ b, At code msg ret.toNat rest b
        (gas - (24 + keccak256Cost (w256 xs.length))) st ss rd e ∧
        b.size = mem.size ∧ Holds b 0x920 (hashBytes (plan .leanSphincs) xs 20).toByteArray ∧
        Frame 1920 mem b 0x920 32) := by
  obtain ⟨a, p, k, w, ⟨j, j'⟩⟩ := h
  have space : 0x920 + 32 ≤ mem.size := by have := data.1; omega
  refine Triple.seq (hash_entry a (by simp only [List.length_cons]; omega) (by omega)) ?_
  rw [← size]
  refine Triple.seq (p.run (by decide) (by omega) (by simp only [List.length_cons]; omega)) ?_
  refine Triple.seq (keccak_spec k data (by decide) bound (by omega)) ?_
  refine Triple.seq (wr_spec w (by decide) space (by simp only [List.length_cons]; omega)
    (by omega)) ?_
  refine Triple.seq (jump j j' (by omega) valid) ?_
  intro e he
  have fit : 0x920 + (wordBytes (keccak xs.toByteArray)).size ≤ mem.size := by
    rwa [size_wordBytes]
  rw [show gas - 7 - 3 - keccak256Cost (w256 xs.length) - 6 - 8 =
    gas - (24 + keccak256Cost (w256 xs.length)) by omega] at he
  exact ⟨e, .refl _, _, he, size_memoryWrite fit, holds_keccak (holds_memoryWrite fit) _,
    fun _ _ _ apart keep => keep.memoryWrite_of_disjoint fit (by rwa [size_wordBytes])⟩

def IncAt (code : ByteArray) (o a n : Nat) : Prop :=
  ReadAt code o a ∧ PushAt code (o+4) 1 n ∧ ByteAt code (o+6) 0x01 ∧ WriteAt code (o+7) a

def BelowAt (code : ByteArray) (o a n : Nat) : Prop :=
  PushAt code o 1 n ∧ ReadAt code (o+2) a ∧ ByteAt code (o+6) 0x10

theorem inc_spec {a n v : Nat} (h : IncAt code pc a n) (ha : a < 2 ^ 256)
    (reg : Holds mem a (wordBytes (w256 v))) (hr : rest.length + 2 ≤ STACK_LIMIT)
    (hg : 18 ≤ gas) :
    Hoare fork (At code msg pc rest mem gas st ss rd)
      (At code msg (pc+11) rest (memoryWrite mem a (wordBytes (w256 (v+n))))
        (gas-18) st ss rd) := by
  obtain ⟨r, p, ⟨j, j'⟩, w⟩ := h
  have fit := reg.1
  rw [size_wordBytes] at fit
  refine Triple.seq (read_reg r ha reg (by omega) (by omega)) ?_
  refine Triple.seq (p.run (by decide) (by omega) (by simp only [List.length_cons]; omega)) ?_
  refine Triple.seq (add_rule j j' (by omega)) ?_
  refine Triple.seq (wr_spec w ha fit hr (by omega)) ?_
  simp only [add, w256, ← BitVec.ofNat_add, Nat.sub_sub]
  rw [Nat.add_comm n v]
  exact Triple.of_imp fun _ x => x

theorem below_spec {a n v : Nat} (h : BelowAt code pc a n) (ha : a < 2 ^ 256)
    (reg : Holds mem a (wordBytes (w256 v))) (hr : rest.length + 2 ≤ STACK_LIMIT)
    (hg : 12 ≤ gas) :
    Hoare fork (At code msg pc rest mem gas st ss rd)
      (At code msg (pc+7) (lessThan (w256 v) (w256 n) :: rest) mem (gas-12) st ss rd) := by
  obtain ⟨p, r, ⟨j, j'⟩⟩ := h
  refine Triple.seq (p.run (by decide) (by omega) (by omega)) ?_
  refine Triple.seq (read_reg r ha reg (by simp only [List.length_cons]; omega) (by omega)) ?_
  refine Triple.seq (lt_rule j j' (by omega)) ?_
  simp only [Nat.sub_sub]
  exact Triple.of_imp fun _ x => x

theorem jump_if_spec {dst : Nat} {b : U256} (h : JumpIfAt code pc dst)
    (valid : isValidJumpDest (validJumpDestinations code) dst = true)
    (hd : dst < 2 ^ 256) (hr : rest.length + 2 ≤ STACK_LIMIT) (hg : 13 ≤ gas) :
    Hoare fork (At code msg pc (b :: rest) mem gas st ss rd)
      (At code msg (if b = 0 then pc+4 else dst) rest mem (gas-13) st ss rd) := by
  obtain ⟨p, ⟨j, j'⟩⟩ := h
  refine Triple.seq (p.run (by decide) (by omega) (by simp only [List.length_cons]; omega)) ?_
  rw [show gas - 13 = gas - 3 - 10 by omega]
  split
  · next hz => exact jumpi_of_eq_zero j j' (by omega) hz
  · next hn =>
    refine Triple.seq (jumpi_taken j j' (by omega) hn (by rwa [toNat_w256 hd])) ?_
    rw [toNat_w256 hd]
    exact Triple.of_imp fun _ x => x

def copyFee (mem : ByteArray) (a n : Nat) :=
  3 + 3 * wordCount n + (extendMemory mem.size [(w256 a, w256 n)]).cost

def copied (mem data : ByteArray) (a off n : Nat) : ByteArray :=
  let ex := extendMemory mem.size [(w256 a, w256 n)]
  memoryWrite (memoryExtend mem ex.expandBy) a ⟨(bufferRead data off n).toArray⟩

theorem copy_spec {a off n : Nat} (h : ByteAt code pc 0x37)
    (ha : a < 2 ^ 256) (ho : off < 2 ^ 256) (hn : n < 2 ^ 256)
    (hg : copyFee mem a n ≤ gas) :
    Hoare fork (At code msg pc (w256 a :: w256 off :: w256 n :: rest) mem gas st ss rd)
      (At code msg (pc+1) rest (copied mem msg.data a off n)
        (gas-copyFee mem a n) st ss rd) := by
  refine Triple.seq (calldatacopy h.choose h.choose_spec (by rw [toNat_w256 hn]; exact hg)) ?_
  rw [toNat_w256 ha, toNat_w256 ho, toNat_w256 hn]
  exact Triple.of_imp fun _ x => x

def CdAt (code : ByteArray) (o a off n : Nat) : Prop :=
  PushAt code o 1 n ∧
  (if off = 0 then ByteAt code (o+2) 0x5f ∧ PushAt code (o+3) 2 a ∧ ByteAt code (o+6) 0x37
   else PushAt code (o+2) 1 off ∧ PushAt code (o+4) 2 a ∧ ByteAt code (o+7) 0x37)

theorem cd_spec {a off n : Nat} (hf : .dencun ≤ fork) (h : CdAt code pc a off n)
    (ha : a < 2 ^ 256) (ho : off < 2 ^ 256) (hn : n < 2 ^ 256)
    (hr : rest.length + 3 ≤ STACK_LIMIT) (hg : 9 + copyFee mem a n ≤ gas) :
    Hoare fork (At code msg pc rest mem gas st ss rd)
      (At code msg (pc + if off = 0 then 7 else 8) rest (copied mem msg.data a off n)
        (gas - ((if off = 0 then 8 else 9) + copyFee mem a n)) st ss rd) := by
  obtain ⟨p, h⟩ := h
  simp only [STACK_LIMIT] at hr
  refine Triple.seq (p.run (by decide) (by omega) (by evm_room)) ?_
  by_cases z : off = 0
  · subst off
    simp only [↓reduceIte] at h ⊢
    obtain ⟨⟨a, a'⟩, d, c⟩ := h
    refine Triple.seq (push0 (by evm_fork) a a' (by omega) (by evm_room)) ?_
    refine Triple.seq (d.run (by decide) (by omega) (by evm_room)) ?_
    refine Triple.seq (copy_spec c ha ho hn (by omega)) ?_
    simp only [Nat.sub_sub, Nat.add_assoc, Nat.reduceAdd]
    exact Triple.of_imp fun _ x => x
  · simp only [z, ↓reduceIte] at h ⊢
    obtain ⟨o, d, c⟩ := h
    refine Triple.seq (o.run (by decide) (by omega) (by evm_room)) ?_
    refine Triple.seq (d.run (by decide) (by omega) (by evm_room)) ?_
    refine Triple.seq (copy_spec c ha ho hn (by omega)) ?_
    simp only [Nat.sub_sub, Nat.add_assoc, Nat.reduceAdd]
    exact Triple.of_imp fun _ x => x

def TakeAt (code : ByteArray) (o a n : Nat) : Prop :=
  PushAt code o 1 n ∧ ReadAt code (o+2) 0x800 ∧ PushAt code (o+6) 2 a ∧
  ByteAt code (o+9) 0x37 ∧ IncAt code (o+10) 0x800 n

theorem takeSig_spec {a off n : Nat} {xs : Bytes} (h : TakeAt code pc a n)
    (ha : a < 2 ^ 256) (ho : off + n < 2 ^ 256) (dst : 0x820 ≤ a)
    (space : a + n ≤ mem.size) (reg : Holds mem 0x800 (wordBytes (w256 off)))
    (data : Holds msg.data off xs.toByteArray) (len : xs.length = n)
    (hr : rest.length + 3 ≤ STACK_LIMIT) (hg : 33 + 3 * wordCount n ≤ gas) :
    Hoare fork (At code msg pc rest mem gas st ss rd)
      (At code msg (pc+21) rest
        (memoryWrite (memoryWrite mem a xs.toByteArray) 0x800 (wordBytes (w256 (off+n))))
        (gas - (33 + 3 * wordCount n)) st ss rd) := by
  obtain ⟨p, r, d, c, inc⟩ := h
  have hn : n < 2^256 := by omega
  have ex := extendMemory_of_le (start := w256 a) (length := w256 n) (size := mem.size)
    (by rw [toNat_w256 ha, toNat_w256 hn]; exact space)
  have cost : copyFee mem a n = 3 + 3 * wordCount n := by rw [copyFee, ex]; rfl
  have eq : copied mem msg.data a off n = memoryWrite mem a xs.toByteArray := by
    have read := buffer_of_holds data
    rw [len] at read
    rw [copied, ex]
    dsimp only
    rw [memoryExtend_zero, read, show xs.toByteArray = ⟨xs.toArray⟩ from
      toByteArray_eq_iff.mpr List.toList_toArray.symm]
  simp only [STACK_LIMIT] at hr
  refine Triple.seq (p.run (by decide) (by omega) (by evm_room)) ?_
  refine Triple.seq (read_reg r (by decide) reg (by evm_room) (by omega)) ?_
  refine Triple.seq (d.run (by decide) (by omega) (by evm_room)) ?_
  refine Triple.seq (copy_spec (off := off) c ha (by omega) hn (by omega)) ?_
  rw [eq, cost]
  have reg' := reg.memoryWrite_of_disjoint (s := a) (value := xs.toByteArray)
    (by rwa [List.size_toByteArray, len]) (.inl (by rw [size_wordBytes]; exact dst))
  refine Triple.seq (inc_spec inc (by decide) reg' (by evm_room) (by omega)) ?_
  rw [show gas - 3 - 6 - 3 - (3 + 3 * wordCount n) - 18 = gas - (33 + 3 * wordCount n) by omega]
  exact Triple.of_imp fun _ x => x

def SaveAt (code : ByteArray) (o base n : Nat) : Prop :=
  PushAt code o 1 n ∧ PushAt code (o+2) 2 0x920 ∧ ReadAt code (o+5) 0x8c0 ∧
  PushAt code (o+9) 1 n ∧ ByteAt code (o+11) 0x02 ∧ PushAt code (o+12) 2 base ∧
  ByteAt code (o+15) 0x01 ∧ ByteAt code (o+16) 0x5e

theorem saveAt_spec {i base n : Nat} {xs : Bytes} (hf : .dencun ≤ fork)
    (h : SaveAt code pc base n) (bound : base + i*n + n < 2^256)
    (space : base + i*n + n ≤ mem.size) (ha : mem.size % 32 = 0)
    (reg : Holds mem 0x8c0 (wordBytes (w256 i))) (data : Holds mem 0x920 xs.toByteArray)
    (len : xs.length = n) (hr : rest.length + 4 ≤ STACK_LIMIT)
    (hg : 29 + 3 * wordCount n ≤ gas) :
    Hoare fork (At code msg pc rest mem gas st ss rd)
      (At code msg (pc+17) rest (memoryWrite mem (base+i*n) xs.toByteArray)
        (gas - (29 + 3 * wordCount n)) st ss rd) := by
  obtain ⟨a, b, r, d, ⟨e, e'⟩, f, ⟨g, g'⟩, ⟨j, j'⟩⟩ := h
  have fit := data.1
  have read := data.2
  rw [List.size_toByteArray, len] at fit read
  have hn : n < 2^256 := by omega
  have hd : base+i*n < 2^256 := by omega
  have ex := extendMemory_eq_zero mem.size
    [(w256 0x920, w256 n), (w256 (base+i*n), w256 n)] (by
      intro p hp
      rw [ceil32_of_mod ha]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · right; apply ceil32_le ha
        rw [toNat_w256 hn, toNat_w256 (by decide)]; exact fit
      · right; apply ceil32_le ha
        rw [toNat_w256 hn, toNat_w256 hd]; exact space)
  simp only [STACK_LIMIT] at hr
  refine Triple.seq (a.run (by decide) (by omega) (by evm_room)) ?_
  refine Triple.seq (b.run (by decide) (by omega) (by evm_room)) ?_
  refine Triple.seq (read_reg r (by decide) reg (by evm_room) (by omega)) ?_
  refine Triple.seq (d.run (by decide) (by omega) (by evm_room)) ?_
  refine Triple.seq (mul_rule e e' (by omega)) ?_
  refine Triple.seq (f.run (by decide) (by omega) (by evm_room)) ?_
  refine Triple.seq (add_rule g g' (by omega)) ?_
  rw [show add (w256 base) (mul (w256 n) (w256 i)) = w256 (base+i*n) by
    rw [Nat.mul_comm i n]; simp only [add, mul, w256, BitVec.ofNat_add, BitVec.ofNat_mul]]
  refine Triple.seq (mcopy hf j j' (by rw [ex, toNat_w256 hn]; dsimp only; omega)) ?_
  rw [ex, memoryExtend_zero, toNat_w256 hd, toNat_w256 hn, toNat_w256 (by decide), read]
  dsimp only
  refine reshape rfl rfl ?_
  omega

def ShakeBodyAt (code : ByteArray) (o entry : Nat) (p : Plan) : Prop :=
  HashEntryAt code o (p.n + p.aw) ∧ PushAt code (o+4) 2 (o+22) ∧
  ByteAt code (o+7) 0x90 ∧ PushAt code (o+8) 1 p.n ∧ ByteAt code (o+10) 0x90 ∧
  PushAt code (o+11) 2 0x920 ∧ ByteAt code (o+14) 0x90 ∧
  PushAt code (o+15) 2 (0x1a00 - p.aw - p.n) ∧ PushAt code (o+18) 2 entry ∧
  ByteAt code (o+21) 0x56 ∧ ByteAt code (o+22) 0x5b ∧ ByteAt code (o+23) 0x56 ∧
  isValidJumpDest (validJumpDestinations code) entry = true ∧
  isValidJumpDest (validJumpDestinations code) (o+22) = true

theorem thBody_shake_spec {p : Plan} {xs : Bytes} {len entry : Nat}
    {ret : U256} {cost : Nat → Nat → Nat} (hf : .dencun ≤ fork) (hp : p.plusC = false)
    (h : ShakeBodyAt code pc entry p) (subr : ShakeSubroutine code entry cost msg st ss rd)
    (valid : isValidJumpDest (validJumpDestinations code) ret.toNat = true)
    (he : entry < 2 ^ 256) (ho : pc + 22 < 2 ^ 256) (hn : p.n ≤ 32)
    (hd : msg.data.size < 2 ^ 256)
    (data : Holds mem (0x1a00 - p.aw - p.n) xs.toByteArray)
    (size : xs.length = p.n + p.aw + len) (bound : 0x1a00 - p.aw - p.n + xs.length < 2 ^ 256)
    (ha : mem.size % 32 = 0) (hr : rest.length + 22 ≤ STACK_LIMIT)
    (hg : 48 + cost xs.length p.n ≤ gas) :
    Hoare fork (At code msg pc (w256 len :: ret :: rest) mem gas st ss rd)
      (fun e => ∃ b, At code msg ret.toNat rest b (gas - (48 + cost xs.length p.n)) st ss rd e ∧
        b.size = mem.size ∧ Holds b 0x920 (hashBytes p xs p.n).toByteArray ∧
        Frame 1920 mem b 0x920 p.n) := by
  obtain ⟨a, b, ⟨c, c'⟩, d, ⟨e, e'⟩, f, ⟨g, g'⟩, i, j, ⟨k, k'⟩, ⟨l, l'⟩, ⟨m, m'⟩,
    dest, back⟩ := h
  have aw : p.aw = 32 := by simp [Plan.aw, hp]
  have fit := data.1
  simp only [STACK_LIMIT] at hr
  refine Triple.seq (hash_entry a (by evm_room) (by omega)) ?_
  rw [← size]
  refine Triple.seq (b.run (by decide) (by omega) (by evm_room)) ?_
  refine Triple.seq (swap 0 c c' rfl (by omega)) ?_
  simp only [Fin.val_zero, List.set_cons_zero]
  refine Triple.seq (d.run (by decide) (by omega) (by evm_room)) ?_
  refine Triple.seq (swap 0 e e' rfl (by omega)) ?_
  simp only [Fin.val_zero, List.set_cons_zero]
  refine Triple.seq (f.run (by decide) (by omega) (by evm_room)) ?_
  refine Triple.seq (swap 0 g g' rfl (by omega)) ?_
  simp only [Fin.val_zero, List.set_cons_zero]
  refine Triple.seq (i.run (by decide) (by omega) (by evm_room)) ?_
  refine Triple.seq (j.run (by decide) (by omega) (by evm_room)) ?_
  refine Triple.seq (jump k k' (by omega) (by rwa [toNat_w256 he])) ?_
  simp only [toNat_w256 he, Nat.sub_sub, Nat.reduceAdd]
  rw [Nat.sub_sub] at data bound
  rw [← List.size_toByteArray (l := xs)]
  refine Triple.seq (subr (ret := w256 (pc+22)) hf hd (by rwa [toNat_w256 ho])
    (by omega) (by decide) (by rwa [List.size_toByteArray]) (by omega) data (by omega)
    (by omega) ha (by evm_room) (by rw [List.size_toByteArray]; omega)) ?_
  rintro ev ⟨mem', hev, same, out, keep⟩
  rw [toNat_w256 ho] at hev
  have run := jumpdest (fork := fork) l l' (gas := gas-39-cost xs.toByteArray.size p.n)
    (by rw [List.size_toByteArray]; omega) ev hev
  obtain ⟨ev', reach, hev'⟩ := run
  obtain ⟨last, finish, lastAt⟩ := jump (fork := fork) m m'
    (gas := gas-39-cost xs.toByteArray.size p.n-1)
    (by rw [List.size_toByteArray]; omega) valid ev' hev'
  refine ⟨last, reach.trans finish, mem', ?_, same, ?_, keep⟩
  · rw [show gas - (48 + cost xs.toByteArray.size p.n) =
      gas - 39 - cost xs.toByteArray.size p.n - 1 - 8 by omega]
    exact lastAt
  · rw [hashBytes, ite_eq_right (by simp [hp]), toList_eq_data_toList, toByteArray_data_toList]
    exact out

theorem word_toBE (w x : Nat) : word w x = (ByteOrder.toBE w x).toList := by
  apply List.ext_getElem
  · simp [word]
  · intro i hi hj
    have h : i < w := by simpa [word] using hi
    simp only [word, List.getElem_map, List.getElem_reverse, List.getElem_range,
      List.length_range, Vector.getElem_toList, ByteOrder.getElem_toBE h,
      Nat.shiftRight_eq_div_pow, Nat.pow_mul]
    exact UInt8.ofNat_mod_size.symm

theorem word_length (w x : Nat) : (word w x).length = w := by simp [word]

theorem pack_field {x w : Nat} (xs : Bytes) (h : x < 256^w) :
    ByteOrder.ofBE (xs ++ word w x) = (ByteOrder.ofBE xs <<< (8*w)) ||| x := by
  have fit : x < 2 ^ (8*w) := by rw [Nat.pow_mul]; exact h
  rw [ByteOrder.ofBE_append, word_length, word_toBE, ByteOrder.ofBE_toBE_of_lt h,
    ← Nat.shiftLeft_add_eq_or_of_lt fit, Nat.shiftLeft_eq, Nat.pow_mul]

def packedAddr (p : Plan) (u : Pos) (ty y z : Nat) :=
  (u.layer <<< (if p.plusC then 168 else 224)) |||
  (u.tree <<< (if p.plusC then 104 else 128)) ||| (ty <<< 96) |||
  ((if ty = 2 then 0 else u.leaf) <<< 64) ||| (y <<< 32) ||| z

theorem address_number (p : Plan) (u : Pos) (ty y z : Nat)
    (layer : u.layer < 256) (tree : u.tree < 2^64) (tag : ty < 256)
    (leaf : u.leaf < 2^32) (hy : y < 2^32) (hz : z < 2^32) :
    ByteOrder.ofBE (addr p u ty y z) = packedAddr p u ty y z := by
  have key : (if ty = 2 then 0 else u.leaf) < 256^4 := by split <;> omega
  unfold addr packedAddr
  rw [pack_field _ (show z < 256^4 from hz), pack_field _ (show y < 256^4 from hy),
    pack_field _ key]
  split
  · rw [pack_field _ (show ty < 256^1 from tag), pack_field _ (show u.tree < 256^8 from tree),
      word_toBE, ByteOrder.ofBE_toBE_of_lt (show u.layer < 256^1 from layer)]
    simp only [Nat.shiftLeft_or_distrib, ← Nat.shiftLeft_add, Nat.reduceAdd, Nat.reduceMul]
  · rw [pack_field _ (show ty < 256^4 by omega), pack_field _ (show u.tree < 256^12 by omega),
      word_toBE, ByteOrder.ofBE_toBE_of_lt (show u.layer < 256^4 by omega)]
    simp only [Nat.shiftLeft_or_distrib, ← Nat.shiftLeft_add, Nat.reduceAdd, Nat.reduceMul]

theorem address_length (p : Plan) (u : Pos) (ty y z : Nat) :
    (addr p u ty y z).length = p.aw := by
  unfold addr Plan.aw
  split <;> simp only [List.length_append, word_length]

theorem pack_word (xs : Bytes) (h : xs.length = 32) :
    wordBytes (w256 (ByteOrder.ofBE xs)) = xs.toByteArray := by
  have b := ByteOrder.ofBE_lt xs
  rw [h] at b
  apply Eq.symm
  rw [toByteArray_eq_iff, wordBytes, U256.toBeBytes, toNat_w256 b]
  exact (Vector.toList_toArray.trans (ByteOrder.toList_toBE_ofBE_of_length h)).symm

/-- The compact address occupies the low 22 bytes, so the seed may overwrite ten bytes. -/
theorem address_suffix {p : Plan} {u : Pos} {ty y z : Nat}
    (layer : u.layer < 256) (tree : u.tree < 2^64) (tag : ty < 256)
    (leaf : u.leaf < 2^32) (hy : y < 2^32) (hz : z < 2^32)
    (h : Holds mem (0x1a00-32) (wordBytes (w256 (packedAddr p u ty y z)))) :
    Holds mem (0x1a00-p.aw) (addr p u ty y z).toByteArray := by
  let pad : Bytes := List.replicate (32-p.aw) 0
  have width : p.aw ≤ 32 := by unfold Plan.aw; split <;> decide
  have len : (pad ++ addr p u ty y z).length = 32 := by
    rw [List.length_append, address_length, List.length_replicate]; omega
  have packed := pack_word _ len
  rw [ByteOrder.ofBE_replicate_zero_append, address_number p u ty y z layer tree tag leaf hy hz,
    List.toByteArray_append] at packed
  rw [packed] at h
  have right := h.right
  rw [List.size_toByteArray, List.length_replicate,
    show 0x1a00 - 32 + (32-p.aw) = 0x1a00-p.aw by omega] at right
  exact right

def wotsBytes (p : Plan) := p.chains * p.n + if p.plusC then 4 else 0
def htStart (p : Plan) := (1 + p.k * (1 + p.a)) * p.n

/-- The subtrees, signature ranges and memory ranges for all seven plans. -/
def PlanBounds (p : Plan) : Prop :=
  0 < p.n ∧ p.n ≤ 32 ∧ 0 < p.k ∧ 0 < p.a ∧ p.a ≤ 14 ∧ p.mb ≤ 49 ∧
  octets (p.k*p.a) + octets p.treeBits + octets p.leafBits ≤ p.mb ∧
  p.treeBits ≤ 64 ∧ p.hs.head? = some p.leafBits ∧ p.hs.sum = p.treeBits + p.leafBits ∧
  p.chains = 2*p.n + (if p.plusC then 0 else 3) ∧
  htStart p + p.hs.length * wotsBytes p + p.hs.sum * p.n = p.sigBytes ∧
  0xa00 + p.mb + 32 ≤ 0xa80 ∧ 0xa80 + p.n + 32 ≤ 0xb00 ∧
  0xb00 + p.chains*p.n ≤ 0x1400 ∧ 0x1400 + p.k*p.n ≤ 0x1a00-p.aw-p.n ∧
  0x1a00 + p.chains*p.n ≤ 0x2400 ∧ 0x1a00 + p.k*p.n ≤ 0x2400

theorem plan_bounds (v : Profile) : PlanBounds (plan v) := by
  cases v with
  | leanSphincs => unfold PlanBounds; decide +kernel
  | fips p hv =>
    simp only [Params.valid, standard, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [plan] <;> unfold PlanBounds <;> decide +kernel

theorem index_split {tree leaf h : Nat} (bound : leaf < 2 ^ h) :
    (tree * 2^h + leaf) >>> h = tree ∧ (tree * 2^h + leaf) % 2^h = leaf := by
  rw [Nat.shiftRight_eq_div_pow, Nat.mul_comm, Nat.mul_add_div (Nat.two_pow_pos h),
    Nat.div_eq_of_lt bound, Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt bound]
  exact ⟨rfl, rfl⟩

end EvmShakeSlhDsa.SlhDsa.Proofs
