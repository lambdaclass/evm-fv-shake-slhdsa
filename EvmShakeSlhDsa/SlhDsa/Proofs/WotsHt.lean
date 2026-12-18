import EvmShakeSlhDsa.SlhDsa.Proofs.ClimbFors

/-!
# WOTS digit preparation and hypertree results

The EVM proofs start with the chain input at the node register.

The fold lemmas follow FIPS 205 Algorithms 8 and 13.
-/

namespace EvmShakeSlhDsa.SlhDsa.Proofs

open EthLib.Base EthLib.Execution EthLib.Execution.Evm EthLib.Execution.Evm.Logic
open EthLib.Cryptography.SlhDsa

variable {fork : Fork} {msg : Message fork} {st : State.TransactionState} {ss : Substate}
  {code mem rd : ByteArray} {pc gas : Nat} {rest : List U256}

def DigitAt (code : ByteArray) (o : Nat) : Prop :=
  ReadAt code o 0x8c0 ∧ PushAt code (o+4) 1 1 ∧ ByteAt code (o+6) 0x1c ∧
  PushAt code (o+7) 2 0xa80 ∧ ByteAt code (o+10) 0x01 ∧ ByteAt code (o+11) 0x51 ∧
  ReadAt code (o+12) 0x8c0 ∧ PushAt code (o+16) 1 1 ∧ ByteAt code (o+18) 0x16 ∧
  PushAt code (o+19) 1 2 ∧ ByteAt code (o+21) 0x1b ∧ PushAt code (o+22) 1 252 ∧
  ByteAt code (o+24) 0x03 ∧ ByteAt code (o+25) 0x1c ∧
  PushAt code (o+26) 1 15 ∧ ByteAt code (o+28) 0x16

theorem mask_word (x : U256) {w : Nat} (hw : w < 256) :
    (bitwiseAnd (w256 (2^w-1)) x).toNat = x.toNat % 2^w := by
  have b : 2^w < 2^256 := Nat.pow_lt_pow_right (by decide) hw
  rw [bitwiseAnd, BitVec.toNat_and, toNat_w256 (by omega), Nat.and_comm,
    Nat.and_two_pow_sub_one_eq_mod]

theorem digit_shift {i : Nat} (b : i < 2^256) :
    (sub (w256 252) (bitwiseShl (w256 2) (bitwiseAnd (w256 1) (w256 i)))).toNat =
      252 - 4 * (i%2) := by
  have low : (bitwiseAnd (w256 1) (w256 i)).toNat = i%2 := by
    have := mask_word (w256 i) (w := 1) (by decide)
    rwa [toNat_w256 b] at this
  have shifted : (bitwiseShl (w256 2) (bitwiseAnd (w256 1) (w256 i))).toNat = 4*(i%2) := by
    rw [bitwiseShl, toNat_w256 (by decide), ite_eq_left (by decide), BitVec.toNat_shiftLeft,
      low, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega), Nat.mul_comm]
  rw [sub, BitVec.toNat_sub_of_le (by
    rw [BitVec.le_def, shifted, toNat_w256 (by decide)]; omega), shifted, toNat_w256 (by decide)]

theorem digit_spec {i : Nat} {xs : Bytes} (hf : .dencun ≤ fork) (h : DigitAt code pc)
    (reg : Holds mem 0x8c0 (wordBytes (w256 i))) (data : Holds mem 0xa80 xs.toByteArray)
    (fit : i < 2 * xs.length) (len : xs.length ≤ 64) (space : 0xb00 ≤ mem.size)
    (hr : rest.length + 3 ≤ STACK_LIMIT) (hg : 54 ≤ gas) :
    Hoare fork (At code msg pc rest mem gas st ss rd)
      (At code msg (pc+29) (w256 (baseDigit xs 4 i) :: rest) mem (gas-54) st ss rd) := by
  obtain ⟨a, b, ⟨c, c'⟩, d, ⟨e, e'⟩, ⟨f, f'⟩, g, j, ⟨k, k'⟩, l, ⟨m, m'⟩, n, ⟨o, o'⟩,
    ⟨p, p'⟩, q, ⟨r, r'⟩⟩ := h
  have bound : i < 2^256 := by omega
  have idx : add (w256 0xa80) (bitwiseShr (w256 1) (w256 i)) = w256 (0xa80 + i/2) := by
    rw [add, show w256 (0xa80 + i/2) = w256 0xa80 + w256 (i/2) from BitVec.ofNat_add _ _]
    congr 1
    apply BitVec.eq_of_toNat_eq
    rw [bitwiseShr, toNat_w256 (by decide), ite_eq_left (by decide), BitVec.toNat_ushiftRight,
      toNat_w256 bound, Nat.shiftRight_eq_div_pow, toNat_w256 (by omega)]
  simp only [STACK_LIMIT] at hr
  refine Triple.seq (read_reg a (by decide) reg (by evm_room) (by omega)) ?_
  refine Triple.seq (b.run (by decide) (by omega) (by evm_room)) ?_
  refine Triple.seq (shr_rule (by evm_fork) c c' (by omega)) ?_
  refine Triple.seq (d.run (by decide) (by omega) (by evm_room)) ?_
  refine Triple.seq (add_rule e e' (by omega)) ?_
  rw [idx]
  have off : 0xa80 + i/2 < 2^256 := by omega
  have room : 0xa80 + i/2 + 32 ≤ mem.size := by omega
  have ex := extendMemory_of_le (size := mem.size) (start := w256 (0xa80 + i/2))
    (length := 32) (by rw [toNat_w256 off]; exact room)
  refine Triple.seq (mload f f' (by rw [ex]; change 3 + 0 ≤ _; omega)) ?_
  rw [ex, memoryExtend_zero, toNat_w256 off]
  have read : loadWord (memoryReadBytes mem (0xa80 + i/2) 32) 0 32 =
      loadWord mem (0xa80 + i/2) 32 := by
    unfold loadWord
    rw [bufferRead_eq, bufferRead_eq]
    congr 2
    exact List.map_congr_left fun j hj => by
      rw [Nat.zero_add, byteAtOrZero_memoryReadBytes room, ite_eq_left (List.mem_range.mp hj)]
  rw [read]
  dsimp only
  refine Triple.seq (read_reg g (by decide) reg (by evm_room) (by omega)) ?_
  refine Triple.seq (j.run (by decide) (by omega) (by evm_room)) ?_
  refine Triple.seq (and_rule k k' (by omega)) ?_
  refine Triple.seq (l.run (by decide) (by omega) (by evm_room)) ?_
  refine Triple.seq (shl_rule (by evm_fork) m m' (by omega)) ?_
  refine Triple.seq (n.run (by decide) (by omega) (by evm_room)) ?_
  refine Triple.seq (sub_rule o o' (by omega)) ?_
  refine Triple.seq (shr_rule (by evm_fork) p p' (by omega)) ?_
  refine Triple.seq (q.run (by decide) (by omega) (by evm_room)) ?_
  refine Triple.seq (and_rule r r' (by omega)) ?_
  simp only [Nat.sub_sub, Nat.reduceAdd]
  refine reshape (congrArg (· :: rest) ?_) rfl rfl
  apply BitVec.eq_of_toNat_eq
  have small : baseDigit xs 4 i < 2^256 :=
    Nat.lt_trans (Nat.mod_lt _ (by decide : 0 < 2^4)) (by decide)
  rw [toNat_w256 small, show 15 = 2^4-1 by decide, mask_word _ (by decide), bitwiseShr,
    digit_shift bound, ite_eq_left (by omega), BitVec.toNat_ushiftRight]
  exact wots_digit data fit

def digitSum (xs : Bytes) (i : Nat) := ((List.range i).map (baseDigit xs 4)).sum

theorem digitSum_succ (xs : Bytes) (i : Nat) :
    digitSum xs (i+1) = digitSum xs i + baseDigit xs 4 i := by
  simp [digitSum, List.range_succ, List.sum_append]

theorem digitSum_le (xs : Bytes) (i : Nat) : digitSum xs i ≤ 15 * i := by
  induction i with
  | zero => simp [digitSum]
  | succ i ih =>
    have h : baseDigit xs 4 i < 16 := Nat.mod_lt _ (by decide : 0 < 2 ^ 4)
    rw [digitSum_succ]
    omega

def SumLoopAt (code : ByteArray) (o n : Nat) : Prop :=
  isValidJumpDest (validJumpDestinations code) o = true ∧ ByteAt code o 0x5b ∧
  DigitAt code (o+1) ∧ ReadAt code (o+30) 0x900 ∧ ByteAt code (o+34) 0x01 ∧
  WriteAt code (o+35) 0x900 ∧ IncAt code (o+39) 0x8c0 1 ∧ BelowAt code (o+50) 0x8c0 n ∧
  JumpIfAt code (o+57) o

def Summing (mem : ByteArray) (xs : Bytes) (i : Nat) : Prop :=
  Holds mem 0x8c0 (wordBytes (w256 i)) ∧ Holds mem 0x900 (wordBytes (w256 (digitSum xs i))) ∧
  Holds mem 0xa80 xs.toByteArray ∧ 0xb00 ≤ mem.size

theorem sum_step {xs : Bytes} {i n : Nat} (hf : .dencun ≤ fork) (ho : pc < 2 ^ 256)
    (h : SumLoopAt code pc n) (s : Summing mem xs i)
    (hi : i < n) (hn : n ≤ 2 * xs.length) (len : xs.length ≤ 64)
    (hr : rest.length + 3 ≤ STACK_LIMIT) (hg : 113 ≤ gas) :
    Hoare fork (At code msg pc rest mem gas st ss rd)
      (fun e => ∃ b, At code msg (if i+1 < n then pc else pc+61) rest b (gas-113) st ss rd e ∧
        Summing b xs (i+1) ∧ b.size = mem.size ∧ Frame 0 mem b 0x8c0 96) := by
  obtain ⟨dest, ⟨a, a'⟩, d, r, ⟨j, j'⟩, w, inc, below, jump⟩ := h
  obtain ⟨idx, acc, data, space⟩ := s
  refine Triple.seq (jumpdest a a' (by omega)) ?_
  refine Triple.seq (digit_spec hf d idx data (by omega) len space hr (by omega)) ?_
  refine Triple.seq (read_reg r (by decide) acc (by simp only [List.length_cons]; omega)
    (by omega)) ?_
  refine Triple.seq (add_rule j j' (by omega)) ?_
  rw [show add (w256 (digitSum xs i)) (w256 (baseDigit xs 4 i)) = w256 (digitSum xs (i+1))
    by rw [digitSum_succ]; exact (BitVec.ofNat_add _ _).symm]
  refine Triple.seq (wr_spec w (by decide) (by omega) (by omega) (by omega)) ?_
  let value := wordBytes (w256 (digitSum xs (i+1)))
  let m := memoryWrite mem 0x900 value
  have vfit : 0x900 + value.size ≤ mem.size := by unfold value; rw [size_wordBytes]; omega
  have ms : m.size = mem.size := size_memoryWrite vfit
  have reg := idx.memoryWrite_of_disjoint vfit (.inl (by rw [size_wordBytes]; decide))
  refine Triple.seq (inc_spec inc (by decide) reg (by omega) (by omega)) ?_
  have ifit : 0x8c0 + (wordBytes (w256 (i+1))).size ≤ m.size := by
    rw [size_wordBytes, ms]; omega
  have reg' := holds_memoryWrite ifit
  refine Triple.seq (below_spec below (by decide) reg' (by omega) (by omega)) ?_
  refine Triple.seq (jump_if_spec jump dest ho (by omega) (by omega)) ?_
  have branch : (if lessThan (w256 (i+1)) (w256 n) = 0 then pc+61 else pc) =
      (if i+1 < n then pc else pc+61) := by
    rw [lessThan, toNat_w256 (by omega), toNat_w256 (by omega)]
    split <;> simp
  refine Triple.of_imp fun e he => ?_
  have vs : value.size = 32 := size_wordBytes _
  have s' := (size_memoryWrite ifit).trans ms
  refine ⟨_, ?_, ⟨reg', (holds_memoryWrite vfit).memoryWrite_of_disjoint ifit
    (.inr (by rw [size_wordBytes]; decide)), ?_, by rw [s']; exact space⟩, s', ?_⟩
  · rw [← branch, show gas-113 = gas-1-54-6-3-6-18-12-13 by omega]
    exact he
  · exact (data.memoryWrite_of_disjoint vfit (.inr (by omega))).memoryWrite_of_disjoint
      ifit (.inr (by rw [size_wordBytes]; decide))
  · intro a b _ apart keep
    exact (keep.memoryWrite_of_disjoint vfit (by omega)).memoryWrite_of_disjoint
      ifit (by rw [size_wordBytes]; omega)

theorem sum_loop_spec {xs : Bytes} {n : Nat} (hf : .dencun ≤ fork) (ho : pc < 2 ^ 256)
    (h : SumLoopAt code pc n) (s : Summing mem xs 0)
    (pos : 0 < n) (hn : n ≤ 2 * xs.length) (len : xs.length ≤ 64)
    (hr : rest.length + 3 ≤ STACK_LIMIT) (hg : 113*n ≤ gas) :
    Hoare fork (At code msg pc rest mem gas st ss rd)
      (fun e => ∃ b, At code msg (pc+61) rest b (gas-113*n) st ss rd e ∧
        Summing b xs n ∧ b.size = mem.size ∧ Frame 0 mem b 0x8c0 96) := by
  let inv := fun i e => ∃ b, At code msg (if i < n then pc else pc+61)
    rest b (gas-113*i) st ss rd e ∧ Summing b xs i ∧ b.size = mem.size ∧ Frame 0 mem b 0x8c0 96
  suffices run : Hoare fork (inv 0) (inv n) by
    refine run.consequence (fun e he => ⟨mem, ?_, s, rfl, fun _ _ _ _ hx => hx⟩) ?_
    · simpa only [ite_eq_left pos, Nat.mul_zero, Nat.sub_zero]
    · simpa only [inv, Nat.lt_irrefl, ↓reduceIte] using fun e (hi : inv n e) => hi
  refine Triple.chain (F := inv) fun i hi => ?_
  rintro e ⟨m, hm, sm, sz, keep⟩
  rw [ite_eq_left hi] at hm
  obtain ⟨e', path, b, hb, sb, sz', keep'⟩ :=
    sum_step (gas := gas-113*i) hf ho h sm hi hn len hr (by omega) e hm
  rw [show gas - 113*i - 113 = gas - 113*(i+1) by omega] at hb
  exact ⟨e', path, b, hb, sb, sz'.trans sz, fun a v lo apart before =>
    keep' a v lo apart (keep a v lo apart before)⟩

theorem checksum_reject_spec {xs : Bytes} {dst : Nat}
    (hf : .dencun ≤ fork) (ho : pc < 2 ^ 256) (hd : dst < 2 ^ 256)
    (h : SumLoopAt code pc 40) (c : SumAt code (pc+61) dst) (r : RejectAt code dst)
    (s : Summing mem xs 0) (len : xs.length = 20) (bad : digitSum xs 40 ≠ 375)
    (ha : mem.size % 32 = 0) (hr : rest.length + 3 ≤ STACK_LIMIT) (hg : 4561 ≤ gas) :
    Spec fork (At code msg pc rest mem gas st ss rd)
      (Halted false (wordBytes 0) (gas-4561) st ss) := by
  refine Spec.seq (sum_loop_spec hf ho h s (by decide) (by omega) (by omega) hr (by omega)) ?_
  rintro e ⟨b, hb, sb, sz, -⟩
  have bound := digitSum_le xs 40
  rw [show gas - 4561 = gas - 113*40 - 41 by omega]
  exact sum_reject_spec (gas := gas-113*40) hf c r hd sb.2.1 (by omega) bad
    (by rwa [sz]) (by omega) (by omega) e hb

theorem checksum_continue_spec {xs : Bytes} {dst : Nat}
    (hf : .dencun ≤ fork) (ho : pc < 2 ^ 256)
    (h : SumLoopAt code pc 40) (c : SumAt code (pc+61) dst)
    (s : Summing mem xs 0) (len : xs.length = 20) (ok : digitSum xs 40 = 375)
    (hr : rest.length + 3 ≤ STACK_LIMIT) (hg : 4548 ≤ gas) :
    Hoare fork (At code msg pc rest mem gas st ss rd)
      (fun e => ∃ b, At code msg (pc+74) rest b (gas-4548) st ss rd e ∧
        Summing b xs 40 ∧ b.size = mem.size ∧ Frame 0 mem b 0x8c0 96) := by
  refine Triple.seq (sum_loop_spec hf ho h s (by decide) (by omega) (by omega) hr (by omega)) ?_
  rintro e ⟨b, hb, sb, sz, keep⟩
  have total := sb.2.1
  rw [ok] at total
  obtain ⟨e', path, he⟩ := sum_continue_spec (gas := gas-113*40)
    c total (by omega) (by omega) e hb
  rw [show gas - 4548 = gas - 113*40 - 28 by omega]
  exact ⟨e', path, b, he, sb, sz, keep⟩

def checksum (n total : Nat) := word 2 ((30 * n - total) <<< 4)

theorem checksum_prefix {v : Nat} (h : v ≤ 960) :
    wordBytes (w256 (v <<< 244)) =
      (word 2 (v <<< 4)).toByteArray ++ (List.replicate 30 (0 : UInt8)).toByteArray := by
  let xs := word 2 (v <<< 4) ++ List.replicate 30 (0 : UInt8)
  have size : xs.length = 32 := by rw [List.length_append, word_length, List.length_replicate]
  have z : ByteOrder.ofBE (List.replicate 30 (0 : UInt8)) = 0 := by
    simpa using ByteOrder.ofBE_replicate_zero_append 30 []
  have num : ByteOrder.ofBE xs = v <<< 244 := by
    unfold xs
    rw [ByteOrder.ofBE_append, z, Nat.add_zero, List.length_replicate, word_toBE,
      ByteOrder.ofBE_toBE_of_lt (by rw [Nat.shiftLeft_eq]; omega), Nat.shiftLeft_eq,
      Nat.shiftLeft_eq, Nat.mul_assoc]
  rw [← num, pack_word _ size, List.toByteArray_append]

def ChecksumAt (code : ByteArray) (o n : Nat) : Prop :=
  ReadAt code o 0x900 ∧ PushAt code (o+4) 2 (30*n) ∧ ByteAt code (o+7) 0x03 ∧
  PushAt code (o+8) 1 244 ∧ ByteAt code (o+10) 0x1b ∧ WriteAt code (o+11) (0xa80+n)

theorem checksum_spec {xs : Bytes} {n : Nat} (hf : .dencun ≤ fork) (h : ChecksumAt code pc n)
    (s : Summing mem xs (2*n)) (len : xs.length = n) (hn : n ≤ 32)
    (hr : rest.length + 2 ≤ STACK_LIMIT) (hg : 24 ≤ gas) :
    Hoare fork (At code msg pc rest mem gas st ss rd)
      (fun e => ∃ b, At code msg (pc+15) rest b (gas-24) st ss rd e ∧
        Holds b 0xa80 (xs ++ checksum n (digitSum xs (2*n))).toByteArray ∧
        b.size = mem.size ∧ Frame 0 mem b (0xa80+n) 32) := by
  obtain ⟨r, p, ⟨a, a'⟩, q, ⟨b, b'⟩, w⟩ := h
  obtain ⟨-, total, data, space⟩ := s
  have bound := digitSum_le xs (2*n)
  let v := 30*n - digitSum xs (2*n)
  have le : v ≤ 960 := by unfold v; omega
  have diff : sub (w256 (30*n)) (w256 (digitSum xs (2*n))) = w256 v := by
    apply BitVec.eq_of_toNat_eq
    rw [sub, BitVec.toNat_sub_of_le (by
      rw [BitVec.le_def, toNat_w256 (by omega), toNat_w256 (by omega)]; omega),
      toNat_w256 (by omega), toNat_w256 (by omega), toNat_w256 (by omega)]
  have shifted : bitwiseShl (w256 244) (w256 v) = w256 (v <<< 244) := by
    apply BitVec.eq_of_toNat_eq
    rw [bitwiseShl, toNat_w256 (by decide), ite_eq_left (by decide), BitVec.toNat_shiftLeft,
      toNat_w256 (by omega)]
    rfl
  refine Triple.seq (read_reg r (by decide) total (by omega) (by omega)) ?_
  refine Triple.seq (p.run (by decide) (by omega) (by simp only [List.length_cons]; omega)) ?_
  refine Triple.seq (sub_rule a a' (by omega)) ?_
  rw [diff]
  refine Triple.seq (q.run (by decide) (by omega) (by simp only [List.length_cons]; omega)) ?_
  refine Triple.seq (shl_rule (by evm_fork) b b' (by omega)) ?_
  rw [shifted]
  refine Triple.seq (wr_spec w (by omega) (by omega) hr (by omega)) ?_
  have fit : 0xa80+n+(wordBytes (w256 (v <<< 244))).size ≤ mem.size := by
    rw [size_wordBytes]; omega
  have keep := data.memoryWrite_of_disjoint fit
    (.inl (by simp only [List.size_toByteArray, len, Nat.le_refl]))
  have more := holds_memoryWrite fit
  rw [checksum_prefix le] at more
  refine Triple.of_imp fun e he => ⟨_, ?_, ?_, size_memoryWrite fit, ?_⟩
  · simp only [Nat.sub_sub, Nat.reduceAdd] at he
    exact he
  · rw [List.toByteArray_append]
    apply keep.append
    rw [List.size_toByteArray, len, checksum_prefix le]
    exact more.left
  · exact fun _ _ _ apart prev => prev.memoryWrite_of_disjoint fit (by rwa [size_wordBytes])

def InitAt (code : ByteArray) (o n : Nat) : Prop :=
  PushAt code o 1 n ∧ PushAt code (o+2) 2 0x920 ∧ PushAt code (o+5) 2 0xa80 ∧
  ByteAt code (o+8) 0x5e ∧ ByteAt code (o+9) 0x5f ∧ WriteAt code (o+10) 0x8c0 ∧
  ByteAt code (o+14) 0x5f ∧ WriteAt code (o+15) 0x900

set_option maxRecDepth 2048 in
theorem prepare_init {n : Nat} {xs : Bytes} (hf : .dencun ≤ fork) (h : InitAt code pc n)
    (len : xs.length = n) (pos : 0 < n) (hn : n ≤ 32) (source : Holds mem 0x920 xs.toByteArray)
    (space : 0xb00 ≤ mem.size) (ha : mem.size % 32 = 0)
    (hr : rest.length + 3 ≤ STACK_LIMIT) (hg : 31 ≤ gas) :
    Hoare fork (At code msg pc rest mem gas st ss rd)
      (fun e => ∃ b, At code msg (pc+19) rest b (gas-31) st ss rd e ∧
        Summing b xs 0 ∧ b.size = mem.size ∧
        ∀ a v, (a + v.size ≤ 0x8c0 ∨ 0x920 ≤ a) → (a + v.size ≤ 0xa80 ∨ 0xa80+n ≤ a) →
          Holds mem a v → Holds b a v) := by
  obtain ⟨p, q, r, ⟨j, j'⟩, ⟨z, z'⟩, i, ⟨y, y'⟩, s⟩ := h
  have hn' : n < 2 ^ 256 := by omega
  have ex := extendMemory_eq_zero mem.size [(w256 0x920, w256 n), (w256 0xa80, w256 n)] (by
    intro b hb
    rw [ceil32_of_mod ha]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl <;> right <;> apply ceil32_le ha <;>
      rw [toNat_w256 hn', toNat_w256 (by decide)] <;> omega)
  have read := source.2
  rw [List.size_toByteArray, len] at read
  have wc : wordCount n = 1 := by
    unfold wordCount ceil32 WORD_BYTES
    split <;> omega
  have hf' : .shapella ≤ fork := Nat.le_trans (by decide : Fork.shapella ≤ .dencun) hf
  simp only [STACK_LIMIT] at hr
  refine Triple.seq (p.run (by decide) (by omega) (by evm_room)) ?_
  refine Triple.seq (q.run (by decide) (by omega) (by evm_room)) ?_
  refine Triple.seq (r.run (by decide) (by omega) (by evm_room)) ?_
  refine Triple.seq (mcopy hf j j' (by rw [ex, toNat_w256 hn', wc]; dsimp only; omega)) ?_
  rw [ex, memoryExtend_zero, toNat_w256 hn', toNat_w256 (by decide),
    toNat_w256 (by decide), read, wc]
  dsimp only
  have size : xs.toByteArray.size = n := by rwa [List.size_toByteArray]
  have fit : 0xa80 + xs.toByteArray.size ≤ mem.size := by omega
  have sz := size_memoryWrite fit
  have fi : 0x8c0 + (wordBytes 0).size ≤ (memoryWrite mem 0xa80 xs.toByteArray).size := by
    rw [sz, size_wordBytes]; omega
  have sz' := (size_memoryWrite fi).trans sz
  have fs : 0x900 + (wordBytes 0).size ≤
      (memoryWrite (memoryWrite mem 0xa80 xs.toByteArray) 0x8c0 (wordBytes 0)).size := by
    rw [sz', size_wordBytes]; omega
  have sz'' := (size_memoryWrite fs).trans sz'
  refine Triple.seq (push0 hf' z z' (by omega) (by evm_room)) ?_
  refine Triple.seq (wr_spec i (by decide) (by omega) (by evm_room) (by omega)) ?_
  refine Triple.seq (push0 hf' y y' (by omega) (by evm_room)) ?_
  refine Triple.seq (wr_spec s (by decide) (by omega) (by evm_room) (by omega)) ?_
  refine Triple.of_imp fun e he => ?_
  refine ⟨_, ?_, ⟨(holds_memoryWrite fi).memoryWrite_of_disjoint fs (.inl (by decide)),
    holds_memoryWrite fs, ?_, by omega⟩, sz'', ?_⟩
  · simp only [Nat.sub_sub, Nat.reduceAdd, Nat.reduceMul] at he
    exact he
  · exact ((holds_memoryWrite fit).memoryWrite_of_disjoint fi (.inr (by decide)))
      |>.memoryWrite_of_disjoint fs (.inr (by decide))
  · intro a v apart rest keep
    exact ((keep.memoryWrite_of_disjoint fit (by rwa [size])).memoryWrite_of_disjoint fi
      (by rw [size_wordBytes]; omega)).memoryWrite_of_disjoint fs (by rw [size_wordBytes]; omega)

def encoded (p : Plan) (seed : Bytes) (u : Pos) (message sig : Bytes) :=
  if p.plusC then th p seed u 7 0 0 (message ++ sig.take 4) else message

theorem wots_none_of_bad_sum {p : Plan} {seed message sig : Bytes} {u : Pos}
    (c : p.plusC = true) (bad : digitSum (encoded p seed u message sig) (2*p.n) ≠ 375) :
    wots p seed u message sig = none := by
  simp only [digitSum, encoded, c, ↓reduceIte] at bad
  simp [wots, c, bad]

theorem prepare_reject_spec {seed message sig : Bytes} {u : Pos} {dst : Nat}
    (hf : .dencun ≤ fork) (ho : pc+19 < 2 ^ 256) (hd : dst < 2 ^ 256)
    (init : InitAt code pc 20) (loop : SumLoopAt code (pc+19) 40)
    (c : SumAt code (pc+80) dst) (r : RejectAt code dst)
    (source : Holds mem 0x920 (encoded (plan .leanSphincs) seed u message sig).toByteArray)
    (bad : digitSum (encoded (plan .leanSphincs) seed u message sig) 40 ≠ 375)
    (space : 0xb00 ≤ mem.size) (ha : mem.size % 32 = 0)
    (hr : rest.length + 3 ≤ STACK_LIMIT) (hg : 4592 ≤ gas) :
    wots (plan .leanSphincs) seed u message sig = none ∧
    Spec fork (At code msg pc rest mem gas st ss rd)
      (Halted false (wordBytes 0) (gas-4592) st ss) := by
  have len : (encoded (plan .leanSphincs) seed u message sig).length = 20 := by
    simp only [encoded, th, hashBytes, plan, ↓reduceIte, List.length_take,
      Vector.length_toList]
    rfl
  refine ⟨wots_none_of_bad_sum rfl bad, ?_⟩
  refine Spec.seq (prepare_init hf init len (by decide) (by decide) source space ha hr
    (by omega)) ?_
  rintro e ⟨b, hb, sb, sz, -⟩
  rw [show gas - 4592 = gas - 31 - 4561 by omega]
  exact checksum_reject_spec (gas := gas-31) hf ho hd loop c r sb len bad
    (by rwa [sz]) hr (by omega) e hb

theorem prepare_fips_spec {xs : Bytes} {n : Nat}
    (hf : .dencun ≤ fork) (ho : pc+19 < 2 ^ 256)
    (init : InitAt code pc n) (loop : SumLoopAt code (pc+19) (2*n))
    (cs : ChecksumAt code (pc+80) n) (source : Holds mem 0x920 xs.toByteArray)
    (len : xs.length = n) (pos : 0 < n) (hn : n ≤ 32)
    (space : 0xb00 ≤ mem.size) (ha : mem.size % 32 = 0)
    (hr : rest.length + 3 ≤ STACK_LIMIT) (hg : 55 + 226*n ≤ gas) :
    Hoare fork (At code msg pc rest mem gas st ss rd)
      (fun e => ∃ b, At code msg (pc+95) rest b (gas-(55+226*n)) st ss rd e ∧
        Holds b 0xa80 (xs ++ checksum n (digitSum xs (2*n))).toByteArray ∧
        b.size = mem.size ∧
        ∀ a v, (a + v.size ≤ 0x8c0 ∨ 0x920 ≤ a) → (a + v.size ≤ 0xa80 ∨ 0xa80+n+32 ≤ a) →
          Holds mem a v → Holds b a v) := by
  refine Triple.seq (prepare_init hf init len pos hn source space ha hr (by omega)) ?_
  rintro e ⟨b, hb, sb, sz, keep⟩
  obtain ⟨e', path, m, hm, sm, sz', keep'⟩ := sum_loop_spec (gas := gas-31)
    hf ho loop sb (by omega) (by omega) (by omega) hr (by omega) e hb
  obtain ⟨last, path', out, he, data, size, preserve⟩ :=
    checksum_spec (gas := gas-31-113*(2*n)) hf cs sm len hn (by omega) (by omega) e' hm
  rw [show gas - (55 + 226*n) = gas - 31 - 113*(2*n) - 24 by omega]
  refine ⟨last, path.trans path', out, he, data, size.trans (sz'.trans sz), ?_⟩
  intro a v registers digits holds
  exact preserve a v (Nat.zero_le _) (by omega) (keep' a v (Nat.zero_le _) (by omega)
    (keep a v registers (by omega) holds))

theorem prepare_continue_spec {xs : Bytes} {dst : Nat}
    (hf : .dencun ≤ fork) (ho : pc+19 < 2 ^ 256)
    (init : InitAt code pc 20) (loop : SumLoopAt code (pc+19) 40)
    (c : SumAt code (pc+80) dst) (source : Holds mem 0x920 xs.toByteArray)
    (len : xs.length = 20) (ok : digitSum xs 40 = 375)
    (space : 0xb00 ≤ mem.size) (ha : mem.size % 32 = 0)
    (hr : rest.length + 3 ≤ STACK_LIMIT) (hg : 4579 ≤ gas) :
    Hoare fork (At code msg pc rest mem gas st ss rd)
      (fun e => ∃ b, At code msg (pc+93) rest b (gas-4579) st ss rd e ∧
        Summing b xs 40 ∧ b.size = mem.size ∧
        ∀ a v, (a + v.size ≤ 0x8c0 ∨ 0x920 ≤ a) → (a + v.size ≤ 0xa80 ∨ 0xa80+20 ≤ a) →
          Holds mem a v → Holds b a v) := by
  refine Triple.seq (prepare_init hf init len (by decide) (by decide) source space ha hr
    (by omega)) ?_
  rintro e ⟨b, hb, sb, sz, keep⟩
  obtain ⟨last, path, out, he, data, size, preserve⟩ := checksum_continue_spec (gas := gas-31)
    hf ho loop c sb len ok hr (by omega) e hb
  rw [show gas - 4579 = gas - 31 - 4548 by omega]
  exact ⟨last, path, out, he, data, size.trans sz, fun a v registers digits holds =>
    preserve a v (Nat.zero_le _) (by omega) (keep a v registers digits holds)⟩

/-- The two checksum bytes supply the three digits after the 2*n message digits. -/
theorem checksum_digits (xs cs : Bytes) (len : cs.length = 2) :
    (List.range (2*xs.length+3)).map (baseDigit (xs ++ cs) 4) =
      (List.range (2*xs.length)).map (baseDigit xs 4) ++ (List.range 3).map (baseDigit cs 4) := by
  rw [List.range_add, List.map_append, List.map_map]
  congr 1
  · apply List.map_congr_left
    intro i hi
    have := List.mem_range.mp hi
    simp only [baseDigit, List.length_append, num, ← ByteOrder.ofBE_eq_foldl]
    rw [show 8 * (xs.length + cs.length) - (i+1)*4 =
      8 * cs.length + (8 * xs.length - (i+1)*4) by omega, Nat.shiftRight_add, shr_append]
  · apply List.map_congr_left
    intro i hi
    have := List.mem_range.mp hi
    simp only [Function.comp_apply, baseDigit, List.length_append, num, ← ByteOrder.ofBE_eq_foldl]
    have eq := field_eq xs cs [] (8*cs.length - (i+1)*4) 4 (by omega)
    simp only [List.append_nil, List.length_nil, Nat.mul_zero, Nat.zero_add] at eq
    rw [show 8*(xs.length+cs.length) - (2*xs.length+i+1)*4 =
      8*cs.length - (i+1)*4 by omega]
    exact eq

def wotsDigits (p : Plan) (xs : Bytes) : List Nat :=
  let ds := (List.range (2*p.n)).map (baseDigit xs 4)
  if p.plusC then ds else ds ++ (List.range 3).map (baseDigit (checksum p.n ds.sum) 4)

def digitBytes (p : Plan) (xs : Bytes) : Bytes :=
  if p.plusC then xs else xs ++ checksum p.n (digitSum xs (2*p.n))

theorem read_wots_digits {p : Plan} {xs : Bytes} (len : xs.length = p.n)
    (chains : p.chains = 2*p.n + (if p.plusC then 0 else 3)) :
    (List.range p.chains).map (baseDigit (digitBytes p xs) 4) = wotsDigits p xs := by
  rw [chains, digitBytes, wotsDigits]
  split
  · rfl
  · rw [← len]
    exact checksum_digits _ _ (word_length _ _)

def chainValue (p : Plan) (seed : Bytes) (u : Pos) (i start count : Nat) (v : Bytes) :=
  (List.range' start count).foldl (fun x j => th p seed u 0 i j x) v

theorem chain_step (p : Plan) (seed : Bytes) (u : Pos) (i start count : Nat) (v : Bytes) :
    chainValue p seed u i start (count+1) v =
      th p seed u 0 i (start+count) (chainValue p seed u i start count v) := by
  rw [chainValue, List.range'_1_concat, List.foldl_append]
  rfl

def chainEnd (p : Plan) (seed : Bytes) (u : Pos) (sig : Bytes) (pair : Nat × Nat) :=
  let off := (if p.plusC then 4 else 0) + pair.2 * p.n
  chainValue p seed u pair.2 pair.1 (15-pair.1) (slice sig off p.n)

theorem wots_of_good_sum {p : Plan} {seed message sig : Bytes} {u : Pos}
    (ok : p.plusC = true → digitSum (encoded p seed u message sig) (2*p.n) = 375) :
    wots p seed u message sig =
      some (th p seed u 1 0 0
        ((wotsDigits p (encoded p seed u message sig)).zipIdx.flatMap
          (chainEnd p seed u sig))) := by
  unfold chainEnd
  cases h : p.plusC with
  | false =>
    simp only [wots, wotsDigits, encoded, h, Bool.false_eq_true, Bool.false_and, ↓reduceIte]
    rfl
  | true =>
    have total := ok h
    simp only [digitSum, encoded, h, ↓reduceIte] at total
    simp only [wots, encoded, wotsDigits, h, total, bne_self_eq_false, Bool.and_false,
      Bool.false_eq_true, ↓reduceIte]
    rfl

def layerStep (p : Plan) (seed sig : Bytes) (s : Bytes × Nat × Nat) (hl : Nat × Nat) :
    Option (Bytes × Nat × Nat) := do
  let (value, i, off) := s
  let (height, l) := hl
  let u : Pos := ⟨l, i >>> height, i % (2 ^ height)⟩
  let leaf ← wots p seed u value (slice sig off (wotsBytes p))
  let root := climb p seed u 2 u.leaf height leaf (sig.drop (off + wotsBytes p))
  pure (root, u.tree, off + wotsBytes p + height * p.n)

theorem ht_result (p : Plan) (seed sig value : Bytes) (index : Nat) :
    hypertree p seed sig value index =
      (p.hs.zipIdx.foldlM (layerStep p seed sig) (value,index,0)).map Prod.fst := by
  unfold hypertree
  dsimp only
  change (do
    let (v,_,_) ← p.hs.zipIdx.foldlM (layerStep p seed sig) (value,index,0)
    pure v) = _
  cases p.hs.zipIdx.foldlM (layerStep p seed sig) (value,index,0) <;> rfl

theorem ht_reject {p : Plan} {seed sig value current : Bytes} {index tree off height l : Nat}
    {before after : List (Nat × Nat)}
    (layers : p.hs.zipIdx = before ++ (height,l) :: after)
    (run : before.foldlM (layerStep p seed sig) (value,index,0) = some (current,tree,off))
    (bad : wots p seed ⟨l, tree >>> height, tree % (2^height)⟩ current
      (slice sig off (wotsBytes p)) = none) :
    hypertree p seed sig value index = none := by
  rw [ht_result, layers, List.foldlM_append, run]
  have step : layerStep p seed sig (current,tree,off) (height,l) = none := by
    simp [layerStep, bad]
  simp [List.foldlM_cons, step]

theorem hash_length {p : Plan} (hn : p.n ≤ 32) (s : Bytes) :
    (hashBytes p s p.n).length = p.n := by
  unfold hashBytes
  split
  · rw [List.length_take, Vector.length_toList]
    exact Nat.min_eq_left hn
  · rw [length_toList_eq_size, EthLib.Cryptography.Hash.Keccak.shake256_size]

theorem climb_length {p : Plan} (hn : p.n ≤ 32) {v : Bytes} (hv : v.length = p.n)
    (seed : Bytes) (u : Pos) (ty idx h : Nat) (path : Bytes) :
    (climb p seed u ty idx h v path).length = p.n := by
  cases h with
  | zero => exact hv
  | succ h =>
    rw [climb_step]
    exact hash_length hn _

theorem fors_length {p : Plan} (hn : p.n ≤ 32) (seed : Bytes) (u : Pos) (md sig : Bytes) :
    (fors p seed u md sig).length = p.n := hash_length hn _

theorem wots_length {p : Plan} {seed message sig root : Bytes} {u : Pos}
    (hn : p.n ≤ 32) (ok : wots p seed u message sig = some root) : root.length = p.n := by
  have good : p.plusC = true → digitSum (encoded p seed u message sig) (2*p.n) = 375 := by
    intro hc
    by_cases h : digitSum (encoded p seed u message sig) (2*p.n) = 375
    · exact h
    · rw [wots_none_of_bad_sum hc h] at ok
      contradiction
  rw [wots_of_good_sum good, Option.some.injEq] at ok
  subst root
  exact hash_length hn _

theorem layer_length {p : Plan} {seed sig : Bytes} (hn : p.n ≤ 32)
    {s t : Bytes × Nat × Nat} {hl : Nat × Nat}
    (ok : layerStep p seed sig s hl = some t) : t.1.length = p.n := by
  rcases s with ⟨v,i,off⟩
  rcases hl with ⟨h,l⟩
  let u : Pos := ⟨l, i >>> h, i % (2^h)⟩
  cases hw : wots p seed u v (slice sig off (wotsBytes p)) with
  | none => simp [layerStep, show (⟨l, i >>> h, i % (2^h)⟩ : Pos) = u from rfl, hw] at ok
  | some x =>
    simp [layerStep, show (⟨l, i >>> h, i % (2^h)⟩ : Pos) = u from rfl, hw] at ok
    subst t
    exact climb_length hn (wots_length hn hw) _ _ _ _ _ _

theorem layers_length {p : Plan} {seed sig : Bytes} (hn : p.n ≤ 32)
    {layers : List (Nat × Nat)} {s t : Bytes × Nat × Nat} (hs : s.1.length = p.n)
    (ok : layers.foldlM (layerStep p seed sig) s = some t) : t.1.length = p.n := by
  induction layers generalizing s with
  | nil =>
    change some s = some t at ok
    exact (Option.some.inj ok) ▸ hs
  | cons h tail ih =>
    rw [List.foldlM_cons] at ok
    cases run : layerStep p seed sig s h with
    | none => simp [run] at ok
    | some mid =>
      rw [run] at ok
      exact ih (layer_length hn run) ok

theorem ht_length {p : Plan} {seed sig v root : Bytes} {index : Nat}
    (hn : p.n ≤ 32) (hv : v.length = p.n)
    (ok : hypertree p seed sig v index = some root) : root.length = p.n := by
  rw [ht_result] at ok
  cases run : p.hs.zipIdx.foldlM (layerStep p seed sig) (v,index,0) with
  | none => simp [run] at ok
  | some t =>
    rw [run] at ok
    change some t.1 = some root at ok
    rw [← Option.some.inj ok]
    exact layers_length hn hv run

end EvmShakeSlhDsa.SlhDsa.Proofs
