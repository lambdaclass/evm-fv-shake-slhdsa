import EvmShakeSlhDsa.SlhDsa.Proofs.Common

/-!
# Authentication paths and FORS

Digit extraction, tree indices and loop transitions for FIPS 205 Algorithms 11 and 17.
-/

namespace EvmShakeSlhDsa.SlhDsa.Proofs

open EthLib.Base EthLib.Execution EthLib.Execution.Evm EthLib.Execution.Evm.Logic
open EthLib.Cryptography.SlhDsa

variable {fork : Fork} {msg : Message fork} {st : State.TransactionState} {ss : Substate}
  {code mem rd : ByteArray} {pc gas : Nat} {rest : List U256}

/-- Removing whole bytes before a field and after it leaves the field unchanged. -/
theorem field_eq (xs ys zs : Bytes) (s w : Nat) (fit : s + w ≤ 8 * ys.length) :
    (ByteOrder.ofBE (xs ++ ys ++ zs) >>> (8 * zs.length + s)) % 2 ^ w =
      (ByteOrder.ofBE ys >>> s) % 2 ^ w := by
  rw [Nat.shiftRight_add, shr_append,
    NatCode.shiftRight_mod_two_pow _ _ _ _ fit, ByteOrder.ofBE_append, Nat.pow_mul,
    show 2 ^ 8 = 256 by decide, Nat.mul_comm, Nat.mul_add_mod,
    Nat.mod_eq_of_lt (ByteOrder.ofBE_lt _)]

theorem buffer_part {a : Nat} {xs : Bytes} (h : Holds mem a xs.toByteArray)
    {o q : Nat} (fit : o + q ≤ xs.length) :
    bufferRead mem (a+o) q = slice xs o q := by
  have eq : bufferRead mem (a+o) q = bufferRead ⟨xs.toArray⟩ o q := by
    rw [bufferRead_eq, bufferRead_eq]
    refine List.map_congr_left fun j hj => ?_
    have hj' := List.mem_range.mp hj
    rw [Nat.add_assoc, h.byteAtOrZero_eq (by rw [List.size_toByteArray]; omega)]
    rw [show xs.toByteArray = ⟨xs.toArray⟩ from toByteArray_eq_iff.mpr List.toList_toArray.symm]
  rw [eq, bufferRead_of_le fit]
  rfl

/-- A digit may cross a byte boundary but lies within the first q bytes of the load. -/
theorem digit_load {a i w o q : Nat} {xs : Bytes} (h : Holds mem a xs.toByteArray)
    (start : 8 * o ≤ i * w) (stop : (i+1) * w ≤ 8 * (o+q))
    (fit : o + q ≤ xs.length) (size : q ≤ 32) :
    (loadWord mem (a+o) 32).toNat >>> (256 - ((i+1)*w - 8*o)) % 2 ^ w =
      baseDigit xs w i := by
  let s := 8 * (o + q) - (i+1) * w
  have next : (i+1)*w = i*w + w := Nat.succ_mul i w
  have len : (slice xs o q).length = q := by
    simp only [slice, List.length_take, List.length_drop]; omega
  have ok : s + w ≤ 8 * (slice xs o q).length := by rw [len]; unfold s; omega
  have left := field_eq [] (slice xs o q) (bufferRead mem (a+o+q) (32-q)) s w ok
  have right := field_eq (xs.take o) (slice xs o q) ((xs.drop o).drop q) s w ok
  rw [List.nil_append, ← buffer_part h fit, ← bufferRead_add, Nat.add_sub_of_le size,
    bufferRead_length, show 8 * (32 - q) + s = 256 - ((i+1)*w - 8*o) by unfold s; omega] at left
  rw [show xs.take o ++ slice xs o q ++ (xs.drop o).drop q = xs by
        rw [slice, List.append_assoc, List.take_append_drop, List.take_append_drop],
    List.length_drop, List.length_drop,
    show 8 * (xs.length - o - q) + s = 8 * xs.length - (i+1)*w by unfold s; omega] at right
  rw [load_toNat, baseDigit, num, ← ByteOrder.ofBE_eq_foldl]
  rw [buffer_part h fit] at left
  exact left.trans right.symm

theorem fors_digit {i w : Nat} {md : Bytes} (h : Holds mem 0xa00 md.toByteArray)
    (hw : w ≤ 14) (fit : (i+1) * w ≤ 8 * md.length) :
    (loadWord mem (0xa00 + i*w/8) 32).toNat >>> (256 - w - i*w%8) % 2 ^ w =
      baseDigit md w i := by
  have next : (i+1)*w = i*w + w := Nat.succ_mul i w
  rw [show 256 - w - i*w%8 = 256 - ((i+1)*w - 8*(i*w/8)) by omega]
  exact digit_load (q := ((i+1)*w + 7)/8 - i*w/8) h
    (by omega) (by omega) (by omega) (by omega)

theorem wots_digit {a i : Nat} {xs : Bytes} (h : Holds mem a xs.toByteArray)
    (fit : i < 2 * xs.length) :
    (loadWord mem (a + i/2) 32).toNat >>> (252 - 4 * (i%2)) % 16 = baseDigit xs 4 i := by
  rw [show 252 - 4 * (i%2) = 256 - ((i+1)*4 - 8*(i/2)) by omega]
  exact digit_load (q := 1) h (by omega) (by omega) (by omega) (by omega)

theorem climb_step (p : Plan) (seed : Bytes) (u : Pos) (ty idx j : Nat) (v path : Bytes) :
    climb p seed u ty idx (j+1) v path =
      let here := climb p seed u ty idx j v path
      let sibling := slice path (j*p.n) p.n
      let pair := if (idx >>> j) % 2 = 0 then here ++ sibling else sibling ++ here
      th p seed u ty (j+1) ((idx >>> j) >>> 1) pair := by
  simp only [climb, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
    Nat.shiftRight_add]

theorem fors_index (p : Plan) (md : Bytes) (i : Nat) :
    (i <<< p.a) ||| baseDigit md p.a i = i * 2 ^ p.a + baseDigit md p.a i := by
  have fit : baseDigit md p.a i < 2^p.a := Nat.mod_lt _ (Nat.two_pow_pos _)
  rw [← Nat.shiftLeft_add_eq_or_of_lt fit, Nat.shiftLeft_eq]

def forsTree (p : Plan) (seed : Bytes) (u : Pos) (md sig : Bytes) (i : Nat) :=
  let ix := i * 2 ^ p.a + baseDigit md p.a i
  let chunk := sig.drop (i * (1+p.a) * p.n)
  let v := th p seed u 3 0 ix (chunk.take p.n)
  climb p seed u 3 ix p.a v (chunk.drop p.n)

theorem fors_roots (p : Plan) (seed : Bytes) (u : Pos) (md sig : Bytes) :
    fors p seed u md sig =
      th p seed u 4 0 0 ((List.range p.k).flatMap (forsTree p seed u md sig)) := rfl

theorem fors_root_step (p : Plan) (seed : Bytes) (u : Pos) (md sig : Bytes) (i : Nat) :
    (List.range (i+1)).flatMap (forsTree p seed u md sig) =
      (List.range i).flatMap (forsTree p seed u md sig) ++ forsTree p seed u md sig i := by
  rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]

theorem fors_cursor (p : Plan) :
    3*p.n + p.k*(1+p.a)*p.n = 2*p.n + htStart p := by
  rw [htStart, Nat.add_mul, Nat.one_mul]
  omega

def JoinAt (code : ByteArray) (o : Nat) : Prop :=
  ByteAt code o 0x5b ∧ ReadAt code (o+1) 0x880 ∧ PushAt code (o+5) 1 1 ∧
  ByteAt code (o+7) 0x1c ∧ WriteAt code (o+8) 0x880 ∧ IncAt code (o+12) 0x8a0 1

/-- Both child orders join here, after the sibling copy and before the address write. -/
theorem climb_join_spec {idx j : Nat} (hf : .dencun ≤ fork) (h : JoinAt code pc)
    (bound : idx < 2 ^ 256) (index : Holds mem 0x880 (wordBytes (w256 (idx >>> j))))
    (level : Holds mem 0x8a0 (wordBytes (w256 j)))
    (hr : rest.length + 2 ≤ STACK_LIMIT) (hg : 37 ≤ gas) :
    Hoare fork (At code msg pc rest mem gas st ss rd)
      (fun e => ∃ b, At code msg (pc+23) rest b (gas-37) st ss rd e ∧
        Holds b 0x880 (wordBytes (w256 (idx >>> (j+1)))) ∧
        Holds b 0x8a0 (wordBytes (w256 (j+1))) ∧ b.size = mem.size ∧ Frame 0 mem b 0x880 64) := by
  obtain ⟨⟨a, a'⟩, r, p, ⟨s, s'⟩, w, inc⟩ := h
  have fit := level.1
  rw [size_wordBytes] at fit
  have shr : bitwiseShr (w256 1) (w256 (idx >>> j)) = w256 (idx >>> (j+1)) := by
    have le (k : Nat) : idx >>> k < 2^256 := by
      rw [Nat.shiftRight_eq_div_pow]
      exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) bound
    apply BitVec.eq_of_toNat_eq
    rw [bitwiseShr, toNat_w256 (by decide), ite_eq_left (by decide),
      BitVec.toNat_ushiftRight, toNat_w256 (le j), toNat_w256 (le (j+1)), Nat.shiftRight_add]
  refine Triple.seq (jumpdest a a' (by omega)) ?_
  refine Triple.seq (read_reg r (by decide) index (by omega) (by omega)) ?_
  refine Triple.seq (p.run (by decide) (by omega) (by simp only [List.length_cons]; omega)) ?_
  refine Triple.seq (shr_rule (by evm_fork) s s' (by omega)) ?_
  rw [shr]
  refine Triple.seq (wr_spec w (by decide) (by omega) hr (by omega)) ?_
  let x := wordBytes (w256 (idx >>> (j+1)))
  have fx : 0x880 + x.size ≤ mem.size := by unfold x; rw [size_wordBytes]; omega
  have keep := level.memoryWrite_of_disjoint fx (.inr (by unfold x; rw [size_wordBytes]))
  have fy : 0x8a0 + (wordBytes (w256 (j+1))).size ≤ (memoryWrite mem 0x880 x).size := by
    rw [size_wordBytes, size_memoryWrite fx]; exact fit
  refine Triple.seq (inc_spec inc (by decide) keep hr (by omega)) ?_
  have sx : x.size = 32 := size_wordBytes _
  refine Triple.of_imp fun e he => ⟨_, ?_, (holds_memoryWrite fx).memoryWrite_of_disjoint fy
    (.inl (by omega)), holds_memoryWrite fy, (size_memoryWrite fy).trans (size_memoryWrite fx),
    ?_⟩
  · simp only [Nat.sub_sub, Nat.reduceAdd] at he
    exact he
  · intro a v _ apart prev
    exact (prev.memoryWrite_of_disjoint fx (by omega)).memoryWrite_of_disjoint fy
      (by rw [size_wordBytes]; omega)

def ClimbTestAt (code : ByteArray) (o up : Nat) : Prop :=
  ByteAt code o 0x5b ∧ ReadAt code (o+1) 0x940 ∧ ReadAt code (o+5) 0x8a0 ∧
  ByteAt code (o+9) 0x10 ∧ JumpIfAt code (o+10) up ∧ ByteAt code (o+14) 0x56 ∧
  isValidJumpDest (validJumpDestinations code) up = true

theorem climb_test_spec {up j height : Nat} {ret : U256} (h : ClimbTestAt code pc up)
    (valid : isValidJumpDest (validJumpDestinations code) ret.toNat = true)
    (hu : up < 2 ^ 256) (hj : j ≤ height) (hh : height < 2 ^ 256)
    (level : Holds mem 0x8a0 (wordBytes (w256 j)))
    (depth : Holds mem 0x940 (wordBytes (w256 height)))
    (hr : rest.length + 3 ≤ STACK_LIMIT) (hg : 37 ≤ gas) :
    Hoare fork (At code msg pc (ret :: rest) mem gas st ss rd)
      (if j < height then At code msg up (ret :: rest) mem (gas-29) st ss rd
       else At code msg ret.toNat rest mem (gas-37) st ss rd) := by
  obtain ⟨⟨a, a'⟩, r, s, ⟨l, l'⟩, test, ⟨j, j'⟩, dst⟩ := h
  simp only [STACK_LIMIT] at hr
  refine Triple.seq (jumpdest a a' (by omega)) ?_
  refine Triple.seq (read_reg r (by decide) depth (by evm_room) (by omega)) ?_
  refine Triple.seq (read_reg s (by decide) level (by evm_room) (by omega)) ?_
  refine Triple.seq (lt_rule l l' (by omega)) ?_
  refine Triple.seq (jump_if_spec test dst hu (by evm_room) (by omega)) ?_
  rw [lessThan, toNat_w256 (Nat.lt_of_le_of_lt hj hh), toNat_w256 hh]
  split
  · simp only [Nat.sub_sub, Nat.reduceAdd, BitVec.reduceEq, ↓reduceIte]
    exact Triple.of_imp fun _ x => x
  · simp only [Nat.sub_sub, Nat.reduceAdd, ↓reduceIte]
    refine Triple.seq (jump j j' (by omega) valid) ?_
    rw [Nat.sub_sub]
    exact Triple.of_imp fun _ x => x

end EvmShakeSlhDsa.SlhDsa.Proofs
