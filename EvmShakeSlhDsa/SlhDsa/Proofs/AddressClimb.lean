import EvmShakeSlhDsa.SlhDsa.Proofs.Verifier

namespace EvmShakeSlhDsa.SlhDsa.Proofs

open EthLib.Base EthLib.Execution EthLib.Execution.Evm EthLib.Execution.Evm.Logic
open EthLib.Cryptography.SlhDsa

variable {fork : Fork} {msg : Message fork} {st : State.TransactionState} {ss : Substate}
  {code mem rd : ByteArray} {pc gas : Nat} {rest : List U256}

abbrev Reg (m : ByteArray) (a x : Nat) := Holds m a (wordBytes (w256 x))

def PosRegs (m : ByteArray) (u : Pos) : Prop :=
  Reg m 0x820 u.layer ∧ Reg m 0x840 u.tree ∧ Reg m 0x860 u.leaf

def SmallPos (u : Pos) : Prop := u.layer < 256 ∧ u.tree < 2^64 ∧ u.leaf < 2^32

def ShiftAt (c : ByteArray) (o n : Nat) : Prop :=
  PushAt c o 1 n ∧ ByteAt c (o+2) 0x1b

theorem shift_spec {x n : Nat} (hf : .dencun ≤ fork) (h : ShiftAt code pc n)
    (hx : x < 2^256) (hn : n < 256) (hr : rest.length + 2 ≤ STACK_LIMIT) (hg : 6 ≤ gas) :
    Hoare fork (At code msg pc (w256 x :: rest) mem gas st ss rd)
      (At code msg (pc+3) (w256 (x <<< n) :: rest) mem (gas-6) st ss rd) := by
  obtain ⟨p, ⟨s, t⟩⟩ := h
  refine Triple.seq (p.run (by decide) (by omega) (by simp only [List.length_cons]; omega)) ?_
  refine Triple.seq (shl_rule (by evm_fork) s t (by omega)) ?_
  rw [Nat.sub_sub]
  refine reshape (congrArg (· :: rest) ?_) rfl rfl
  apply BitVec.eq_of_toNat_eq
  rw [bitwiseShl, toNat_w256 (by omega), ite_eq_left hn, BitVec.toNat_shiftLeft, toNat_w256 hx]
  rfl

theorem merge_spec {x y : Nat} (h : ByteAt code pc 0x17) (hg : 3 ≤ gas) :
    Hoare fork (At code msg pc (w256 y :: w256 x :: rest) mem gas st ss rd)
      (At code msg (pc+1) (w256 (x ||| y) :: rest) mem (gas-3) st ss rd) := by
  refine Triple.seq (or_rule h.choose h.choose_spec hg) ?_
  rw [bitwiseOr, BitVec.or_comm, w256, w256, w256, BitVec.ofNat_or]
  exact Triple.of_imp fun _ x => x

def opSize (r : Nat) := if r = 0 then 1 else 4
def opGas (r : Nat) := if r = 0 then 2 else 6

def OperandAt (c : ByteArray) (o r : Nat) : Prop :=
  if r = 0 then ByteAt c o 0x5f else ReadAt c o r

def Operand (m : ByteArray) (r v : Nat) : Prop :=
  if r = 0 then v = 0 else r < 2^256 ∧ Reg m r v

theorem operand_spec {r v : Nat} (hf : .dencun ≤ fork) (h : OperandAt code pc r)
    (hv : Operand mem r v) (hr : rest.length < STACK_LIMIT) (hg : opGas r ≤ gas) :
    Hoare fork (At code msg pc rest mem gas st ss rd)
      (At code msg (pc+opSize r) (w256 v :: rest) mem (gas-opGas r) st ss rd) := by
  by_cases z : r = 0 <;>
    simp only [opSize, opGas, Operand, OperandAt, z, ↓reduceIte] at *
  · subst v
    exact push0 (by evm_fork) h.choose h.choose_spec hg hr
  · exact read_reg h hv.1 hv.2 hr hg

def tagSize (t : Nat) := if t = 0 then 1 else 14
def tagGas (t : Nat) := if t = 0 then 2 else 3

def TagAt (c : ByteArray) (o t : Nat) : Prop :=
  if t = 0 then ByteAt c o 0x5f else PushAt c o 13 (t <<< 96)

theorem tag_spec {t : Nat} (hf : .dencun ≤ fork) (h : TagAt code pc t)
    (hr : rest.length < STACK_LIMIT) (hg : tagGas t ≤ gas) :
    Hoare fork (At code msg pc rest mem gas st ss rd)
      (At code msg (pc+tagSize t) (w256 (t <<< 96) :: rest) mem (gas-tagGas t) st ss rd) := by
  by_cases z : t = 0 <;> simp only [tagSize, tagGas, TagAt, z, ↓reduceIte] at *
  · exact push0 (by evm_fork) h.choose h.choose_spec hg hr
  · exact h.run (by decide) hg hr

def keySize (t : Nat) := if t = 2 then 0 else 8
def keyGas (t : Nat) := if t = 2 then 0 else 15

def KeyAt (c : ByteArray) (o t : Nat) : Prop :=
  if t = 2 then True
  else ReadAt c o 0x860 ∧ ShiftAt c (o+4) 64 ∧ ByteAt c (o+7) 0x17

theorem key_spec {t x l : Nat} (hf : .dencun ≤ fork) (h : KeyAt code pc t)
    (hl : l < 2^32) (reg : Reg mem 0x860 l)
    (hr : rest.length + 3 ≤ STACK_LIMIT) (hg : keyGas t ≤ gas) :
    Hoare fork (At code msg pc (w256 x :: rest) mem gas st ss rd)
      (At code msg (pc+keySize t) (w256 (x ||| ((if t = 2 then 0 else l) <<< 64)) :: rest)
        mem (gas-keyGas t) st ss rd) := by
  by_cases z : t = 2 <;> simp only [keySize, keyGas, KeyAt, z, ↓reduceIte] at *
  · simp only [Nat.zero_shiftLeft, Nat.or_zero, Nat.add_zero, Nat.sub_zero]
    exact Triple.of_imp fun _ x => x
  · simp only [STACK_LIMIT] at hr
    refine Triple.seq (read_reg h.1 (by decide) reg (by evm_room) (by omega)) ?_
    refine Triple.seq (shift_spec hf h.2.1 (by omega) (by decide) (by evm_room) (by omega)) ?_
    refine Triple.seq (merge_spec h.2.2 (by omega)) ?_
    simp only [Nat.sub_sub]
    exact Triple.of_imp fun _ x => x

def addrSize (t r s : Nat) := 15 + tagSize t + 1 + keySize t + opSize r + 4 + opSize s + 12

def addrGas (t r s : Nat) := 27 + tagGas t + 3 + keyGas t + opGas r + 9 + opGas s + 23

def AddressAt (c : ByteArray) (o : Nat) (p : Plan) (t r s : Nat) : Prop :=
  let a := o+15+tagSize t+1
  let b := a+keySize t
  let d := b+opSize r
  let e := d+4+opSize s
  ReadAt c o 0x820 ∧ ShiftAt c (o+4) (if p.plusC then 168 else 224) ∧
  ReadAt c (o+7) 0x840 ∧ ShiftAt c (o+11) (if p.plusC then 104 else 128) ∧
  ByteAt c (o+14) 0x17 ∧ TagAt c (o+15) t ∧ ByteAt c (o+15+tagSize t) 0x17 ∧
  KeyAt c a t ∧ OperandAt c b r ∧ ShiftAt c d 32 ∧ ByteAt c (d+3) 0x17 ∧
  OperandAt c (d+4) s ∧ ByteAt c e 0x17 ∧ WriteAt c (e+1) (0x1a00-32) ∧
  CdAt c (e+5) (0x1a00-p.aw-p.n) 0 p.n

theorem wordCount_small {n : Nat} (hn : 0 < n) (le : n ≤ 32) : wordCount n = 1 := by
  unfold wordCount ceil32 WORD_BYTES
  split <;> omega

set_option maxHeartbeats 1000000 in
theorem address_spec {p : Plan} {u : Pos} {t r s y z : Nat} {seed : Bytes}
    (hf : .dencun ≤ fork) (h : AddressAt code pc p t r s)
    (pos : SmallPos u) (ht : t < 256) (hy : y < 2^32) (hz : z < 2^32)
    (regs : PosRegs mem u) (yr : Operand mem r y) (zr : Operand mem s z)
    (hn : 10 ≤ p.n) (le : p.n ≤ 32) (len : seed.length = p.n)
    (key : Holds msg.data 0 seed.toByteArray) (space : 0x1a00 ≤ mem.size)
    (hr : rest.length + 3 ≤ STACK_LIMIT) (hg : addrGas t r s + 1 ≤ gas) :
    Hoare fork (At code msg pc rest mem gas st ss rd)
      (fun e => ∃ b, At code msg (pc+addrSize t r s) rest b (gas-addrGas t r s) st ss rd e ∧
        b.size = mem.size ∧ Holds b (0x1a00-p.aw-p.n) seed.toByteArray ∧
        Holds b (0x1a00-p.aw) (addr p u t y z).toByteArray ∧
        Frame 0 mem b (0x1a00-p.aw-p.n) (p.n+p.aw)) := by
  obtain ⟨l, a, tr, b, c, d, f, k, v, w, i, j, m, wr, cd⟩ := h
  obtain ⟨hl, htr, hk⟩ := pos
  obtain ⟨rl, rt, rk⟩ := regs
  have aw : 22 ≤ p.aw ∧ p.aw ≤ 32 := by unfold Plan.aw; split <;> decide
  -- In both encodings the seed starts at or before the 32-byte store.
  have low : 0x1a00-p.aw-p.n ≤ 0x1a00-32 := by omega
  unfold addrGas at hg
  simp only [STACK_LIMIT] at hr
  refine Triple.seq (read_reg l (by decide) rl (by evm_room) (by omega)) ?_
  refine Triple.seq (shift_spec hf a (by omega) (by split <;> decide) (by evm_room)
    (by omega)) ?_
  refine Triple.seq (read_reg tr (by decide) rt (by evm_room) (by omega)) ?_
  refine Triple.seq (shift_spec hf b (by omega) (by split <;> decide) (by evm_room)
    (by omega)) ?_
  refine Triple.seq (merge_spec c (by omega)) ?_
  refine Triple.seq (tag_spec hf d (by evm_room) (by omega)) ?_
  refine Triple.seq (merge_spec f (by omega)) ?_
  refine Triple.seq (key_spec hf k hk rk (by evm_room) (by omega)) ?_
  refine Triple.seq (operand_spec hf v yr (by evm_room) (by omega)) ?_
  refine Triple.seq (shift_spec hf w (by omega) (by decide) (by evm_room) (by omega)) ?_
  refine Triple.seq (merge_spec i (by omega)) ?_
  refine Triple.seq (operand_spec hf j zr (by evm_room) (by omega)) ?_
  refine Triple.seq (merge_spec m (by omega)) ?_
  refine Triple.seq (wr_spec wr (by decide) space (by evm_room) (by omega)) ?_
  let value := wordBytes (w256 (packedAddr p u t y z))
  let tmp := memoryWrite mem (0x1a00-32) value
  have fv : 0x1a00-32+value.size ≤ mem.size := by unfold value; rwa [size_wordBytes]
  have sz : tmp.size = mem.size := size_memoryWrite fv
  have hs := address_suffix hl htr ht hk hy hz (holds_memoryWrite fv)
  let base := 0x1a00-p.aw-p.n
  have fb : base + seed.toByteArray.size ≤ tmp.size := by
    rw [List.size_toByteArray, len, sz]; unfold base; omega
  have off : base < 2^256 := by unfold base; omega
  have ex := extendMemory_of_le (start := w256 base) (length := w256 p.n)
    (size := tmp.size) (by rw [toNat_w256 off, toNat_w256 (by omega), sz]; unfold base; omega)
  have fee : copyFee tmp base p.n = 6 := by
    rw [copyFee, ex, wordCount_small (by omega) le]; rfl
  have eq : copied tmp msg.data base 0 p.n = memoryWrite tmp base seed.toByteArray := by
    have read := buffer_of_holds key
    rw [len] at read
    rw [copied, ex]
    dsimp only
    rw [memoryExtend_zero, read, show seed.toByteArray = ⟨seed.toArray⟩ from
      toByteArray_eq_iff.mpr List.toList_toArray.symm]
  refine Triple.seq (cd_spec (mem := tmp) hf cd off (by decide) (by omega) (by evm_room)
    (by rw [fee]; omega)) ?_
  rw [eq, fee]
  refine Triple.of_imp fun e he => ⟨_, ?_, (size_memoryWrite fb).trans sz,
    holds_memoryWrite fb, hs.memoryWrite_of_disjoint fb (.inr ?_), ?_⟩
  · simp only [addrSize, addrGas, ↓reduceIte, Nat.sub_sub, Nat.add_assoc, Nat.reduceAdd] at he ⊢
    exact he
  · rw [List.size_toByteArray, len]; unfold base; omega
  · intro a x _ apart prev
    exact (prev.memoryWrite_of_disjoint fv (by unfold value; rw [size_wordBytes]; omega)
      ).memoryWrite_of_disjoint fb (by rw [List.size_toByteArray, len]; unfold base; omega)

abbrev Dest (c : ByteArray) (o : Nat) :=
  isValidJumpDest (validJumpDestinations c) o = true

def GoAt (c : ByteArray) (o dst : Nat) : Prop :=
  PushAt c o 2 dst ∧ ByteAt c (o+3) 0x56 ∧ Dest c dst ∧ dst < 2^256

theorem go_spec {dst : Nat} (h : GoAt code pc dst) (hr : rest.length < STACK_LIMIT)
    (hg : 11 ≤ gas) :
    Hoare fork (At code msg pc rest mem gas st ss rd)
      (At code msg dst rest mem (gas-11) st ss rd) := by
  obtain ⟨p, ⟨j, b⟩, d, hd⟩ := h
  refine Triple.seq (p.run (by decide) (by omega) hr) ?_
  refine Triple.seq (jump j b (by omega) (by rw [toNat_w256 hd]; exact d)) ?_
  rw [toNat_w256 hd, Nat.sub_sub]
  exact Triple.of_imp fun _ x => x

def HashBody (c : ByteArray) (p : Plan) (o entry : Nat) : Prop :=
  (p = plan .leanSphincs ∧ KeccakBodyAt c o) ∨
    (p.plusC = false ∧ ShakeBodyAt c o entry p ∧ entry < 2^256 ∧ o+22 < 2^256)

def HashCall (c : ByteArray) (o n body ret : Nat) : Prop :=
  let k : Fin 33 := if n < 256 then 1 else 2
  PushAt c o 2 ret ∧ PushAt c (o+3) k n ∧ GoAt c (o+4+k.val) body ∧
  ret = o+8+k.val ∧ Dest c ret ∧ ret < 2^256

def thGas (p : Plan) (cost : Nat → Nat → Nat) (len : Nat) :=
  let n := p.n + p.aw + len
  17 + if p.plusC then 24 + keccak256Cost (w256 n) else 48 + cost n p.n

variable {p : Plan} {cost : Nat → Nat → Nat} {body entry ret : Nat}

theorem th_call_spec {xs : Bytes} {len : Nat}
    (hf : .dencun ≤ fork) (hc : HashCall code pc len body ret)
    (hb : HashBody code p body entry)
    (subr : p.plusC = false → ShakeSubroutine code entry cost msg st ss rd)
    (hn : p.n ≤ 32) (hd : msg.data.size < 2^256)
    (data : Holds mem (0x1a00-p.aw-p.n) xs.toByteArray)
    (size : xs.length = p.n+p.aw+len) (bound : 0x1a00-p.aw-p.n+xs.length < 2^256)
    (ha : mem.size % 32 = 0) (hr : rest.length + 22 ≤ STACK_LIMIT)
    (hg : thGas p cost len ≤ gas) :
    Hoare fork (At code msg pc rest mem gas st ss rd)
      (fun e => ∃ b, At code msg ret rest b (gas-thGas p cost len) st ss rd e ∧
        b.size = mem.size ∧ Holds b 0x920 (hashBytes p xs p.n).toByteArray ∧
        Frame 1920 mem b 0x920 32) := by
  obtain ⟨r, l, g, -, valid, fit⟩ := hc
  have enough : 17 ≤ gas := by dsimp only [thGas] at hg; omega
  simp only [STACK_LIMIT] at hr
  refine Triple.seq (r.run (by decide) (by omega) (by evm_room)) ?_
  refine Triple.seq (l.run (by split <;> decide) (by omega) (by evm_room)) ?_
  simp only [← Nat.add_assoc]
  refine Triple.seq (go_spec g (by evm_room) (by omega)) ?_
  have dest : Dest code (w256 ret).toNat := by rw [toNat_w256 fit]; exact valid
  simp only [Nat.sub_sub, Nat.reduceAdd]
  dsimp only [thGas] at hg ⊢
  rw [← size] at hg ⊢
  rw [← Nat.sub_sub]
  rcases hb with ⟨rfl, h⟩ | ⟨hp, h, he, ho⟩
  · have hs : xs.length = 42 + len := size
    change 17 + (24 + keccak256Cost (w256 xs.length)) ≤ gas at hg
    refine Triple.seq (thBody_keccak_spec h dest data hs (by omega) (by evm_room)
      (by omega)) ?_
    rw [toNat_w256 fit]
    exact Triple.of_imp fun _ x => x
  · simp only [hp, Bool.false_eq_true, ↓reduceIte] at hg ⊢
    refine Triple.seq (thBody_shake_spec hf hp h (subr hp) dest he ho hn hd data size bound
      ha (by evm_room) (by omega)) ?_
    rw [toNat_w256 fit]
    refine Triple.of_imp fun _ ⟨b, atb, sz, out, keep⟩ =>
      ⟨b, atb, sz, out, fun a v lo sep => keep a v lo (by omega)⟩

theorem hash_input {u : Pos} {seed xs : Bytes} {t y z : Nat}
    (hn : p.n ≤ 32) (hlen : seed.length = p.n)
    (key : Holds mem (0x1a00-p.aw-p.n) seed.toByteArray)
    (address : Holds mem (0x1a00-p.aw) (addr p u t y z).toByteArray)
    (payload : Holds mem 0x1a00 xs.toByteArray) :
    Holds mem (0x1a00-p.aw-p.n) (seed ++ addr p u t y z ++ xs).toByteArray := by
  have aw : p.aw ≤ 32 := by unfold Plan.aw; split <;> decide
  rw [List.append_assoc, List.toByteArray_append, List.toByteArray_append]
  apply key.append
  rw [List.size_toByteArray, hlen, show 0x1a00-p.aw-p.n+p.n = 0x1a00-p.aw by omega]
  apply address.append
  rw [List.size_toByteArray, address_length, show 0x1a00-p.aw+p.aw = 0x1a00 by omega]
  exact payload

def MoveAt (c : ByteArray) (o dst src n : Nat) : Prop :=
  PushAt c o 1 n ∧ PushAt c (o+2) 2 src ∧ PushAt c (o+5) 2 dst ∧ ByteAt c (o+8) 0x5e

theorem move_spec {src dst n : Nat} {xs : Bytes}
    (hf : .dencun ≤ fork) (h : MoveAt code pc dst src n)
    (hs : src < 2^256) (hd : dst < 2^256) (hn : 0 < n) (le : n ≤ 32)
    (data : Holds mem src xs.toByteArray) (len : xs.length = n)
    (space : dst+n ≤ mem.size) (ha : mem.size % 32 = 0)
    (hr : rest.length+3 ≤ STACK_LIMIT) (hg : 15 ≤ gas) :
    Hoare fork (At code msg pc rest mem gas st ss rd)
      (At code msg (pc+9) rest (memoryWrite mem dst xs.toByteArray) (gas-15) st ss rd) := by
  obtain ⟨p, q, r, ⟨j, j'⟩⟩ := h
  have hn' : n < 2^256 := by omega
  have fit := data.1
  have read := data.2
  rw [List.size_toByteArray, len] at fit read
  have ex := extendMemory_eq_zero mem.size [(w256 src, w256 n), (w256 dst, w256 n)] (by
    intro b hb
    rw [ceil32_of_mod ha]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl <;> right <;> apply ceil32_le ha
    · rw [toNat_w256 hn', toNat_w256 hs]; exact fit
    · rw [toNat_w256 hn', toNat_w256 hd]; exact space)
  have wc := wordCount_small hn le
  simp only [STACK_LIMIT] at hr
  refine Triple.seq (p.run (by decide) (by omega) (by evm_room)) ?_
  refine Triple.seq (q.run (by decide) (by omega) (by evm_room)) ?_
  refine Triple.seq (r.run (by decide) (by omega) (by evm_room)) ?_
  refine Triple.seq (mcopy hf j j' (by rw [ex, toNat_w256 hn', wc]; dsimp only; omega)) ?_
  rw [ex, memoryExtend_zero, toNat_w256 hn', toNat_w256 hd, toNat_w256 hs, read, wc]
  simp only [Nat.sub_sub]
  exact Triple.of_imp fun _ x => x

def BeforePayload (m b : ByteArray) : Prop :=
  ∀ a x, 0x820 ≤ a → a+x.size ≤ 0x1a00 → Holds m a x → Holds b a x

def CopiedPair (m b : ByteArray) (off n : Nat) (xs : Bytes) : Prop :=
  b.size = m.size ∧ Reg b 0x800 (off+n) ∧ Holds b 0x1a00 xs.toByteArray ∧ BeforePayload m b

def SiblingAt (c : ByteArray) (o n : Nat) (odd : Bool) : Prop :=
  if odd then TakeAt c o 0x1a00 n ∧ MoveAt c (o+21) (0x1a00+n) 0x920 n
  else MoveAt c o 0x1a00 0x920 n ∧ TakeAt c (o+9) (0x1a00+n) n

set_option maxRecDepth 3000 in
theorem sibling_spec {off n : Nat} {xs ys : Bytes} {odd : Bool}
    (hf : .dencun ≤ fork) (h : SiblingAt code pc n odd)
    (hn : 0 < n) (le : n ≤ 32) (ho : off+n < 2^256)
    (node : Holds mem 0x920 xs.toByteArray) (cur : Reg mem 0x800 off)
    (sib : Holds msg.data off ys.toByteArray) (lx : xs.length = n) (ly : ys.length = n)
    (space : 0x1a00+2*n ≤ mem.size) (ha : mem.size % 32 = 0)
    (hr : rest.length+3 ≤ STACK_LIMIT) (hg : 51 ≤ gas) :
    Hoare fork (At code msg pc rest mem gas st ss rd)
      (fun e => ∃ b, At code msg (pc+30) rest b (gas-51) st ss rd e ∧
        CopiedPair mem b off n (if odd then ys ++ xs else xs ++ ys)) := by
  have wc := wordCount_small hn le
  have sx : xs.toByteArray.size = n := by rwa [List.size_toByteArray]
  have sy : ys.toByteArray.size = n := by rwa [List.size_toByteArray]
  let w := wordBytes (w256 (off+n))
  have sw : w.size = 32 := size_wordBytes _
  have sw' := size_wordBytes (w256 (off+n))
  cases odd <;> simp only [SiblingAt, Bool.false_eq_true, ↓reduceIte] at h ⊢
  · have f : 0x1a00+xs.toByteArray.size ≤ mem.size := by omega
    let m := memoryWrite mem 0x1a00 xs.toByteArray
    have sz : m.size = mem.size := size_memoryWrite f
    have f' : 0x1a00+n+ys.toByteArray.size ≤ m.size := by omega
    have sz' := (size_memoryWrite f').trans sz
    have fw : 0x800+w.size ≤ (memoryWrite m (0x1a00+n) ys.toByteArray).size := by omega
    refine Triple.seq (move_spec hf h.1 (by decide) (by decide) hn le node lx
      (by omega) ha hr (by omega)) ?_
    have cur' := cur.memoryWrite_of_disjoint f (.inl (by rw [size_wordBytes]; decide))
    refine Triple.seq (takeSig_spec (mem := m) h.2 (by omega) ho (by omega) (by omega)
      cur' sib ly hr (by omega)) ?_
    rw [wc, Nat.sub_sub]
    refine Triple.of_imp fun _ he => ⟨_, he, (size_memoryWrite fw).trans sz',
      holds_memoryWrite fw, ?_, ?_⟩
    · rw [List.toByteArray_append]
      apply Holds.memoryWrite_of_disjoint _ fw (.inr (by rw [size_wordBytes]; omega))
      apply ((holds_memoryWrite f).memoryWrite_of_disjoint f' (.inl (by omega))).append
      rw [sx]
      exact holds_memoryWrite f'
    · intro a x lo hi prev
      exact ((prev.memoryWrite_of_disjoint f (.inl hi)).memoryWrite_of_disjoint f'
        (.inl (by omega))).memoryWrite_of_disjoint fw (.inr (by rw [size_wordBytes]; omega))
  · have f : 0x1a00+ys.toByteArray.size ≤ mem.size := by omega
    let m := memoryWrite mem 0x1a00 ys.toByteArray
    have sz : m.size = mem.size := size_memoryWrite f
    have fw : 0x800+w.size ≤ m.size := by omega
    let m' := memoryWrite m 0x800 w
    have sz' : m'.size = mem.size := (size_memoryWrite fw).trans sz
    have f' : 0x1a00+n+xs.toByteArray.size ≤ m'.size := by omega
    have keep : BeforePayload mem m' := fun a x lo hi prev =>
      (prev.memoryWrite_of_disjoint f (.inl hi)).memoryWrite_of_disjoint fw
        (.inr (by rw [size_wordBytes]; omega))
    have node' := keep _ _ (by decide) (by omega) node
    refine Triple.seq (takeSig_spec h.1 (by decide) ho (by decide) (by omega) cur sib ly hr
      (by omega)) ?_
    refine Triple.seq (move_spec (mem := m') hf h.2 (by decide) (by omega) hn le node' lx
      (by omega) ((congrArg (· % 32) sz').trans ha) hr (by omega)) ?_
    rw [wc, Nat.sub_sub]
    refine Triple.of_imp fun _ he => ⟨_, he, (size_memoryWrite f').trans sz',
      (holds_memoryWrite fw).memoryWrite_of_disjoint f' (.inl (by omega)), ?_, ?_⟩
    · rw [List.toByteArray_append]
      apply (((holds_memoryWrite f).memoryWrite_of_disjoint fw
        (.inr (by rw [size_wordBytes]; omega))).memoryWrite_of_disjoint f' (.inl (by omega))).append
      rw [sy]
      exact holds_memoryWrite f'
    · intro a x lo hi prev
      exact (keep a x lo hi prev).memoryWrite_of_disjoint f' (.inl (by omega))

def OrderAt (c : ByteArray) (o n : Nat) : Prop :=
  ByteAt c o 0x5b ∧ ReadAt c (o+1) 0x880 ∧ PushAt c (o+5) 1 1 ∧
  ByteAt c (o+7) 0x16 ∧ JumpIfAt c (o+8) (o+46) ∧ Dest c (o+46) ∧
  SiblingAt c (o+12) n false ∧ GoAt c (o+42) (o+77) ∧
  ByteAt c (o+46) 0x5b ∧ SiblingAt c (o+47) n true

def ordered (i : Nat) (x y : Bytes) := if i%2 = 0 then x ++ y else y ++ x

theorem order_spec {off n idx : Nat} {xs ys : Bytes}
    (hf : .dencun ≤ fork) (h : OrderAt code pc n)
    (hn : 0 < n) (le : n ≤ 32) (ho : off+n < 2^256) (hi : idx < 2^256)
    (ix : Reg mem 0x880 idx) (node : Holds mem 0x920 xs.toByteArray) (cur : Reg mem 0x800 off)
    (sib : Holds msg.data off ys.toByteArray) (lx : xs.length = n) (ly : ys.length = n)
    (space : 0x1a00+2*n ≤ mem.size) (ha : mem.size % 32 = 0)
    (hr : rest.length+3 ≤ STACK_LIMIT) (hg : 88 ≤ gas) :
    Hoare fork (At code msg pc rest mem gas st ss rd)
      (fun e => ∃ b g, At code msg (pc+77) rest b g st ss rd e ∧
        g ≤ gas ∧ gas ≤ g+88 ∧ CopiedPair mem b off n (ordered idx xs ys)) := by
  obtain ⟨⟨a, a'⟩, r, p, ⟨d, d'⟩, br, dst, even, go, ⟨l, l'⟩, odd⟩ := h
  have fit : pc+46 < 2^256 := by have := go.2.2.2; omega
  have low : (bitwiseAnd (w256 1) (w256 idx)).toNat = idx%2 := by
    have := mask_word (w256 idx) (w := 1) (by decide)
    rwa [toNat_w256 hi] at this
  have zero : bitwiseAnd (w256 1) (w256 idx) = 0 ↔ idx%2 = 0 := by
    rw [← low]
    exact ⟨fun h => by rw [h]; rfl, fun h => BitVec.eq_of_toNat_eq h⟩
  simp only [STACK_LIMIT] at hr
  refine Triple.seq (jumpdest a a' (by omega)) ?_
  refine Triple.seq (read_reg r (by decide) ix (by evm_room) (by omega)) ?_
  refine Triple.seq (p.run (by decide) (by omega) (by evm_room)) ?_
  refine Triple.seq (and_rule d d' (by omega)) ?_
  refine Triple.seq (jump_if_spec br dst fit (by evm_room) (by omega)) ?_
  simp only [zero, ordered, Nat.sub_sub, Nat.reduceAdd]
  split
  · refine Triple.seq (sibling_spec hf even hn le ho node cur sib lx ly space ha hr (by omega)) ?_
    rintro e ⟨b, he, out⟩
    obtain ⟨e', path, he'⟩ := go_spec (gas := gas-26-51) go
      (by evm_room) (by omega) e he
    exact ⟨e', path, b, _, he', by omega, by omega, out⟩
  · refine Triple.seq (jumpdest l l' (by omega)) ?_
    refine Triple.seq (sibling_spec hf odd hn le ho node cur sib lx ly space ha hr (by omega)) ?_
    exact Triple.of_imp fun _ ⟨b, he, out⟩ => ⟨b, _, he, by omega, by omega, out⟩

theorem holds_slice {a i n : Nat} {xs : Bytes} (h : Holds mem a xs.toByteArray)
    (hi : i ≤ xs.length) : Holds mem (a+i) (slice xs i n).toByteArray := by
  have split : Holds mem a ((xs.take i).toByteArray ++ (xs.drop i).toByteArray) := by
    rwa [← List.toByteArray_append, List.take_append_drop]
  have right := split.right
  rw [List.size_toByteArray, List.length_take, Nat.min_eq_left hi] at right
  exact holds_take right n

def ClimbAt (c : ByteArray) (o : Nat) (p : Plan) (t body back : Nat) : Prop :=
  ByteAt c o 0x5b ∧ ByteAt c (o+1) 0x5f ∧ WriteAt c (o+2) 0x8a0 ∧
  OrderAt c (o+6) p.n ∧ JoinAt c (o+83) ∧ AddressAt c (o+106) p t 0x8a0 0x880 ∧
  HashCall c (o+106+addrSize t 0x8a0 0x880) (2*p.n) body back ∧
  ClimbTestAt c back (o+6) ∧ o+6 < 2^256

def climbGas (p : Plan) (cost : Nat → Nat → Nat) (t : Nat) :=
  88 + 37 + addrGas t 0x8a0 0x880 + thGas p cost (2*p.n) + 37

/-- Preserve caller registers, the depth, the digest and both arrays of intermediate roots. -/
def ClimbFrame (m b : ByteArray) : Prop :=
  ∀ a x, 0x820 ≤ a → a+x.size ≤ 0x19c0 → (a+x.size ≤ 0x880 ∨ 0x8c0 ≤ a) →
    (a+x.size ≤ 0x920 ∨ 0x940 ≤ a) → Holds m a x → Holds b a x

theorem ClimbFrame.pos {m b : ByteArray} {u : Pos} (h : ClimbFrame m b)
    (r : PosRegs m u) : PosRegs b u :=
  ⟨h _ _ (by decide) (by rw [size_wordBytes]; decide)
    (.inl (by rw [size_wordBytes]; decide)) (.inl (by rw [size_wordBytes]; decide)) r.1,
   h _ _ (by decide) (by rw [size_wordBytes]; decide)
    (.inl (by rw [size_wordBytes]; decide)) (.inl (by rw [size_wordBytes]; decide)) r.2.1,
   h _ _ (by decide) (by rw [size_wordBytes]; decide)
    (.inl (by rw [size_wordBytes])) (.inl (by rw [size_wordBytes]; decide)) r.2.2⟩

def ClimbRegs (m : ByteArray) (ix j off : Nat) (v : Bytes) : Prop :=
  Reg m 0x880 ix ∧ Reg m 0x8a0 j ∧ Reg m 0x800 off ∧ Holds m 0x920 v.toByteArray

variable {u : Pos} {seed path v : Bytes} {t idx j off height back : Nat}

set_option maxHeartbeats 1200000 in
theorem climb_hash {xs : Bytes}
    (hf : .dencun ≤ fork) (hd : msg.data.size < 2^256)
    (addrAt : AddressAt code pc p t 0x8a0 0x880)
    (hc : HashCall code (pc+addrSize t 0x8a0 0x880) (2*p.n) body back)
    (hb : HashBody code p body entry)
    (subr : p.plusC = false → ShakeSubroutine code entry cost msg st ss rd)
    (hn : 10 ≤ p.n) (le : p.n ≤ 32) (hlen : seed.length = p.n)
    (key : Holds msg.data 0 seed.toByteArray) (ht : t < 256)
    (pos : SmallPos u) (regs : PosRegs mem u)
    (hj : j < 2^32) (hi : idx < 2^32) (level : Reg mem 0x8a0 j) (ix : Reg mem 0x880 idx)
    (cur : Reg mem 0x800 off) (data : Holds mem 0x1a00 xs.toByteArray) (len : xs.length = 2*p.n)
    (space : 0x2400 ≤ mem.size) (ha : mem.size % 32 = 0)
    (hr : rest.length+22 ≤ STACK_LIMIT)
    (hg : addrGas t 0x8a0 0x880 + thGas p cost (2*p.n) + 1 ≤ gas) :
    Hoare fork (At code msg pc rest mem gas st ss rd)
      (fun e => ∃ b, At code msg back rest b
        (gas - (addrGas t 0x8a0 0x880 + thGas p cost (2*p.n))) st ss rd e ∧
        b.size = mem.size ∧ ClimbRegs b idx j off (th p seed u t j idx xs) ∧ ClimbFrame mem b) := by
  refine Triple.seq (address_spec hf addrAt pos ht hj hi regs
    (by exact ⟨by decide, level⟩) (by exact ⟨by decide, ix⟩) hn le hlen key (by omega)
    (by omega) (by omega)) ?_
  rintro e ⟨m, he, sz, k, a, keep⟩
  have aw : p.aw ≤ 32 := by unfold Plan.aw; split <;> decide
  have arg := hash_input le hlen k a (keep _ _ (by decide) (.inr (by omega)) data)
  have size : (seed ++ addr p u t j idx ++ xs).length = p.n+p.aw+2*p.n := by
    rw [List.length_append, List.length_append, hlen, address_length, len]
  obtain ⟨e', reach, b, he', sz', out, keep'⟩ := th_call_spec (gas := gas-addrGas t 0x8a0 0x880)
    hf hc hb subr le hd arg size (by omega) (by omega) hr (by omega) e he
  have safe (a : Nat) (x : ByteArray) (lo : 0x800 ≤ a) (hi : a+x.size ≤ 0x19c0)
      (apart : a+x.size ≤ 0x920 ∨ 0x940 ≤ a) (prev : Holds mem a x) : Holds b a x :=
    keep' a x (by omega) apart (keep _ _ (by omega) (.inl (by omega)) prev)
  rw [Nat.sub_sub] at he'
  refine ⟨e', reach, b, he', sz'.trans sz, ⟨?_, ?_, ?_, out⟩,
    fun a x lo hi _ apart => safe a x (by omega) hi apart⟩
  · exact safe _ _ (by decide) (by rw [size_wordBytes]; decide)
      (.inl (by rw [size_wordBytes]; decide)) ix
  · exact safe _ _ (by decide) (by rw [size_wordBytes]; decide)
      (.inl (by rw [size_wordBytes]; decide)) level
  · exact safe _ _ (by decide) (by rw [size_wordBytes]; decide)
      (.inl (by rw [size_wordBytes]; decide)) cur

theorem ClimbFrame.trans {a b c : ByteArray} (h : ClimbFrame a b) (h' : ClimbFrame b c) :
    ClimbFrame a c := fun r x l u i n v => h' r x l u i n (h r x l u i n v)

theorem ClimbFrame.depth {a b : ByteArray} (h : ClimbFrame a b)
    (d : Reg a 0x940 height) : Reg b 0x940 height :=
  h _ _ (by decide) (by rw [size_wordBytes]; decide) (.inr (by decide)) (.inr (by decide)) d

set_option maxHeartbeats 1500000 in
theorem climb_round (hf : .dencun ≤ fork) (hd : msg.data.size < 2^256)
    (h : ClimbAt code pc p t body back) (hb : HashBody code p body entry)
    (subr : p.plusC = false → ShakeSubroutine code entry cost msg st ss rd)
    (hn : 10 ≤ p.n) (le : p.n ≤ 32) (hlen : seed.length = p.n)
    (key : Holds msg.data 0 seed.toByteArray) (ht : t < 256)
    (pos : SmallPos u) (regs : PosRegs mem u)
    (hi : idx < 2^32) (hj : j+1 < 2^32)
    (src : Holds msg.data off path.toByteArray) (bound : j*p.n+p.n ≤ path.length)
    (lv : v.length = p.n)
    (state : ClimbRegs mem (idx >>> j) j (off+j*p.n) (climb p seed u t idx j v path))
    (space : 0x2400 ≤ mem.size) (ha : mem.size % 32 = 0)
    (hr : rest.length+22 ≤ STACK_LIMIT) (hg : climbGas p cost t ≤ gas) :
    Hoare fork (At code msg (pc+6) rest mem gas st ss rd)
      (fun e => ∃ b g, At code msg back rest b g st ss rd e ∧
        g ≤ gas ∧ gas+37 ≤ g+climbGas p cost t ∧ b.size = mem.size ∧
        ClimbRegs b (idx >>> (j+1)) (j+1) (off+(j+1)*p.n)
          (climb p seed u t idx (j+1) v path) ∧ ClimbFrame mem b) := by
  obtain ⟨-, -, -, order, join, addrAt, call, -⟩ := h
  obtain ⟨ix, level, cur, node⟩ := state
  have shift (k : Nat) : idx >>> k < 2^32 := by
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hi
  have fit := src.1
  rw [List.size_toByteArray] at fit
  have sib := holds_slice (i := j*p.n) (n := p.n) src (by omega)
  have ly : (slice path (j*p.n) p.n).length = p.n := by
    rw [slice, List.length_take, List.length_drop]; omega
  have lx := climb_length le lv seed u t idx j path
  have len : (ordered (idx >>> j) (climb p seed u t idx j v path)
      (slice path (j*p.n) p.n)).length = 2*p.n := by
    unfold ordered
    split <;> rw [List.length_append, lx, ly] <;> omega
  unfold climbGas at hg ⊢
  refine Triple.seq (order_spec hf order (by omega) le (by omega)
    (Nat.lt_trans (shift j) (by decide)) ix node cur sib lx ly (by omega) ha (by omega)
    (by omega)) ?_
  rintro e ⟨m, g, he, upper, lower, sz, cur', pair, keep⟩
  have ix' := keep _ _ (by decide) (by rw [size_wordBytes]; decide) ix
  have level' := keep _ _ (by decide) (by rw [size_wordBytes]; decide) level
  obtain ⟨e', path1, b, he', next, up, sz', keep'⟩ :=
    climb_join_spec (gas := g) hf join (by omega) ix' level' (by omega) (by omega) e he
  have pre : ClimbFrame mem b := fun a x lo high sep _ prev =>
    keep' a x (by omega) sep (keep a x lo (by omega) prev)
  have cur'' := keep' _ _ (by decide) (.inl (by rw [size_wordBytes]; decide)) cur'
  have pair' := keep' _ _ (by decide) (.inr (by decide)) pair
  obtain ⟨e'', path2, b', he'', sz'', out, keep''⟩ :=
    climb_hash (gas := g-37) hf hd addrAt call hb subr hn le hlen key ht pos (pre.pos regs)
      hj (shift (j+1)) up next cur'' pair' len (by omega) (by omega) hr (by omega) e' he'
  refine ⟨e'', path1.trans path2, b', _, he'', by omega, by omega, sz''.trans (sz'.trans sz),
    ?_, pre.trans keep''⟩
  rw [Nat.succ_mul, ← Nat.add_assoc, climb_step]
  rw [Nat.shiftRight_add] at out
  exact out

set_option maxHeartbeats 1800000 in
theorem climb_spec {dst : U256}
    (hf : .dencun ≤ fork) (hd : msg.data.size < 2^256)
    (h : ClimbAt code pc p t body back) (hb : HashBody code p body entry)
    (subr : p.plusC = false → ShakeSubroutine code entry cost msg st ss rd)
    (hn : 10 ≤ p.n) (le : p.n ≤ 32) (hlen : seed.length = p.n)
    (key : Holds msg.data 0 seed.toByteArray) (ht : t < 256)
    (pos : SmallPos u) (regs : PosRegs mem u) (hi : idx < 2^32)
    (hh : 0 < height) (small : height < 2^32)
    (src : Holds msg.data off path.toByteArray) (bound : height*p.n ≤ path.length)
    (lv : v.length = p.n) (node : Holds mem 0x920 v.toByteArray)
    (ix : Reg mem 0x880 idx) (cur : Reg mem 0x800 off) (depth : Reg mem 0x940 height)
    (space : 0x2400 ≤ mem.size) (ha : mem.size % 32 = 0)
    (valid : Dest code dst.toNat) (hr : rest.length+23 ≤ STACK_LIMIT)
    (hg : 9 + height*climbGas p cost t ≤ gas) :
    Hoare fork (At code msg pc (dst :: rest) mem gas st ss rd)
      (fun e => ∃ b g, At code msg dst.toNat rest b g st ss rd e ∧
        g ≤ gas ∧ gas ≤ g+9+height*climbGas p cost t ∧ b.size = mem.size ∧
        Reg b 0x800 (off+height*p.n) ∧
        Holds b 0x920 (climb p seed u t idx height v path).toByteArray ∧ ClimbFrame mem b) := by
  let inv := fun j e => ∃ b g,
    (if j < height then At code msg (pc+6) (dst :: rest) b g st ss rd
     else At code msg dst.toNat rest b g st ss rd) e ∧
    g ≤ gas ∧ gas ≤ g+9+j*climbGas p cost t ∧ b.size = mem.size ∧
    ClimbRegs b (idx >>> j) j (off+j*p.n) (climb p seed u t idx j v path) ∧ ClimbFrame mem b
  have loop : Hoare fork (inv 0) (inv height) := by
    refine Triple.chain (F := inv) fun j hj => ?_
    rintro e ⟨m, g, he, upper, lower, sz, state, keep⟩
    rw [ite_eq_left hj] at he
    have budget := Nat.mul_le_mul_right (climbGas p cost t) hj
    have pathFit := Nat.mul_le_mul_right p.n hj
    change (j+1)*_ ≤ _ at budget pathFit
    rw [Nat.succ_mul] at budget pathFit
    obtain ⟨e', r1, b, g', he', less, spent, sz', state', keep'⟩ :=
      climb_round (gas := g) (rest := dst :: rest) hf hd h hb subr hn le hlen key ht pos
        (keep.pos regs) hi (by omega) src (by omega) lv state (by omega) (by omega)
        (by simp only [List.length_cons]; omega) (by omega) e he
    have frame := keep.trans keep'
    have test := h.2.2.2.2.2.2.2.1
    have hu := h.2.2.2.2.2.2.2.2
    obtain ⟨last, r2, run⟩ := climb_test_spec (gas := g') (rest := rest)
      test valid hu hj (by omega) state'.2.1 (frame.depth depth) (by omega) (by omega) e' he'
    by_cases next : j+1 < height
    · rw [ite_eq_left next] at run
      refine ⟨last, r1.trans r2, b, g'-29, ?_, by omega, ?_, sz'.trans sz, state', frame⟩
      · rwa [ite_eq_left next]
      · rw [Nat.succ_mul]; omega
    · rw [ite_eq_right next] at run
      refine ⟨last, r1.trans r2, b, g'-37, ?_, by omega, ?_, sz'.trans sz, state', frame⟩
      · rwa [ite_eq_right next]
      · rw [Nat.succ_mul]; omega
  obtain ⟨⟨a, a'⟩, ⟨z, z'⟩, wr, -⟩ := h
  simp only [STACK_LIMIT] at hr
  refine Triple.seq (jumpdest a a' (by omega)) ?_
  refine Triple.seq (push0 (by evm_fork) z z' (by omega) (by evm_room)) ?_
  refine Triple.seq (wr_spec wr (by decide) (by omega) (by evm_room) (by omega)) ?_
  have fw : 0x8a0+(wordBytes 0).size ≤ mem.size := by rw [size_wordBytes]; omega
  refine loop.consequence ?_ ?_
  · intro e he
    refine ⟨_, gas-9, ?_, by omega, by omega, size_memoryWrite fw, ?_, ?_⟩
    · rw [ite_eq_left hh]
      simp only [Nat.sub_sub, Nat.reduceAdd] at he
      exact he
    · rw [Nat.shiftRight_zero, Nat.zero_mul, Nat.add_zero]
      exact ⟨ix.memoryWrite_of_disjoint fw (.inl (by rw [size_wordBytes])),
        holds_memoryWrite fw,
        cur.memoryWrite_of_disjoint fw (.inl (by rw [size_wordBytes]; decide)),
        node.memoryWrite_of_disjoint fw (.inr (by rw [size_wordBytes]; decide))⟩
    · intro a x _ _ sep _ prev
      exact prev.memoryWrite_of_disjoint fw (by rw [size_wordBytes]; omega)
  · rintro e ⟨b, g, he, upper, lower, sz, state, keep⟩
    rw [ite_eq_right (Nat.lt_irrefl _)] at he
    exact ⟨b, g, he, upper, lower, sz, state.2.2.1, state.2.2.2, keep⟩

set_option maxHeartbeats 4500000 in
theorem leanSphincs_climb_layout :
    ClimbAt leanSphincsCode 520 (plan .leanSphincs) 3 1496 697 ∧
    ClimbAt leanSphincsCode 1312 (plan .leanSphincs) 2 1496 1481 ∧
    HashBody leanSphincsCode (plan .leanSphincs) 1496 0 := by
  refine ⟨?_, ?_, Or.inl ⟨rfl, leanSphincs_blocks.2.2.2.2.2.2.1⟩⟩
  all_goals
    unfold leanSphincsCode
    simp only [ClimbAt, OrderAt, SiblingAt, MoveAt, GoAt, TakeAt, IncAt, ReadAt, WriteAt,
      JoinAt, AddressAt, TagAt, KeyAt, ShiftAt, OperandAt, CdAt, HashCall, ClimbTestAt,
      JumpIfAt, plan, tagSize, keySize, opSize, addrSize, Plan.aw, Nat.reduceEqDiff,
      Nat.reduceMul, Nat.reduceLT, Bool.false_eq_true, ↓reduceIte, true_and]
    repeat' first
      | with_reducible apply And.intro
      | exact byte_at_nat (by decide) (by decide +kernel)
      | exact push_at_nat (by decide) (by decide +kernel) (by decide +kernel)
      | exact NatCode.valid_of_walk (by decide +kernel) (by decide +kernel)
      | decide

end EvmShakeSlhDsa.SlhDsa.Proofs
