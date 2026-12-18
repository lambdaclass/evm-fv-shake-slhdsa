import EvmShakeSlhDsa.SlhDsa.Proofs.Hypertree

namespace EvmShakeSlhDsa.SlhDsa.Proofs

open EthLib.Base EthLib.Execution EthLib.Execution.Evm EthLib.Execution.Evm.Logic
open EthLib.Cryptography.SlhDsa

variable {fork : Fork} {msg : Message fork} {st : State.TransactionState} {ss : Substate}
  {code mem rd : ByteArray} {pc gas : Nat} {rest : List U256}

variable {p : Plan} {cost : Nat → Nat → Nat} {body entry ret : Nat}
  {u : Pos} {seed path v : Bytes} {t idx j off height back : Nat}

variable {a n len : Nat} {xs ys : Bytes}

def copyCost (old a n : Nat) :=
  3 + 3*wordCount n + (extendMemory old [(w256 a, w256 n)]).cost

def grow (mem : ByteArray) (a n : Nat) :=
  memoryExtend mem (extendMemory mem.size [(w256 a, w256 n)]).expandBy

theorem grow_size (ha : a < 2^256) (hn : n < 2^256) (align : mem.size%32 = 0)
    (hi : mem.size ≤ ceil32 a) (nz : n = 0 → a ≤ mem.size) :
    (grow mem a n).size = ceil32 (a+n) := by
  by_cases z : n = 0
  · have eq : mem.size = ceil32 a := Nat.le_antisymm hi (ceil32_le align (nz z))
    subst n
    unfold grow
    rw [show w256 0 = 0 from rfl, extendMemory_of_length_eq_zero, memoryExtend_zero]
    exact eq
  · have ne : w256 n ≠ 0 := by
      intro h
      apply z
      rw [← toNat_w256 hn, h]; rfl
    unfold grow
    rw [size_memoryExtend_extendMemory align ne, toNat_w256 ha, toNat_w256 hn,
      Nat.max_eq_right (Nat.le_trans hi (ceil32_mono (Nat.le_add_right _ _)))]

theorem copy_data (ha : a < 2^256) (hn : n < 2^256) (align : mem.size%32 = 0)
    (hi : mem.size ≤ ceil32 a) (nz : n = 0 → a ≤ mem.size)
    (data : Holds msg.data off xs.toByteArray) (size : xs.length = n) :
    (copied mem msg.data a off n).size = ceil32 (a+n) ∧
    Holds (copied mem msg.data a off n) a xs.toByteArray ∧
    ∀ b y, b+y.size ≤ a → Holds mem b y → Holds (copied mem msg.data a off n) b y := by
  have read := buffer_of_holds data
  rw [size] at read
  have eq : copied mem msg.data a off n = memoryWrite (grow mem a n) a xs.toByteArray := by
    unfold copied grow
    rw [read, show xs.toByteArray = ⟨xs.toArray⟩ from
      toByteArray_eq_iff.mpr List.toList_toArray.symm]
  have sz := grow_size ha hn align hi nz
  have fit : a+xs.toByteArray.size ≤ (grow mem a n).size := by
    rw [List.size_toByteArray, size, sz]; exact le_ceil32 _
  rw [eq]
  exact ⟨(size_memoryWrite fit).trans sz, holds_memoryWrite fit,
    fun _ _ sep old => (old.memoryExtend _).memoryWrite_of_disjoint fit (.inl sep)⟩

def ByteStoreAt (c : ByteArray) (o a : Nat) (v : UInt8) : Prop :=
  if v = 0 then ByteAt c o 0x5f ∧ PushAt c (o+1) 2 a ∧ ByteAt c (o+4) 0x53
  else PushAt c o 1 v.toNat ∧ PushAt c (o+2) 2 a ∧ ByteAt c (o+5) 0x53

def byteWidth (v : UInt8) := if v = 0 then 5 else 6
def byteGas (a : Nat) (v : UInt8) :=
  (if v = 0 then 8 else 9) + (extendMemory (ceil32 a) [(w256 a, 1)]).cost

theorem store_byte_spec {v : UInt8} (hf : .dencun ≤ fork) (h : ByteStoreAt code pc a v)
    (ha : a < 2^256) (size : mem.size = ceil32 a) (hg : byteGas a v ≤ gas) :
    Hoare fork (At code msg pc [] mem gas st ss rd)
      (At code msg (pc+byteWidth v) [] (memoryWrite (grow mem a 1) a [v].toByteArray)
        (gas-byteGas a v) st ss rd) := by
  have eq : [v].toByteArray = ⟨#[UInt8.ofNat (w256 v.toNat).toNat]⟩ := by
    rw [toNat_w256 (Nat.lt_trans v.toNat_lt (by decide)), UInt8.ofNat_toNat]
    exact toByteArray_eq_iff.mpr rfl
  rw [eq]
  by_cases z : v = 0 <;>
    simp only [ByteStoreAt, byteWidth, byteGas, z, ↓reduceIte] at h hg ⊢
  · obtain ⟨⟨b,b'⟩, d, ⟨j,j'⟩⟩ := h
    refine Triple.seq (push0 (by evm_fork) b b' (by omega) (by decide)) ?_
    refine Triple.seq (d.run (by decide) (by omega) (by simp [STACK_LIMIT])) ?_
    refine Triple.seq (mstore8 j j' (by rw [size]; omega)) ?_
    rw [toNat_w256 ha, grow, size]
    refine reshape rfl rfl ?_
    omega
  · obtain ⟨b, d, ⟨j,j'⟩⟩ := h
    refine Triple.seq (b.run (by decide) (by omega) (by decide)) ?_
    refine Triple.seq (d.run (by decide) (by omega) (by simp [STACK_LIMIT])) ?_
    refine Triple.seq (mstore8 j j' (by rw [size]; omega)) ?_
    rw [toNat_w256 ha, grow, size]
    refine reshape rfl rfl ?_
    omega

def FrameAt (c : ByteArray) (o a : Nat) : Bytes → Prop
  | [] => True
  | v :: tail => ByteStoreAt c o a v ∧ FrameAt c (o+byteWidth v) (a+1) tail

def frameSize : Bytes → Nat
  | [] => 0
  | v :: tail => byteWidth v + frameSize tail

def frameGas (a : Nat) : Bytes → Nat
  | [] => 0
  | v :: tail => byteGas a v + frameGas (a+1) tail

set_option maxHeartbeats 650000 in
theorem frame_spec (hf : .dencun ≤ fork) (h : FrameAt code pc a xs)
    (bound : a+xs.length < 2^256) (size : mem.size = ceil32 a)
    (hg : frameGas a xs ≤ gas) :
    Hoare fork (At code msg pc [] mem gas st ss rd)
      (fun e => ∃ b, At code msg (pc+frameSize xs) [] b (gas-frameGas a xs) st ss rd e ∧
        b.size = ceil32 (a+xs.length) ∧ Holds b a xs.toByteArray ∧
        ∀ d y, d+y.size ≤ a → Holds mem d y → Holds b d y) := by
  induction xs generalizing mem a pc gas with
  | nil =>
    exact Triple.of_imp fun _ he =>
      ⟨mem, he, size, holds_empty (by rw [size]; exact le_ceil32 _), fun _ _ _ old => old⟩
  | cons v tail ih =>
    rw [FrameAt] at h
    rw [List.length_cons] at bound
    rw [frameGas] at hg
    refine Triple.seq (store_byte_spec hf h.1 (by omega) size (by omega)) ?_
    have sz := grow_size (mem := mem) (a := a) (n := 1) (by omega) (by decide)
      (by rw [size]; exact ceil32_mod _) size.le (by omega)
    have one : [v].toByteArray.size = 1 := by rw [List.size_toByteArray]; rfl
    have fw : a+[v].toByteArray.size ≤ (grow mem a 1).size := by
      rw [one, sz]; exact le_ceil32 _
    refine Triple.seq (ih h.2 (by omega) ((size_memoryWrite fw).trans sz) (by omega)) ?_
    refine Triple.of_imp fun _ ⟨b, he, sb, data, keep⟩ => ⟨b, ?_, ?_, ?_, ?_⟩
    · rw [frameSize, frameGas, ← Nat.add_assoc, ← Nat.sub_sub]; exact he
    · rw [List.length_cons, show a+(tail.length+1) = a+1+tail.length by omega]; exact sb
    · rw [show v :: tail = [v] ++ tail from rfl, List.toByteArray_append]
      apply (keep _ _ (by rw [one]) (holds_memoryWrite fw)).append
      rw [one]; exact data
    · intro d y sep old
      exact keep _ _ (by omega) ((old.memoryExtend _).memoryWrite_of_disjoint fw (.inl sep))

def fixedSize (p : Plan) := 2*p.n+p.sigBytes
def headerSize (p : Plan) := 3*p.n+p.frame.length
def afterCheck (p : Plan) := if p.plusC then 10 else 9
def digestPc (p : Plan) := afterCheck p+15+frameSize p.frame+12

def LengthAt (c : ByteArray) (o fixed : Nat) : Prop :=
  PushAt c o 2 fixed ∧ ByteAt c (o+3) 0x36 ∧ ByteAt c (o+4) 0x03

theorem length_spec (h : LengthAt code pc a)
    (len : msg.data.size = a+n) (hr : rest.length+2 ≤ STACK_LIMIT) (hg : 8 ≤ gas) :
    Hoare fork (At code msg pc rest mem gas st ss rd)
      (At code msg (pc+5) (w256 n :: rest) mem (gas-8) st ss rd) := by
  obtain ⟨p, ⟨s,s'⟩, ⟨d,d'⟩⟩ := h
  refine Triple.seq (p.run (by decide) (by omega) (by omega)) ?_
  refine Triple.seq (calldatasize s s' (by omega) (by simp only [List.length_cons]; omega)) ?_
  refine Triple.seq (sub_rule d d' (by omega)) ?_
  rw [sub, len, BitVec.ofNat_add, BitVec.add_comm, BitVec.add_sub_cancel, Nat.sub_sub, Nat.sub_sub]
  exact Triple.of_imp fun _ x => x

def BufferAt (c : ByteArray) (p : Plan) : Prop :=
  let o := afterCheck p
  let a := o+15+frameSize p.frame
  CdAt c o 0x2400 (2*p.n) p.n ∧ CdAt c (o+8) (0x2400+p.n) 0 (2*p.n) ∧
  FrameAt c (o+15) (0x2400+3*p.n) p.frame ∧ LengthAt c a (fixedSize p) ∧
  PushAt c (a+5) 2 (fixedSize p) ∧ PushAt c (a+8) 2 (0x2400+headerSize p) ∧
  ByteAt c (a+11) 0x37

def bufferGas (p : Plan) (n : Nat) :=
  9 + copyCost 0 0x2400 p.n +
    (8 + copyCost (ceil32 (0x2400+p.n)) (0x2400+p.n) (2*p.n)) +
    frameGas (0x2400+3*p.n) p.frame + 14 +
    copyCost (ceil32 (0x2400+headerSize p)) (0x2400+headerSize p) n

variable {pk sig message : Bytes}

def inputBytes (p : Plan) (pk sig message : Bytes) := sig.take p.n ++ pk ++ p.frame ++ message

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 3500 in
theorem buffer_spec (hf : .dencun ≤ fork) (hd : msg.data.size < 2^256)
    (h : BufferAt code p) (hn : 10 ≤ p.n) (le : p.n ≤ 32) (fl : p.frame.length ≤ 20)
    (len : msg.data.size = fixedSize p + message.length)
    (key : Holds msg.data 0 pk.toByteArray) (hk : pk.length = 2*p.n)
    (signature : Holds msg.data (2*p.n) sig.toByteArray) (hs : p.n ≤ sig.length)
    (data : Holds msg.data (fixedSize p) message.toByteArray)
    (hg : bufferGas p message.length ≤ gas) :
    Hoare fork (At code msg (afterCheck p) [] .empty gas st ss rd)
      (fun e => ∃ b, At code msg (digestPc p) [] b (gas-bufferGas p message.length) st ss rd e ∧
        b.size = ceil32 (0x2400+headerSize p+message.length) ∧
        Holds b 0x2400 (inputBytes p pk sig message).toByteArray) := by
  obtain ⟨r, k, f, length, off, addr, copy⟩ := h
  have hp : 2*p.n ≠ 0 := by omega
  have hlen : (sig.take p.n).length = p.n := by rw [List.length_take]; omega
  have bh : headerSize p ≤ 116 := by unfold headerSize; omega
  unfold bufferGas at hg ⊢
  let m := copied .empty msg.data 0x2400 (2*p.n) p.n
  have eq1 : copyFee .empty 0x2400 p.n = copyCost 0 0x2400 p.n := rfl
  refine Triple.seq (cd_spec hf r (by decide) (by omega) (by omega) (by decide)
    (by rw [eq1]; omega)) ?_
  simp only [hp, ↓reduceIte, eq1]
  obtain ⟨sz, nonce, -⟩ := copy_data (mem := .empty) (a := 0x2400) (by decide) (by omega)
    (by decide) (by decide) (by omega) (holds_take signature p.n) hlen
  change m.size = _ at sz
  have eq2 : copyFee m (0x2400+p.n) (2*p.n) =
      copyCost (ceil32 (0x2400+p.n)) (0x2400+p.n) (2*p.n) := by rw [copyFee, sz]; rfl
  refine Triple.seq (cd_spec (mem := m) hf k (by omega) (by decide) (by omega) (by decide)
    (by rw [eq2]; omega)) ?_
  obtain ⟨sz2, pkAt, keep⟩ := copy_data (mem := m) (a := 0x2400+p.n) (by omega) (by omega)
    (by rw [sz]; exact ceil32_mod _) sz.le (by omega) key hk
  have pre := (keep _ _ (by rw [List.size_toByteArray, hlen]) nonce).append
    (more := pk.toByteArray) (by rw [List.size_toByteArray, hlen]; exact pkAt)
  rw [← List.toByteArray_append] at pre
  have preLen : (sig.take p.n ++ pk).length = 3*p.n := by
    rw [List.length_append, hlen, hk]; omega
  rw [show 0x2400+p.n+2*p.n = 0x2400+3*p.n by omega] at sz2
  simp only [↓reduceIte, eq2]
  refine Triple.seq (frame_spec hf f (by omega) sz2 (by omega)) ?_
  rintro e ⟨b, he, sz3, fr, pass⟩
  have start := (pass _ _ (by rw [List.size_toByteArray, preLen]) pre).append
    (more := p.frame.toByteArray) (by rw [List.size_toByteArray, preLen]; exact fr)
  rw [← List.toByteArray_append] at start
  have header : (sig.take p.n ++ pk ++ p.frame).length = headerSize p := by
    rw [List.length_append, preLen]; rfl
  rw [Nat.add_assoc 0x2400] at sz3
  change b.size = ceil32 (0x2400+headerSize p) at sz3
  let g := gas-(9+copyCost 0 0x2400 p.n)-
    (8+copyCost (ceil32 (0x2400+p.n)) (0x2400+p.n) (2*p.n))-frameGas (0x2400+3*p.n) p.frame
  have fee : copyFee b (0x2400+headerSize p) message.length =
      copyCost (ceil32 (0x2400+headerSize p)) (0x2400+headerSize p) message.length := by
    rw [copyFee, sz3]; rfl
  have budget : 14+copyFee b (0x2400+headerSize p) message.length ≤ g := by
    rw [fee]; unfold g; omega
  obtain ⟨e1, r1, he1⟩ := length_spec (gas := g) length len (by decide) (by omega) e he
  obtain ⟨e2, r2, he2⟩ := off.run (gas := g-8) (by decide) (by omega)
    (by simp [STACK_LIMIT]) e1 he1
  obtain ⟨e3, r3, he3⟩ := addr.run (gas := g-8-3) (by decide) (by omega)
    (by simp [STACK_LIMIT]) e2 he2
  obtain ⟨last, r4, done⟩ := copy_spec (gas := g-8-3-3) (mem := b) copy
    (by omega) (by omega) (by omega) (by omega) e3 he3
  obtain ⟨sb, msgAt, safe⟩ := copy_data (mem := b) (a := 0x2400+headerSize p)
    (by omega) (by omega) (by rw [sz3]; exact ceil32_mod _) sz3.le
    (by intro; rw [sz3]; exact le_ceil32 _) data rfl
  rw [fee] at done
  refine ⟨last, r1.trans (r2.trans (r3.trans r4)), _, ?_, sb, ?_⟩
  · unfold g at done
    simp only [Nat.sub_sub, Nat.add_assoc, Nat.reduceAdd, digestPc] at done ⊢
    exact done
  · rw [inputBytes, List.toByteArray_append]
    apply (safe _ _ (by rw [List.size_toByteArray, header]) start).append
    rw [List.size_toByteArray, header]; exact msgAt

def MsgHashAt (c : ByteArray) (o : Nat) (p : Plan) (entry : Nat) : Prop :=
  (p = plan .leanSphincs ∧ PushAt c o 1 120 ∧ PushAt c (o+2) 2 0x2400 ∧
    ByteAt c (o+5) 0x20 ∧ WriteAt c (o+6) 0xa00) ∨
  (p.plusC = false ∧ PushAt c o 2 (o+23) ∧ PushAt c (o+3) 1 p.mb ∧
    PushAt c (o+5) 2 0xa00 ∧ LengthAt c (o+8) (fixedSize p) ∧
    PushAt c (o+13) 1 (headerSize p) ∧ ByteAt c (o+15) 0x01 ∧
    PushAt c (o+16) 2 0x2400 ∧ GoAt c (o+19) entry ∧ Dest c (o+23) ∧
    o+23 < 2^256 ∧ ByteAt c (o+23) 0x5b)

def msgHashGas (p : Plan) (cost : Nat → Nat → Nat) (n : Nat) :=
  if p.plusC then 12 + keccak256Cost (w256 120) else 38 + cost (headerSize p+n) p.mb

def msgHashSize (p : Plan) := if p.plusC then 10 else 24

set_option maxHeartbeats 900000 in
theorem msg_hash_spec (hf : .dencun ≤ fork) (hd : msg.data.size < 2^256)
    (h : MsgHashAt code pc p entry)
    (subr : p.plusC = false → ShakeSubroutine code entry cost msg st ss rd)
    (mb : p.mb ≤ 49) (len : msg.data.size = fixedSize p+n)
    (hm : p.plusC = true → n = 40)
    (fit : 0x2400+headerSize p+n < 2^256)
    (data : Holds mem 0x2400 xs.toByteArray) (size : xs.length = headerSize p+n)
    (ha : mem.size%32 = 0) (hg : msgHashGas p cost n ≤ gas) :
    Hoare fork (At code msg pc [] mem gas st ss rd)
      (fun e => ∃ b, At code msg (pc+msgHashSize p) [] b (gas-msgHashGas p cost n) st ss rd e ∧
        b.size = mem.size ∧ Holds b 0xa00 (hashBytes p xs p.mb).toByteArray) := by
  have room := data.1
  rcases h with ⟨rfl, a, b, k, wr⟩ | ⟨hp, r, out, d, length, hdr, ⟨j,j'⟩, src, go,
    valid, bound, ⟨l,l'⟩⟩
  · have eq := hm rfl
    subst n
    have size' : xs.length = 120 := by rw [size]; decide +kernel
    change 12 + keccak256Cost (w256 120) ≤ gas at hg
    refine Triple.seq (a.run (by decide) (by omega) (by decide)) ?_
    refine Triple.seq (b.run (by decide) (by omega) (by decide)) ?_
    rw [← size']
    refine Triple.seq (keccak_spec k data (by decide) (by omega)
      (by rw [size']; omega)) ?_
    rw [size']
    refine Triple.seq (wr_spec wr (by decide) (by omega) (by decide) (by omega)) ?_
    have fw : 0xa00+(wordBytes (keccak xs.toByteArray)).size ≤ mem.size := by
      rw [size_wordBytes]; omega
    refine Triple.of_imp fun _ he => ⟨_, ?_, size_memoryWrite fw,
      holds_keccak (holds_memoryWrite fw) _⟩
    rw [show msgHashGas (plan .leanSphincs) cost 40 = 12+keccak256Cost (w256 120) from rfl,
      show gas-(12+keccak256Cost (w256 120)) = gas-3-3-keccak256Cost (w256 120)-6 by omega]
    exact he
  · simp only [msgHashGas, msgHashSize, hp, Bool.false_eq_true, ↓reduceIte] at hg ⊢
    refine Triple.seq (r.run (by decide) (by omega) (by decide)) ?_
    refine Triple.seq (out.run (by decide) (by omega) (by simp [STACK_LIMIT])) ?_
    refine Triple.seq (d.run (by decide) (by omega) (by simp [STACK_LIMIT])) ?_
    refine Triple.seq (length_spec length len (by simp [STACK_LIMIT]) (by omega)) ?_
    refine Triple.seq (hdr.run (by decide) (by omega) (by simp [STACK_LIMIT])) ?_
    refine Triple.seq (add_rule j j' (by omega)) ?_
    rw [add, show w256 (headerSize p) + w256 n = w256 (headerSize p+n) from
      (BitVec.ofNat_add _ _).symm]
    refine Triple.seq (src.run (by decide) (by omega) (by simp [STACK_LIMIT])) ?_
    refine Triple.seq (go_spec go (by simp [STACK_LIMIT]) (by omega)) ?_
    have sx : xs.toByteArray.size = headerSize p+n := by rw [List.size_toByteArray, size]
    simp only [Nat.sub_sub, Nat.reduceAdd]
    rw [← sx]
    refine Triple.seq (subr hp (ret := w256 (pc+23)) hf hd
      (by rw [toNat_w256 bound]; exact valid) (by decide) (by decide) (by omega)
      (by omega) data (by omega) (by omega) ha (by decide) (by rw [sx]; omega)) ?_
    rintro e ⟨b, he, sz, digest, -⟩
    rw [toNat_w256 bound] at he
    obtain ⟨last, path, done⟩ := jumpdest (gas := gas-37-cost xs.toByteArray.size p.mb)
      l l' (by rw [sx]; omega) e he
    refine ⟨last, path, b, ?_, sz, ?_⟩
    · rw [show gas - (38 + cost xs.toByteArray.size p.mb) =
        gas-37-cost xs.toByteArray.size p.mb-1 by omega]
      exact done
    · simp only [hashBytes, hp, Bool.false_eq_true, ↓reduceIte]
      rw [toList_eq_data_toList, toByteArray_data_toList]
      exact digest

def FieldAt (c : ByteArray) (o a w dst : Nat) : Prop :=
  ReadAt c o a ∧ ShrAt c (o+4) (octets w) ∧
  PushAt c (o+7) (Fin.ofNat 33 (octets w)) (2^w-1) ∧
  ByteAt c (o+8+octets w) 0x16 ∧ WriteAt c (o+9+octets w) dst

theorem field_spec {w dst : Nat} (hf : .dencun ≤ fork) (h : FieldAt code pc a w dst)
    (hw : 0 < w) (le : w ≤ 64) (ha : a+32 ≤ 0x2400) (hd : dst+32 ≤ 0x2400)
    (data : Holds mem a xs.toByteArray) (len : xs.length = octets w)
    (space : 0x2400 ≤ mem.size) (hg : 24 ≤ gas) :
    Hoare fork (At code msg pc [] mem gas st ss rd)
      (At code msg (pc+13+octets w) []
        (memoryWrite mem dst (wordBytes (w256 (num xs % 2^w)))) (gas-24) st ss rd) := by
  obtain ⟨r, s, p, ⟨j,j'⟩, wr⟩ := h
  have hn : 0 < octets w ∧ octets w ≤ 8 := by unfold octets; omega
  have kw : (Fin.ofNat 33 (octets w)).val = octets w := Nat.mod_eq_of_lt (by omega)
  have gs : shrGas (octets w) = 6 := by unfold shrGas; split <;> omega
  refine Triple.seq (getBits_spec hf r s (by omega) (by omega) data len hn.1 (by omega)
    (by decide) (by omega)) ?_
  rw [gs, show shrSize (octets w) = 3 by unfold shrSize; split <;> omega]
  refine Triple.seq (p.run (by omega) (by omega) (by simp [STACK_LIMIT])) ?_
  rw [kw, ← Nat.add_assoc]
  refine Triple.seq (and_rule j j' (by omega)) ?_
  have eq : bitwiseAnd (w256 (2^w-1)) (w256 (num xs)) = w256 (num xs % 2^w) := by
    have small : num xs < 2^256 := by
      rw [num, ← ByteOrder.ofBE_eq_foldl]
      exact Nat.lt_of_lt_of_le (ByteOrder.ofBE_lt xs)
        (Nat.pow_le_pow_right (by decide : 0 < 256) (show xs.length ≤ 32 by omega))
    apply BitVec.eq_of_toNat_eq
    rw [mask_word _ (by omega), toNat_w256 small,
      toNat_w256 (Nat.lt_of_le_of_lt (Nat.mod_le _ _) small)]
  rw [eq, show pc+4+3+1+octets w+1 = pc+9+octets w by omega]
  refine Triple.seq (wr_spec wr (by omega) (by omega) (by decide) (by omega)) ?_
  rw [show pc+9+octets w+4 = pc+13+octets w by omega]
  simp only [Nat.sub_sub]
  exact Triple.of_imp fun _ x => x

def mdSize (p : Plan) := octets (p.k*p.a)
def fieldEnd (p : Plan) (o : Nat) := o+13+octets p.treeBits+13+octets p.leafBits

def ParseAt (c : ByteArray) (o : Nat) (p : Plan) : Prop :=
  FieldAt c o (0xa00+mdSize p) p.treeBits 0x840 ∧
  FieldAt c (o+13+octets p.treeBits) (0xa00+(mdSize p+octets p.treeBits)) p.leafBits 0x860 ∧
  SetAt c (fieldEnd p o) 0x800 (3*p.n) ∧ ZeroAt c (fieldEnd p o+6) 0x820

def initialPos (p : Plan) (d : Bytes) : Pos :=
  ⟨0, num (slice d (mdSize p) (octets p.treeBits)) % 2^p.treeBits,
    num (slice d (mdSize p+octets p.treeBits) (octets p.leafBits)) % 2^p.leafBits⟩

set_option maxHeartbeats 1300000 in
set_option maxRecDepth 3000 in
theorem parse_spec {d : Bytes} (hf : .dencun ≤ fork) (h : ParseAt code pc p)
    (ht : 0 < p.treeBits) (le : p.treeBits ≤ 64)
    (hl : 0 < p.leafBits) (ll : p.leafBits < 32)
    (fit : mdSize p+octets p.treeBits+octets p.leafBits ≤ d.length) (lim : d.length ≤ 49)
    (data : Holds mem 0xa00 d.toByteArray) (space : 0x2400 ≤ mem.size) (hg : 65 ≤ gas) :
    Hoare fork (At code msg pc [] mem gas st ss rd)
      (fun e => ∃ b, At code msg (fieldEnd p pc+11) [] b (gas-65) st ss rd e ∧
        b.size = mem.size ∧ Reg b 0x800 (3*p.n) ∧ PosRegs b (initialPos p d) ∧
        Holds b 0xa00 d.toByteArray) := by
  obtain ⟨tree, leaf, cur, layer⟩ := h
  have t := holds_slice (i := mdSize p) (n := octets p.treeBits) data (by omega)
  have l := holds_slice (i := mdSize p+octets p.treeBits) (n := octets p.leafBits) data (by omega)
  have tl : (slice d (mdSize p) (octets p.treeBits)).length = octets p.treeBits := by
    rw [slice, List.length_take, List.length_drop]; omega
  have ll' : (slice d (mdSize p+octets p.treeBits) (octets p.leafBits)).length =
      octets p.leafBits := by rw [slice, List.length_take, List.length_drop]; omega
  let u := initialPos p d
  let mt := memoryWrite mem 0x840 (wordBytes (w256 u.tree))
  let ml := memoryWrite mt 0x860 (wordBytes (w256 u.leaf))
  let mc := memoryWrite ml 0x800 (wordBytes (w256 (3*p.n)))
  have ft : 0x840+(wordBytes (w256 u.tree)).size ≤ mem.size := by rw [size_wordBytes]; omega
  have st' : mt.size = mem.size := size_memoryWrite ft
  have fl : 0x860+(wordBytes (w256 u.leaf)).size ≤ mt.size := by rw [size_wordBytes]; omega
  have sl : ml.size = mem.size := (size_memoryWrite fl).trans st'
  have fc : 0x800+(wordBytes (w256 (3*p.n))).size ≤ ml.size := by rw [size_wordBytes]; omega
  have sc : mc.size = mem.size := (size_memoryWrite fc).trans sl
  have fa : 0x820+(wordBytes (w256 0)).size ≤ mc.size := by rw [size_wordBytes]; omega
  refine Triple.seq (field_spec hf tree ht le (by omega) (by decide) t tl space (by omega)) ?_
  have l' := l.memoryWrite_of_disjoint ft (.inr (by rw [size_wordBytes]; omega))
  refine Triple.seq (field_spec (mem := mt) hf leaf hl (by omega) (by omega)
    (by decide) l' ll' (by omega) (by omega)) ?_
  refine Triple.seq (set_spec (mem := ml) cur (by decide) (by omega) (by decide) (by omega)) ?_
  refine Triple.seq (zero_spec (mem := mc) hf layer (by decide) (by omega) (by decide)
    (by omega)) ?_
  have keep (a : Nat) (x : ByteArray) (lo : 0x840 ≤ a) (prev : Holds ml a x) :=
    (prev.memoryWrite_of_disjoint fc (.inr (by rw [size_wordBytes]; omega))
      ).memoryWrite_of_disjoint fa (.inr (by rw [size_wordBytes]; omega))
  simp only [Nat.sub_sub, Nat.reduceAdd]
  refine Triple.of_imp fun _ he => ⟨_, he, (size_memoryWrite fa).trans sc,
    (holds_memoryWrite fc).memoryWrite_of_disjoint fa (.inl (by rw [size_wordBytes])),
    ⟨holds_memoryWrite fa, keep _ _ (by decide)
      ((holds_memoryWrite ft).memoryWrite_of_disjoint fl (.inl (by rw [size_wordBytes]))),
      keep _ _ (by decide) (holds_memoryWrite fl)⟩, keep _ _ (by decide) ?_⟩
  exact (data.memoryWrite_of_disjoint ft (.inr (by rw [size_wordBytes]; decide))
    ).memoryWrite_of_disjoint fl (.inr (by rw [size_wordBytes]; decide))

def StartAt (c : ByteArray) (p : Plan) (reject entry : Nat) : Prop :=
  CheckAt c p reject ∧ BufferAt c p ∧ MsgHashAt c (digestPc p) p entry ∧
  ParseAt c (digestPc p+msgHashSize p) p

def startEnd (p : Plan) := fieldEnd p (digestPc p+msgHashSize p)+11

def startGas (p : Plan) (cost : Nat → Nat → Nat) (n : Nat) :=
  (if p.plusC then 24 else 21) + bufferGas p n + msgHashGas p cost n + 65

def digestValue (p : Plan) (pk sig message : Bytes) :=
  hashBytes p (inputBytes p pk sig message) p.mb

def Limits (p : Plan) : Prop :=
  10 ≤ p.n ∧ p.n ≤ 32 ∧ p.n ≤ p.sigBytes ∧ p.frame.length ≤ 20 ∧
  p.mb ≤ 49 ∧ (p.plusC = true → p.mb ≤ 32) ∧
  0 < p.treeBits ∧ p.treeBits ≤ 64 ∧ 0 < p.leafBits ∧ p.leafBits < 32 ∧
  mdSize p+octets p.treeBits+octets p.leafBits ≤ p.mb ∧
  0 < p.k ∧ p.k ≤ 36 ∧ 0 < p.a ∧ p.a ≤ 14 ∧ 0x1400+p.k*p.n ≤ 0x19c0 ∧
  p.chains = 2*p.n + (if p.plusC then 0 else 3) ∧ 0xb00+p.chains*p.n ≤ 0x1400

theorem limits (profile : Profile) : Limits (plan profile) := by
  cases profile
  case' fips p hv =>
    simp only [Params.valid, standard, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [plan]; unfold Limits; decide +kernel

theorem digest_size {profile : Profile} (pk sig message : Bytes) :
    (digestValue (plan profile) pk sig message).length = (plan profile).mb := by
  unfold digestValue hashBytes
  split
  · next hp =>
    rw [List.length_take, Vector.length_toList]
    exact Nat.min_eq_left ((limits profile).2.2.2.2.2.1 hp)
  · rw [length_toList_eq_size, EthLib.Cryptography.Hash.Keccak.shake256_size]

variable {profile : Profile} {reject : Nat}

set_option maxHeartbeats 1300000 in
theorem start_spec (hf : .dencun ≤ fork) (hd : msg.data.size < 2^256)
    (h : StartAt code (plan profile) reject entry)
    (subr : (plan profile).plusC = false → ShakeSubroutine code entry cost msg st ss rd)
    (fit : 0x2400+headerSize (plan profile)+message.length < 2^256)
    (key : Holds msg.data 0 pk.toByteArray) (hk : pk.length = 2*(plan profile).n)
    (signature : Holds msg.data (2*(plan profile).n) sig.toByteArray)
    (hs : sig.length = (plan profile).sigBytes)
    (data : Holds msg.data (fixedSize (plan profile)) message.toByteArray)
    (len : msg.data.size = fixedSize (plan profile) + message.length)
    (hm : (plan profile).plusC = true → message.length = 40)
    (hg : startGas (plan profile) cost message.length ≤ gas) :
    Hoare fork (At code msg 0 [] .empty gas st ss rd)
      (fun e => ∃ b, At code msg (startEnd (plan profile)) [] b
        (gas-startGas (plan profile) cost message.length) st ss rd e ∧
        b.size = ceil32 (0x2400+headerSize (plan profile)+message.length) ∧
        Reg b 0x800 (3*(plan profile).n) ∧
        PosRegs b (initialPos (plan profile) (digestValue (plan profile) pk sig message)) ∧
        Holds b 0xa00 (digestValue (plan profile) pk sig message).toByteArray) := by
  obtain ⟨check, buffer, hash, parse⟩ := h
  obtain ⟨hn, le, sigLen, fl, mb, -, ht, ht', hl, hl', bits, -⟩ := limits profile
  have good : ¬badLength (plan profile) msg.data.size := by
    rw [len]
    unfold badLength requiredBytes fixedSize
    cases hp : (plan profile).plusC with
    | true => simp [hm hp]
    | false => simp
  let p := plan profile
  let fee := if p.plusC then 24 else 21
  let xs := inputBytes p pk sig message
  have size : xs.length = headerSize p+message.length := by
    unfold xs inputBytes headerSize
    rw [List.length_append, List.length_append, List.length_append, List.length_take, hk]
    unfold p; omega
  unfold startGas at hg ⊢
  refine Triple.seq (length_continue_spec check hd good (by omega)) ?_
  refine Triple.seq (buffer_spec hf hd buffer hn le fl len key hk signature (by omega)
    data (by omega)) ?_
  rintro e ⟨m, he, sz, input⟩
  let g := gas-fee-bufferGas p message.length
  have budget : msgHashGas p cost message.length + 65 ≤ g := by unfold g fee p; omega
  have room := le_ceil32 (0x2400+headerSize p+message.length)
  obtain ⟨e', r1, b, he', sb, digest⟩ := msg_hash_spec (gas := g) (cost := cost) hf hd hash
    subr mb len hm fit input size (by rw [sz]; exact ceil32_mod _)
    (Nat.le_trans (Nat.le_add_right _ _) budget) e he
  have dlen := digest_size (profile := profile) pk sig message
  rw [← dlen] at bits mb
  obtain ⟨last, r2, b', done, sb', current, regs, out⟩ :=
    parse_spec (gas := g-msgHashGas p cost message.length) hf parse ht ht' hl hl' bits mb
      digest (by unfold p at room; omega) (by omega) e' he'
  refine ⟨last, r1.trans r2, b', ?_, sb'.trans (sb.trans sz), current, regs, out⟩
  simp only [Nat.sub_sub, Nat.add_assoc, g, fee, p] at done ⊢
  exact done

set_option maxHeartbeats 5500000 in
set_option maxRecDepth 3500 in
theorem leanSphincs_start_layout : StartAt leanSphincsCode (plan .leanSphincs) 244 0 := by
  have frame : (plan .leanSphincs).frame =
      [0,18,108,101,97,110,83,80,72,73,78,67,83,58,49,54,48,45,118,49] := by decide +kernel
  unfold StartAt MsgHashAt
  simp only [BufferAt, LengthAt, CdAt, digestPc, FrameAt, ByteStoreAt, frameSize,
    afterCheck, headerSize, ParseAt, FieldAt, ZeroAt, SetAt, WriteAt, ReadAt, ShrAt,
    fieldEnd, msgHashSize, frame, leanSphincsCode, CheckAt, JumpIfAt,
    show (plan .leanSphincs).plusC = true from rfl, Bool.true_eq_false, false_and,
    or_false, true_and, ↓reduceIte]
  simp only [show 2*(plan .leanSphincs).n ≠ 0 by decide,
    show (18 : UInt8) ≠ 0 by decide,
    show (108 : UInt8) ≠ 0 by decide,
    show (101 : UInt8) ≠ 0 by decide,
    show (97 : UInt8) ≠ 0 by decide,
    show (110 : UInt8) ≠ 0 by decide,
    show (83 : UInt8) ≠ 0 by decide,
    show (80 : UInt8) ≠ 0 by decide,
    show (72 : UInt8) ≠ 0 by decide,
    show (73 : UInt8) ≠ 0 by decide,
    show (78 : UInt8) ≠ 0 by decide,
    show (67 : UInt8) ≠ 0 by decide,
    show (58 : UInt8) ≠ 0 by decide,
    show (49 : UInt8) ≠ 0 by decide,
    show (54 : UInt8) ≠ 0 by decide,
    show (48 : UInt8) ≠ 0 by decide,
    show (45 : UInt8) ≠ 0 by decide,
    show (118 : UInt8) ≠ 0 by decide,
    show octets (plan .leanSphincs).treeBits ≠ 32 by decide,
    show octets (plan .leanSphincs).leafBits ≠ 32 by decide, ↓reduceIte]
  repeat' first
      | with_reducible apply And.intro
      | exact byte_at_nat (by decide) (by decide +kernel)
      | exact push_at_nat (by decide) (by decide +kernel) (by decide +kernel)
      | decide +kernel


end EvmShakeSlhDsa.SlhDsa.Proofs
