import EvmShakeSlhDsa.SlhDsa.Proofs.AddressClimb

namespace EvmShakeSlhDsa.SlhDsa.Proofs

open EthLib.Base EthLib.Execution EthLib.Execution.Evm EthLib.Execution.Evm.Logic
open EthLib.Cryptography.SlhDsa

variable {fork : Fork} {msg : Message fork} {st : State.TransactionState} {ss : Substate}
  {code mem rd : ByteArray} {pc gas : Nat} {rest : List U256}

variable {p : Plan} {cost : Nat → Nat → Nat} {body entry ret : Nat}
  {u : Pos} {seed path v : Bytes} {t idx j off height back : Nat}

def maskWidth (n : Nat) : Fin 33 := if n ≤ 8 then 1 else 2

def IndexAt (c : ByteArray) (o w : Nat) : Prop :=
  let q := o+27+(maskWidth w).val
  ByteAt c o 0x5b ∧ ReadAt c (o+1) 0x8c0 ∧ PushAt c (o+5) 1 w ∧ ByteAt c (o+7) 0x02 ∧
  ByteAt c (o+8) 0x80 ∧ PushAt c (o+9) 1 3 ∧ ByteAt c (o+11) 0x1c ∧
  PushAt c (o+12) 2 0xa00 ∧ ByteAt c (o+15) 0x01 ∧ ByteAt c (o+16) 0x51 ∧
  ByteAt c (o+17) 0x90 ∧ PushAt c (o+18) 1 7 ∧ ByteAt c (o+20) 0x16 ∧
  PushAt c (o+21) 1 (256-w) ∧ ByteAt c (o+23) 0x03 ∧ ByteAt c (o+24) 0x1c ∧
  PushAt c (o+25) (maskWidth w) (2^w-1) ∧ ByteAt c (o+26+(maskWidth w).val) 0x16 ∧
  ReadAt c q 0x8c0 ∧ ShiftAt c (q+4) w ∧ ByteAt c (q+7) 0x17 ∧ WriteAt c (q+8) 0x880

def treeIndex (p : Plan) (md : Bytes) (i : Nat) := i * 2^p.a + baseDigit md p.a i

theorem index_bound {i : Nat} (md : Bytes) (hw : p.a ≤ 14) (hi : i < 36) :
    treeIndex p md i < 2^32 := by
  have b := Nat.pow_le_pow_right (by decide : 0 < 2) hw
  have c := Nat.mul_le_mul_right (2^p.a) hi.le
  have d : baseDigit md p.a i < 2^p.a := Nat.mod_lt _ (Nat.two_pow_pos _)
  unfold treeIndex
  omega

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 3000 in
theorem index_spec {i : Nat} {md : Bytes} (hf : .dencun ≤ fork) (h : IndexAt code pc p.a)
    (hi : i < 36) (hw : 0 < p.a) (le : p.a ≤ 14)
    (reg : Reg mem 0x8c0 i) (data : Holds mem 0xa00 md.toByteArray)
    (fit : (i+1)*p.a ≤ 8*md.length) (space : 0xb00 ≤ mem.size)
    (hr : rest.length+3 ≤ STACK_LIMIT) (hg : 78 ≤ gas) :
    Hoare fork (At code msg pc rest mem gas st ss rd)
      (At code msg (pc+27+(maskWidth p.a).val+12) rest
        (memoryWrite mem 0x880 (wordBytes (w256 (treeIndex p md i)))) (gas-78) st ss rd) := by
  obtain ⟨⟨a,a'⟩, r, w, ⟨b,b'⟩, ⟨c,c'⟩, d, ⟨f,f'⟩, k, ⟨l,l'⟩, ⟨m,m'⟩, ⟨n,n'⟩, q,
    ⟨s,s'⟩, t, ⟨u,u'⟩, ⟨v,v'⟩, mask, ⟨y,y'⟩, reg', shift, ⟨z,z'⟩, wr⟩ := h
  have mulBound := Nat.mul_le_mul_right p.a hi.le
  have small : i*p.a < 2^256 := by omega
  have idx : add (w256 0xa00) (bitwiseShr (w256 3) (w256 (i*p.a))) =
      w256 (0xa00 + i*p.a/8) := by
    rw [add, show w256 (0xa00 + i*p.a/8) = w256 0xa00 + w256 (i*p.a/8) from
      BitVec.ofNat_add _ _]
    congr 1
    apply BitVec.eq_of_toNat_eq
    rw [bitwiseShr, toNat_w256 (by decide), ite_eq_left (by decide), BitVec.toNat_ushiftRight,
      toNat_w256 small, Nat.shiftRight_eq_div_pow, toNat_w256 (by omega)]
  have offset : 0xa00+i*p.a/8 < 2^256 := by omega
  have room : 0xa00+i*p.a/8+32 ≤ mem.size := by omega
  have ex := extendMemory_of_le (size := mem.size) (start := w256 (0xa00+i*p.a/8))
    (length := 32) (by rw [toNat_w256 offset]; exact room)
  have read : loadWord (memoryReadBytes mem (0xa00+i*p.a/8) 32) 0 32 =
      loadWord mem (0xa00+i*p.a/8) 32 := by
    unfold loadWord
    rw [bufferRead_eq, bufferRead_eq]
    congr 2
    exact List.map_congr_left fun j hj => by
      rw [Nat.zero_add, byteAtOrZero_memoryReadBytes room, ite_eq_left (List.mem_range.mp hj)]
  have low : (bitwiseAnd (w256 7) (w256 (i*p.a))).toNat = i*p.a%8 := by
    have := mask_word (w256 (i*p.a)) (w := 3) (by decide)
    rwa [toNat_w256 small] at this
  have dist : (sub (w256 (256-p.a)) (bitwiseAnd (w256 7) (w256 (i*p.a)))).toNat =
      256-p.a-i*p.a%8 := by
    rw [sub, BitVec.toNat_sub_of_le (by rw [BitVec.le_def, low, toNat_w256 (by omega)]; omega),
      low, toNat_w256 (by omega)]
  simp only [STACK_LIMIT] at hr
  refine Triple.seq (jumpdest a a' (by omega)) ?_
  refine Triple.seq (read_reg r (by decide) reg (by evm_room) (by omega)) ?_
  refine Triple.seq (w.run (by decide) (by omega) (by evm_room)) ?_
  refine Triple.seq (mul_rule b b' (by omega)) ?_
  rw [mul, show w256 p.a * w256 i = w256 (i*p.a) by
    rw [Nat.mul_comm]; exact (BitVec.ofNat_mul _ _).symm]
  refine Triple.seq (dup1 c c' (by omega) (by evm_room)) ?_
  refine Triple.seq (d.run (by decide) (by omega) (by evm_room)) ?_
  refine Triple.seq (shr_rule (by evm_fork) f f' (by omega)) ?_
  refine Triple.seq (k.run (by decide) (by omega) (by evm_room)) ?_
  refine Triple.seq (add_rule l l' (by omega)) ?_
  rw [idx]
  refine Triple.seq (mload m m' (by rw [ex]; change 3+0 ≤ _; omega)) ?_
  rw [ex, memoryExtend_zero, toNat_w256 offset, read]
  dsimp only
  refine Triple.seq (swap 0 n n' rfl (by omega)) ?_
  simp only [Fin.val_zero, List.set_cons_zero]
  refine Triple.seq (q.run (by decide) (by omega) (by evm_room)) ?_
  refine Triple.seq (and_rule s s' (by omega)) ?_
  refine Triple.seq (t.run (by decide) (by omega) (by evm_room)) ?_
  refine Triple.seq (sub_rule u u' (by omega)) ?_
  refine Triple.seq (shr_rule (by evm_fork) v v' (by omega)) ?_
  refine Triple.seq (mask.run (by unfold maskWidth; split <;> decide) (by omega)
    (by evm_room)) ?_
  simp only [← Nat.add_assoc]
  refine Triple.seq (and_rule y y' (by omega)) ?_
  have digit : bitwiseAnd (w256 (2^p.a-1)) (bitwiseShr
      (sub (w256 (256-p.a)) (bitwiseAnd (w256 7) (w256 (i*p.a))))
      (loadWord mem (0xa00+i*p.a/8) 32)) = w256 (baseDigit md p.a i) := by
    apply BitVec.eq_of_toNat_eq
    have db : baseDigit md p.a i < 2^256 :=
      Nat.lt_trans (Nat.mod_lt _ (Nat.two_pow_pos p.a))
        (Nat.pow_lt_pow_right (by decide) (by omega))
    rw [mask_word _ (by omega), bitwiseShr, dist, ite_eq_left (by omega),
      BitVec.toNat_ushiftRight, toNat_w256 db]
    exact fors_digit data le fit
  rw [digit, show pc+26+(maskWidth p.a).val+1 = pc+27+(maskWidth p.a).val by omega]
  refine Triple.seq (read_reg reg' (by decide) reg (by evm_room) (by omega)) ?_
  refine Triple.seq (shift_spec hf shift (by omega) (by omega) (by evm_room) (by omega)) ?_
  refine Triple.seq (or_rule z z' (by omega)) ?_
  rw [bitwiseOr, show (w256 (i <<< p.a) ||| w256 (baseDigit md p.a i)) =
    w256 (treeIndex p md i) by rw [treeIndex, ← fors_index]; exact BitVec.ofNat_or.symm]
  refine Triple.seq (wr_spec wr (by decide) (by omega) (by evm_room) (by omega)) ?_
  simp only [Nat.sub_sub, Nat.reduceAdd]
  exact Triple.of_imp fun _ x => x

def CallAt (c : ByteArray) (o dst : Nat) : Prop :=
  PushAt c o 2 (o+7) ∧ GoAt c (o+3) dst ∧ Dest c (o+7) ∧ o+7 < 2^256 ∧ ByteAt c (o+7) 0x5b

theorem call_spec {dst : Nat} (h : CallAt code pc dst)
    (hr : rest.length+2 ≤ STACK_LIMIT) (hg : 14 ≤ gas) :
    Hoare fork (At code msg pc rest mem gas st ss rd)
      (At code msg dst (w256 (pc+7) :: rest) mem (gas-14) st ss rd) := by
  refine Triple.seq (h.1.run (by decide) (by omega) (by omega)) ?_
  refine Triple.seq (go_spec h.2.1 (by simp only [List.length_cons]; omega) (by omega)) ?_
  rw [Nat.sub_sub]
  exact Triple.of_imp fun _ x => x

def ItemFrame (m b : ByteArray) : Prop :=
  ∀ a x, 0x820 ≤ a → a+x.size ≤ 0x19c0 → (a+x.size ≤ 0x880 ∨ 0x8c0 ≤ a) →
    (a+x.size ≤ 0x8e0 ∨ 0x940 ≤ a) → Holds m a x → Holds b a x

theorem ItemFrame.reg {m b : ByteArray} {i : Nat} (h : ItemFrame m b)
    (reg : Reg m 0x8c0 i) : Reg b 0x8c0 i :=
  h _ _ (by decide) (by rw [size_wordBytes]; decide) (.inr (by decide))
    (.inl (by rw [size_wordBytes])) reg

theorem ItemFrame.pos {m b : ByteArray} {u : Pos} (h : ItemFrame m b)
    (r : PosRegs m u) : PosRegs b u :=
  ⟨h _ _ (by decide) (by rw [size_wordBytes]; decide)
    (.inl (by rw [size_wordBytes]; decide)) (.inl (by rw [size_wordBytes]; decide)) r.1,
   h _ _ (by decide) (by rw [size_wordBytes]; decide)
    (.inl (by rw [size_wordBytes]; decide)) (.inl (by rw [size_wordBytes]; decide)) r.2.1,
   h _ _ (by decide) (by rw [size_wordBytes]; decide)
    (.inl (by rw [size_wordBytes])) (.inl (by rw [size_wordBytes]; decide)) r.2.2⟩

theorem ItemFrame.depth {m b : ByteArray} {n : Nat} (h : ItemFrame m b)
    (d : Reg m 0x940 n) : Reg b 0x940 n :=
  h _ _ (by decide) (by rw [size_wordBytes]; decide) (.inr (by decide)) (.inr (by decide)) d

def indexSize (p : Plan) := 27+(maskWidth p.a).val+12

def TreeAt (c : ByteArray) (o : Nat) (p : Plan) (body fclimb fleaf : Nat) : Prop :=
  let a := o+indexSize p
  IndexAt c o p.a ∧ AddressAt c a p 3 0 0x880 ∧ TakeAt c (a+59) 0x1a00 p.n ∧
  HashCall c (a+80) p.n body fleaf ∧ ByteAt c fleaf 0x5b ∧ CallAt c (fleaf+1) fclimb

def treeGas (p : Plan) (cost : Nat → Nat → Nat) :=
  78 + addrGas 3 0 0x880 + 36 + thGas p cost p.n + 1 + 14 + 9 + p.a*climbGas p cost 3 + 1

variable {i fclimb fleaf : Nat} {md sig : Bytes}

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 3500 in
theorem tree_spec (hf : .dencun ≤ fork) (hd : msg.data.size < 2^256)
    (h : TreeAt code pc p body fclimb fleaf) (cl : ClimbAt code fclimb p 3 body back)
    (hb : HashBody code p body entry)
    (subr : p.plusC = false → ShakeSubroutine code entry cost msg st ss rd)
    (hn : 10 ≤ p.n) (le : p.n ≤ 32) (hlen : seed.length = p.n)
    (key : Holds msg.data 0 seed.toByteArray) (pos : SmallPos u) (regs : PosRegs mem u)
    (hi : i < 36) (hw : 0 < p.a) (hw' : p.a ≤ 14)
    (reg : Reg mem 0x8c0 i) (depth : Reg mem 0x940 p.a)
    (data : Holds mem 0xa00 md.toByteArray) (fit : (i+1)*p.a ≤ 8*md.length)
    (src : Holds msg.data off sig.toByteArray) (length : (i+1)*(1+p.a)*p.n ≤ sig.length)
    (cur : Reg mem 0x800 (off+i*(1+p.a)*p.n))
    (space : 0x2400 ≤ mem.size) (ha : mem.size % 32 = 0)
    (hr : rest.length+23 ≤ STACK_LIMIT) (hg : treeGas p cost ≤ gas) :
    Hoare fork (At code msg pc rest mem gas st ss rd)
      (fun e => ∃ b g, At code msg (fleaf+9) rest b g st ss rd e ∧
        g ≤ gas ∧ gas ≤ g+treeGas p cost ∧ b.size = mem.size ∧
        Reg b 0x800 (off+(i+1)*(1+p.a)*p.n) ∧
        Holds b 0x920 (forsTree p seed u md sig i).toByteArray ∧ ItemFrame mem b) := by
  obtain ⟨ind, ad, take, hc, ⟨l,l'⟩, call⟩ := h
  let ix := treeIndex p md i
  let j := i*(1+p.a)*p.n
  let chunk := sig.drop j
  have step : (i+1)*(1+p.a)*p.n = j+p.n+p.a*p.n := by
    rw [Nat.succ_mul, Nat.add_mul, Nat.add_mul, Nat.one_mul, ← Nat.add_assoc]
  rw [step] at length ⊢
  have sb := src.1
  rw [List.size_toByteArray] at sb
  have lv : (chunk.take p.n).length = p.n := by
    rw [List.length_take, List.length_drop]; omega
  have ly : p.a*p.n ≤ (chunk.drop p.n).length := by
    rw [List.length_drop, List.length_drop]; omega
  have first := holds_slice (i := j) (n := p.n) src (by omega)
  have tail : Holds msg.data (off+j+p.n) (chunk.drop p.n).toByteArray := by
    have right := holds_slice (i := j+p.n) (n := sig.length) src (by omega)
    rw [slice, List.take_of_length_le (by rw [List.length_drop]; omega)] at right
    rw [List.drop_drop, Nat.add_assoc]
    exact right
  have wc := wordCount_small (n := p.n) (by omega) le
  have bound : ix < 2^32 := index_bound md hw' hi
  unfold treeGas at hg ⊢
  refine Triple.seq (index_spec hf ind hi hw hw' reg data fit (by omega) (by omega)
    (by omega)) ?_
  let m := memoryWrite mem 0x880 (wordBytes (w256 ix))
  have fw : 0x880+(wordBytes (w256 ix)).size ≤ mem.size := by rw [size_wordBytes]; omega
  have sz : m.size = mem.size := size_memoryWrite fw
  have frame : ItemFrame mem m := fun a x _ _ sep _ prev =>
    prev.memoryWrite_of_disjoint fw (by rw [size_wordBytes]; omega)
  have cur1 : Reg m 0x800 (off+j) :=
    cur.memoryWrite_of_disjoint fw (.inl (by rw [size_wordBytes]; decide))
  have ix1 : Reg m 0x880 ix := holds_memoryWrite fw
  rw [show pc+27+(maskWidth p.a).val+12 = pc+indexSize p by unfold indexSize; omega]
  refine Triple.seq (address_spec (mem := m) hf ad pos (by decide) (y := 0) (by decide)
    bound (frame.pos regs) rfl (by exact ⟨by decide, ix1⟩) hn le hlen key (by omega)
    (by omega) (by omega)) ?_
  rintro e ⟨b, he, sz1, k, address, keep⟩
  have aw : p.aw ≤ 32 := by unfold Plan.aw; split <;> decide
  have low (a : Nat) (x : ByteArray) (hi : a+x.size ≤ 0x19c0) :=
    keep a x (Nat.zero_le _) (.inl (by omega))
  have cur2 := low _ _ (by rw [size_wordBytes]; decide) cur1
  obtain ⟨e1, r1, he1⟩ := takeSig_spec (gas := gas-78-addrGas 3 0 0x880) take
    (by decide) (by omega) (by decide) (by omega) cur2 first lv (by omega) (by omega) e he
  rw [wc] at he1
  let x := (chunk.take p.n).toByteArray
  have sx : x.size = p.n := by unfold x; rw [List.size_toByteArray, lv]
  have fx : 0x1a00+x.size ≤ b.size := by omega
  have sz2 := (size_memoryWrite fx).trans sz1
  let w := wordBytes (w256 (off+j+p.n))
  have sw : w.size = 32 := size_wordBytes _
  have fcur : 0x800+w.size ≤ (memoryWrite b 0x1a00 x).size := by omega
  have sz3 := (size_memoryWrite fcur).trans sz2
  have stay : BeforePayload b (memoryWrite (memoryWrite b 0x1a00 x) 0x800 w) :=
    fun a v lo hi prev => (prev.memoryWrite_of_disjoint fx (.inl hi)).memoryWrite_of_disjoint
      fcur (.inr (by rw [size_wordBytes]; omega))
  have arg := hash_input le hlen
    (stay _ _ (by omega) (by rw [List.size_toByteArray, hlen]; omega) k)
    (stay _ _ (by omega) (by rw [List.size_toByteArray, address_length]; omega) address)
    ((holds_memoryWrite fx).memoryWrite_of_disjoint fcur (.inr (by rw [size_wordBytes]; decide)))
  have argLen : (seed ++ addr p u 3 0 ix ++ chunk.take p.n).length = p.n+p.aw+p.n := by
    rw [List.length_append, List.length_append, hlen, address_length, lv]
  let g := gas-78-addrGas 3 0 0x880-36
  obtain ⟨e2, r2, b2, he2, sz4, node, keep2⟩ := th_call_spec (gas := g) hf hc hb subr le hd
    arg argLen (by omega) (by omega) (by omega) (by unfold g; omega) e1 he1
  have pass (a : Nat) (v : ByteArray) (lo : 0x820 ≤ a) (hi : a+v.size ≤ 0x19c0)
      (sep : a+v.size ≤ 0x920 ∨ 0x940 ≤ a) (prev : Holds m a v) :=
    keep2 _ _ (by omega) sep (stay _ _ lo (by omega) (low _ _ hi prev))
  have frame2 : ItemFrame mem b2 := fun a x lo hi sep sep' prev =>
    pass a x lo hi (by omega) (frame a x lo hi sep sep' prev)
  have ix2 := pass _ _ (by decide) (by rw [size_wordBytes]; decide)
    (.inl (by rw [size_wordBytes]; decide)) ix1
  have cur3 := keep2 _ _ (by decide) (.inl (by rw [size_wordBytes]; decide))
    (holds_memoryWrite fcur)
  have paid : thGas p cost p.n + 1 + 14 + 9 + p.a*climbGas p cost 3 + 1 ≤ g := by
    unfold g; omega
  obtain ⟨e3, r3, he3⟩ := jumpdest (gas := g-thGas p cost p.n) l l' (by omega) e2 he2
  obtain ⟨e4, r4, he4⟩ := call_spec (gas := g-thGas p cost p.n-1) call
    (by omega) (by omega) e3 he3
  obtain ⟨-, -, dst, small, ⟨d,d'⟩⟩ := call
  obtain ⟨e5, r5, b5, g5, he5, upper, lower, sz5, cur5, root, keep5⟩ :=
    climb_spec (gas := g-thGas p cost p.n-1-14) (dst := w256 (fleaf+1+7))
      (v := th p seed u 3 0 ix (chunk.take p.n)) hf hd cl hb subr hn le hlen key
      (by decide) pos (frame2.pos regs) bound hw (by omega) tail ly (hash_length le _) node
      ix2 cur3 (frame2.depth depth) (by omega) (by omega) (by rw [toNat_w256 small]; exact dst)
      hr (by omega) e4 he4
  rw [toNat_w256 small] at he5
  obtain ⟨e6, r6, he6⟩ := jumpdest (gas := g5) d d' (by omega) e5 he5
  refine ⟨e6, r1.trans (r2.trans (r3.trans (r4.trans (r5.trans r6)))), b5, _, he6,
    by unfold g at *; omega, by unfold g at *; omega, ?_, ?_, root, ?_⟩
  · exact sz5.trans (sz4.trans (sz3.trans sz))
  · rw [← Nat.add_assoc, ← Nat.add_assoc]; exact cur5
  · intro a x lo hi sep sep' prev
    exact keep5 a x lo hi sep (by omega) (frame2 a x lo hi sep sep' prev)

def SaveLoopAt (c : ByteArray) (o base n count loop : Nat) : Prop :=
  SaveAt c o base n ∧ IncAt c (o+17) 0x8c0 1 ∧ BelowAt c (o+28) 0x8c0 count ∧
  JumpIfAt c (o+35) loop ∧ Dest c loop ∧ loop < 2^256

def ArrayFrame (base : Nat) (m b : ByteArray) : Prop :=
  ∀ a x, 0x820 ≤ a → a+x.size ≤ base → (a+x.size ≤ 0x880 ∨ 0x940 ≤ a) →
    Holds m a x → Holds b a x

variable {base n count loop : Nat} {xs ys : Bytes}

set_option maxHeartbeats 800000 in
theorem save_loop_spec (hf : .dencun ≤ fork) (h : SaveLoopAt code pc base n count loop)
    (lo : 0xb00 ≤ base) (room : base+i*n+n ≤ 0x19c0)
    (space : 0x2400 ≤ mem.size) (ha : mem.size % 32 = 0)
    (hi : i < count) (lim : count < 2^256) (hn : 0 < n) (le : n ≤ 32)
    (reg : Reg mem 0x8c0 i) (cur : Reg mem 0x800 off)
    (roots : Holds mem base xs.toByteArray) (size : xs.length = i*n)
    (node : Holds mem 0x920 ys.toByteArray) (len : ys.length = n)
    (hr : rest.length+4 ≤ STACK_LIMIT) (hg : 75 ≤ gas) :
    Hoare fork (At code msg pc rest mem gas st ss rd)
      (fun e => ∃ b, At code msg (if i+1 < count then loop else pc+39) rest b (gas-75)
        st ss rd e ∧ b.size = mem.size ∧ Reg b 0x8c0 (i+1) ∧ Reg b 0x800 off ∧
        Holds b base (xs ++ ys).toByteArray ∧ ArrayFrame base mem b) := by
  obtain ⟨save, inc, below, br, dest, fit⟩ := h
  have wc := wordCount_small hn le
  refine Triple.seq (saveAt_spec hf save (by omega) (by omega) ha reg node len hr (by omega)) ?_
  rw [wc]
  have fx : base+i*n+ys.toByteArray.size ≤ mem.size := by rw [List.size_toByteArray, len]; omega
  have sz := size_memoryWrite fx
  have reg' := reg.memoryWrite_of_disjoint fx (.inl (by rw [size_wordBytes]; omega))
  refine Triple.seq (inc_spec inc (by decide) reg' (by omega) (by omega)) ?_
  have fw : 0x8c0+(wordBytes (w256 (i+1))).size ≤
      (memoryWrite mem (base+i*n) ys.toByteArray).size := by rw [size_wordBytes, sz]; omega
  have next := holds_memoryWrite fw
  refine Triple.seq (below_spec below (by decide) next (by omega) (by omega)) ?_
  refine Triple.seq (jump_if_spec br dest fit (by omega) (by omega)) ?_
  have branch : (if lessThan (w256 (i+1)) (w256 count) = 0 then pc+39 else loop) =
      (if i+1 < count then loop else pc+39) := by
    rw [lessThan, toNat_w256 (by omega), toNat_w256 lim]
    split <;> simp
  refine Triple.of_imp fun _ he => ⟨_, ?_, (size_memoryWrite fw).trans sz, next, ?_, ?_, ?_⟩
  · rw [← branch, show gas-75 = gas-(29+3*1)-18-12-13 by omega]
    exact he
  · exact (cur.memoryWrite_of_disjoint fx (.inl (by rw [size_wordBytes]; omega))
      ).memoryWrite_of_disjoint fw (.inl (by rw [size_wordBytes]; decide))
  · rw [List.toByteArray_append]
    apply Holds.memoryWrite_of_disjoint _ fw (.inr (by rw [size_wordBytes]; omega))
    apply (roots.memoryWrite_of_disjoint fx (.inl (by rw [List.size_toByteArray, size]))).append
    rw [List.size_toByteArray, size]
    exact holds_memoryWrite fx
  · intro a x _ high sep prev
    exact (prev.memoryWrite_of_disjoint fx (.inl (by omega))).memoryWrite_of_disjoint fw
      (by rw [size_wordBytes]; omega)

theorem ArrayFrame.pos {m b : ByteArray} (f : ArrayFrame base m b)
    (lo : 0xb00 ≤ base) (regs : PosRegs m u) : PosRegs b u :=
  ⟨f _ _ (by decide) (by rw [size_wordBytes]; omega)
    (.inl (by rw [size_wordBytes]; decide)) regs.1,
   f _ _ (by decide) (by rw [size_wordBytes]; omega)
    (.inl (by rw [size_wordBytes]; decide)) regs.2.1,
   f _ _ (by decide) (by rw [size_wordBytes]; omega)
    (.inl (by rw [size_wordBytes])) regs.2.2⟩

theorem ArrayFrame.depth {m b : ByteArray} (f : ArrayFrame base m b)
    (lo : 0xb00 ≤ base) (d : Reg m 0x940 n) : Reg b 0x940 n :=
  f _ _ (by decide) (by rw [size_wordBytes]; omega) (.inr (by decide)) d

/-- The sum of `f i` over the first `k` indices. -/
def prefixSum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k+1 => prefixSum f k + f k

theorem prefixSum_succ (f : Nat → Nat) (k : Nat) :
    prefixSum f (k+1) = prefixSum f k + f k := rfl

theorem prefixSum_mono {f : Nat → Nat} {j k : Nat} (h : j ≤ k) :
    prefixSum f j ≤ prefixSum f k := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [prefixSum_succ]; omega

theorem prefixSum_const (c k : Nat) : prefixSum (fun _ => c) k = k*c := by
  induction k with
  | zero => rw [Nat.zero_mul]; rfl
  | succ k ih => rw [prefixSum_succ, ih, Nat.succ_mul]

set_option maxHeartbeats 900000 in
/-- The save loop whose round `i` costs at most `fee i` before its save, which costs 75. -/
theorem collect_fee_spec {cursor : Nat → Nat} {item : Nat → Bytes} {fee : Nat → Nat}
    (hf : .dencun ≤ fork) (h : SaveLoopAt code pc base n count loop)
    (lo : 0xb00 ≤ base) (room : base+count*n ≤ 0x19c0)
    (space : 0x2400 ≤ mem.size) (ha : mem.size % 32 = 0)
    (pos : 0 < count) (lim : count < 2^256) (hn : 0 < n) (le : n ≤ 32)
    (reg : Reg mem 0x8c0 0) (cur : Reg mem 0x800 (cursor 0))
    (hr : rest.length+4 ≤ STACK_LIMIT) (hg : prefixSum (fun i => fee i+75) count ≤ gas)
    (step : ∀ i, i < count → (item i).length = n ∧
      ∀ (m : ByteArray) (g : Nat), m.size = mem.size → ArrayFrame base mem m →
        Reg m 0x8c0 i → Reg m 0x800 (cursor i) → fee i ≤ g →
        Hoare fork (At code msg loop rest m g st ss rd)
          (fun e => ∃ b g', At code msg pc rest b g' st ss rd e ∧
            g' ≤ g ∧ g ≤ g'+fee i ∧ b.size = m.size ∧ Reg b 0x800 (cursor (i+1)) ∧
            Holds b 0x920 (item i).toByteArray ∧ ItemFrame m b)) :
    Hoare fork (At code msg loop rest mem gas st ss rd)
      (fun e => ∃ b g, At code msg (pc+39) rest b g st ss rd e ∧
        g ≤ gas ∧ gas ≤ g+prefixSum (fun i => fee i+75) count ∧ b.size = mem.size ∧
        Reg b 0x800 (cursor count) ∧
        Holds b base ((List.range count).flatMap item).toByteArray ∧
        ((List.range count).flatMap item).length = count*n ∧ ArrayFrame base mem b) := by
  let inv := fun i e => ∃ m g, At code msg (if i < count then loop else pc+39)
    rest m g st ss rd e ∧ g ≤ gas ∧ gas ≤ g+prefixSum (fun i => fee i+75) i ∧
    m.size = mem.size ∧ Reg m 0x8c0 i ∧ Reg m 0x800 (cursor i) ∧
    Holds m base ((List.range i).flatMap item).toByteArray ∧
    ((List.range i).flatMap item).length = i*n ∧ ArrayFrame base mem m
  suffices run : Hoare fork (inv 0) (inv count) by
    refine run.consequence (fun e he =>
      ⟨mem, gas, ?_, by omega, Nat.le_add_right _ _, rfl, reg, cur, ?_, ?_,
        fun _ _ _ _ _ x => x⟩) ?_
    · rwa [ite_eq_left pos]
    · exact holds_empty (by omega)
    · simp
    · rintro e ⟨b, g, he, upper, lower, sz, -, last, data, len, keep⟩
      rw [ite_eq_right (Nat.lt_irrefl _)] at he
      exact ⟨b, g, he, upper, lower, sz, last, data, len, keep⟩
  refine Triple.chain (F := inv) fun i hi => ?_
  rintro e ⟨m, g, he, upper, lower, sz, idx, off, prev, size, keep⟩
  rw [ite_eq_left hi] at he
  have fit : (i+1)*n ≤ count*n := Nat.mul_le_mul_right _ hi
  have paid := prefixSum_mono (f := fun i => fee i+75) (Nat.succ_le_of_lt hi)
  rw [Nat.succ_mul] at fit
  simp only [prefixSum_succ] at paid
  obtain ⟨len, body⟩ := step i hi
  obtain ⟨e', r1, b, g', he', less, spent, sz', next, node, keep'⟩ :=
    body m g sz keep idx off (by omega) e he
  have roots := keep' _ _ (by omega) (by rw [List.size_toByteArray, size]; omega)
    (.inr (by omega)) (.inr (by omega)) prev
  obtain ⟨last, r2, c, done, sz'', j, finalCur, data, frame⟩ :=
    save_loop_spec (gas := g') hf h lo (by omega) (by omega) (by omega) hi lim hn le
      (keep'.reg idx) next roots size node len hr (by omega) e' he'
  have eq : (List.range (i+1)).flatMap item = (List.range i).flatMap item ++ item i := by
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  refine ⟨last, r1.trans r2, c, _, done, by omega, ?_, sz''.trans (sz'.trans sz),
    j, finalCur, ?_, ?_, ?_⟩
  · simp only [prefixSum_succ]; omega
  · rw [eq]; exact data
  · rw [eq, List.length_append, size, len, Nat.succ_mul]
  · intro a x low high sep old
    exact frame a x low high sep
      (keep' a x low (by omega) (by omega) (by omega) (keep a x low high sep old))

/-- The save loop whose rounds all cost at most `fee` before their save. -/
theorem collect_spec {cursor : Nat → Nat} {item : Nat → Bytes} {fee : Nat}
    (hf : .dencun ≤ fork) (h : SaveLoopAt code pc base n count loop)
    (lo : 0xb00 ≤ base) (room : base+count*n ≤ 0x19c0)
    (space : 0x2400 ≤ mem.size) (ha : mem.size % 32 = 0)
    (pos : 0 < count) (lim : count < 2^256) (hn : 0 < n) (le : n ≤ 32)
    (reg : Reg mem 0x8c0 0) (cur : Reg mem 0x800 (cursor 0))
    (hr : rest.length+4 ≤ STACK_LIMIT) (hg : count*(fee+75) ≤ gas)
    (step : ∀ i, i < count → (item i).length = n ∧
      ∀ (m : ByteArray) (g : Nat), m.size = mem.size → ArrayFrame base mem m →
        Reg m 0x8c0 i → Reg m 0x800 (cursor i) → fee ≤ g →
        Hoare fork (At code msg loop rest m g st ss rd)
          (fun e => ∃ b g', At code msg pc rest b g' st ss rd e ∧
            g' ≤ g ∧ g ≤ g'+fee ∧ b.size = m.size ∧ Reg b 0x800 (cursor (i+1)) ∧
            Holds b 0x920 (item i).toByteArray ∧ ItemFrame m b)) :
    Hoare fork (At code msg loop rest mem gas st ss rd)
      (fun e => ∃ b g, At code msg (pc+39) rest b g st ss rd e ∧
        g ≤ gas ∧ gas ≤ g+count*(fee+75) ∧ b.size = mem.size ∧ Reg b 0x800 (cursor count) ∧
        Holds b base ((List.range count).flatMap item).toByteArray ∧
        ((List.range count).flatMap item).length = count*n ∧ ArrayFrame base mem b) := by
  have run := collect_fee_spec (gas := gas) (fee := fun _ => fee) hf h lo room space ha pos lim hn le reg cur
    hr (by rw [prefixSum_const]; exact hg) step
  rw [prefixSum_const] at run
  exact run

def moveWidth (n : Nat) : Fin 33 := if n < 256 then 1 else 2

def WideMoveAt (c : ByteArray) (o dst src n : Nat) : Prop :=
  let q := o+(1+(moveWidth n).val)
  PushAt c o (moveWidth n) n ∧ PushAt c q 2 src ∧ PushAt c (q+3) 2 dst ∧ ByteAt c (q+6) 0x5e

theorem wide_move_spec {src dst n : Nat} {xs : Bytes}
    (hf : .dencun ≤ fork) (h : WideMoveAt code pc dst src n)
    (hs : src < 2^256) (hd : dst < 2^256) (hn : n < 2^256)
    (data : Holds mem src xs.toByteArray) (len : xs.length = n)
    (space : dst+n ≤ mem.size) (ha : mem.size % 32 = 0)
    (hr : rest.length+3 ≤ STACK_LIMIT) (hg : 12+3*wordCount n ≤ gas) :
    Hoare fork (At code msg pc rest mem gas st ss rd)
      (At code msg (pc+(1+(moveWidth n).val)+7) rest (memoryWrite mem dst xs.toByteArray)
        (gas-(12+3*wordCount n)) st ss rd) := by
  obtain ⟨p, q, r, ⟨j, j'⟩⟩ := h
  have fit := data.1
  have read := data.2
  rw [List.size_toByteArray, len] at fit read
  have ex := extendMemory_eq_zero mem.size [(w256 src, w256 n), (w256 dst, w256 n)] (by
    intro b hb
    rw [ceil32_of_mod ha]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl <;> right <;> apply ceil32_le ha
    · rw [toNat_w256 hn, toNat_w256 hs]; exact fit
    · rw [toNat_w256 hn, toNat_w256 hd]; exact space)
  simp only [STACK_LIMIT] at hr
  refine Triple.seq (p.run (by unfold moveWidth; split <;> decide) (by omega) (by evm_room)) ?_
  refine Triple.seq (q.run (by decide) (by omega) (by evm_room)) ?_
  refine Triple.seq (r.run (by decide) (by omega) (by evm_room)) ?_
  refine Triple.seq (mcopy hf j j' (by rw [ex, toNat_w256 hn]; dsimp only; omega)) ?_
  rw [ex, memoryExtend_zero, toNat_w256 hn, toNat_w256 hd, toNat_w256 hs, read]
  dsimp only
  refine reshape rfl rfl ?_
  omega

def CompressAt (c : ByteArray) (o : Nat) (p : Plan) (t base len body label : Nat) : Prop :=
  AddressAt c o p t 0 0 ∧ WideMoveAt c (o+addrSize t 0 0) 0x1a00 base len ∧
  HashCall c (o+addrSize t 0 0+(1+(moveWidth len).val)+7) len body label ∧
  ByteAt c label 0x5b ∧ ByteAt c (label+1) 0x56

def compressGas (p : Plan) (cost : Nat → Nat → Nat) (t len : Nat) :=
  addrGas t 0 0 + (12+3*wordCount len) + thGas p cost len + 9

set_option maxHeartbeats 1000000 in
theorem compress_spec {dst : U256} {label len : Nat} (hf : .dencun ≤ fork)
    (hd : msg.data.size < 2^256) (h : CompressAt code pc p t base len body label)
    (hb : HashBody code p body entry)
    (subr : p.plusC = false → ShakeSubroutine code entry cost msg st ss rd)
    (hn : 10 ≤ p.n) (le : p.n ≤ 32) (hlen : seed.length = p.n)
    (key : Holds msg.data 0 seed.toByteArray) (pos : SmallPos u) (regs : PosRegs mem u)
    (ht : t < 256) (room : base+len ≤ 0x19c0) (fit : 0x1a00+len ≤ 0x2400)
    (src : Holds mem base xs.toByteArray) (size : xs.length = len)
    (space : 0x2400 ≤ mem.size) (ha : mem.size % 32 = 0)
    (hr : rest.length+23 ≤ STACK_LIMIT) (valid : Dest code dst.toNat)
    (hg : compressGas p cost t len ≤ gas) :
    Hoare fork (At code msg pc (dst :: rest) mem gas st ss rd)
      (fun e => ∃ b, At code msg dst.toNat rest b (gas-compressGas p cost t len) st ss rd e ∧
        b.size = mem.size ∧ Holds b 0x920 (th p seed u t 0 0 xs).toByteArray ∧
        ∀ a x, 0x800 ≤ a → a+x.size ≤ 0x19c0 → (a+x.size ≤ 0x920 ∨ 0x940 ≤ a) →
          Holds mem a x → Holds b a x) := by
  obtain ⟨ad, mv, hc, ⟨l,l'⟩, ⟨j,j'⟩⟩ := h
  have aw : p.aw ≤ 32 := by unfold Plan.aw; split <;> decide
  unfold compressGas at hg ⊢
  simp only [STACK_LIMIT] at hr
  refine Triple.seq (address_spec (y := 0) (z := 0) hf ad pos ht (by decide)
    (by decide) regs rfl rfl hn le hlen key (by omega) (by evm_room) (by omega)) ?_
  rintro e ⟨m, he, sz, k, address, keep⟩
  have source := keep _ _ (by omega) (.inl (by rw [List.size_toByteArray, size]; omega)) src
  obtain ⟨e1, r1, he1⟩ := wide_move_spec (gas := gas-addrGas t 0 0) hf mv (by omega)
    (by decide) (by omega) source size (by omega) (by omega) (by evm_room) (by omega) e he
  have fw : 0x1a00+xs.toByteArray.size ≤ m.size := by rw [List.size_toByteArray, size]; omega
  have sz1 := size_memoryWrite fw
  have arg := hash_input le hlen
    (k.memoryWrite_of_disjoint fw (.inl (by rw [List.size_toByteArray, hlen]; omega)))
    (address.memoryWrite_of_disjoint fw
      (.inl (by rw [List.size_toByteArray, address_length]; omega))) (holds_memoryWrite fw)
  have length : (seed ++ addr p u t 0 0 ++ xs).length = p.n+p.aw+len := by
    rw [List.length_append, List.length_append, hlen, address_length, size]
  let g := gas-addrGas t 0 0-(12+3*wordCount len)
  have budget : thGas p cost len + 9 ≤ g := by unfold g; omega
  obtain ⟨e2, r2, b, he2, sz2, out, keep2⟩ := th_call_spec (gas := g) hf hc hb subr le hd
    arg length (by omega) (by omega) (by evm_room) (by omega) e1 he1
  obtain ⟨e3, r3, he3⟩ := jumpdest (gas := g-thGas p cost len) l l' (by omega) e2 he2
  obtain ⟨e4, r4, he4⟩ := jump (gas := g-thGas p cost len-1) j j' (by omega) valid e3 he3
  rw [show gas - (addrGas t 0 0 + (12+3*wordCount len) + thGas p cost len + 9) =
    g-thGas p cost len-1-8 by unfold g; omega]
  refine ⟨e4, r1.trans (r2.trans (r3.trans r4)), b, he4, sz2.trans (sz1.trans sz), out, ?_⟩
  intro a x lo hi sep prev
  exact keep2 a x (by omega) sep
    ((keep a x (by omega) (.inl (by omega)) prev).memoryWrite_of_disjoint fw (.inl (by omega)))

def ZeroAt (c : ByteArray) (o a : Nat) : Prop :=
  ByteAt c o 0x5f ∧ WriteAt c (o+1) a

theorem zero_spec {a : Nat} (hf : .dencun ≤ fork) (h : ZeroAt code pc a)
    (bound : a < 2^256) (room : a+32 ≤ mem.size)
    (hr : rest.length+2 ≤ STACK_LIMIT) (hg : 8 ≤ gas) :
    Hoare fork (At code msg pc rest mem gas st ss rd)
      (At code msg (pc+5) rest (memoryWrite mem a (wordBytes (w256 0))) (gas-8) st ss rd) := by
  obtain ⟨⟨z,z'⟩, w⟩ := h
  refine Triple.seq (push0 (by evm_fork) z z' (by omega) (by omega)) ?_
  refine Triple.seq (wr_spec w bound room hr (by omega)) ?_
  rw [Nat.sub_sub]
  exact Triple.of_imp fun _ x => x

def ForsAt (c : ByteArray) (o : Nat) (p : Plan) (body fclimb fleaf back label : Nat) : Prop :=
  ByteAt c o 0x5b ∧ ZeroAt c (o+1) 0x8c0 ∧ PushAt c (o+6) 1 p.a ∧
  WriteAt c (o+8) 0x940 ∧ TreeAt c (o+12) p body fclimb fleaf ∧
  ClimbAt c fclimb p 3 body back ∧ SaveLoopAt c (fleaf+9) 0x1400 p.n p.k (o+12) ∧
  CompressAt c (fleaf+48) p 4 0x1400 (p.k*p.n) body label

def forsGas (p : Plan) (cost : Nat → Nat → Nat) :=
  18 + p.k*(treeGas p cost+75) + compressGas p cost 4 (p.k*p.n)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 3000 in
theorem fors_spec {dst : U256} {label : Nat} (hf : .dencun ≤ fork)
    (hd : msg.data.size < 2^256) (h : ForsAt code pc p body fclimb fleaf back label)
    (hb : HashBody code p body entry)
    (subr : p.plusC = false → ShakeSubroutine code entry cost msg st ss rd)
    (hn : 10 ≤ p.n) (le : p.n ≤ 32) (hlen : seed.length = p.n)
    (key : Holds msg.data 0 seed.toByteArray) (pos : SmallPos u) (regs : PosRegs mem u)
    (hk : 0 < p.k) (hk' : p.k ≤ 36) (hw : 0 < p.a) (hw' : p.a ≤ 14)
    (room : 0x1400+p.k*p.n ≤ 0x19c0)
    (data : Holds mem 0xa00 md.toByteArray) (bits : p.k*p.a ≤ 8*md.length)
    (mdLen : md.length ≤ 49) (src : Holds msg.data (3*p.n) sig.toByteArray)
    (length : p.k*(1+p.a)*p.n ≤ sig.length) (cur : Reg mem 0x800 (3*p.n))
    (space : 0x2400 ≤ mem.size) (ha : mem.size % 32 = 0)
    (hr : rest.length+24 ≤ STACK_LIMIT) (valid : Dest code dst.toNat)
    (hg : forsGas p cost ≤ gas) :
    Hoare fork (At code msg pc (dst :: rest) mem gas st ss rd)
      (fun e => ∃ b g, At code msg dst.toNat rest b g st ss rd e ∧
        g ≤ gas ∧ gas ≤ g+forsGas p cost ∧ b.size = mem.size ∧
        Reg b 0x800 (2*p.n+htStart p) ∧ PosRegs b u ∧
        Holds b 0x920 (fors p seed u md sig).toByteArray) := by
  obtain ⟨⟨a,a'⟩, zero, n, wr, tree, cl, save, compress⟩ := h
  unfold forsGas at hg ⊢
  simp only [STACK_LIMIT] at hr
  refine Triple.seq (jumpdest a a' (by omega)) ?_
  refine Triple.seq (zero_spec hf zero (by decide) (by omega) (by evm_room) (by omega)) ?_
  have fi : 0x8c0+(wordBytes (w256 0)).size ≤ mem.size := by rw [size_wordBytes]; omega
  have si := size_memoryWrite fi
  refine Triple.seq (n.run (by decide) (by omega) (by evm_room)) ?_
  refine Triple.seq (wr_spec wr (by decide) (by rw [si]; omega) (by evm_room) (by omega)) ?_
  let m := memoryWrite (memoryWrite mem 0x8c0 (wordBytes (w256 0))) 0x940 (wordBytes (w256 p.a))
  have fd : 0x940+(wordBytes (w256 p.a)).size ≤
      (memoryWrite mem 0x8c0 (wordBytes (w256 0))).size := by rw [size_wordBytes, si]; omega
  have sz : m.size = mem.size := (size_memoryWrite fd).trans si
  have keep (a : Nat) (x : ByteArray) (sep : a+x.size ≤ 0x8c0 ∨ 0x960 ≤ a)
      (old : Holds mem a x) : Holds m a x :=
    (old.memoryWrite_of_disjoint fi (by rw [size_wordBytes]; omega)).memoryWrite_of_disjoint fd
      (by rw [size_wordBytes]; omega)
  have regs' : PosRegs m u :=
    ⟨keep _ _ (.inl (by rw [size_wordBytes]; decide)) regs.1,
     keep _ _ (.inl (by rw [size_wordBytes]; decide)) regs.2.1,
     keep _ _ (.inl (by rw [size_wordBytes]; decide)) regs.2.2⟩
  let cursor := fun i => 3*p.n+i*(1+p.a)*p.n
  have cur' : Reg m 0x800 (cursor 0) := by
    simp only [cursor, Nat.zero_mul, Nat.add_zero]
    exact keep _ _ (.inl (by rw [size_wordBytes]; decide)) cur
  have reg : Reg m 0x8c0 0 := (holds_memoryWrite fi).memoryWrite_of_disjoint fd
    (.inl (by rw [size_wordBytes]; decide))
  have dep : Reg m 0x940 p.a := holds_memoryWrite fd
  have md' := keep _ _ (.inr (by decide)) data
  simp only [Nat.sub_sub, Nat.reduceAdd]
  refine Triple.seq (collect_spec (mem := m) (item := forsTree p seed u md sig)
    (cursor := cursor) (fee := treeGas p cost) hf save (by decide) room (by omega) (by omega)
    hk (by omega) (by omega) le reg cur' (by evm_room) (by omega) ?_) ?_
  · intro j hj
    refine ⟨climb_length le (hash_length le _) _ _ _ _ _ _, ?_⟩
    intro b g sz' frame idx current budget
    have d := frame _ _ (by decide) (by rw [List.size_toByteArray]; omega)
      (.inr (by decide)) md'
    exact tree_spec hf hd tree cl hb subr hn le hlen key pos (frame.pos (by decide) regs')
      (by omega) hw hw' idx (frame.depth (by decide) dep) d
      (Nat.le_trans (Nat.mul_le_mul_right _ hj) bits) src
      (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hj)) length)
      current (by omega) (by omega) (by evm_room) budget
  · rintro e ⟨b, g, he, upper, lower, sz', current, roots, len, frame⟩
    have r := frame.pos (by decide) regs'
    obtain ⟨last, path, b', done, sz'', out, safe⟩ := compress_spec (gas := g) hf hd compress
      hb subr hn le hlen key pos r (by decide) room (by omega) roots len
      (by omega) (by omega) (by evm_room) valid (by omega) e he
    rw [show cursor p.k = 2*p.n+htStart p from fors_cursor p] at current
    have pass : ArrayFrame 0x880 b b' := fun a x lo hi _ =>
      safe a x (by omega) (by omega) (.inl (by omega))
    refine ⟨last, path, b', _, done, by omega, by omega, sz''.trans (sz'.trans sz),
      safe _ _ (by decide) (by rw [size_wordBytes]; decide)
        (.inl (by rw [size_wordBytes]; decide)) current, ?_, out⟩
    exact ⟨pass _ _ (by decide) (by rw [size_wordBytes]; decide)
             (.inl (by rw [size_wordBytes]; decide)) r.1,
           pass _ _ (by decide) (by rw [size_wordBytes]; decide)
             (.inl (by rw [size_wordBytes]; decide)) r.2.1,
           pass _ _ (by decide) (by rw [size_wordBytes]) (.inl (by rw [size_wordBytes])) r.2.2⟩

set_option maxHeartbeats 5200000 in
theorem leanSphincs_fors_layout :
    ForsAt leanSphincsCode 252 (plan .leanSphincs) 1496 520 394 697 518 := by
  unfold leanSphincsCode
  simp only [ForsAt, ClimbAt, OrderAt, SiblingAt, MoveAt, JoinAt, ClimbTestAt,
      ZeroAt, TreeAt, IndexAt, indexSize, maskWidth, CallAt, GoAt, TakeAt, IncAt,
      ReadAt, WriteAt, SaveLoopAt, SaveAt, BelowAt, CompressAt, WideMoveAt, AddressAt,
      TagAt, KeyAt, ShiftAt, OperandAt, CdAt, HashCall, JumpIfAt, plan, tagSize, keySize,
      opSize, addrSize, Plan.aw, Nat.reduceEqDiff, Nat.reduceMul, Nat.reduceLT,
      Bool.false_eq_true, ↓reduceIte]
  repeat' first
      | with_reducible apply And.intro
      | exact byte_at_nat (by decide) (by decide +kernel)
      | exact push_at_nat (by decide) (by decide +kernel) (by decide +kernel)
      | exact NatCode.valid_of_walk (by decide +kernel) (by decide +kernel)
      | decide

end EvmShakeSlhDsa.SlhDsa.Proofs
