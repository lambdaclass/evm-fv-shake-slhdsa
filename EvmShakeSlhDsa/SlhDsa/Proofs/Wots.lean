import EvmShakeSlhDsa.SlhDsa.Proofs.Fors

namespace EvmShakeSlhDsa.SlhDsa.Proofs

open EthLib.Base EthLib.Execution EthLib.Execution.Evm EthLib.Execution.Evm.Logic
open EthLib.Cryptography.SlhDsa

variable {fork : Fork} {msg : Message fork} {st : State.TransactionState} {ss : Substate}
  {code mem rd : ByteArray} {pc gas : Nat} {rest : List U256}

variable {p : Plan} {cost : Nat → Nat → Nat} {body entry ret : Nat}
  {u : Pos} {seed path v : Bytes} {t idx j off height back : Nat}

variable {start : Nat} {message : Bytes}

def ChainTestAt (c : ByteArray) (o : Nat) : Prop :=
  ByteAt c o 0x5b ∧ BelowAt c (o+1) 0x8e0 15 ∧ ByteAt c (o+8) 0x15 ∧
  JumpIfAt c (o+9) (o+96) ∧ Dest c (o+96) ∧ o+96 < 2^256

def ChainAt (c : ByteArray) (o : Nat) (p : Plan) (body : Nat) : Prop :=
  ChainTestAt c o ∧ AddressAt c (o+13) p 0 0x8c0 0x8e0 ∧ MoveAt c (o+62) 0x1a00 0x920 p.n ∧
  HashCall c (o+71) p.n body (o+80) ∧ ByteAt c (o+80) 0x5b ∧
  IncAt c (o+81) 0x8e0 1 ∧ GoAt c (o+92) o ∧ ByteAt c (o+96) 0x5b

def chainGas (p : Plan) (cost : Nat → Nat → Nat) :=
  29 + addrGas 0 0x8c0 0x8e0 + 15 + thGas p cost p.n + 30

theorem chain_test_spec (h : ChainTestAt code pc) (reg : Reg mem 0x8e0 j)
    (hj : j ≤ 15) (hr : rest.length+2 ≤ STACK_LIMIT) (hg : 29 ≤ gas) :
    Hoare fork (At code msg pc rest mem gas st ss rd)
      (At code msg (if j < 15 then pc+13 else pc+96) rest mem (gas-29) st ss rd) := by
  obtain ⟨⟨a,a'⟩, below, ⟨b,b'⟩, br, dest, fit⟩ := h
  refine Triple.seq (jumpdest a a' (by omega)) ?_
  refine Triple.seq (below_spec below (by decide) reg hr (by omega)) ?_
  refine Triple.seq (iszero_rule b b' (by omega)) ?_
  refine Triple.seq (jump_if_spec br dest fit hr (by omega)) ?_
  rw [lessThan, toNat_w256 (by omega), toNat_w256 (by decide)]
  split <;> simp only [isZero, ↓reduceIte, BitVec.reduceEq, Nat.sub_sub, Nat.reduceAdd] <;>
    exact Triple.of_imp fun _ x => x

theorem ItemFrame.trans {a b c : ByteArray} (f : ItemFrame a b) (g : ItemFrame b c) :
    ItemFrame a c := fun x v l h p q prev => g x v l h p q (f x v l h p q prev)

set_option maxHeartbeats 1300000 in
theorem chain_round (hf : .dencun ≤ fork) (hd : msg.data.size < 2^256)
    (h : ChainAt code pc p body) (hb : HashBody code p body entry)
    (subr : p.plusC = false → ShakeSubroutine code entry cost msg st ss rd)
    (hn : 10 ≤ p.n) (le : p.n ≤ 32) (hlen : seed.length = p.n)
    (key : Holds msg.data 0 seed.toByteArray) (pos : SmallPos u) (regs : PosRegs mem u)
    (hi : i < 2^32) (hj : j < 15) (ir : Reg mem 0x8c0 i) (jr : Reg mem 0x8e0 j)
    (cur : Reg mem 0x800 off) (node : Holds mem 0x920 v.toByteArray) (lv : v.length = p.n)
    (space : 0x2400 ≤ mem.size) (ha : mem.size % 32 = 0)
    (hr : rest.length+22 ≤ STACK_LIMIT) (hg : chainGas p cost ≤ gas) :
    Hoare fork (At code msg pc rest mem gas st ss rd)
      (fun e => ∃ b, At code msg pc rest b (gas-chainGas p cost) st ss rd e ∧
        b.size = mem.size ∧ Reg b 0x8e0 (j+1) ∧ Reg b 0x800 off ∧
        Holds b 0x920 (th p seed u 0 i j v).toByteArray ∧ ItemFrame mem b) := by
  obtain ⟨test, ad, mv, hc, ⟨l,l'⟩, inc, go, -⟩ := h
  have aw : p.aw ≤ 32 := by unfold Plan.aw; split <;> decide
  unfold chainGas at hg ⊢
  refine Triple.seq (chain_test_spec test jr hj.le (by omega) (by omega)) ?_
  rw [ite_eq_left hj]
  refine Triple.seq (address_spec hf ad pos (by decide) hi (z := j) (by omega)
    regs (by exact ⟨by decide, ir⟩) (by exact ⟨by decide, jr⟩) hn le hlen key (by omega)
    (by omega) (by omega)) ?_
  rintro e ⟨m, he, sz, k, address, keep⟩
  have source := keep _ _ (by decide) (.inl (by rw [List.size_toByteArray, lv]; omega)) node
  obtain ⟨e1, r1, he1⟩ := move_spec (gas := gas-29-addrGas 0 0x8c0 0x8e0) hf mv (by decide)
    (by decide) (by omega) le source lv (by omega) (by omega) (by omega) (by omega) e he
  have fw : 0x1a00+v.toByteArray.size ≤ m.size := by rw [List.size_toByteArray, lv]; omega
  have sz1 := size_memoryWrite fw
  have arg := hash_input le hlen
    (k.memoryWrite_of_disjoint fw (.inl (by rw [List.size_toByteArray, hlen]; omega)))
    (address.memoryWrite_of_disjoint fw
      (.inl (by rw [List.size_toByteArray, address_length]; omega))) (holds_memoryWrite fw)
  have length : (seed ++ addr p u 0 i j ++ v).length = p.n+p.aw+p.n := by
    rw [List.length_append, List.length_append, hlen, address_length, lv]
  let g := gas-29-addrGas 0 0x8c0 0x8e0-15
  have paid : thGas p cost p.n + 30 ≤ g := by unfold g; omega
  obtain ⟨e2, r2, b, he2, sz2, out, keep2⟩ := th_call_spec (gas := g) hf hc hb subr le hd
    arg length (by omega) (by omega) hr (by omega) e1 he1
  have pass (a : Nat) (x : ByteArray) (lo : 0x800 ≤ a) (high : a+x.size ≤ 0x19c0)
      (sep : a+x.size ≤ 0x920 ∨ 0x940 ≤ a) (prev : Holds mem a x) :=
    keep2 a x (by omega) sep
      ((keep a x (by omega) (.inl (by omega)) prev).memoryWrite_of_disjoint fw (.inl (by omega)))
  have reg := pass _ _ (by decide) (by rw [size_wordBytes]; decide)
    (.inl (by rw [size_wordBytes]; decide)) jr
  obtain ⟨e3, r3, he3⟩ := jumpdest (gas := g-thGas p cost p.n) l l' (by omega) e2 he2
  obtain ⟨e4, r4, he4⟩ := inc_spec (gas := g-thGas p cost p.n-1) inc (by decide)
    reg (by omega) (by omega) e3 he3
  obtain ⟨e5, r5, he5⟩ := go_spec (gas := g-thGas p cost p.n-1-18) go
    (by omega) (by omega) e4 he4
  have fj : 0x8e0+(wordBytes (w256 (j+1))).size ≤ b.size := by rw [size_wordBytes]; omega
  rw [show gas - (29 + addrGas 0 0x8c0 0x8e0 + 15 + thGas p cost p.n + 30) =
    g-thGas p cost p.n-1-18-11 by unfold g; omega]
  refine ⟨e5, r1.trans (r2.trans (r3.trans (r4.trans r5))), _, he5,
    (size_memoryWrite fj).trans (sz2.trans (sz1.trans sz)), holds_memoryWrite fj, ?_,
    out.memoryWrite_of_disjoint fj (.inr (by rw [size_wordBytes]; decide)), ?_⟩
  · exact (pass _ _ (by decide) (by rw [size_wordBytes]; decide)
      (.inl (by rw [size_wordBytes]; decide)) cur).memoryWrite_of_disjoint fj
        (.inl (by rw [size_wordBytes]; decide))
  · intro a x lo high _ sep prev
    exact (pass a x (by omega) high (by omega) prev).memoryWrite_of_disjoint fj
      (by rw [size_wordBytes]; omega)

set_option maxHeartbeats 900000 in
theorem chain_spec (hf : .dencun ≤ fork) (hd : msg.data.size < 2^256)
    (h : ChainAt code pc p body) (hb : HashBody code p body entry)
    (subr : p.plusC = false → ShakeSubroutine code entry cost msg st ss rd)
    (hn : 10 ≤ p.n) (le : p.n ≤ 32) (hlen : seed.length = p.n)
    (key : Holds msg.data 0 seed.toByteArray) (pos : SmallPos u) (regs : PosRegs mem u)
    (hi : i < 2^32) (hs : start ≤ 15) (ir : Reg mem 0x8c0 i) (jr : Reg mem 0x8e0 start)
    (cur : Reg mem 0x800 off) (node : Holds mem 0x920 v.toByteArray) (lv : v.length = p.n)
    (space : 0x2400 ≤ mem.size) (ha : mem.size % 32 = 0)
    (hr : rest.length+22 ≤ STACK_LIMIT) (hg : (15-start)*chainGas p cost + 30 ≤ gas) :
    Hoare fork (At code msg pc rest mem gas st ss rd)
      (fun e => ∃ b, At code msg (pc+97) rest b (gas-((15-start)*chainGas p cost+30))
        st ss rd e ∧ b.size = mem.size ∧ Reg b 0x800 off ∧
        Holds b 0x920 (chainValue p seed u i start (15-start) v).toByteArray ∧
        ItemFrame mem b) := by
  let value := fun k => chainValue p seed u i start k v
  let inv := fun k e => ∃ b, At code msg pc rest b (gas-k*chainGas p cost) st ss rd e ∧
    b.size = mem.size ∧ Reg b 0x8e0 (start+k) ∧ Reg b 0x800 off ∧
    Holds b 0x920 (value k).toByteArray ∧ ItemFrame mem b
  have loop : Hoare fork (inv 0) (inv (15-start)) := by
    refine Triple.chain (F := inv) fun k hk => ?_
    rintro e ⟨b, he, sz, j, current, data, keep⟩
    have length : (value k).length = p.n := by
      cases k with
      | zero => exact lv
      | succ k => unfold value; rw [chain_step]; exact hash_length le _
    have paid : (k+1)*chainGas p cost ≤ (15-start)*chainGas p cost := Nat.mul_le_mul_right _ hk
    rw [Nat.succ_mul] at paid
    obtain ⟨e', path, b', he', sz', j', current', out, keep'⟩ :=
      chain_round (gas := gas-k*chainGas p cost) hf hd h hb subr hn le hlen key pos
        (keep.pos regs) hi (by omega) (keep.reg ir) j current data length
        (by omega) (by omega) hr (by omega) e he
    refine ⟨e', path, b', ?_, sz'.trans sz, j', current', ?_, keep.trans keep'⟩
    · rw [Nat.succ_mul, ← Nat.sub_sub]; exact he'
    · unfold value; rw [chain_step]; exact out
  refine Triple.seq (loop.consequence (P' := At code msg pc rest mem gas st ss rd)
    (Q' := inv (15-start)) (fun e he =>
      ⟨mem, by simpa only [Nat.zero_mul, Nat.sub_zero] using he, rfl, jr, cur, node,
        fun _ _ _ _ _ _ x => x⟩) (fun _ x => x)) ?_
  rintro e ⟨b, he, sz, j, current, data, keep⟩
  rw [Nat.add_sub_of_le hs] at j
  obtain ⟨e', r1, he'⟩ := chain_test_spec (gas := gas-(15-start)*chainGas p cost)
    h.1 j (by decide) (by omega) (by omega) e he
  rw [ite_eq_right (Nat.lt_irrefl _)] at he'
  obtain ⟨-, -, -, -, -, -, -, ⟨a,a'⟩⟩ := h
  obtain ⟨last, r2, run⟩ := jumpdest (gas := gas-(15-start)*chainGas p cost-29)
    a a' (by omega) e' he'
  simp only [Nat.sub_sub] at run
  exact ⟨last, r1.trans r2, b, run, sz, current, data, keep⟩

def WotsItemAt (c : ByteArray) (o : Nat) (p : Plan) (body : Nat) : Prop :=
  ByteAt c o 0x5b ∧ DigitAt c (o+1) ∧ WriteAt c (o+30) 0x8e0 ∧
  TakeAt c (o+34) 0x920 p.n ∧ ChainAt c (o+55) p body

/-- The gas of one chain whose digit is `d`: it takes the `15-d` steps left to the end. -/
def wotsItemGas (p : Plan) (cost : Nat → Nat → Nat) (d : Nat) := 97 + (15-d)*chainGas p cost + 30

def skipBytes (p : Plan) : Nat := if p.plusC then 4 else 0

def wotsItem (p : Plan) (seed : Bytes) (u : Pos) (sig digits : Bytes) (i : Nat) :=
  chainEnd p seed u sig (baseDigit digits 4 i, i)

def wotsOffset (p : Plan) (off i : Nat) := off + (skipBytes p + i*p.n)

theorem digit_bound (xs : Bytes) (i : Nat) : baseDigit xs 4 i ≤ 15 :=
  Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0 < 16))

/-- The chain steps that the first `k` digits of `xs` take. -/
def chainSteps (xs : Bytes) (k : Nat) := prefixSum (fun i => 15 - baseDigit xs 4 i) k

/-- Each digit and its steps make 15. -/
theorem chainSteps_add (xs : Bytes) (k : Nat) : chainSteps xs k + digitSum xs k = 15*k := by
  induction k with
  | zero => simp [chainSteps, prefixSum, digitSum]
  | succ k ih =>
    have h := digit_bound xs k
    simp only [chainSteps, prefixSum_succ] at ih ⊢
    rw [digitSum_succ]
    omega

/-- The gas of the first `k` chains with their saves: 202 each, plus their steps. -/
theorem items_gas (p : Plan) (cost : Nat → Nat → Nat) (xs : Bytes) (k : Nat) :
    prefixSum (fun i => wotsItemGas p cost (baseDigit xs 4 i) + 75) k =
      k*202 + chainSteps xs k * chainGas p cost := by
  induction k with
  | zero => simp [chainSteps, prefixSum]
  | succ k ih =>
    simp only [prefixSum_succ, chainSteps, wotsItemGas] at ih ⊢
    have := Nat.add_mul (prefixSum (fun i => 15 - baseDigit xs 4 i) k) (15 - baseDigit xs 4 k)
      (chainGas p cost)
    omega

theorem wots_slice {i : Nat} {sig : Bytes} (hi : i < p.chains) (len : wotsBytes p ≤ sig.length) :
    skipBytes p+i*p.n+p.n ≤ sig.length := by
  have fit : (i+1)*p.n ≤ p.chains*p.n := Nat.mul_le_mul_right _ hi
  rw [Nat.succ_mul] at fit
  unfold wotsBytes at len
  unfold skipBytes
  omega

variable {sig digits : Bytes} {i : Nat}

theorem wots_item_length (hi : i < p.chains) (le : p.n ≤ 32) (len : wotsBytes p ≤ sig.length) :
    (wotsItem p seed u sig digits i).length = p.n := by
  have fit := wots_slice hi len
  unfold skipBytes at fit
  simp only [wotsItem, chainEnd]
  cases 15-baseDigit digits 4 i with
  | zero =>
    simp only [chainValue, List.range'_zero, List.foldl_nil, slice,
      List.length_take, List.length_drop]
    omega
  | succ k => rw [chain_step]; exact hash_length le _

set_option maxHeartbeats 1300000 in
set_option maxRecDepth 3000 in
theorem wots_item_spec (hf : .dencun ≤ fork) (hd : msg.data.size < 2^256)
    (h : WotsItemAt code pc p body) (hb : HashBody code p body entry)
    (subr : p.plusC = false → ShakeSubroutine code entry cost msg st ss rd)
    (hn : 10 ≤ p.n) (le : p.n ≤ 32) (hlen : seed.length = p.n)
    (key : Holds msg.data 0 seed.toByteArray) (pos : SmallPos u) (regs : PosRegs mem u)
    (hi : i < p.chains) (fit : p.chains ≤ 2*digits.length) (ds : digits.length ≤ 64)
    (data : Holds mem 0xa80 digits.toByteArray)
    (src : Holds msg.data off sig.toByteArray) (len : wotsBytes p ≤ sig.length)
    (ir : Reg mem 0x8c0 i) (cur : Reg mem 0x800 (wotsOffset p off i))
    (space : 0x2400 ≤ mem.size) (ha : mem.size % 32 = 0)
    (hr : rest.length+22 ≤ STACK_LIMIT) (hg : wotsItemGas p cost (baseDigit digits 4 i) ≤ gas) :
    Hoare fork (At code msg pc rest mem gas st ss rd)
      (fun e => ∃ b g, At code msg (pc+152) rest b g st ss rd e ∧
        g ≤ gas ∧ gas ≤ g+wotsItemGas p cost (baseDigit digits 4 i) ∧ b.size = mem.size ∧
        Reg b 0x800 (wotsOffset p off (i+1)) ∧
        Holds b 0x920 (wotsItem p seed u sig digits i).toByteArray ∧ ItemFrame mem b) := by
  obtain ⟨⟨a,a'⟩, d, wr, take, chain⟩ := h
  let val := baseDigit digits 4 i
  have bound : val ≤ 15 := digit_bound digits i
  let j := skipBytes p+i*p.n
  let part := slice sig j p.n
  have fs : j+p.n ≤ sig.length := wots_slice hi len
  have lp : part.length = p.n := by
    unfold part slice; rw [List.length_take, List.length_drop]; omega
  have room := src.1
  rw [List.size_toByteArray] at room
  have first := holds_slice (i := j) (n := p.n) src (by omega)
  have wc := wordCount_small (n := p.n) (by omega) le
  have same : (15-val)*chainGas p cost = (15-baseDigit digits 4 i)*chainGas p cost := rfl
  unfold wotsItemGas at hg ⊢
  refine Triple.seq (jumpdest a a' (by omega)) ?_
  refine Triple.seq (digit_spec hf d ir data (by omega) ds (by omega) (by omega) (by omega)) ?_
  refine Triple.seq (wr_spec wr (by decide) (by omega) (by omega) (by omega)) ?_
  let m := memoryWrite mem 0x8e0 (wordBytes (w256 val))
  have fj : 0x8e0+(wordBytes (w256 val)).size ≤ mem.size := by rw [size_wordBytes]; omega
  have sz : m.size = mem.size := size_memoryWrite fj
  have cur' : Reg m 0x800 (off+j) :=
    cur.memoryWrite_of_disjoint fj (.inl (by rw [size_wordBytes]; decide))
  refine Triple.seq (takeSig_spec (mem := m) (xs := part) take (by decide) (by omega)
    (by decide) (by omega) cur' first lp (by omega) (by omega)) ?_
  have fx : 0x920+part.toByteArray.size ≤ m.size := by rw [List.size_toByteArray, lp]; omega
  have sz' := size_memoryWrite fx
  have fw : 0x800+(wordBytes (w256 (off+j+p.n))).size ≤
      (memoryWrite m 0x920 part.toByteArray).size := by rw [size_wordBytes]; omega
  let b := memoryWrite (memoryWrite m 0x920 part.toByteArray) 0x800 (wordBytes (w256 (off+j+p.n)))
  have size : b.size = mem.size := (size_memoryWrite fw).trans (sz'.trans sz)
  have stay (a : Nat) (x : ByteArray) (lo : 0x820 ≤ a) (sep : a+x.size ≤ 0x920 ∨ 0x940 ≤ a)
      (old : Holds m a x) : Holds b a x :=
    (old.memoryWrite_of_disjoint fx (by rw [List.size_toByteArray, lp]; omega)
      ).memoryWrite_of_disjoint fw (.inr (by rw [size_wordBytes]; omega))
  have keep : ItemFrame mem b := fun a x lo _ _ sep old => stay a x lo (by omega)
    (old.memoryWrite_of_disjoint fj (by rw [size_wordBytes]; omega))
  have jr : Reg b 0x8e0 val := stay _ _ (by decide) (.inl (by rw [size_wordBytes]; decide))
    (holds_memoryWrite fj)
  have node : Holds b 0x920 part.toByteArray := (holds_memoryWrite fx).memoryWrite_of_disjoint fw
    (.inr (by rw [size_wordBytes]; decide))
  rw [wc]
  refine Triple.seq (chain_spec (mem := b) hf hd chain hb subr hn le hlen key pos
    (keep.pos regs) (by omega) bound (keep.reg ir) jr (holds_memoryWrite fw) node lp
    (by omega) (by omega) hr (by omega)) ?_
  refine Triple.of_imp fun _ ⟨m', he, sz'', current, out, frame⟩ =>
    ⟨m', _, he, by omega, by omega, sz''.trans size, ?_, out, keep.trans frame⟩
  rw [wotsOffset, Nat.succ_mul, ← Nat.add_assoc, ← Nat.add_assoc]
  rw [Nat.add_assoc off]
  exact current

theorem wots_roots (hp : p.chains = 2*p.n + (if p.plusC then 0 else 3))
    (len : (encoded p seed u message sig).length = p.n)
    (good : p.plusC = true → digitSum (encoded p seed u message sig) (2*p.n) = 375) :
    wots p seed u message sig = some (th p seed u 1 0 0
      ((List.range p.chains).flatMap (wotsItem p seed u sig (digitBytes p
        (encoded p seed u message sig))))) := by
  let f := baseDigit (digitBytes p (encoded p seed u message sig)) 4
  have eq : (wotsDigits p (encoded p seed u message sig)).zipIdx =
      (List.range p.chains).map (fun i => (f i, i)) := by
    rw [← read_wots_digits len hp]
    apply List.ext_getElem (by simp)
    intro i h1 h2
    simp only [List.getElem_zipIdx, List.getElem_map, List.getElem_range, Nat.zero_add, f]
  rw [wots_of_good_sum good, eq, List.flatMap_map]
  rfl

def WotsLoopAt (c : ByteArray) (o : Nat) (p : Plan) (body label : Nat) : Prop :=
  ZeroAt c o 0x8c0 ∧ WotsItemAt c (o+5) p body ∧
  SaveLoopAt c (o+157) 0xb00 p.n p.chains (o+5) ∧
  CompressAt c (o+196) p 1 0xb00 (p.chains*p.n) body label

/-- At most the chain steps of one WOTS signature: the digits of `leanSPHINCS` must sum to 375. -/
def stepBound (p : Plan) := if p.plusC then 15*p.chains - 375 else 15*p.chains

def wotsLoopGas (p : Plan) (cost : Nat → Nat → Nat) :=
  8 + p.chains*202 + stepBound p*chainGas p cost + compressGas p cost 1 (p.chains*p.n)

def WotsFinish (p : Plan) (seed : Bytes) (u : Pos) (sig digits : Bytes) :=
  th p seed u 1 0 0 ((List.range p.chains).flatMap (wotsItem p seed u sig digits))

variable {label : Nat} {dst : U256}

set_option maxHeartbeats 1300000 in
theorem wots_loop_spec (hf : .dencun ≤ fork) (hd : msg.data.size < 2^256)
    (h : WotsLoopAt code pc p body label) (hb : HashBody code p body entry)
    (subr : p.plusC = false → ShakeSubroutine code entry cost msg st ss rd)
    (hn : 10 ≤ p.n) (le : p.n ≤ 32) (hlen : seed.length = p.n)
    (key : Holds msg.data 0 seed.toByteArray) (pos : SmallPos u) (regs : PosRegs mem u)
    (nc : 0 < p.chains) (fit : p.chains ≤ 2*digits.length) (ds : digits.length ≤ 64)
    (room : 0xb00+p.chains*p.n ≤ 0x1400) (data : Holds mem 0xa80 digits.toByteArray)
    (steps : chainSteps digits p.chains ≤ stepBound p)
    (src : Holds msg.data off sig.toByteArray) (len : wotsBytes p ≤ sig.length)
    (cur : Reg mem 0x800 (off+skipBytes p)) (dep : Reg mem 0x940 height)
    (space : 0x2400 ≤ mem.size) (ha : mem.size % 32 = 0)
    (hr : rest.length+23 ≤ STACK_LIMIT) (valid : Dest code dst.toNat)
    (hg : wotsLoopGas p cost ≤ gas) :
    Hoare fork (At code msg pc (dst :: rest) mem gas st ss rd)
      (fun e => ∃ b g, At code msg dst.toNat rest b g st ss rd e ∧
        g ≤ gas ∧ gas ≤ g+wotsLoopGas p cost ∧ b.size = mem.size ∧
        Reg b 0x800 (off+wotsBytes p) ∧ PosRegs b u ∧ Reg b 0x940 height ∧
        Holds b 0x920 (WotsFinish p seed u sig digits).toByteArray) := by
  obtain ⟨zero, item, save, compress⟩ := h
  have total := items_gas p cost digits p.chains
  have bound := Nat.mul_le_mul_right (chainGas p cost) steps
  unfold wotsLoopGas at hg ⊢
  simp only [STACK_LIMIT] at hr
  refine Triple.seq (zero_spec hf zero (by decide) (by omega) (by evm_room) (by omega)) ?_
  let m := memoryWrite mem 0x8c0 (wordBytes (w256 0))
  have fi : 0x8c0+(wordBytes (w256 0)).size ≤ mem.size := by rw [size_wordBytes]; omega
  have sz : m.size = mem.size := size_memoryWrite fi
  have before : ArrayFrame 0xb00 mem m := fun a x _ _ sep old =>
    old.memoryWrite_of_disjoint fi (by rw [size_wordBytes]; omega)
  have cur' : Reg m 0x800 (wotsOffset p off 0) := by
    simp only [wotsOffset, Nat.zero_mul, Nat.add_zero]
    exact cur.memoryWrite_of_disjoint fi (.inl (by rw [size_wordBytes]; decide))
  have reg : Reg m 0x8c0 0 := holds_memoryWrite fi
  have d := before _ _ (by decide) (by rw [List.size_toByteArray]; omega) (.inr (by decide)) data
  have r := before.pos (by decide) regs
  have depth := before.depth (by decide) dep
  refine Triple.seq (collect_fee_spec (mem := m) (item := wotsItem p seed u sig digits)
    (cursor := wotsOffset p off) (fee := fun i => wotsItemGas p cost (baseDigit digits 4 i)) hf save (by decide) (by omega)
    (by omega) (by omega) nc (by omega) (by omega) le reg cur' (by evm_room) (by omega) ?_) ?_
  · intro j hj
    refine ⟨wots_item_length hj le len, ?_⟩
    intro b g sz' frame idx current budget
    have d' := frame _ _ (by decide) (by rw [List.size_toByteArray]; omega) (.inr (by decide)) d
    exact wots_item_spec hf hd item hb subr hn le hlen key pos (frame.pos (by decide) r)
      hj fit ds d' src len idx current (by omega) (by omega) (by evm_room) budget
  · rintro e ⟨b, g, he, upper, lower, sz', current, roots, len, frame⟩
    have r' := frame.pos (by decide) r
    obtain ⟨last, path, b', done, sz'', out, safe⟩ := compress_spec (gas := g) hf hd compress
      hb subr hn le hlen key pos r' (by decide) (by omega) (by omega) roots len
      (by omega) (by omega) (by evm_room) valid (by omega) e he
    rw [wotsOffset, Nat.add_comm (skipBytes p)] at current
    have pass : ArrayFrame 0xb00 b b' := fun a x lo hi sep =>
      safe a x (by omega) (by omega) (by omega)
    exact ⟨last, path, b', _, done, by omega, by omega, sz''.trans (sz'.trans sz),
      safe _ _ (by decide) (by rw [size_wordBytes]; decide)
        (.inl (by rw [size_wordBytes]; decide)) current,
      pass.pos (by decide) r', pass.depth (by decide) (frame.depth (by decide) depth), out⟩

def EncodeAt (c : ByteArray) (o body : Nat) : Prop :=
  AddressAt c o (plan .leanSphincs) 7 0 0 ∧ MoveAt c (o+56) 0x1a00 0x920 20 ∧
  TakeAt c (o+65) 0x1a14 4 ∧ HashCall c (o+86) 24 body (o+95) ∧ ByteAt c (o+95) 0x5b

def encodeGas (cost : Nat → Nat → Nat) :=
  addrGas 7 0 0 + 15 + 36 + thGas (plan .leanSphincs) cost 24 + 1

set_option maxHeartbeats 1300000 in
set_option maxRecDepth 3500 in
theorem encode_spec (hf : .dencun ≤ fork) (hd : msg.data.size < 2^256)
    (h : EncodeAt code pc body) (hb : HashBody code (plan .leanSphincs) body entry)
    (cost : Nat → Nat → Nat) (hlen : seed.length = 20)
    (key : Holds msg.data 0 seed.toByteArray) (pos : SmallPos u) (regs : PosRegs mem u)
    (src : Holds msg.data off sig.toByteArray) (len : 4 ≤ sig.length)
    (cur : Reg mem 0x800 off) (dep : Reg mem 0x940 height)
    (node : Holds mem 0x920 message.toByteArray) (lv : message.length = 20)
    (space : 0x2400 ≤ mem.size) (ha : mem.size % 32 = 0)
    (hr : rest.length+22 ≤ STACK_LIMIT) (hg : encodeGas cost ≤ gas) :
    Hoare fork (At code msg pc rest mem gas st ss rd)
      (fun e => ∃ b, At code msg (pc+96) rest b (gas-encodeGas cost) st ss rd e ∧
        b.size = mem.size ∧ Reg b 0x800 (off+4) ∧ PosRegs b u ∧ Reg b 0x940 height ∧
        Holds b 0x920 (encoded (plan .leanSphincs) seed u message sig).toByteArray) := by
  obtain ⟨ad, mv, take, hc, ⟨l,l'⟩⟩ := h
  have room := src.1
  rw [List.size_toByteArray] at room
  have first := holds_take src 4
  have size : (sig.take 4).length = 4 := by rw [List.length_take]; omega
  unfold encodeGas at hg ⊢
  refine Triple.seq (address_spec (y := 0) (z := 0) hf ad pos (by decide)
    (by decide) (by decide) regs rfl rfl (by decide) (by decide) hlen key (by omega)
    (by omega) (by omega)) ?_
  rintro e ⟨m, he, sz, k, address, keep⟩
  have low (a : Nat) (x : ByteArray) (hi : a+x.size ≤ 0x19d6) (prev : Holds mem a x) :=
    keep a x (Nat.zero_le _) (.inl hi) prev
  have source := low _ _ (by rw [List.size_toByteArray, lv]; decide) node
  obtain ⟨e1, r1, he1⟩ := move_spec (gas := gas-addrGas 7 0 0) hf mv (by decide) (by decide)
    (by decide) (by decide) source lv (by omega) (by omega) (by omega) (by omega) e he
  have fx : 0x1a00+message.toByteArray.size ≤ m.size := by rw [List.size_toByteArray, lv]; omega
  have sx := size_memoryWrite fx
  have current := (low _ _ (by rw [size_wordBytes]; decide) cur).memoryWrite_of_disjoint fx
    (.inl (by rw [size_wordBytes]; decide))
  obtain ⟨e2, r2, he2⟩ := takeSig_spec (gas := gas-addrGas 7 0 0-15) take (by decide)
    (by omega) (by decide) (by omega) current first size (by omega)
    (by rw [wordCount_small (by decide) (by decide)]; omega) e1 he1
  rw [wordCount_small (by decide) (by decide)] at he2
  have fy : 0x1a14+(sig.take 4).toByteArray.size ≤
      (memoryWrite m 0x1a00 message.toByteArray).size := by rw [List.size_toByteArray, size]; omega
  have sy := size_memoryWrite fy
  let m' := memoryWrite (memoryWrite m 0x1a00 message.toByteArray) 0x1a14 (sig.take 4).toByteArray
  have mid : m'.size = mem.size := sy.trans (sx.trans sz)
  have fw : 0x800+(wordBytes (w256 (off+4))).size ≤ m'.size := by rw [size_wordBytes]; omega
  let b := memoryWrite m' 0x800 (wordBytes (w256 (off+4)))
  have sb : b.size = mem.size := (size_memoryWrite fw).trans mid
  have stay : BeforePayload m b := fun a x lo hi prev =>
    ((prev.memoryWrite_of_disjoint fx (.inl hi)).memoryWrite_of_disjoint fy
      (.inl (by omega))).memoryWrite_of_disjoint fw (.inr (by rw [size_wordBytes]; omega))
  have payload : Holds b 0x1a00 (message ++ sig.take 4).toByteArray := by
    rw [List.toByteArray_append]
    apply Holds.memoryWrite_of_disjoint _ fw (.inr (by rw [size_wordBytes]; decide))
    apply ((holds_memoryWrite fx).memoryWrite_of_disjoint fy
      (.inl (by rw [List.size_toByteArray, lv]))).append
    rw [List.size_toByteArray, lv]
    exact holds_memoryWrite fy
  have arg := hash_input (by decide) hlen
    (stay _ _ (by decide) (by rw [List.size_toByteArray, hlen]; decide) k)
    (stay _ _ (by decide) (by rw [List.size_toByteArray, address_length]; decide) address) payload
  have argLen : (seed ++ addr (plan .leanSphincs) u 7 0 0 ++ (message ++ sig.take 4)).length =
      20+22+24 := by
    rw [List.length_append, List.length_append, List.length_append, hlen, address_length, lv, size]
    rfl
  let g := gas-addrGas 7 0 0-15-36
  have paid : thGas (plan .leanSphincs) cost 24 + 1 ≤ g := by unfold g; omega
  obtain ⟨e3, r3, b', he3, sz3, out, frame⟩ :=
    th_call_spec (gas := g) (cost := cost) (mem := b) hf hc hb (by intro h; cases h)
      (by decide) hd arg argLen (by rw [argLen]; decide) (by omega) hr (by omega) e2 he2
  obtain ⟨last, r4, done⟩ := jumpdest (gas := g-thGas (plan .leanSphincs) cost 24)
    l l' (by omega) e3 he3
  have pass : ArrayFrame 0xb00 mem b' := fun a x lo hi sep prev =>
    frame a x (by omega) (by omega) (stay a x lo (by omega) (low a x (by omega) prev))
  rw [show gas - (addrGas 7 0 0 + 15 + 36 + thGas (plan .leanSphincs) cost 24 + 1) =
    g-thGas (plan .leanSphincs) cost 24-1 by unfold g; omega]
  exact ⟨last, r1.trans (r2.trans (r3.trans r4)), b', done, sz3.trans sb,
    frame _ _ (by decide) (.inl (by rw [size_wordBytes]; decide)) (holds_memoryWrite fw),
    pass.pos (by decide) regs, pass.depth (by decide) dep, out⟩

def PrepareAt (c : ByteArray) (o : Nat) (p : Plan) (body reject loop : Nat) : Prop :=
  (p = plan .leanSphincs ∧ EncodeAt c o body ∧ InitAt c (o+96) 20 ∧
    SumLoopAt c (o+115) 40 ∧ o+115 < 2^256 ∧ SumAt c (o+176) reject ∧
    RejectAt c reject ∧ reject < 2^256 ∧ loop = o+189) ∨
  (p.plusC = false ∧ InitAt c o p.n ∧ SumLoopAt c (o+19) (2*p.n) ∧ o+19 < 2^256 ∧
    ChecksumAt c (o+80) p.n ∧ loop = o+95)

def prepGas (p : Plan) (cost : Nat → Nat → Nat) :=
  if p.plusC then encodeGas cost + 4592 else 55+226*p.n

def GoodSum (p : Plan) (xs : Bytes) : Prop := p.plusC = true → digitSum xs (2*p.n) = 375

variable {reject loop : Nat}

set_option maxHeartbeats 1300000 in
theorem prepare_spec (hf : .dencun ≤ fork) (hd : msg.data.size < 2^256)
    (h : PrepareAt code pc p body reject loop) (hb : HashBody code p body entry)
    (hn : 10 ≤ p.n) (le : p.n ≤ 32) (hlen : seed.length = p.n)
    (key : Holds msg.data 0 seed.toByteArray) (pos : SmallPos u) (regs : PosRegs mem u)
    (src : Holds msg.data off sig.toByteArray) (len : wotsBytes p ≤ sig.length)
    (cur : Reg mem 0x800 off) (dep : Reg mem 0x940 height)
    (node : Holds mem 0x920 message.toByteArray) (lv : message.length = p.n)
    (space : 0x2400 ≤ mem.size) (ha : mem.size % 32 = 0)
    (hr : rest.length+22 ≤ STACK_LIMIT) (hg : prepGas p cost ≤ gas) :
    Hoare fork (At code msg pc rest mem gas st ss rd) (fun e =>
      (wots p seed u message sig = none ∧
        Halted false (wordBytes 0) (gas-prepGas p cost) st ss e) ∨
      ∃ b g, At code msg loop rest b g st ss rd e ∧ g ≤ gas ∧ gas ≤ g+prepGas p cost ∧
        b.size = mem.size ∧ Reg b 0x800 (off+skipBytes p) ∧ PosRegs b u ∧ Reg b 0x940 height ∧
        GoodSum p (encoded p seed u message sig) ∧
        Holds b 0xa80 (digitBytes p (encoded p seed u message sig)).toByteArray) := by
  rcases h with ⟨rfl, enc, init, sum, bound, test, bad, fit, rfl⟩ |
    ⟨hp, init, sum, bound, cs, rfl⟩
  · rw [show prepGas (plan .leanSphincs) cost = encodeGas cost + 4592 from rfl] at hg ⊢
    refine Triple.seq (encode_spec hf hd enc hb cost hlen key pos regs src
      (Nat.le_trans (by decide : 4 ≤ wotsBytes (plan .leanSphincs)) len)
      cur dep node lv space ha hr (by omega)) ?_
    rintro e ⟨m, he, sz, current, r, d, out⟩
    let x := encoded (plan .leanSphincs) seed u message sig
    have length : x.length = 20 := hash_length (p := plan .leanSphincs) (by decide)
      (seed ++ addr (plan .leanSphincs) u 7 0 0 ++ (message ++ sig.take 4))
    by_cases ok : digitSum x 40 = 375
    · obtain ⟨last, path, b, done, data, sz', keep⟩ :=
        prepare_continue_spec (gas := gas-encodeGas cost) hf bound init sum test out length ok
          (by omega) (by omega) (by omega) (by omega) e he
      have frame : ArrayFrame 0xa80 m b := fun a v _ high sep prev =>
        keep a v (by omega) (.inl high) prev
      refine ⟨last, path, Or.inr ⟨b, _, done, by omega, by omega, sz'.trans sz, ?_, ?_, ?_,
        fun _ => ok, data.2.2.1⟩⟩
      · exact keep _ _ (.inl (by rw [size_wordBytes]; decide))
          (.inl (by rw [size_wordBytes]; decide)) current
      · exact ⟨frame _ _ (by decide) (by rw [size_wordBytes]; decide)
            (.inl (by rw [size_wordBytes]; decide)) r.1,
          frame _ _ (by decide) (by rw [size_wordBytes]; decide)
            (.inl (by rw [size_wordBytes]; decide)) r.2.1,
          frame _ _ (by decide) (by rw [size_wordBytes]; decide)
            (.inl (by rw [size_wordBytes])) r.2.2⟩
      · exact frame _ _ (by decide) (by rw [size_wordBytes]; decide) (.inr (by decide)) d
    · obtain ⟨none, stop⟩ := prepare_reject_spec (gas := gas-encodeGas cost)
        (rest := rest) (st := st) (ss := ss) (rd := rd) (msg := msg) hf bound fit init sum test
        bad out ok (by omega) (by omega) (by omega) (by omega)
      obtain ⟨last, path, -, done⟩ := stop e he
      rw [Nat.sub_sub] at done
      exact ⟨last, path, Or.inl ⟨none, done⟩⟩
  · simp only [prepGas, skipBytes, encoded, digitBytes, hp, Bool.false_eq_true, ↓reduceIte,
      Nat.add_zero] at hg ⊢
    refine Triple.seq (prepare_fips_spec hf bound init sum cs node lv (by omega)
      le (by omega) ha (by omega) hg) ?_
    refine Triple.of_imp fun _ ⟨b, done, data, sz, keep⟩ => Or.inr
      ⟨b, _, done, by omega, by omega, sz, ?_, ?_, ?_, fun h => by rw [hp] at h; contradiction,
        data⟩
    · exact keep _ _ (.inl (by rw [size_wordBytes]; decide))
        (.inl (by rw [size_wordBytes]; decide)) cur
    · exact ⟨keep _ _ (.inl (by rw [size_wordBytes]; decide))
          (.inl (by rw [size_wordBytes]; decide)) regs.1,
        keep _ _ (.inl (by rw [size_wordBytes]; decide))
          (.inl (by rw [size_wordBytes]; decide)) regs.2.1,
        keep _ _ (.inl (by rw [size_wordBytes]; decide))
          (.inl (by rw [size_wordBytes]; decide)) regs.2.2⟩
    · exact keep _ _ (.inr (by decide)) (.inl (by rw [size_wordBytes]; decide)) dep

/-- Digits that pass the checks of `prepare` take at most `stepBound p` chain steps. -/
theorem chainSteps_le (hp : p.chains = 2*p.n + (if p.plusC then 0 else 3)) {xs : Bytes}
    (good : GoodSum p xs) : chainSteps (digitBytes p xs) p.chains ≤ stepBound p := by
  have total := chainSteps_add (digitBytes p xs) p.chains
  unfold stepBound
  cases hc : p.plusC with
  | false => simp only [Bool.false_eq_true, ↓reduceIte]; omega
  | true =>
    have sum := good hc
    simp only [hc, ↓reduceIte, Nat.add_zero] at hp ⊢
    simp only [digitBytes, hc, ↓reduceIte] at total ⊢
    rw [hp] at total ⊢
    omega

def WotsAt (c : ByteArray) (o : Nat) (p : Plan) (body reject loop label : Nat) : Prop :=
  ByteAt c o 0x5b ∧ PrepareAt c (o+1) p body reject loop ∧ WotsLoopAt c loop p body label

def wotsGas (p : Plan) (cost : Nat → Nat → Nat) :=
  1 + prepGas p cost + wotsLoopGas p cost

set_option maxHeartbeats 1100000 in
theorem wots_spec (hf : .dencun ≤ fork) (hd : msg.data.size < 2^256)
    (h : WotsAt code pc p body reject loop label) (hb : HashBody code p body entry)
    (subr : p.plusC = false → ShakeSubroutine code entry cost msg st ss rd)
    (hn : 10 ≤ p.n) (le : p.n ≤ 32) (hlen : seed.length = p.n)
    (key : Holds msg.data 0 seed.toByteArray) (pos : SmallPos u) (regs : PosRegs mem u)
    (hp : p.chains = 2*p.n + (if p.plusC then 0 else 3)) (room : 0xb00+p.chains*p.n ≤ 0x1400)
    (src : Holds msg.data off sig.toByteArray) (len : wotsBytes p ≤ sig.length)
    (cur : Reg mem 0x800 off) (dep : Reg mem 0x940 height)
    (node : Holds mem 0x920 message.toByteArray) (lv : message.length = p.n)
    (space : 0x2400 ≤ mem.size) (ha : mem.size % 32 = 0)
    (hr : rest.length+23 ≤ STACK_LIMIT) (valid : Dest code dst.toNat)
    (hg : wotsGas p cost ≤ gas) :
    Hoare fork (At code msg pc (dst :: rest) mem gas st ss rd) (fun e =>
      ∃ g, g ≤ gas ∧ gas ≤ g+wotsGas p cost ∧
        match wots p seed u message sig with
        | none => Halted false (wordBytes 0) g st ss e
        | some root => ∃ b, At code msg dst.toNat rest b g st ss rd e ∧ b.size = mem.size ∧
            Reg b 0x800 (off+wotsBytes p) ∧ PosRegs b u ∧ Reg b 0x940 height ∧
            Holds b 0x920 root.toByteArray) := by
  obtain ⟨⟨a,a'⟩, prep, chains⟩ := h
  unfold wotsGas at hg ⊢
  refine Triple.seq (jumpdest a a' (by omega)) ?_
  refine Triple.seq (prepare_spec (cost := cost) hf hd prep hb hn le hlen key pos regs
    src len cur dep node lv space ha (by simp only [List.length_cons]; omega) (by omega)) ?_
  rintro e (⟨bad, stop⟩ | ⟨m, g, he, upper, lower, sz, current, r, d, good, data⟩)
  · rw [bad]
    exact ⟨e, .refl _, gas-1-prepGas p cost, by omega, by omega, stop⟩
  · have length : (encoded p seed u message sig).length = p.n := by
      unfold encoded
      split
      · exact hash_length le _
      · exact lv
    have fit : p.chains ≤ 2*(digitBytes p (encoded p seed u message sig)).length ∧
        (digitBytes p (encoded p seed u message sig)).length ≤ 64 := by
      rw [hp, digitBytes]
      split
      · omega
      · rw [List.length_append, checksum, word_length]; omega
    obtain ⟨last, path, b, g', done, upper', lower', sz', cur', r', d', out⟩ :=
      wots_loop_spec (gas := g) hf hd chains hb subr hn le hlen key pos r (by omega)
        fit.1 fit.2 room data (chainSteps_le hp good) src len current d (by omega) (by omega) hr
        valid (by omega) e he
    rw [wots_roots hp length good]
    exact ⟨last, path, g', by omega, by omega, b, done, sz'.trans sz, cur', r', d', out⟩

set_option maxHeartbeats 5600000 in
theorem leanSphincs_wots_layout :
    WotsAt leanSphincsCode 848 (plan .leanSphincs) 1496 244 1038 1310 := by
  unfold leanSphincsCode
  simp only [WotsAt, PrepareAt, EncodeAt, InitAt, SumLoopAt, SumAt, RejectAt, RetAt,
      WotsLoopAt, ZeroAt,
      WotsItemAt, DigitAt, WriteAt, TakeAt, ChainAt, ChainTestAt, BelowAt, JumpIfAt,
      AddressAt, TagAt, KeyAt, ShiftAt, OperandAt, CdAt, MoveAt, HashCall, GoAt, IncAt,
      ReadAt, SaveLoopAt, SaveAt, CompressAt, WideMoveAt, plan, tagSize, keySize, opSize,
      addrSize, Plan.aw, Nat.reduceEqDiff, Nat.reduceMul, Nat.reduceLT, ↓reduceIte,
      Bool.true_eq_false, false_and, or_false]
  repeat' first
      | with_reducible apply And.intro
      | exact byte_at_nat (by decide) (by decide +kernel)
      | exact push_at_nat (by decide) (by decide +kernel) (by decide +kernel)
      | exact NatCode.valid_of_walk (by decide +kernel) (by decide +kernel)
      | rfl
      | decide

end EvmShakeSlhDsa.SlhDsa.Proofs
