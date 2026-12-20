import EvmShakeSlhDsa.SlhDsa.Proofs.Wots

namespace EvmShakeSlhDsa.SlhDsa.Proofs

open EthLib.Base EthLib.Execution EthLib.Execution.Evm EthLib.Execution.Evm.Logic
open EthLib.Cryptography.SlhDsa

variable {fork : Fork} {msg : Message fork} {st : State.TransactionState} {ss : Substate}
  {code mem rd : ByteArray} {pc gas : Nat} {rest : List U256}

variable {p : Plan} {cost : Nat → Nat → Nat} {body entry ret : Nat}
  {u : Pos} {seed path v : Bytes} {t idx j off height back : Nat}

def layerHeight (p : Plan) (l : Nat) : Nat :=
  if p.plusC then (if l < 2 then 5 else 20) else p.leafBits

def SetAt (c : ByteArray) (o a x : Nat) : Prop :=
  PushAt c o 1 x ∧ WriteAt c (o+2) a

theorem set_spec {a x : Nat} (h : SetAt code pc a x) (fit : a < 2^256)
    (room : a+32 ≤ mem.size) (hr : rest.length+2 ≤ STACK_LIMIT) (hg : 9 ≤ gas) :
    Hoare fork (At code msg pc rest mem gas st ss rd)
      (At code msg (pc+6) rest (memoryWrite mem a (wordBytes (w256 x))) (gas-9) st ss rd) := by
  refine Triple.seq (h.1.run (by decide) (by omega) (by omega)) ?_
  refine Triple.seq (wr_spec h.2 fit room hr (by omega)) ?_
  rw [Nat.sub_sub]
  exact Triple.of_imp fun _ x => x

def VariableAt (c : ByteArray) (o : Nat) : Prop :=
  SetAt c o 0x940 5 ∧ BelowAt c (o+6) 0x820 2 ∧ JumpIfAt c (o+13) (o+23) ∧
  Dest c (o+23) ∧ o+23 < 2^256 ∧ SetAt c (o+17) 0x940 20 ∧ ByteAt c (o+23) 0x5b

def DepthAt (c : ByteArray) (o : Nat) (p : Plan) (first : Bool) : Prop :=
  if p.plusC then VariableAt c o else if first then SetAt c o 0x940 p.leafBits else True

def depthSize (p : Plan) (first : Bool) :=
  if p.plusC then 24 else if first then 6 else 0

def depthGas (p : Plan) (first : Bool) (l : Nat) :=
  if p.plusC then (if l < 2 then 35 else 44) else if first then 9 else 0

theorem depth_spec {first : Bool} {l : Nat} (h : DepthAt code pc p first)
    (hl : l < 256) (layer : Reg mem 0x820 l)
    (prev : p.plusC = false → first = false → Reg mem 0x940 p.leafBits)
    (space : 0x2400 ≤ mem.size) (hr : rest.length+2 ≤ STACK_LIMIT)
    (hg : depthGas p first l ≤ gas) :
    Hoare fork (At code msg pc rest mem gas st ss rd)
      (fun e => ∃ b, At code msg (pc+depthSize p first) rest b (gas-depthGas p first l) st ss rd e ∧
        b.size = mem.size ∧ Reg b 0x940 (layerHeight p l) ∧ Frame 0 mem b 0x940 32) := by
  cases hp : p.plusC <;>
    simp only [DepthAt, depthSize, depthGas, layerHeight, hp, Bool.false_eq_true, ↓reduceIte]
      at h hg ⊢
  · cases first <;> simp only [Bool.false_eq_true, ↓reduceIte] at h hg ⊢
    · exact Triple.of_imp fun _ he => ⟨mem, he, rfl, prev hp rfl, fun _ _ _ _ old => old⟩
    · refine Triple.seq (set_spec h (by decide) (by omega) hr hg) ?_
      have fw : 0x940+(wordBytes (w256 p.leafBits)).size ≤ mem.size := by
        rw [size_wordBytes]; omega
      exact Triple.of_imp fun _ he => ⟨_, he, size_memoryWrite fw, holds_memoryWrite fw,
        fun _ _ _ sep old => old.memoryWrite_of_disjoint fw (by rw [size_wordBytes]; exact sep)⟩
  · obtain ⟨s, below, br, dest, fit, high, ⟨a,a'⟩⟩ := h
    have paid : 35 ≤ gas := by split at hg <;> omega
    refine Triple.seq (set_spec s (by decide) (by omega) hr (by omega)) ?_
    have f : 0x940+(wordBytes (w256 5)).size ≤ mem.size := by rw [size_wordBytes]; omega
    have r := layer.memoryWrite_of_disjoint f (.inl (by rw [size_wordBytes]; decide))
    refine Triple.seq (below_spec below (by decide) r hr (by omega)) ?_
    refine Triple.seq (jump_if_spec br dest fit hr (by omega)) ?_
    rw [lessThan, toNat_w256 (by omega), toNat_w256 (by decide)]
    split
    · simp only [BitVec.reduceEq, ↓reduceIte]
      refine Triple.seq (jumpdest a a' (by omega)) ?_
      simp only [Nat.sub_sub]
      exact Triple.of_imp fun _ he => ⟨_, he, size_memoryWrite f, holds_memoryWrite f,
        fun _ _ _ sep old => old.memoryWrite_of_disjoint f (by rw [size_wordBytes]; exact sep)⟩
    · next no =>
      rw [ite_eq_right no] at hg
      simp only [↓reduceIte]
      refine Triple.seq (set_spec high (by decide) (by rw [size_memoryWrite f]; omega)
        hr (by omega)) ?_
      refine Triple.seq (jumpdest a a' (by omega)) ?_
      have fw : 0x940+(wordBytes (w256 20)).size ≤
          (memoryWrite mem 0x940 (wordBytes (w256 5))).size := by
        rw [size_wordBytes, size_memoryWrite f]; omega
      simp only [Nat.sub_sub]
      exact Triple.of_imp fun _ he => ⟨_, he, (size_memoryWrite fw).trans (size_memoryWrite f),
        holds_memoryWrite fw, fun _ _ _ sep old =>
          (old.memoryWrite_of_disjoint f (by rw [size_wordBytes]; exact sep)
            ).memoryWrite_of_disjoint fw (by rw [size_wordBytes]; exact sep)⟩

def SplitAt (c : ByteArray) (o loop : Nat) : Prop :=
  ReadAt c o 0x840 ∧ PushAt c (o+4) 1 1 ∧ ReadAt c (o+6) 0x940 ∧
  ByteAt c (o+10) 0x1b ∧ PushAt c (o+11) 1 1 ∧ ByteAt c (o+13) 0x90 ∧
  ByteAt c (o+14) 0x03 ∧ ByteAt c (o+15) 0x16 ∧ WriteAt c (o+16) 0x860 ∧
  ReadAt c (o+20) 0x840 ∧ ReadAt c (o+24) 0x940 ∧ ByteAt c (o+28) 0x1c ∧
  WriteAt c (o+29) 0x840 ∧ GoAt c (o+33) loop

variable {loop l x : Nat}

def splitPos (l x h : Nat) : Pos := ⟨l, x >>> h, x % (2^h)⟩

theorem small_split (hl : l < 256) (hx : x < 2^64) (hh : height < 32) :
    SmallPos (splitPos l x height) := by
  refine ⟨hl, ?_, Nat.lt_trans (Nat.mod_lt _ (Nat.two_pow_pos _))
    (Nat.pow_lt_pow_right (by decide) hh)⟩
  simp only [splitPos, Nat.shiftRight_eq_div_pow]
  exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hx

set_option maxHeartbeats 1000000 in
theorem split_spec (hf : .dencun ≤ fork) (h : SplitAt code pc loop)
    (hx : x < 2^64) (hh : height < 32) (layer : Reg mem 0x820 l)
    (tree : Reg mem 0x840 x) (depth : Reg mem 0x940 height)
    (hr : rest.length+3 ≤ STACK_LIMIT) (hg : 68 ≤ gas) :
    Hoare fork (At code msg pc rest mem gas st ss rd)
      (fun e => ∃ b, At code msg loop rest b (gas-68) st ss rd e ∧ b.size = mem.size ∧
        PosRegs b (splitPos l x height) ∧ Frame 0 mem b 0x840 64) := by
  obtain ⟨r, p, d, ⟨s,s'⟩, q, ⟨u,u'⟩, ⟨a,a'⟩, ⟨b,b'⟩, wr, t, z, ⟨j,j'⟩, w, go⟩ := h
  have fit := depth.1
  rw [size_wordBytes] at fit
  have small := Nat.pow_lt_pow_right (by decide : 1 < 2) (show height < 256 by omega)
  have positive := Nat.two_pow_pos height
  have mask : sub (bitwiseShl (w256 height) (w256 1)) (w256 1) = w256 (2^height-1) := by
    have eq : (bitwiseShl (w256 height) (w256 1)).toNat = 2^height := by
      rw [bitwiseShl, toNat_w256 (by omega), ite_eq_left (by omega), BitVec.toNat_shiftLeft,
        toNat_w256 (by decide), Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt small]
    apply BitVec.eq_of_toNat_eq
    rw [sub, BitVec.toNat_sub_of_le (by rw [BitVec.le_def, eq, toNat_w256 (by decide)]; omega),
      eq, toNat_w256 (by decide), toNat_w256 (by omega)]
  have low : bitwiseAnd (w256 (2^height-1)) (w256 x) = w256 (x%2^height) := by
    apply BitVec.eq_of_toNat_eq
    rw [mask_word _ (by omega), toNat_w256 (by omega), toNat_w256
      (Nat.lt_trans (Nat.mod_lt _ positive) small)]
  have high : bitwiseShr (w256 height) (w256 x) = w256 (x >>> height) := by
    apply BitVec.eq_of_toNat_eq
    rw [bitwiseShr, toNat_w256 (by omega), ite_eq_left (by omega), BitVec.toNat_ushiftRight,
      toNat_w256 (by omega), toNat_w256 (by
        rw [Nat.shiftRight_eq_div_pow]
        exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))]
  simp only [STACK_LIMIT] at hr
  refine Triple.seq (read_reg r (by decide) tree (by evm_room) (by omega)) ?_
  refine Triple.seq (p.run (by decide) (by omega) (by evm_room)) ?_
  refine Triple.seq (read_reg d (by decide) depth (by evm_room) (by omega)) ?_
  refine Triple.seq (shl_rule (by evm_fork) s s' (by omega)) ?_
  refine Triple.seq (q.run (by decide) (by omega) (by evm_room)) ?_
  refine Triple.seq (swap 0 u u' rfl (by omega)) ?_
  simp only [Fin.val_zero, List.set_cons_zero]
  refine Triple.seq (sub_rule a a' (by omega)) ?_
  rw [mask]
  refine Triple.seq (and_rule b b' (by omega)) ?_
  rw [low]
  refine Triple.seq (wr_spec wr (by decide) (by omega) (by evm_room) (by omega)) ?_
  have fl : 0x860+(wordBytes (w256 (x%2^height))).size ≤ mem.size := by
    rw [size_wordBytes]; omega
  have tree' := tree.memoryWrite_of_disjoint fl (.inl (by rw [size_wordBytes]))
  have depth' := depth.memoryWrite_of_disjoint fl (.inr (by rw [size_wordBytes]; decide))
  refine Triple.seq (read_reg t (by decide) tree' (by evm_room) (by omega)) ?_
  refine Triple.seq (read_reg z (by decide) depth' (by evm_room) (by omega)) ?_
  refine Triple.seq (shr_rule (by evm_fork) j j' (by omega)) ?_
  rw [high]
  refine Triple.seq (wr_spec w (by decide) (by rw [size_memoryWrite fl]; omega)
    (by evm_room) (by omega)) ?_
  refine Triple.seq (go_spec go (by evm_room) (by omega)) ?_
  have ft : 0x840+(wordBytes (w256 (x >>> height))).size ≤
      (memoryWrite mem 0x860 (wordBytes (w256 (x%2^height)))).size := by
    rw [size_wordBytes, size_memoryWrite fl]; omega
  have keep : Frame 0 mem
      (memoryWrite (memoryWrite mem 0x860 (wordBytes (w256 (x%2^height)))) 0x840
        (wordBytes (w256 (x >>> height)))) 0x840 64 := fun a v _ sep prev =>
    (prev.memoryWrite_of_disjoint fl (by rw [size_wordBytes]; omega)
      ).memoryWrite_of_disjoint ft (by rw [size_wordBytes]; omega)
  simp only [Nat.sub_sub, Nat.reduceAdd]
  exact Triple.of_imp fun _ he => ⟨_, he, (size_memoryWrite ft).trans (size_memoryWrite fl),
    ⟨keep _ _ (by decide) (.inl (by rw [size_wordBytes])) layer, holds_memoryWrite ft,
      (holds_memoryWrite fl).memoryWrite_of_disjoint ft (.inr (by rw [size_wordBytes]))⟩, keep⟩

def AdvanceAt (c : ByteArray) (o : Nat) (p : Plan) (loop top : Nat) : Prop :=
  IncAt c o 0x820 1 ∧ BelowAt c (o+11) 0x820 p.hs.length ∧ ByteAt c (o+18) 0x15 ∧
  JumpIfAt c (o+19) top ∧ Dest c top ∧ top < 2^256 ∧
  DepthAt c (o+23) p false ∧ SplitAt c (o+23+depthSize p false) loop ∧
  ByteAt c top 0x5b ∧ ByteAt c (top+1) 0x56

variable {dst : U256} {top : Nat}

set_option maxHeartbeats 1300000 in
theorem advance_spec (hf : .dencun ≤ fork) (h : AdvanceAt code pc p loop top)
    (layer : Reg mem 0x820 l) (tree : Reg mem 0x840 x) (depth : Reg mem 0x940 (layerHeight p l))
    (cur : Reg mem 0x800 off) (node : Holds mem 0x920 v.toByteArray) (lv : v.length = p.n)
    (hx : x < 2^64) (hh : layerHeight p (l+1) < 32)
    (hl : l < p.hs.length) (lim : p.hs.length < 256) (le : p.n ≤ 32)
    (space : 0x2400 ≤ mem.size) (valid : Dest code dst.toNat)
    (hr : rest.length+4 ≤ STACK_LIMIT) (hg : 158 ≤ gas) :
    Hoare fork (At code msg pc (dst :: rest) mem gas st ss rd)
      (fun e => ∃ b g, g ≤ gas ∧ gas ≤ g+158 ∧ b.size = mem.size ∧
        Reg b 0x800 off ∧ Holds b 0x920 v.toByteArray ∧
        if l+1 < p.hs.length then At code msg loop (dst :: rest) b g st ss rd e ∧
          PosRegs b (splitPos (l+1) x (layerHeight p (l+1)))
        else At code msg dst.toNat rest b g st ss rd e) := by
  obtain ⟨inc, below, ⟨a,a'⟩, br, dest, fit, set, splitAt, ⟨b,b'⟩, ⟨j,j'⟩⟩ := h
  simp only [STACK_LIMIT] at hr
  refine Triple.seq (inc_spec inc (by decide) layer (by evm_room) (by omega)) ?_
  have fw : 0x820+(wordBytes (w256 (l+1))).size ≤ mem.size := by rw [size_wordBytes]; omega
  have sz := size_memoryWrite fw
  have next := holds_memoryWrite fw
  have cur' := cur.memoryWrite_of_disjoint fw (.inl (by rw [size_wordBytes]))
  have node' := node.memoryWrite_of_disjoint fw (.inr (by rw [size_wordBytes]; decide))
  refine Triple.seq (below_spec below (by decide) next (by evm_room) (by omega)) ?_
  refine Triple.seq (iszero_rule a a' (by omega)) ?_
  refine Triple.seq (jump_if_spec br dest fit (by evm_room) (by omega)) ?_
  rw [lessThan, toNat_w256 (by omega), toNat_w256 (by omega)]
  by_cases more : l+1 < p.hs.length <;>
    simp only [more, ↓reduceIte, isZero, BitVec.reduceEq, Nat.sub_sub, Nat.reduceAdd]
  · have paid : depthGas p false (l+1) ≤ 44 := by
      unfold depthGas
      split <;> split <;> decide
    have prev : p.plusC = false → false = false →
        Reg (memoryWrite mem 0x820 (wordBytes (w256 (l+1)))) 0x940 p.leafBits := by
      intro hp _
      simp only [layerHeight, hp, Bool.false_eq_true, ↓reduceIte] at depth
      exact depth.memoryWrite_of_disjoint fw (.inr (by rw [size_wordBytes]; decide))
    refine Triple.seq (depth_spec set (by omega) next prev (by omega) (by evm_room)
      (by omega)) ?_
    rintro e ⟨m, he, sz', dep, keep⟩
    have layer' := keep _ _ (by decide) (.inl (by rw [size_wordBytes]; decide)) next
    have tree' := keep _ _ (by decide) (.inl (by rw [size_wordBytes]; decide))
      (tree.memoryWrite_of_disjoint fw (.inr (by rw [size_wordBytes])))
    obtain ⟨last, path, m', done, sz'', regs, safe⟩ :=
      split_spec (gas := gas-46-depthGas p false (l+1)) hf splitAt hx hh layer' tree' dep
        (by evm_room) (by omega) e he
    exact ⟨last, path, m', gas-46-depthGas p false (l+1)-68, by omega, by omega,
      sz''.trans (sz'.trans sz),
      safe _ _ (by decide) (.inl (by rw [size_wordBytes]; decide))
        (keep _ _ (by decide) (.inl (by rw [size_wordBytes]; decide)) cur'),
      safe _ _ (by decide) (.inr (by decide))
        (keep _ _ (by decide) (.inl (by rw [List.size_toByteArray, lv]; omega)) node'),
      done, regs⟩
  · refine Triple.seq (jumpdest b b' (by omega)) ?_
    refine Triple.seq (jump j j' (by omega) valid) ?_
    exact Triple.of_imp fun _ he =>
      ⟨_, gas-46-1-8, by omega, by omega, sz, cur', node', he⟩

def layerBytes (p : Plan) : Nat → Nat
  | 0 => 0
  | l+1 => layerBytes p l + wotsBytes p + layerHeight p l * p.n

theorem layerBytes_mono {j k : Nat} (h : j ≤ k) : layerBytes p j ≤ layerBytes p k := by
  induction h with
  | refl => exact Nat.le_refl _
  | step h ih => rw [layerBytes]; omega

def Levels (p : Plan) : Prop :=
  p.hs = (List.range p.hs.length).map (layerHeight p) ∧
  0 < p.hs.length ∧ p.hs.length < 256 ∧ 0 < p.leafBits ∧ p.leafBits < 32 ∧
  layerHeight p 0 = p.leafBits ∧ htStart p + layerBytes p p.hs.length = p.sigBytes

theorem profile_levels (v : Profile) : Levels (plan v) := by
  cases v
  case' fips p hv =>
    simp only [Params.valid, standard, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [plan]; unfold Levels; decide +kernel

theorem height_range (levels : Levels p) (l : Nat) :
    0 < layerHeight p l ∧ layerHeight p l < 32 := by
  unfold layerHeight
  split
  · split <;> decide
  · exact ⟨levels.2.2.2.1, levels.2.2.2.2.1⟩

structure HtLabels where
  wots : Nat
  chain : Nat
  wpk : Nat
  reject : Nat
  xclimb : Nat
  xhash : Nat
  top : Nat

def LayerAt (c : ByteArray) (o : Nat) (p : Plan) (body : Nat) (q : HtLabels) : Prop :=
  let a := o+1+depthSize p true
  ByteAt c o 0x5b ∧ DepthAt c (o+1) p true ∧ CallAt c a q.wots ∧
  WotsAt c q.wots p body q.reject q.chain q.wpk ∧
  ReadAt c (a+8) 0x860 ∧ WriteAt c (a+12) 0x880 ∧ CallAt c (a+16) q.xclimb ∧
  ClimbAt c q.xclimb p 2 body q.xhash ∧ AdvanceAt c (a+24) p o q.top

/-- The gas of layer `l`: its WOTS key, then one climb step for each level of its height. -/
def layerGas (p : Plan) (cost : Nat → Nat → Nat) (l : Nat) :=
  260 + wotsGas p cost + layerHeight p l*climbGas p cost 2

def AtLayer (c : ByteArray) (msg : Message fork) (loop : Nat) (dst : U256) (rest : List U256)
    (gas : Nat) (st : State.TransactionState) (ss : Substate) (rd : ByteArray)
    (p : Plan) (l base size : Nat) (res : Option (Bytes × Nat × Nat)) (e : Evm fork Nat) : Prop :=
  match res with
  | none => Halted false (wordBytes 0) gas st ss e
  | some (root, x, used) => ∃ b, b.size = size ∧ used = layerBytes p l ∧
      root.length = p.n ∧ Reg b 0x800 (base+used) ∧ Holds b 0x920 root.toByteArray ∧
      if l < p.hs.length then At c msg loop (dst :: rest) b gas st ss rd e ∧
        SmallPos (splitPos l x (layerHeight p l)) ∧ PosRegs b (splitPos l x (layerHeight p l))
      else At c msg dst.toNat rest b gas st ss rd e

variable {q : HtLabels} {base : Nat} {sig : Bytes}

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 3500 in
theorem layer_spec (hf : .dencun ≤ fork) (hd : msg.data.size < 2^256)
    (h : LayerAt code pc p body q) (hb : HashBody code p body entry)
    (subr : p.plusC = false → ShakeSubroutine code entry cost msg st ss rd)
    (hn : 10 ≤ p.n) (le : p.n ≤ 32) (hlen : seed.length = p.n)
    (key : Holds msg.data 0 seed.toByteArray) (levels : Levels p)
    (hp : p.chains = 2*p.n + (if p.plusC then 0 else 3)) (room : 0xb00+p.chains*p.n ≤ 0x1400)
    (src : Holds msg.data base sig.toByteArray) (len : layerBytes p p.hs.length ≤ sig.length)
    (hl : l < p.hs.length) (pos : SmallPos (splitPos l x (layerHeight p l)))
    (regs : PosRegs mem (splitPos l x (layerHeight p l)))
    (cur : Reg mem 0x800 (base+layerBytes p l))
    (node : Holds mem 0x920 v.toByteArray) (lv : v.length = p.n)
    (space : 0x2400 ≤ mem.size) (ha : mem.size % 32 = 0)
    (hr : rest.length+24 ≤ STACK_LIMIT) (valid : Dest code dst.toNat)
    (hg : layerGas p cost l ≤ gas) :
    Hoare fork (At code msg pc (dst :: rest) mem gas st ss rd)
      (fun e => ∃ g, g ≤ gas ∧ gas ≤ g+layerGas p cost l ∧
        AtLayer code msg pc dst rest g st ss rd p (l+1) base mem.size
          (layerStep p seed sig (v,x,layerBytes p l) (layerHeight p l,l)) e) := by
  obtain ⟨⟨a,a'⟩, depth, cw, wotsAt, read, wr, cx, climbAt, advance⟩ := h
  let u := splitPos l x (layerHeight p l)
  let part := slice sig (layerBytes p l) (wotsBytes p)
  let tail := sig.drop (layerBytes p l + wotsBytes p)
  have lim := levels.2.2.1
  obtain ⟨positive, small⟩ := height_range levels l
  have fit : layerBytes p (l+1) ≤ sig.length := Nat.le_trans (layerBytes_mono hl) len
  rw [layerBytes] at fit
  have length : wotsBytes p ≤ part.length := by
    unfold part slice; rw [List.length_take, List.length_drop]; omega
  have pathFit : layerHeight p l*p.n ≤ tail.length := by
    unfold tail; rw [List.length_drop]; omega
  have path : Holds msg.data (base+layerBytes p l+wotsBytes p) tail.toByteArray := by
    have right := holds_slice (i := layerBytes p l+wotsBytes p) (n := sig.length) src (by omega)
    rw [slice, List.take_of_length_le (by rw [List.length_drop]; omega)] at right
    rw [Nat.add_assoc]; exact right
  have sigAt : Holds msg.data (base+layerBytes p l) part.toByteArray :=
    holds_slice src (by omega)
  have paid : depthGas p true l ≤ 44 := by unfold depthGas; split <;> split <;> decide
  unfold layerGas at hg ⊢
  simp only [STACK_LIMIT] at hr
  refine Triple.seq (jumpdest a a' (by omega)) ?_
  refine Triple.seq (depth_spec (l := l) depth (by omega) regs.1 (by simp)
    space (by evm_room) (by omega)) ?_
  rintro e ⟨m, he, sz, dep, keep⟩
  have r : PosRegs m u := ⟨keep _ _ (by decide) (.inl (by rw [size_wordBytes]; decide)) regs.1,
    keep _ _ (by decide) (.inl (by rw [size_wordBytes]; decide)) regs.2.1,
    keep _ _ (by decide) (.inl (by rw [size_wordBytes]; decide)) regs.2.2⟩
  have cur1 := keep _ _ (by decide) (.inl (by rw [size_wordBytes]; decide)) cur
  have node1 := keep _ _ (by decide) (.inl (by rw [List.size_toByteArray, lv]; omega)) node
  let start := pc+1+depthSize p true
  let g := gas-1-depthGas p true l-14
  have budget : wotsGas p cost + layerHeight p l*climbGas p cost 2 + 200 ≤ g := by unfold g; omega
  obtain ⟨e1, r1, he1⟩ := call_spec (gas := gas-1-depthGas p true l) cw
    (by evm_room) (by omega) e he
  obtain ⟨-, -, dest, fit1, ⟨b,b'⟩⟩ := cw
  obtain ⟨e2, r2, g2, less, spent, result⟩ :=
    wots_spec (gas := g) (dst := w256 (start+7)) hf hd wotsAt hb subr hn le hlen key pos r hp
      room sigAt length cur1 dep node1 lv (by omega) (by omega) (by evm_room)
      (by rw [toNat_w256 fit1]; exact dest) (by omega) e1 he1
  cases hw : wots p seed u v part with
  | none =>
    rw [hw] at result
    have fail : layerStep p seed sig (v,x,layerBytes p l) (layerHeight p l,l) = none := by
      unfold u splitPos part at hw
      simp [layerStep, hw]
    rw [fail]
    exact ⟨e2, r1.trans r2, g2, by unfold g at *; omega, by unfold g at *; omega, result⟩
  | some leaf =>
    rw [hw] at result
    obtain ⟨m2, he2, sz2, cur2, r', dep2, leafAt⟩ := result
    rw [toNat_w256 fit1] at he2
    obtain ⟨e3, r3, he3⟩ := jumpdest (gas := g2) b b' (by omega) e2 he2
    obtain ⟨e4, r4, he4⟩ := read_reg (gas := g2-1) read (by decide) r'.2.2
      (by evm_room) (by omega) e3 he3
    obtain ⟨e5, r5, he5⟩ := wr_spec (gas := g2-1-6) wr (by decide) (by omega)
      (by evm_room) (by omega) e4 he4
    have fi : 0x880+(wordBytes (w256 u.leaf)).size ≤ m2.size := by rw [size_wordBytes]; omega
    have si := size_memoryWrite fi
    have safe : ItemFrame m2 (memoryWrite m2 0x880 (wordBytes (w256 u.leaf))) :=
      fun a x _ _ sep _ old => old.memoryWrite_of_disjoint fi (by rw [size_wordBytes]; omega)
    have cur3 := cur2.memoryWrite_of_disjoint fi (.inl (by rw [size_wordBytes]; decide))
    have leaf3 := leafAt.memoryWrite_of_disjoint fi (.inr (by rw [size_wordBytes]; decide))
    obtain ⟨e6, r6, he6⟩ := call_spec (gas := g2-1-6-6) cx (by evm_room) (by omega) e5 he5
    obtain ⟨-, -, dest2, fit2, ⟨d,d'⟩⟩ := cx
    obtain ⟨e7, r7, m7, g7, he7, less7, spent7, sz7, cur7, node7, frame⟩ :=
      climb_spec (gas := g2-1-6-6-14) (dst := w256 (start+16+7)) (idx := u.leaf)
        hf hd climbAt hb subr hn le hlen key (by decide) pos (safe.pos r') pos.2.2 positive
        (by omega) path pathFit (wots_length le hw) leaf3 (holds_memoryWrite fi) cur3
        (safe.depth dep2) (by omega) (by omega) (by rw [toNat_w256 fit2]; exact dest2)
        (by evm_room) (by omega) e6 he6
    rw [toNat_w256 fit2] at he7
    have final := frame.pos (safe.pos r')
    have length7 := climb_length le (wots_length le hw) seed u 2 u.leaf (layerHeight p l) tail
    obtain ⟨e8, r8, he8⟩ := jumpdest (gas := g7) d d' (by omega) e7 he7
    obtain ⟨last, r9, m9, g9, less9, spent9, sz9, cur9, node9, run⟩ :=
      advance_spec (gas := g7-1) (l := l) (x := u.tree) hf advance final.1 final.2.1
        (frame.depth (safe.depth dep2)) cur7 node7 length7 pos.2.1 (height_range levels _).2
        hl lim le (by omega) valid (by evm_room) (by omega) e8 he8
    refine ⟨last, r1.trans (r2.trans (r3.trans (r4.trans (r5.trans (r6.trans
      (r7.trans (r8.trans r9))))))), g9, by unfold g at *; omega, by unfold g at *; omega, ?_⟩
    have step : layerStep p seed sig (v,x,layerBytes p l) (layerHeight p l,l) =
        some (climb p seed u 2 u.leaf (layerHeight p l) leaf tail, u.tree, layerBytes p (l+1)) := by
      unfold u splitPos part at hw
      simp [layerStep, hw, u, splitPos, tail, layerBytes]
    rw [step]
    refine ⟨m9, sz9.trans (sz7.trans (si.trans (sz2.trans sz))), rfl, length7, ?_, node9, ?_⟩
    · rw [layerBytes, ← Nat.add_assoc, ← Nat.add_assoc]; exact cur9
    · split at run
      · next next =>
        rw [ite_eq_left next]
        exact ⟨run.1, small_split (by omega) pos.2.1 (height_range levels _).2, run.2⟩
      · next done => rw [ite_eq_right done]; exact run

def htGas (p : Plan) (cost : Nat → Nat → Nat) := 1+prefixSum (layerGas p cost) p.hs.length

def layerResult (p : Plan) (seed sig v : Bytes) (x k : Nat) :=
  ((List.range k).map (fun i => (layerHeight p i, i))).foldlM
    (layerStep p seed sig) (v,x,0)

theorem layerResult_succ :
    layerResult p seed sig v x (l+1) =
      (layerResult p seed sig v x l).bind fun s =>
        layerStep p seed sig s (layerHeight p l,l) := by
  rw [layerResult, List.range_succ, List.map_append, List.foldlM_append]
  simp only [List.map_cons, List.map_nil, List.foldlM_cons, List.foldlM_nil]
  simp [layerResult]

theorem layerResult_eq (levels : Levels p) :
    hypertree p seed sig v x = (layerResult p seed sig v x p.hs.length).map Prod.fst := by
  have eq : p.hs.zipIdx = (List.range p.hs.length).map (fun i => (layerHeight p i,i)) := by
    conv => lhs; rw [levels.1]
    apply List.ext_getElem (by simp)
    intro i h1 h2
    simp only [List.getElem_zipIdx, List.getElem_map, List.getElem_range, Nat.zero_add]
  rw [ht_result, eq]
  rfl

set_option maxHeartbeats 1500000 in
theorem ht_spec (hf : .dencun ≤ fork) (hd : msg.data.size < 2^256)
    (lab : ByteAt code pc 0x5b) (h : LayerAt code (pc+1) p body q)
    (hb : HashBody code p body entry)
    (subr : p.plusC = false → ShakeSubroutine code entry cost msg st ss rd)
    (hn : 10 ≤ p.n) (le : p.n ≤ 32) (hlen : seed.length = p.n)
    (key : Holds msg.data 0 seed.toByteArray) (levels : Levels p)
    (hp : p.chains = 2*p.n + (if p.plusC then 0 else 3)) (room : 0xb00+p.chains*p.n ≤ 0x1400)
    (src : Holds msg.data base sig.toByteArray) (len : layerBytes p p.hs.length ≤ sig.length)
    (pos : SmallPos (splitPos 0 x p.leafBits)) (regs : PosRegs mem (splitPos 0 x p.leafBits))
    (cur : Reg mem 0x800 base) (node : Holds mem 0x920 v.toByteArray) (lv : v.length = p.n)
    (space : 0x2400 ≤ mem.size) (ha : mem.size % 32 = 0)
    (hr : rest.length+24 ≤ STACK_LIMIT) (valid : Dest code dst.toNat)
    (hg : htGas p cost ≤ gas) :
    Hoare fork (At code msg pc (dst :: rest) mem gas st ss rd)
      (fun e => ∃ g, g ≤ gas ∧ gas ≤ g+htGas p cost ∧
        match hypertree p seed sig v x with
        | none => Halted false (wordBytes 0) g st ss e
        | some root => ∃ b, At code msg dst.toNat rest b g st ss rd e ∧ b.size = mem.size ∧
            Reg b 0x800 (base+layerBytes p p.hs.length) ∧ Holds b 0x920 root.toByteArray) := by
  let inv := fun l e => ∃ g, g ≤ gas ∧ gas ≤ g+1+prefixSum (layerGas p cost) l ∧
    AtLayer code msg (pc+1) dst rest g st ss rd p l base mem.size (layerResult p seed sig v x l) e
  unfold htGas at hg ⊢
  have loop : Hoare fork (inv 0) (inv p.hs.length) := by
    refine Triple.chain (F := inv) fun i hi => ?_
    rintro e ⟨g, upper, lower, state⟩
    have budget := prefixSum_mono (f := layerGas p cost) (Nat.succ_le_of_lt hi)
    rw [prefixSum_succ] at budget
    cases run : layerResult p seed sig v x i with
    | none =>
      rw [run] at state
      refine ⟨e, .refl _, g, upper, by rw [prefixSum_succ]; omega, ?_⟩
      rw [layerResult_succ, run]
      exact state
    | some s =>
      rcases s with ⟨root, tree, used⟩
      rw [run] at state
      obtain ⟨b, sz, rfl, length, current, data, more⟩ := state
      rw [ite_eq_left hi] at more
      obtain ⟨e', path, g', less, spent, result⟩ := layer_spec (gas := g) hf hd h hb subr
        hn le hlen key levels hp room src len hi more.2.1 more.2.2 current data length
        (by omega) (by omega) hr valid (by omega) e more.1
      refine ⟨e', path, g', by omega, by rw [prefixSum_succ]; omega, ?_⟩
      rw [layerResult_succ, run, ← sz]
      exact result
  refine Triple.seq (jumpdest lab.choose lab.choose_spec (by omega)) ?_
  refine loop.consequence ?_ ?_
  · intro e he
    refine ⟨gas-1, by omega, by omega, mem, rfl, rfl, lv, cur, node, ?_⟩
    rw [ite_eq_left levels.2.1, levels.2.2.2.2.2.1]
    exact ⟨he, pos, regs⟩
  · rintro e ⟨g, upper, lower, state⟩
    refine ⟨g, upper, by omega, ?_⟩
    rw [layerResult_eq levels]
    cases run : layerResult p seed sig v x p.hs.length with
    | none => rw [run] at state; exact state
    | some s =>
      rcases s with ⟨root, tree, used⟩
      rw [run] at state
      obtain ⟨b, sz, rfl, -, current, data, atEnd⟩ := state
      rw [ite_eq_right (Nat.lt_irrefl _)] at atEnd
      exact ⟨b, atEnd, sz, current, data⟩

def leanLabels : HtLabels := ⟨848, 1038, 1310, 244, 1312, 1481, 846⟩

set_option maxHeartbeats 2600000 in
theorem leanSphincs_ht_layout :
    ByteAt leanSphincsCode 712 0x5b ∧ LayerAt leanSphincsCode 713 (plan .leanSphincs) 1496 leanLabels := by
  refine ⟨?_, ?_, ?_, ?_, leanSphincs_wots_layout, ?_, ?_, ?_, leanSphincs_climb_layout.2.1, ?_⟩
  all_goals
    simp only [DepthAt, VariableAt, SetAt, CallAt, GoAt, AdvanceAt, SplitAt, BelowAt,
      JumpIfAt, IncAt, ReadAt, WriteAt, plan, leanLabels, depthSize, ↓reduceIte, leanSphincsCode]
    repeat' first
      | with_reducible apply And.intro
      | exact byte_at_nat (by decide) (by decide +kernel)
      | exact push_at_nat (by decide) (by decide +kernel) (by decide +kernel)
      | exact NatCode.valid_of_walk (by decide +kernel) (by decide +kernel)
      | decide

end EvmShakeSlhDsa.SlhDsa.Proofs
