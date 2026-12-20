import EvmShakeSlhDsa.SlhDsa.Proofs.Start

namespace EvmShakeSlhDsa.SlhDsa.Proofs

open EthLib.Base EthLib.Execution EthLib.Execution.Evm EthLib.Execution.Evm.Logic
open EthLib.Cryptography.SlhDsa

variable {fork : Fork} {msg : Message fork} {st : State.TransactionState} {ss : Substate}
  {code mem rd : ByteArray} {pc gas : Nat} {rest : List U256}

variable {p : Plan} {cost : Nat → Nat → Nat} {body entry ret : Nat}
  {u : Pos} {seed path v : Bytes} {t idx j off height back : Nat}

variable {profile : Profile} {pk sig message : Bytes}

structure Layout where
  reject : Nat
  fors : Nat
  fclimb : Nat
  fleaf : Nat
  fhash : Nat
  fpk : Nat
  ht : Nat
  layers : HtLabels
  body : Nat
  shake : Nat

def VerifierLayout (c : ByteArray) (profile : Profile) (q : Layout) : Prop :=
  let p := plan profile
  let o := startEnd p
  StartAt c p q.reject q.shake ∧ RejectAt c q.reject ∧ q.reject < 2^256 ∧
  CallAt c o q.fors ∧ ForsAt c q.fors p q.body q.fclimb q.fleaf q.fhash q.fpk ∧
  CallAt c (o+8) q.ht ∧ ByteAt c q.ht 0x5b ∧ LayerAt c (q.ht+1) p q.body q.layers ∧
  FinishAt c (o+15) p.n ∧ HashBody c p q.body q.shake

/-- Gas for the relocated SHAKE subroutine when both ranges already fit in memory. -/
def shakeFee (m n : Nat) :=
  let absorb := 54580 * (m/136) + 54573 + 3 * wordCount (m%136)
  let take := fun x => if x < 136 then 19 + 3*wordCount x else 30
  let more := fun x => if x < 136 then 0 else if x = 136 then 58 else 52369
  let pass := fun x => 2036 + take x + more x
  let squeeze := if n = 0 then 23 else
    let j := (n-1)/136
    54435*j + pass (n - 136*j)
  110 + absorb + squeeze + 9

/-- The message length excludes the public key and signature. -/
def verifierGas (p : Plan) (n : Nat) (cost : Nat → Nat → Nat := shakeFee) :=
  40 + startGas p cost n + forsGas p cost + htGas p cost + finishGas p.n

def messageSize (p : Plan) (n : Nat) := n - fixedSize p

def Answer (profile : Profile) (msg : Message fork) (gas : Nat) (st : State.TransactionState)
    (ss : Substate) (e : Evm fork Nat) (cost : Nat → Nat → Nat := shakeFee) : Prop :=
  ∃ g, g ≤ gas ∧ gas - g ≤ verifierGas (plan profile) (messageSize (plan profile) msg.data.size) cost ∧
    Halted false (wordBytes (if verifyData profile msg.data.toList then 1 else 0))
    g st ss e

theorem holds_list (b : ByteArray) : Holds b 0 b.toList.toByteArray := by
  rw [toList_eq_data_toList, toByteArray_data_toList]
  exact holds_self _

theorem holds_drop {b : ByteArray} {a n : Nat} {s : Bytes} (h : Holds b a s.toByteArray)
    (fit : n ≤ s.length) : Holds b (a+n) (s.drop n).toByteArray := by
  have d := holds_slice (i := n) (n := s.length) h fit
  rw [slice, List.take_of_length_le (by rw [List.length_drop]; omega)] at d
  exact d

def leanLayout : Layout := ⟨244, 252, 520, 394, 697, 518, 712, leanLabels, 1496, 0⟩

set_option maxHeartbeats 1500000 in
theorem leanSphincs_layout : VerifierLayout leanSphincsCode .leanSphincs leanLayout := by
  simp only [VerifierLayout, show startEnd (plan .leanSphincs) = 208 by decide +kernel]
  refine ⟨leanSphincs_start_layout, leanSphincs_blocks.2.1, by decide, ?_, leanSphincs_fors_layout,
    ?_, leanSphincs_ht_layout.1, leanSphincs_ht_layout.2, leanSphincs_blocks.2.2.2.1, leanSphincs_climb_layout.2.2⟩
  all_goals
    simp only [CallAt, GoAt, leanSphincsCode, leanLayout]
    repeat' first
      | with_reducible apply And.intro
      | exact byte_at_nat (by decide) (by decide +kernel)
      | exact push_at_nat (by decide) (by decide +kernel) (by decide +kernel)
      | exact NatCode.valid_of_walk (by decide +kernel) (by decide +kernel)
      | decide

variable {q : Layout}

def rootIndex (p : Plan) (u : Pos) := u.tree * 2^p.leafBits + u.leaf

theorem initial_split (d : Bytes) (ht : p.treeBits ≤ 64) (hl : p.leafBits < 32) :
    SmallPos (initialPos p d) ∧
    splitPos 0 (rootIndex p (initialPos p d)) p.leafBits = initialPos p d := by
  let u := initialPos p d
  have bound : u.leaf < 2^p.leafBits := Nat.mod_lt _ (Nat.two_pow_pos _)
  have tree : u.tree < 2^p.treeBits := Nat.mod_lt _ (Nat.two_pow_pos _)
  have eq := index_split (tree := u.tree) bound
  refine ⟨⟨by change 0 < 256; decide, Nat.lt_of_lt_of_le tree (Nat.pow_le_pow_right (by decide) ht),
    Nat.lt_trans bound (Nat.pow_lt_pow_right (by decide) hl)⟩, ?_⟩
  change splitPos 0 (rootIndex p u) p.leafBits = u
  rw [splitPos, rootIndex, eq.1, eq.2]
  rfl

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 3500 in
theorem valid_spec (hf : .dencun ≤ fork) (hd : msg.data.size < 2^256)
    (layout : VerifierLayout code profile q)
    (subr : (plan profile).plusC = false → ShakeSubroutine code q.shake cost msg st ss rd)
    (fit : 0x2400+headerSize (plan profile)+message.length < 2^256)
    (key : Holds msg.data 0 pk.toByteArray) (hk : pk.length = 2*(plan profile).n)
    (signature : Holds msg.data (2*(plan profile).n) sig.toByteArray)
    (hs : sig.length = (plan profile).sigBytes)
    (data : Holds msg.data (fixedSize (plan profile)) message.toByteArray)
    (len : msg.data.size = fixedSize (plan profile) + message.length)
    (hm : (plan profile).plusC = true → message.length = 40)
    (hg : verifierGas (plan profile) message.length cost ≤ gas) :
    Spec fork (At code msg 0 [] .empty gas st ss rd)
      (fun e => ∃ g, g ≤ gas ∧ gas - g ≤ verifierGas (plan profile) message.length cost ∧
        Halted false (wordBytes (if verify profile pk message sig then 1 else 0)) g st ss e) := by
  obtain ⟨start, -, -, cf, forsAt, ch, lab, htAt, finish, hb⟩ := layout
  obtain ⟨hn, le, sigLen, -, mb, -, -, ht, -, hl, bits, hk1, hk2, ha1, ha2,
    spaceF, chains, spaceW⟩ := limits profile
  let p := plan profile
  let o := startEnd p
  let d := digestValue p pk sig message
  let u := initialPos p d
  let seed := pk.take p.n
  let md := d.take (mdSize p)
  let f := fors p seed u md (sig.drop p.n)
  let treeSig := sig.drop (htStart p)
  have seedAt : Holds msg.data 0 seed.toByteArray := holds_take key _
  have seedLen : seed.length = p.n := by unfold seed p; rw [List.length_take]; omega
  have dlen : d.length = p.mb := digest_size _ _ _
  have mdLen : md.length = mdSize p := by
    unfold md; rw [List.length_take, dlen]; unfold p; omega
  have fitBits : p.k*p.a ≤ 8*md.length := by rw [mdLen, mdSize, octets]; omega
  have levels : Levels p := profile_levels profile
  have bytes := levels.2.2.2.2.2.2
  change sig.length = p.sigBytes at hs
  have bounds : htStart p ≤ sig.length := by omega
  have fLen : p.k*(1+p.a)*p.n ≤ (sig.drop p.n).length := by
    rw [List.length_drop]
    rw [htStart, Nat.add_mul, Nat.one_mul] at bounds
    omega
  have treeLen : layerBytes p p.hs.length ≤ treeSig.length := by
    unfold treeSig; rw [List.length_drop]; omega
  have root := holds_drop (n := p.n) key (by unfold p; omega)
  rw [Nat.zero_add] at root
  have fs := holds_drop (n := p.n) signature (by unfold p at hs ⊢; omega)
  rw [show 2*(plan profile).n+p.n = 3*p.n by unfold p; omega] at fs
  have ts := holds_drop signature bounds
  have split := initial_split (p := p) d ht hl
  change verifierGas p message.length cost ≤ gas at hg
  unfold verifierGas at hg
  refine Spec.seq (start_spec hf hd start subr fit key hk signature hs data len hm
    (by change startGas p cost message.length ≤ gas; omega)) ?_
  rintro e ⟨m, he, sz, cur, regs, digest⟩
  have space : 0x2400 ≤ m.size := by rw [sz]; apply Nat.le_trans _ (le_ceil32 _); omega
  have align : m.size%32 = 0 := by rw [sz]; exact ceil32_mod _
  let g := gas-startGas p cost message.length
  have budget : 40 + forsGas p cost + htGas p cost + finishGas p.n ≤ g := by unfold g; omega
  obtain ⟨e1, r1, he1⟩ := call_spec (gas := g) cf (by decide) (by omega) e he
  obtain ⟨-, -, valid, fit1, ⟨a,a'⟩⟩ := cf
  obtain ⟨e2, r2, m2, g2, he2, less, spent, sz2, cur2, r, node⟩ :=
    fors_spec (p := p) (gas := g-14) (dst := w256 (o+7)) hf hd forsAt hb subr hn le seedLen
      seedAt split.1 regs hk1 hk2 ha1 ha2 spaceF (holds_take digest (mdSize p)) fitBits
      (by change md.length ≤ 49; unfold p at mdLen dlen; omega) fs fLen cur space align
      (by decide) (by rw [toNat_w256 fit1]; exact valid) (by omega) e1 he1
  rw [toNat_w256 fit1] at he2
  obtain ⟨e3, r3, he3⟩ := jumpdest (gas := g2) a a' (by omega) e2 he2
  obtain ⟨e4, r4, he4⟩ := call_spec (gas := g2-1) ch (by decide) (by omega) e3 he3
  have small : SmallPos (splitPos 0 (rootIndex p u) p.leafBits) := by rw [split.2]; exact split.1
  have init : PosRegs m2 (splitPos 0 (rootIndex p u) p.leafBits) := by rw [split.2]; exact r
  obtain ⟨-, -, dest, fit2, -⟩ := ch
  obtain ⟨e5, r5, g5, less5, spent5, result⟩ :=
    ht_spec (p := p) (gas := g2-1-14) (dst := w256 (o+8+7)) (v := f) hf hd lab htAt hb subr
      hn le seedLen seedAt levels chains spaceW ts treeLen small init cur2 node
      (fors_length le _ _ _ _) (by omega) (by omega) (by decide)
      (by rw [toNat_w256 fit2]; exact dest) (by omega) e4 he4
  have reach := r1.trans (r2.trans (r3.trans (r4.trans r5)))
  change (match candidate p pk message sig with
    | none => Halted false (wordBytes 0) g5 st ss e5
    | some root => ∃ b, At code msg (w256 (o+8+7)).toNat [] b g5 st ss rd e5 ∧
        b.size = m2.size ∧ Reg b 0x800 (2*p.n+htStart p+layerBytes p p.hs.length) ∧
        Holds b 0x920 root.toByteArray) at result
  cases hroot : candidate p pk message sig with
  | none =>
    rw [hroot] at result
    have answer : verify profile pk message sig = false := by
      rw [verify_eq_candidate hk hs hm, hroot]; rfl
    rw [answer]
    exact ⟨e5, reach, result.1, g5, by unfold g at less; omega,
      by change gas - g5 ≤ verifierGas p message.length cost; unfold verifierGas; unfold g at less spent; omega, result⟩
  | some value =>
    rw [hroot] at result
    obtain ⟨b, atEnd, same, -, out⟩ := result
    rw [toNat_w256 fit2] at atEnd
    obtain ⟨last, r6, stopped, done⟩ := finish_verify_spec (gas := g5) hf finish hk hs hm hroot
      out root (by omega) (by omega) (by change finishGas p.n ≤ g5; omega) e5 atEnd
    exact ⟨last, reach.trans r6, stopped, _, by unfold g at less; omega,
      by change gas - (g5 - finishGas p.n) ≤ verifierGas p message.length cost; unfold verifierGas; unfold g at less spent; omega, done⟩

def InputFits (p : Plan) (size : Nat) : Prop :=
  size < 2^256 ∧ (p.plusC = false → 0x2400+headerSize p+messageSize p size < 2^256)

set_option maxHeartbeats 1300000 in
theorem verifier_spec (hf : .dencun ≤ fork) (fit : InputFits (plan profile) msg.data.size)
    (layout : VerifierLayout code profile q)
    (subr : (plan profile).plusC = false → ShakeSubroutine code q.shake cost msg st ss rd)
    (hg : verifierGas (plan profile) (messageSize (plan profile) msg.data.size) cost ≤ gas) :
    Spec fork (At code msg 0 [] .empty gas st ss rd) (Answer profile msg gas st ss (cost := cost)) := by
  by_cases bad : badLength (plan profile) msg.data.size
  · have paid : badGas (plan profile) ≤ gas := by
      unfold badGas
      unfold verifierGas at hg
      split <;> omega
    exact (wrong_length_verify_spec (st := st) (ss := ss) (rd := rd) hf layout.1.1
      layout.2.1 layout.2.2.1 fit.1 bad paid).consequence (fun _ x => x)
        (fun _ y => ⟨_, Nat.sub_le _ _, by unfold badGas verifierGas; split <;> omega, y⟩)
  let p := plan profile
  let input := msg.data.toList
  let pk := input.take (2*p.n)
  let sig := slice input (2*p.n) p.sigBytes
  let message := input.drop (fixedSize p)
  have size : input.length = msg.data.size := length_toList_eq_size _
  have ok : fixedSize p ≤ msg.data.size ∧
      (p.plusC = true → msg.data.size = fixedSize p+40) := by
    change ¬badLength p msg.data.size at bad
    unfold badLength requiredBytes at bad
    unfold fixedSize
    cases hp : p.plusC <;> simp only [hp, Bool.false_eq_true, ↓reduceIte] at bad ⊢ <;>
      constructor <;> first | omega | (intro; contradiction)
  have hk : pk.length = 2*p.n := by unfold pk; rw [List.length_take]; unfold fixedSize at ok; omega
  have hs : sig.length = p.sigBytes := by
    unfold sig slice; rw [List.length_take, List.length_drop]; unfold fixedSize at ok; omega
  have len : message.length = messageSize p msg.data.size := by
    unfold message; rw [List.length_drop, size]; rfl
  have total : msg.data.size = fixedSize p+message.length := by
    rw [len, messageSize]; omega
  have hm : p.plusC = true → message.length = 40 := by intro hp; have := ok.2 hp; omega
  have space : 0x2400+headerSize p+message.length < 2^256 := by
    cases hp : p.plusC with
    | false => rw [len]; exact fit.2 hp
    | true =>
      have limits' : Limits p := limits profile
      obtain ⟨-, le, -, fl, -⟩ := limits'
      rw [hm hp, headerSize]; omega
  have all : Holds msg.data 0 input.toByteArray := holds_list msg.data
  have signature := holds_slice (i := 2*p.n) (n := p.sigBytes) all
    (by unfold fixedSize at ok; omega)
  have data := holds_drop (n := fixedSize p) all (by omega)
  rw [Nat.zero_add] at signature data
  exact (valid_spec (profile := profile) (pk := pk) (message := message) (sig := sig) hf fit.1 layout
    subr space (holds_take all _) hk signature hs data total hm (by rw [len]; exact hg)).consequence
    (fun _ x => x) (fun _ ⟨g, hle, hsp, hhalt⟩ => ⟨g, hle, by rw [← len]; exact hsp, hhalt⟩)

variable {bound : Nat} {runChild : MessageRunner fork Nat bound} {evm : Evm fork Nat}

theorem verifier_runFrame (hf : .dencun ≤ fork) (fit : InputFits (plan profile) msg.data.size)
    (layout : VerifierLayout code profile q)
    (subr : (plan profile).plusC = false → ShakeSubroutine code q.shake cost msg st ss rd)
    (hg : verifierGas (plan profile) (messageSize (plan profile) msg.data.size) cost ≤ gas)
    (hp : At code msg 0 [] .empty gas st ss rd evm) (within : GasMeter.gasHeld evm.gas ≤ bound) :
    ∃ stopped, runFrame (step fork) (step_decreases fork) bound runChild evm within =
      .ok stopped ∧ Answer profile msg gas st ss stopped (cost := cost) :=
  (verifier_spec hf fit layout subr hg).runFrame hp within

theorem verifier_runsOk (hf : .dencun ≤ fork) (fit : InputFits (plan profile) msg.data.size)
    (layout : VerifierLayout code profile q)
    (subr : (plan profile).plusC = false → ShakeSubroutine code q.shake cost msg st ss rd)
    (hg : verifierGas (plan profile) (messageSize (plan profile) msg.data.size) cost ≤ gas)
    (hp : At code msg 0 [] .empty gas st ss rd evm) (within : GasMeter.gasHeld evm.gas ≤ bound) :
    RunsOk bound runChild evm within :=
  (verifier_spec hf fit layout subr hg).runsOk (fun _ ⟨_, _, _, h⟩ => h.2.1) hp within

def leanSphincsGas (size : Nat) :=
  verifierGas (plan .leanSphincs) (messageSize (plan .leanSphincs) size)

theorem leanSphincs_verify_spec (hf : .dencun ≤ fork) (fit : msg.data.size < 2^256)
    (hg : leanSphincsGas msg.data.size ≤ gas) :
    Spec fork (At leanSphincsCode msg 0 [] .empty gas st ss rd)
      (Answer .leanSphincs msg gas st ss) :=
  verifier_spec (cost := shakeFee) hf ⟨fit, by intro h; cases h⟩ leanSphincs_layout
    (by intro h; cases h) hg

theorem leanSphincs_verify_runFrame (hf : .dencun ≤ fork) (fit : msg.data.size < 2^256)
    (hg : leanSphincsGas msg.data.size ≤ gas)
    (hp : At leanSphincsCode msg 0 [] .empty gas st ss rd evm)
    (within : GasMeter.gasHeld evm.gas ≤ bound) :
    ∃ stopped, runFrame (step fork) (step_decreases fork) bound runChild evm within =
      .ok stopped ∧ ∃ g, g ≤ gas ∧ gas - g ≤ leanSphincsGas msg.data.size ∧ Halted false
        (wordBytes (if verifyData .leanSphincs msg.data.toList then 1 else 0)) g st ss stopped :=
  (leanSphincs_verify_spec hf fit hg).runFrame hp within

theorem leanSphincs_verify_runsOk (hf : .dencun ≤ fork) (fit : msg.data.size < 2^256)
    (hg : leanSphincsGas msg.data.size ≤ gas)
    (hp : At leanSphincsCode msg 0 [] .empty gas st ss rd evm)
    (within : GasMeter.gasHeld evm.gas ≤ bound) :
    RunsOk bound runChild evm within :=
  (leanSphincs_verify_spec hf fit hg).runsOk (fun _ ⟨_, _, _, h⟩ => h.2.1) hp within

/-- The answer of a frame that spent at most `bound` of its `gas`: it halts with no error,
returns the verdict word, and keeps the state and the substate. -/
def AnswerWithin (profile : Profile) (msg : Message fork) (bound gas : Nat)
    (st : State.TransactionState) (ss : Substate) (e : Evm fork Nat) : Prop :=
  ∃ g, g ≤ gas ∧ gas - g ≤ bound ∧
    Halted false (wordBytes (if verifyData profile msg.data.toList then 1 else 0)) g st ss e

/-- The gas that the `leanSPHINCS` verifier spends at most, on any calldata. -/
def leanSphincsMaxGas : Nat := 284641

/-- The one calldata length that the `leanSPHINCS` verifier reads past its first check. -/
theorem leanSphincs_required : requiredBytes (plan .leanSphincs) = 6852 := by decide

/-- On calldata of that length, the bound of `leanSphincs_verify_spec` is `leanSphincsMaxGas`. -/
theorem leanSphincsGas_required : leanSphincsGas 6852 = leanSphincsMaxGas := by decide +kernel

/-- **The `leanSPHINCS` verifier answers every call within 284,641 gas.**

From Dencun, on any calldata that fits a word and with at least `leanSphincsMaxGas` gas, it halts
with no error and returns the verdict word. It keeps the state and the substate. Calldata of any
other length than 6,852 bytes is rejected for 40 gas. -/
theorem leanSphincs_verify_spec_max (hf : .dencun ≤ fork) (fit : msg.data.size < 2^256)
    (hg : leanSphincsMaxGas ≤ gas) :
    Spec fork (At leanSphincsCode msg 0 [] .empty gas st ss rd)
      (AnswerWithin .leanSphincs msg leanSphincsMaxGas gas st ss) := by
  by_cases ok : msg.data.size = 6852
  · have eq : leanSphincsGas msg.data.size = leanSphincsMaxGas := by
      rw [ok]; exact leanSphincsGas_required
    exact (leanSphincs_verify_spec hf fit (by rw [eq]; exact hg)).consequence (fun _ x => x)
      (fun _ ⟨g, hle, hsp, hh⟩ => ⟨g, hle, by rw [← eq]; exact hsp, hh⟩)
  · have bad : badLength (plan .leanSphincs) msg.data.size := by
      simp only [badLength, leanSphincs_required]
      exact ok
    have layout := leanSphincs_layout
    have fee : badGas (plan .leanSphincs) = 40 := by decide
    have paid : badGas (plan .leanSphincs) ≤ gas := by
      rw [fee]; unfold leanSphincsMaxGas at hg; omega
    exact (wrong_length_verify_spec (st := st) (ss := ss) (rd := rd) hf layout.1.1 layout.2.1
      layout.2.2.1 fit bad paid).consequence (fun _ x => x)
        (fun _ y => ⟨_, Nat.sub_le _ _, by rw [fee]; unfold leanSphincsMaxGas; omega, y⟩)

end EvmShakeSlhDsa.SlhDsa.Proofs
