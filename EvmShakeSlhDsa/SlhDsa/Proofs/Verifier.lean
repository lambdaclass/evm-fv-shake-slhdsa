import EvmShakeSlhDsa.SlhDsa.Proofs.WotsHt

/-!
# Verifier entry, rejection and root comparison

The calldata and root predicates connect these blocks to the result of FIPS 205 Algorithm 20.
-/

namespace EvmShakeSlhDsa.SlhDsa.Proofs

open EthLib.Base EthLib.Execution EthLib.Execution.Evm EthLib.Execution.Evm.Logic
open EthLib.Cryptography.SlhDsa

variable {fork : Fork} {msg : Message fork} {st : State.TransactionState} {ss : Substate}
  {code mem rd : ByteArray} {pc gas : Nat} {rest : List U256}

def FinishAt (code : ByteArray) (o n : Nat) : Prop :=
  ByteAt code o 0x5b ∧ ReadAt code (o+1) 0x920 ∧ ShrAt code (o+5) n ∧
  PushAt code (o+5+shrSize n) 1 n ∧ ByteAt code (o+5+shrSize n+2) 0x35 ∧
  ShrAt code (o+5+shrSize n+3) n ∧ ByteAt code (o+5+shrSize n+3+shrSize n) 0x14 ∧
  RetAt code (o+5+shrSize n+3+shrSize n+1)

def finishGas (n : Nat) := 26 + 2 * shrGas n

theorem finish_spec {n : Nat} {root pkRoot : Bytes} (hf : .dencun ≤ fork)
    (h : FinishAt code pc n) (hn : 0 < n) (bound : n ≤ 32)
    (hl : root.length = n) (hp : pkRoot.length = n)
    (hm : Holds mem 0x920 root.toByteArray) (hk : Holds msg.data n pkRoot.toByteArray)
    (space : 0x920 + 32 ≤ mem.size) (ha : mem.size % 32 = 0)
    (hg : finishGas n ≤ gas) :
    Spec fork (At code msg pc [] mem gas st ss rd)
      (Halted false (wordBytes (if root = pkRoot then 1 else 0)) (gas - finishGas n) st ss) := by
  obtain ⟨⟨a, a'⟩, b, c, d, ⟨e, e'⟩, f, ⟨g, g'⟩, r⟩ := h
  have cost : outCost mem = 0 := by
    unfold outCost
    rw [extendMemory_of_le (by change 0 + 32 ≤ _; omega)]
  unfold finishGas at *
  refine Spec.seq (jumpdest a a' (by omega)) ?_
  refine Spec.seq (rd_spec b (by decide) space (by decide) (by omega)) ?_
  refine Spec.seq (shr_spec hf c (by decide) (by omega)) ?_
  refine Spec.seq (d.run (by decide) (by omega) (by evm_room)) ?_
  refine Spec.seq (calldataload e e' (by omega)) ?_
  refine Spec.seq (shr_spec hf f (by evm_room) (by omega)) ?_
  refine Spec.seq (eq_rule g g' (by omega)) ?_
  rw [toNat_w256 (show n < 2 ^ 256 by omega)]
  have eq :
      bitwiseShr (w256 (256 - 8*n)) (loadWord msg.data n 32) =
        bitwiseShr (w256 (256 - 8*n)) (loadWord mem 0x920 32) ↔ root = pkRoot := by
    rw [← BitVec.toNat_inj, load_high hk hp hn bound, load_high hm hl hn bound]
    exact ⟨fun h => ByteOrder.ofBE_inj (hl.trans hp.symm) h.symm, fun h => by rw [h]⟩
  simp only [equal, eq]
  rw [show gas - (26 + 2 * shrGas n) =
    gas - 1 - 6 - shrGas n - 3 - 3 - shrGas n - 3 - (10 + outCost mem) by omega]
  exact retBool_spec hf r ha (by decide) (by omega)

/-- Calldata consists of a fixed-width public key, a fixed-width signature and the message. -/
def verifyData (v : Profile) (input : Bytes) : Bool :=
  let p := plan v
  verify v (input.take (2*p.n)) (input.drop (2*p.n+p.sigBytes))
    (slice input (2*p.n) p.sigBytes)

theorem verifyData_encode (v : Profile) (pk message sig : Bytes)
    (key : pk.length = 2*(plan v).n) (signature : sig.length = (plan v).sigBytes) :
    verifyData v (pk ++ sig ++ message) = verify v pk message sig := by
  dsimp only [verifyData, slice]
  rw [← key, ← signature, ← List.length_append, List.drop_left,
    List.append_assoc, List.take_left, List.drop_left, List.take_left]

theorem verifyData_bad (v : Profile) (input : Bytes) (bad : badLength (plan v) input.length) :
    verifyData v input = false := by
  dsimp only [verifyData, slice, verify]
  apply ite_eq_left
  simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, List.length_take, List.length_drop]
  unfold badLength requiredBytes at bad
  split at bad
  · next h => simp only [h, true_and]; omega
  · left; omega

def candidate (p : Plan) (pk message sig : Bytes) : Option Bytes :=
  let seed := pk.take p.n
  let d := hashBytes p (sig.take p.n ++ pk ++ p.frame ++ message) p.mb
  let b := octets (p.k * p.a)
  let t := octets p.treeBits
  let tree := num (slice d b t) % 2 ^ p.treeBits
  let leaf := num (slice d (b+t) (octets p.leafBits)) % 2 ^ p.leafBits
  let f := fors p seed ⟨0,tree,leaf⟩ (d.take b) (sig.drop p.n)
  hypertree p seed (sig.drop (htStart p)) f (tree * 2 ^ p.leafBits + leaf)

theorem verify_eq_candidate {v : Profile} {pk message sig : Bytes}
    (hk : pk.length = 2*(plan v).n) (hs : sig.length = (plan v).sigBytes)
    (hm : (plan v).plusC = true → message.length = 40) :
    verify v pk message sig =
      (candidate (plan v) pk message sig == some (pk.drop (plan v).n)) := by
  have guard : ((plan v).plusC && message.length != 40) = false := by
    cases hp : (plan v).plusC with
    | false => rfl
    | true => simp [hm hp]
  simp only [verify, hk, hs, guard, bne_self_eq_false, Bool.false_or, Bool.false_eq_true,
    ↓reduceIte]
  rfl

theorem finish_verify_spec {v : Profile} {pk message sig root : Bytes}
    (hf : .dencun ≤ fork) (h : FinishAt code pc (plan v).n)
    (hk : pk.length = 2*(plan v).n) (hs : sig.length = (plan v).sigBytes)
    (hm : (plan v).plusC = true → message.length = 40)
    (result : candidate (plan v) pk message sig = some root)
    (value : Holds mem 0x920 root.toByteArray)
    (data : Holds msg.data (plan v).n (pk.drop (plan v).n).toByteArray)
    (space : 0x920 + 32 ≤ mem.size) (ha : mem.size % 32 = 0)
    (hg : finishGas (plan v).n ≤ gas) :
    Spec fork (At code msg pc [] mem gas st ss rd)
      (Halted false (wordBytes (if verify v pk message sig then 1 else 0))
        (gas - finishGas (plan v).n) st ss) := by
  have b := plan_bounds v
  have len : root.length = (plan v).n := by
    unfold candidate at result
    exact ht_length b.2.1 (fors_length b.2.1 _ _ _ _) result
  rw [verify_eq_candidate hk hs hm, result]
  simp only [beq_iff_eq, Option.some.injEq]
  exact finish_spec hf h b.1 b.2.1 len (by rw [List.length_drop]; omega) value data space ha hg

theorem wrong_length_verify_spec {v : Profile} {dst : Nat} (hf : .dencun ≤ fork)
    (h : CheckAt code (plan v) dst) (r : RejectAt code dst) (hd : dst < 2 ^ 256)
    (fit : msg.data.size < 2 ^ 256) (bad : badLength (plan v) msg.data.size)
    (hg : badGas (plan v) ≤ gas) :
    Spec fork (At code msg 0 [] .empty gas st ss rd)
      (Halted false (wordBytes (if verifyData v msg.data.toList then 1 else 0))
        (gas - badGas (plan v)) st ss) := by
  rw [verifyData_bad _ _ (by rwa [length_toList_eq_size])]
  exact wrong_length_spec hf h r hd fit bad hg

theorem wrong_length_runFrame {v : Profile} {dst bound : Nat}
    {runChild : MessageRunner fork Nat bound} {evm : Evm fork Nat}
    (hf : .dencun ≤ fork) (h : CheckAt code (plan v) dst) (r : RejectAt code dst)
    (hd : dst < 2 ^ 256) (fit : msg.data.size < 2 ^ 256)
    (bad : badLength (plan v) msg.data.size) (hg : badGas (plan v) ≤ gas)
    (hp : At code msg 0 [] .empty gas st ss rd evm) (within : GasMeter.gasHeld evm.gas ≤ bound) :
    ∃ stopped, runFrame (step fork) (step_decreases fork) bound runChild evm within =
      .ok stopped ∧ Halted false (wordBytes 0) (gas - badGas (plan v)) st ss stopped :=
  (wrong_length_spec hf h r hd fit bad hg).runFrame hp within

theorem wrong_length_runsOk {v : Profile} {dst bound : Nat}
    {runChild : MessageRunner fork Nat bound} {evm : Evm fork Nat}
    (hf : .dencun ≤ fork) (h : CheckAt code (plan v) dst) (r : RejectAt code dst)
    (hd : dst < 2 ^ 256) (fit : msg.data.size < 2 ^ 256)
    (bad : badLength (plan v) msg.data.size) (hg : badGas (plan v) ≤ gas)
    (hp : At code msg 0 [] .empty gas st ss rd evm) (within : GasMeter.gasHeld evm.gas ≤ bound) :
    RunsOk bound runChild evm within :=
  (wrong_length_spec hf h r hd fit bad hg).runsOk (fun _ q => q.2.1) hp within

/-- The 1,509-byte Keccak program, packed most significant word first. -/
def leanSphincsNumber : Nat := NatCode.ofWords
  [0x000000000000000000000000000000000000000000000000000000611ac43614,
   0x156100f457601460286124003760285f612414375f61243c53601261243d5360,
   0x6c61243e53606561243f53606161244053606e61244153605361244253605061,
   0x244353604861244453604961244553604e612446536043612447536053612448,
   0x53603a61244953603161244a53603661244b53603061244c53602d61244d5360,
   0x7661244e53603161244f53611a9c3603611a9c61245037607861240020610a00,
   0x52610a165160e01c6301ffffff1661084052610a1a5160f81c601f1661086052,
   0x603c610800525f610820526100d76100fc565b6100df6102c8565b6109205160,
   0x601c60143560601c145f5260205ff35b5f5f5260205ff35b5f6108c052600a61,
   0x0940525b6108c051600a028060031c610a0001519060071660f6031c6103ff16,
   0x6108c051600a1b17610880526108205160a81b6108405160681b176c03000000,
   0x000000000000000000176108605160401b175f60201b1761088051176119e052,
   0x60145f6119d637601461080051611a0037610800516014016108005261018a60,
   0x146105d8565b610192610208565b60146109206108c051601402611400015e61,
   0x08c0516001016108c05260116108c05110610108576108205160a81b61084051,
   0x60681b176c04000000000000000000000000176108605160401b175f60201b17,
   0x5f176119e05260145f6119d637610154611400611a005e6102066101546105d8,
   0x565b565b5f6108a0525b6108805160011661023c576014610920611a005e6014,
   0x61080051611a1437610800516014016108005261025b565b601461080051611a,
   0x003761080051601401610800526014610920611a145e5b6108805160011c6108,
   0x80526108a0516001016108a0526108205160a81b6108405160681b176c030000,
   0x00000000000000000000176108605160401b176108a05160201b176108805117,
   0x6119e05260145f6119d6376102b960286105d8565b610940516108a051106102,
   0x0e57565b5b600561094052600261082051106102e1576014610940525b6102e9,
   0x610350565b61086051610880526102f9610520565b6108205160010161082052,
   0x600361082051101561034e576005610940526002610820511061032857601461,
   0x0940525b610840516001610940511b6001900316610860526108405161094051,
   0x1c610840526102c9565b565b6108205160a81b6108405160681b176c07000000,
   0x000000000000000000176108605160401b175f60201b175f176119e05260145f,
   0x6119d6376014610920611a005e600461080051611a1437610800516004016108,
   0x00526103b060186105d8565b6014610920610a805e5f6108c0525f610900525b,
   0x6108c05160011c610a8001516108c05160011660021b60fc031c600f16610900,
   0x5101610900526108c0516001016108c05260286108c051106103c45761090051,
   0x61017714156100f4575f6108c0525b6108c05160011c610a8001516108c05160,
   0x011660021b60fc031c600f166108e05260146108005161092037610800516014,
   0x01610800525b600f6108e05110156104aa576108205160a81b6108405160681b,
   0x175f176108605160401b176108c05160201b176108e051176119e05260145f61,
   0x19d6376014610920611a005e61049a60146105d8565b6108e0516001016108e0,
   0x5261044a565b60146109206108c051601402610b00015e6108c0516001016108,
   0xc05260286108c05110610413576108205160a81b6108405160681b176c010000,
   0x00000000000000000000176108605160401b175f60201b175f176119e0526014,
   0x5f6119d637610320610b00611a005e61051e6103206105d8565b565b5f6108a0,
   0x525b61088051600116610554576014610920611a005e601461080051611a1437,
   0x6108005160140161080052610573565b601461080051611a0037610800516014,
   0x01610800526014610920611a145e5b6108805160011c610880526108a0516001,
   0x016108a0526108205160a81b6108405160681b176c0200000000000000000000,
   0x0000176108a05160201b1761088051176119e05260145f6119d6376105c96028,
   0x6105d8565b610940516108a0511061052657565b602a016119d6206109205256]

def leanSphincsCode : ByteArray := NatCode.ofNat leanSphincsNumber 1509

theorem byte_at_nat {x n i : Nat} {b : UInt8} (hi : i < n) (hb : NatCode.natByte x n i = b) :
    ByteAt (NatCode.ofNat x n) i b :=
  ⟨by rw [NatCode.size_ofNat]; exact hi, by rw [NatCode.getElem_ofNat]; exact hb⟩

theorem push_at_nat {x n i v : Nat} {k : Fin 33} (hi : i + k.val < n)
    (hb : NatCode.natByte x n i = 0x5f + k.val.toUInt8)
    (hv : (x >>> (8 * (n - 1 - (i + k.val)))) % 256 ^ k.val = v) :
    PushAt (NatCode.ofNat x n) i k v :=
  ⟨byte_at_nat (by omega) hb, by rw [NatCode.pushData_ofNat _ _ _ _ hi, hv]⟩

set_option maxHeartbeats 1600000 in
theorem leanSphincs_blocks :
    CheckAt leanSphincsCode (plan .leanSphincs) 244 ∧ RejectAt leanSphincsCode 244 ∧
    SumAt leanSphincsCode 1025 244 ∧ FinishAt leanSphincsCode 223 20 ∧
    SumLoopAt leanSphincsCode 964 40 ∧ DigitAt leanSphincsCode 1044 ∧ KeccakBodyAt leanSphincsCode 1496 ∧
    TakeAt leanSphincsCode 364 0x1a00 20 ∧ TakeAt leanSphincsCode 1077 0x920 20 ∧
    CdAt leanSphincsCode 10 0x2400 40 20 ∧ CdAt leanSphincsCode 18 0x2414 0 40 ∧
    SaveAt leanSphincsCode 403 0x1400 20 ∧ SaveAt leanSphincsCode 1195 0xb00 20 ∧
    InitAt leanSphincsCode 945 20 := by
  unfold leanSphincsCode
  simp only [CheckAt, plan, RejectAt, JumpIfAt, RetAt, SumAt, ReadAt, FinishAt, ShrAt,
    shrSize, SumLoopAt, IncAt, BelowAt, DigitAt, WriteAt, KeccakBodyAt, HashEntryAt,
    TakeAt, CdAt, InitAt, SaveAt, Nat.reduceEqDiff, ↓reduceIte]
  repeat' first
    | with_reducible apply And.intro
    | exact byte_at_nat (by decide) (by decide +kernel)
    | exact push_at_nat (by decide) (by decide +kernel) (by decide +kernel)
    | exact NatCode.valid_of_walk (by decide +kernel) (by decide +kernel)

theorem leanSphincs_wrong_length_spec (hf : .dencun ≤ fork) (fit : msg.data.size < 2 ^ 256)
    (bad : msg.data.size ≠ 6852) (hg : 40 ≤ gas) :
    Spec fork (At leanSphincsCode msg 0 [] .empty gas st ss rd)
      (Halted false (wordBytes 0) (gas - 40) st ss) :=
  wrong_length_spec hf leanSphincs_blocks.1 leanSphincs_blocks.2.1 (by decide) fit bad hg

theorem leanSphincs_size : leanSphincsCode.size = 1509 := NatCode.size_ofNat _ _

theorem leanSphincs_destinations :
    NatCode.jumpDests leanSphincsNumber 1509 =
      [215, 223, 244, 252, 264, 394, 402, 518, 520, 526, 572, 603, 697, 712, 713, 737,
       745, 761, 808, 846, 848, 944, 964, 1043, 1098, 1178, 1194, 1310, 1312, 1318,
       1364, 1395, 1481, 1496] := by
  decide +kernel

theorem leanSphincs_wrong_length_runFrame {bound : Nat} {runChild : MessageRunner fork Nat bound}
    {evm : Evm fork Nat} (hf : .dencun ≤ fork) (fit : msg.data.size < 2 ^ 256)
    (bad : msg.data.size ≠ 6852) (hg : 40 ≤ gas)
    (hp : At leanSphincsCode msg 0 [] .empty gas st ss rd evm)
    (within : GasMeter.gasHeld evm.gas ≤ bound) :
    ∃ stopped, runFrame (step fork) (step_decreases fork) bound runChild evm within =
      .ok stopped ∧ Halted false (wordBytes 0) (gas-40) st ss stopped :=
  (leanSphincs_wrong_length_spec hf fit bad hg).runFrame hp within

theorem leanSphincs_wrong_length_runsOk {bound : Nat} {runChild : MessageRunner fork Nat bound}
    {evm : Evm fork Nat} (hf : .dencun ≤ fork) (fit : msg.data.size < 2 ^ 256)
    (bad : msg.data.size ≠ 6852) (hg : 40 ≤ gas)
    (hp : At leanSphincsCode msg 0 [] .empty gas st ss rd evm)
    (within : GasMeter.gasHeld evm.gas ≤ bound) :
    RunsOk bound runChild evm within :=
  (leanSphincs_wrong_length_spec hf fit bad hg).runsOk (fun _ q => q.2.1) hp within

theorem leanSphincs_prepare_reject {seed message sig : Bytes} {u : Pos}
    (hf : .dencun ≤ fork)
    (source : Holds mem 0x920 (encoded (plan .leanSphincs) seed u message sig).toByteArray)
    (bad : digitSum (encoded (plan .leanSphincs) seed u message sig) 40 ≠ 375)
    (space : 0xb00 ≤ mem.size) (ha : mem.size % 32 = 0)
    (hr : rest.length + 3 ≤ STACK_LIMIT) (hg : 4592 ≤ gas) :
    wots (plan .leanSphincs) seed u message sig = none ∧
    Spec fork (At leanSphincsCode msg 945 rest mem gas st ss rd)
      (Halted false (wordBytes 0) (gas-4592) st ss) := by
  obtain ⟨-, r, c, -, loop, -, -, -, -, -, -, -, -, init⟩ := leanSphincs_blocks
  exact prepare_reject_spec hf (by decide : 945 + 19 < 2^256) (by decide : 244 < 2^256)
    init loop c r source bad space ha hr hg

theorem leanSphincs_climb_blocks :
    JoinAt leanSphincsCode 603 ∧ JoinAt leanSphincsCode 1395 ∧
    ClimbTestAt leanSphincsCode 697 526 ∧ ClimbTestAt leanSphincsCode 1481 1318 := by
  unfold leanSphincsCode
  simp only [JoinAt, ClimbTestAt, JumpIfAt, ReadAt, IncAt, WriteAt]
  repeat' first
    | with_reducible apply And.intro
    | exact byte_at_nat (by decide) (by decide +kernel)
    | exact push_at_nat (by decide) (by decide +kernel) (by decide +kernel)
    | exact NatCode.valid_of_walk (by decide +kernel) (by decide +kernel)

structure Front where
  finish : Nat
  reject : Nat
  bytes : ByteArray

/-- The portion from entry through the rejection handler, before the FORS subroutine. -/
def front (v : Profile) : Front :=
  match (plan v).n, (plan v).hs.length with
  | 20, _ => ⟨223, 244, NatCode.ofNat (NatCode.ofWords
      [0x00000000611ac43614156100f457601460286124003760285f612414375f6124,
       0x3c53601261243d53606c61243e53606561243f53606161244053606e61244153,
       0x605361244253605061244353604861244453604961244553604e612446536043,
       0x61244753605361244853603a61244953603161244a53603661244b5360306124,
       0x4c53602d61244d53607661244e53603161244f53611a9c3603611a9c61245037,
       0x607861240020610a0052610a165160e01c6301ffffff1661084052610a1a5160,
       0xf81c601f1661086052603c610800525f610820526100d76100fc565b6100df61,
       0x02c8565b6109205160601c60143560601c145f5260205ff35b5f5f5260205ff3]) 252⟩
  | 16, 7 => ⟨131, 152, NatCode.ofNat (NatCode.ofWords
      [0x611ed0361061009857601060206124003760205f612410375f612430535f6124,
       0x3153611ed03603611ed061243237610045601e610a00611ed036036032016124,
       0x0061050a565b610a155160c81c663fffffffffffff1661084052610a1c5160f0,
       0x1c6101ff16610860526030610800525f6108205261007b6100a0565b61008361,
       0x026a565b6109205160801c60103560801c145f5260205ff35b5f5f5260205ff3]) 160⟩
  | 16, 22 => ⟨131, 152, NatCode.ofNat (NatCode.ofWords
      [0x6142e0361061009857601060206124003760205f612410375f612430535f6124,
       0x31536142e036036142e0612432376100456022610a006142e036036032016124,
       0x0061050b565b610a195160c01c677fffffffffffffff1661084052610a215160,
       0xf81c600716610860526030610800525f6108205261007b6100a0565b61008361,
       0x026b565b6109205160801c60103560801c145f5260205ff35b5f5f5260205ff3]) 160⟩
  | 24, 7 => ⟨131, 152, NatCode.ofNat (NatCode.ofWords
      [0x613f90361061009857601860306124003760305f612418375f612448535f6124,
       0x4953613f903603613f9061244a376100456027610a00613f903603604a016124,
       0x0061050c565b610a1e5160c81c663fffffffffffff1661084052610a255160f0,
       0x1c6101ff16610860526048610800525f6108205261007b6100a0565b61008361,
       0x026c565b6109205160401c60183560401c145f5260205ff35b5f5f5260205ff3]) 160⟩
  | 24, 22 => ⟨131, 152, NatCode.ofNat (NatCode.ofWords
      [0x618b80361061009857601860306124003760305f612418375f612448535f6124,
       0x4953618b803603618b8061244a37610045602a610a00618b803603604a016124,
       0x0061050b565b610a215160c01c677fffffffffffffff1661084052610a295160,
       0xf81c600716610860526048610800525f6108205261007b6100a0565b61008361,
       0x026b565b6109205160401c60183560401c145f5260205ff35b5f5f5260205ff3]) 160⟩
  | 32, 8 => ⟨130, 149, NatCode.ofNat (NatCode.ofWords
      [0x0000006174a0361061009557602060406124003760405f612420375f61246053,
       0x5f612461536174a036036174a061246237610045602f610a006174a036036062,
       0x01612400610509565b610a275160c81c66ffffffffffffff1661084052610a2e,
       0x5160f81c60ff16610860526060610800525f6108205261007a61009d565b6100,
       0x82610269565b610920515f1c6020355f1c145f5260205ff35b5f5f5260205ff3]) 157⟩
  | _, _ => ⟨131, 150, NatCode.ofNat (NatCode.ofWords
      [0x000061c300361061009657602060406124003760405f612420375f612460535f,
       0x6124615361c300360361c300612462376100456031610a0061c3003603606201,
       0x61240061050a565b610a285160c01c67ffffffffffffffff1661084052610a30,
       0x5160f81c600f16610860526060610800525f6108205261007b61009e565b6100,
       0x8361026a565b610920515f1c6020355f1c145f5260205ff35b5f5f5260205ff3]) 158⟩

theorem prefix_boundary {prog : ByteArray} {i j : Nat} (h : Holds code 0 prog)
    (b : BoundaryFrom prog i j) : BoundaryFrom code i j := by
  have fit := h.1
  induction b with
  | here hi => exact .here (by omega)
  | @step i j hi _ ih =>
    have byte := h.byteAtOrZero_eq hi
    rw [Nat.zero_add] at byte
    apply BoundaryFrom.step (by omega)
    rw [Evm.nextOpcode_eq, byte, ← Evm.nextOpcode_eq]
    exact ih

theorem prefix_dest {prog : ByteArray} {i : Nat} (h : Holds code 0 prog)
    (d : isValidJumpDest (validJumpDestinations prog) i = true) :
    isValidJumpDest (validJumpDestinations code) i = true := by
  obtain ⟨b, byte⟩ := isValidJumpDest_iff_boundaryFrom.mp d
  refine isValidJumpDest_iff_boundaryFrom.mpr ⟨prefix_boundary h b, ?_⟩
  simpa only [Nat.zero_add] using (h.byteAtOrZero_eq b.bounds.2).trans byte

theorem prefix_byte {prog : ByteArray} {i : Nat} {b : UInt8} (h : Holds code 0 prog)
    (op : ByteAt prog i b) : ByteAt code i b := by
  obtain ⟨hi, byte⟩ := op
  have fit := h.1
  refine ⟨by omega, ?_⟩
  simpa only [Nat.zero_add] using (h.getElem hi).trans byte

theorem prefix_push {prog : ByteArray} {i x : Nat} {k : Fin 33} (h : Holds code 0 prog)
    (hi : i + k.val < prog.size) (p : PushAt prog i k x) : PushAt code i k x := by
  refine ⟨prefix_byte h p.1, ?_⟩
  have eq := (h.pushData hi).trans ((holds_self prog).pushData hi).symm
  simp only [Nat.zero_add] at eq
  exact eq.trans p.2

set_option maxHeartbeats 3200000 in
theorem front_blocks {v : Profile} (h : Holds code 0 (front v).bytes) :
    CheckAt code (plan v) (front v).reject ∧ RejectAt code (front v).reject ∧
    FinishAt code (front v).finish (plan v).n ∧ (front v).reject < 2 ^ 256 := by
  cases v
  case' fips p hv =>
    simp only [Params.valid, standard, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [front, plan, List.length_replicate, List.length_cons, List.length_nil,
      CheckAt, RejectAt, JumpIfAt, RetAt, ReadAt, FinishAt, ShrAt, shrSize,
      Nat.reduceEqDiff, Bool.false_eq_true, ↓reduceIte] at h ⊢
    repeat' first
      | with_reducible apply And.intro
      | exact prefix_byte h (byte_at_nat (by decide) (by decide +kernel))
      | exact prefix_push h (by rw [NatCode.size_ofNat]; decide)
          (push_at_nat (by decide) (by decide +kernel) (by decide +kernel))
      | exact prefix_dest h (NatCode.valid_of_walk (by decide +kernel) (by decide +kernel))
      | decide

theorem prefix_wrong_length_spec {v : Profile} (hf : .dencun ≤ fork)
    (h : Holds code 0 (front v).bytes) (fit : msg.data.size < 2 ^ 256)
    (bad : badLength (plan v) msg.data.size) (hg : badGas (plan v) ≤ gas) :
    Spec fork (At code msg 0 [] .empty gas st ss rd)
      (Halted false (wordBytes 0) (gas-badGas (plan v)) st ss) := by
  obtain ⟨a, b, _, d⟩ := front_blocks h
  exact wrong_length_spec hf a b d fit bad hg

theorem prefix_wrong_length_runFrame {v : Profile} {bound : Nat}
    {runChild : MessageRunner fork Nat bound} {evm : Evm fork Nat}
    (hf : .dencun ≤ fork) (h : Holds code 0 (front v).bytes)
    (fit : msg.data.size < 2 ^ 256) (bad : badLength (plan v) msg.data.size)
    (hg : badGas (plan v) ≤ gas) (hp : At code msg 0 [] .empty gas st ss rd evm)
    (within : GasMeter.gasHeld evm.gas ≤ bound) :
    ∃ stopped, runFrame (step fork) (step_decreases fork) bound runChild evm within =
      .ok stopped ∧ Halted false (wordBytes 0) (gas-badGas (plan v)) st ss stopped :=
  (prefix_wrong_length_spec hf h fit bad hg).runFrame hp within

theorem prefix_wrong_length_runsOk {v : Profile} {bound : Nat}
    {runChild : MessageRunner fork Nat bound} {evm : Evm fork Nat}
    (hf : .dencun ≤ fork) (h : Holds code 0 (front v).bytes)
    (fit : msg.data.size < 2 ^ 256) (bad : badLength (plan v) msg.data.size)
    (hg : badGas (plan v) ≤ gas) (hp : At code msg 0 [] .empty gas st ss rd evm)
    (within : GasMeter.gasHeld evm.gas ≤ bound) :
    RunsOk bound runChild evm within :=
  (prefix_wrong_length_spec hf h fit bad hg).runsOk (fun _ q => q.2.1) hp within

end EvmShakeSlhDsa.SlhDsa.Proofs
