import EvmShakeSlhDsa.Shake256.Proofs.Perm
import EvmShakeSlhDsa.Shake256.Proofs.Xof
import EthLib.Execution.Proofs.Evm.Logic.Relocated

/-!
# Position-Independent Relocation Proof for the Embedded EVM `SHAKE256` Subroutine

Proves `shakeAt_of_relocated` and `relocated_shake_spec`: for ANY contract bytecode `code`
holding the 3,141-byte relocated `Shake256.shake` prefix at offset `o` (`o + 4298 < 65536`)
followed by `permBytesAt (o + 3140)` (4,514 bytes total), calling `o` executes exact
`EthLib.Cryptography.Hash.Keccak.shake256` with exact `shakeCost` and `Frame 1920`.

Instantiates all six FIPS 205 `SLH-DSA-SHAKE` verifiers (`o ∈ {1289, 1290, 1291, 1292}`)
without repeating any sponge or permutation proofs.
-/

namespace EvmShakeSlhDsa.Shake256.Proofs

open EthLib.Base (Fork U256 byteAtOrZero)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Cryptography.Hash.Keccak

-- padded=3168, nwords=99
def shakePrefixNumber : Nat := EthLib.Execution.Evm.Logic.NatCode.ofWords [
  0x0000000000000000000000000000000000000000000000000000005b61070052,
  0x610720526107405261076052610320365f375b60886107205110610031576088,
  0x610700516106605e61005b565b6088366106603761072051610700516106605e,
  0x601f6107205161066001536106c8516080176106c8525b6106605160c01c8066,
  0xff00ff00ff00ff1660081b9060081c66ff00ff00ff00ff16178065ffff0000ff,
  0xff1660101b9060101c65ffff0000ffff16178063ffffffff1660201b9060201c,
  0x63ffffffff16175f51185f526106685160c01c8066ff00ff00ff00ff1660081b,
  0x9060081c66ff00ff00ff00ff16178065ffff0000ffff1660101b9060101c65ff,
  0xff0000ffff16178063ffffffff1660201b9060201c63ffffffff161760205118,
  0x6020526106705160c01c8066ff00ff00ff00ff1660081b9060081c66ff00ff00,
  0xff00ff16178065ffff0000ffff1660101b9060101c65ffff0000ffff16178063,
  0xffffffff1660201b9060201c63ffffffff1617604051186040526106785160c0,
  0x1c8066ff00ff00ff00ff1660081b9060081c66ff00ff00ff00ff16178065ffff,
  0x0000ffff1660101b9060101c65ffff0000ffff16178063ffffffff1660201b90,
  0x60201c63ffffffff1617606051186060526106805160c01c8066ff00ff00ff00,
  0xff1660081b9060081c66ff00ff00ff00ff16178065ffff0000ffff1660101b90,
  0x60101c65ffff0000ffff16178063ffffffff1660201b9060201c63ffffffff16,
  0x17608051186080526106885160c01c8066ff00ff00ff00ff1660081b9060081c,
  0x66ff00ff00ff00ff16178065ffff0000ffff1660101b9060101c65ffff0000ff,
  0xff16178063ffffffff1660201b9060201c63ffffffff161760a0511860a05261,
  0x06905160c01c8066ff00ff00ff00ff1660081b9060081c66ff00ff00ff00ff16,
  0x178065ffff0000ffff1660101b9060101c65ffff0000ffff16178063ffffffff,
  0x1660201b9060201c63ffffffff161760c0511860c0526106985160c01c8066ff,
  0x00ff00ff00ff1660081b9060081c66ff00ff00ff00ff16178065ffff0000ffff,
  0x1660101b9060101c65ffff0000ffff16178063ffffffff1660201b9060201c63,
  0xffffffff161760e0511860e0526106a05160c01c8066ff00ff00ff00ff166008,
  0x1b9060081c66ff00ff00ff00ff16178065ffff0000ffff1660101b9060101c65,
  0xffff0000ffff16178063ffffffff1660201b9060201c63ffffffff1617610100,
  0x5118610100526106a85160c01c8066ff00ff00ff00ff1660081b9060081c66ff,
  0x00ff00ff00ff16178065ffff0000ffff1660101b9060101c65ffff0000ffff16,
  0x178063ffffffff1660201b9060201c63ffffffff161761012051186101205261,
  0x06b05160c01c8066ff00ff00ff00ff1660081b9060081c66ff00ff00ff00ff16,
  0x178065ffff0000ffff1660101b9060101c65ffff0000ffff16178063ffffffff,
  0x1660201b9060201c63ffffffff16176101405118610140526106b85160c01c80,
  0x66ff00ff00ff00ff1660081b9060081c66ff00ff00ff00ff16178065ffff0000,
  0xffff1660101b9060101c65ffff0000ffff16178063ffffffff1660201b906020,
  0x1c63ffffffff16176101605118610160526106c05160c01c8066ff00ff00ff00,
  0xff1660081b9060081c66ff00ff00ff00ff16178065ffff0000ffff1660101b90,
  0x60101c65ffff0000ffff16178063ffffffff1660201b9060201c63ffffffff16,
  0x176101805118610180526106c85160c01c8066ff00ff00ff00ff1660081b9060,
  0x081c66ff00ff00ff00ff16178065ffff0000ffff1660101b9060101c65ffff00,
  0x00ffff16178063ffffffff1660201b9060201c63ffffffff16176101a0511861,
  0x01a0526106d05160c01c8066ff00ff00ff00ff1660081b9060081c66ff00ff00,
  0xff00ff16178065ffff0000ffff1660101b9060101c65ffff0000ffff16178063,
  0xffffffff1660201b9060201c63ffffffff16176101c051186101c0526106d851,
  0x60c01c8066ff00ff00ff00ff1660081b9060081c66ff00ff00ff00ff16178065,
  0xffff0000ffff1660101b9060101c65ffff0000ffff16178063ffffffff166020,
  0x1b9060201c63ffffffff16176101e051186101e0526106e05160c01c8066ff00,
  0xff00ff00ff1660081b9060081c66ff00ff00ff00ff16178065ffff0000ffff16,
  0x60101b9060101c65ffff0000ffff16178063ffffffff1660201b9060201c63ff,
  0xffffff161761020051186102005261063a610c44565b60886107205110610660,
  0x5761070051608801610700526088610720510361072052610017565b61076051,
  0x15610c42575f518066ff00ff00ff00ff1660081b9060081c66ff00ff00ff00ff,
  0x16178065ffff0000ffff1660101b9060101c65ffff0000ffff16178063ffffff,
  0xff1660201b9060201c63ffffffff161760c01b610660526020518066ff00ff00,
  0xff00ff1660081b9060081c66ff00ff00ff00ff16178065ffff0000ffff166010,
  0x1b9060101c65ffff0000ffff16178063ffffffff1660201b9060201c63ffffff,
  0xff161760c01b610668526040518066ff00ff00ff00ff1660081b9060081c66ff,
  0x00ff00ff00ff16178065ffff0000ffff1660101b9060101c65ffff0000ffff16,
  0x178063ffffffff1660201b9060201c63ffffffff161760c01b61067052606051,
  0x8066ff00ff00ff00ff1660081b9060081c66ff00ff00ff00ff16178065ffff00,
  0x00ffff1660101b9060101c65ffff0000ffff16178063ffffffff1660201b9060,
  0x201c63ffffffff161760c01b610678526080518066ff00ff00ff00ff1660081b,
  0x9060081c66ff00ff00ff00ff16178065ffff0000ffff1660101b9060101c65ff,
  0xff0000ffff16178063ffffffff1660201b9060201c63ffffffff161760c01b61,
  0x06805260a0518066ff00ff00ff00ff1660081b9060081c66ff00ff00ff00ff16,
  0x178065ffff0000ffff1660101b9060101c65ffff0000ffff16178063ffffffff,
  0x1660201b9060201c63ffffffff161760c01b6106885260c0518066ff00ff00ff,
  0x00ff1660081b9060081c66ff00ff00ff00ff16178065ffff0000ffff1660101b,
  0x9060101c65ffff0000ffff16178063ffffffff1660201b9060201c63ffffffff,
  0x161760c01b6106905260e0518066ff00ff00ff00ff1660081b9060081c66ff00,
  0xff00ff00ff16178065ffff0000ffff1660101b9060101c65ffff0000ffff1617,
  0x8063ffffffff1660201b9060201c63ffffffff161760c01b6106985261010051,
  0x8066ff00ff00ff00ff1660081b9060081c66ff00ff00ff00ff16178065ffff00,
  0x00ffff1660101b9060101c65ffff0000ffff16178063ffffffff1660201b9060,
  0x201c63ffffffff161760c01b6106a052610120518066ff00ff00ff00ff166008,
  0x1b9060081c66ff00ff00ff00ff16178065ffff0000ffff1660101b9060101c65,
  0xffff0000ffff16178063ffffffff1660201b9060201c63ffffffff161760c01b,
  0x6106a852610140518066ff00ff00ff00ff1660081b9060081c66ff00ff00ff00,
  0xff16178065ffff0000ffff1660101b9060101c65ffff0000ffff16178063ffff,
  0xffff1660201b9060201c63ffffffff161760c01b6106b052610160518066ff00,
  0xff00ff00ff1660081b9060081c66ff00ff00ff00ff16178065ffff0000ffff16,
  0x60101b9060101c65ffff0000ffff16178063ffffffff1660201b9060201c63ff,
  0xffffff161760c01b6106b852610180518066ff00ff00ff00ff1660081b906008,
  0x1c66ff00ff00ff00ff16178065ffff0000ffff1660101b9060101c65ffff0000,
  0xffff16178063ffffffff1660201b9060201c63ffffffff161760c01b6106c052,
  0x6101a0518066ff00ff00ff00ff1660081b9060081c66ff00ff00ff00ff161780,
  0x65ffff0000ffff1660101b9060101c65ffff0000ffff16178063ffffffff1660,
  0x201b9060201c63ffffffff161760c01b6106c8526101c0518066ff00ff00ff00,
  0xff1660081b9060081c66ff00ff00ff00ff16178065ffff0000ffff1660101b90,
  0x60101c65ffff0000ffff16178063ffffffff1660201b9060201c63ffffffff16,
  0x1760c01b6106d0526101e0518066ff00ff00ff00ff1660081b9060081c66ff00,
  0xff00ff00ff16178065ffff0000ffff1660101b9060101c65ffff0000ffff1617,
  0x8063ffffffff1660201b9060201c63ffffffff161760c01b6106d85261020051,
  0x8066ff00ff00ff00ff1660081b9060081c66ff00ff00ff00ff16178065ffff00,
  0x00ffff1660101b9060101c65ffff0000ffff16178063ffffffff1660201b9060,
  0x201c63ffffffff161760c01b6106e05260886107605110610c35576088610660,
  0x610740515e608861076051036107605261074051608801610740526107605115,
  0x610c4257610c30610c44565b610660565b61076051610660610740515e5b565b
]


/-- Canonical 3,141-byte `Shake256.shake` prefix linked at offset `0` (through `perm` JUMPDEST). -/
def shakeBlock : ByteArray := NatCode.ofNat shakePrefixNumber 3141

/-- Bitmask of the 12 relocated `PUSH2` jump-target instructions inside `shakeBlock`. -/
def shakeRelocMask : Nat := 0x2122000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040100000040048000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200080000000

/-- Bitmask of the 10 `JUMPDEST` offsets inside `shakeBlock`. -/
def shakeDestMask : Nat := 0x140021000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000002000000800001

/-- Bitmask of all fixed (non-relocated) bytes in `0..3140` of `shakeBlock`. -/
def shakeFixedMask : Nat := 0x1ffff3933fffffffff9ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe7f9fffffe7fe4fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff3ffcffffffff

private abbrev ShakeReloc (code : ByteArray) (o : Nat) : Prop :=
  Relocated code o shakeBlock shakeFixedMask shakeRelocMask shakeDestMask

private theorem size_shakeBlock : shakeBlock.size = 3141 :=
  NatCode.size_ofNat shakePrefixNumber 3141

private theorem reloc_byte {code : ByteArray} {o i : Nat} {b : UInt8}
    (h : ShakeReloc code o) (hi : i < 3141)
    (hf : shakeFixedMask >>> i % 2 = 1)
    (hb : NatCode.natByte shakePrefixNumber 3141 i = b) :
    ByteOp code (o + i) b := by
  have hlt : o + i < code.size := h.lt (by rw [size_shakeBlock]; exact hi)
  refine ⟨hlt, ?_⟩
  have he := h.byte i (by rw [size_shakeBlock]; exact hi) hf
  rw [byteAtOrZero, dite_eq_left hlt] at he
  rw [he, shakeBlock, NatCode.byteAtOrZero_ofNat, hb]

private theorem reloc_imm_fixed {code : ByteArray} {o i n v : Nat}
    (h : ShakeReloc code o) (hn : n < 33) (hi : i + n < 3141)
    (hfo : shakeFixedMask >>> i % 2 = 1)
    (hfd : (shakeFixedMask >>> (i + 1)) % 2 ^ n = 2 ^ n - 1)
    (hbo : NatCode.natByte shakePrefixNumber 3141 i = 0x5f + UInt8.ofNat n)
    (hval : W (shakePrefixNumber >>> (8 * (3141 - 1 - (i + n))) % 256 ^ n) = W v) :
    Imm code (o + i) n v := by
  refine ⟨hn, reloc_byte h (by omega) hfo hbo, ?_⟩
  have hpd := h.pushData_eq (i := i) (k := n) (by rw [size_shakeBlock]; exact hi) hfd
  exact hpd.trans ((NatCode.pushData_ofNat shakePrefixNumber 3141 i n hi).trans hval)

private theorem reloc_imm_reloc {code : ByteArray} {o i v : Nat}
    (h : ShakeReloc code o) (hi : i + 2 < 3141) (hv : v < 65536)
    (hfo : shakeFixedMask >>> i % 2 = 1)
    (hr : shakeRelocMask >>> i % 2 = 1)
    (hbo : NatCode.natByte shakePrefixNumber 3141 i = 0x61)
    (hval : W (shakePrefixNumber >>> (8 * (3141 - 1 - (i + 2))) % 256 ^ 2) = W v) :
    Imm code (o + i) 2 (o + v) := by
  refine ⟨by decide, reloc_byte h (by omega) hfo (by simpa using hbo), ?_⟩
  have hpd := h.push i (by rw [size_shakeBlock]; exact hi) hr
  have hblk : pushData shakeBlock i 2 = W v :=
    (NatCode.pushData_ofNat shakePrefixNumber 3141 i 2 hi).trans hval
  have hvlt : v < 2 ^ 256 := Nat.lt_trans hv (by decide)
  rw [hpd, hblk, W, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hvlt]

private theorem reloc_holds {code : ByteArray} {o i : Nat} {b : ByteArray}
    (h : ShakeReloc code o)
    (hfit : i + b.size ≤ 3141)
    (hfix : (List.range b.size).all (fun j => shakeFixedMask >>> (i + j) % 2 == 1) = true)
    (hc : holdsNat shakePrefixNumber 3141 i b = true) :
    Holds code (o + i) b := by
  have hb : Holds shakeBlock i b := holds_ofNat hc
  have hbound := h.fit
  rw [size_shakeBlock] at hbound
  apply Holds.of_byteAtOrZero (by omega)
  intro j hj
  have hfj : shakeFixedMask >>> (i + j) % 2 = 1 := by
    have := List.all_eq_true.mp hfix j (List.mem_range.mpr hj)
    simpa using this
  have he := h.byte (i + j) (by rw [size_shakeBlock]; omega) hfj
  rw [Nat.add_assoc, he]
  exact hb.byteAtOrZero_eq hj

private theorem reloc_dest {code : ByteArray} {o i : Nat}
    (h : ShakeReloc code o) (hi : i < 3141)
    (hd : shakeDestMask >>> i % 2 = 1) :
    Dest code (o + i) :=
  h.dest i (by rw [size_shakeBlock]; exact hi) hd

private theorem reloc_byte0 {code : ByteArray} {o : Nat} {b : UInt8}
    (h : ShakeReloc code o)
    (hf : shakeFixedMask >>> 0 % 2 = 1)
    (hb : NatCode.natByte shakePrefixNumber 3141 0 = b) :
    ByteOp code o b := by
  simpa using reloc_byte h (i := 0) (by decide) hf hb

private theorem width_eval :
    width 0 = 0 ∧ width 32 = 1 ∧ width 64 = 1 ∧ width 96 = 1 ∧ width 128 = 1 ∧
    width 160 = 1 ∧ width 192 = 1 ∧ width 224 = 1 ∧ width 256 = 2 ∧ width 288 = 2 ∧
    width 320 = 2 ∧ width 352 = 2 ∧ width 384 = 2 ∧ width 416 = 2 ∧ width 448 = 2 ∧
    width 480 = 2 ∧ width 512 = 2 ∧ width 1792 = 2 ∧ width 1824 = 2 ∧ width 1856 = 2 ∧
    width 1888 = 2 := by decide

local macro "normOff" : tactic =>
  `(tactic| (
    try simp only [nextWord, mixPC, extractPC, width, Nat.add_assoc]
    try norm_num only
    try simp only [↓reduceIte, Bool.false_eq_true, Nat.add_assoc]
    try norm_num only
    try simp only [Nat.add_assoc]))

local macro "relocFacts " h:ident : tactic =>
  `(tactic| (
    normOff
    repeat' first
      | exact reloc_imm_fixed $h (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (by decide +kernel) (by decide +kernel) (by decide +kernel)
      | exact reloc_imm_reloc $h (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (by decide +kernel) (by decide +kernel) (by decide +kernel)
      | exact reloc_byte0 $h (by decide +kernel) (by decide +kernel)
      | exact reloc_byte $h (by decide +kernel) (by decide +kernel) (by decide +kernel)
      | exact reloc_holds $h (by decide +kernel) (by decide +kernel) (by decide +kernel)
      | exact reloc_dest $h (by decide +kernel) (by decide +kernel)
      | decide +kernel
      | omega
      | (constructor <;> normOff)))

private theorem reloc_entry {code : ByteArray} {o : Nat} (h : ShakeReloc code o) :
    EntryAt code o := by
  relocFacts h

private theorem reloc_mix {code : ByteArray} {o : Nat} (h : ShakeReloc code o) :
    ∀ i < 17, MixAt code (mixPC (o + 23 + 69) i) i := by
  suffices ∀ i : Fin 17, MixAt code (mixPC (o + 23 + 69) i.val) i.val from fun i hi => this ⟨i, hi⟩
  intro i
  fin_cases i <;> (simp only [mixPC, Nat.add_assoc]; relocFacts h)

private theorem reloc_extract {code : ByteArray} {o : Nat} (h : ShakeReloc code o) :
    ∀ i < 17, ExtractAt code (extractPC (o + 1632 + 10) i) i := by
  suffices ∀ i : Fin 17, ExtractAt code (extractPC (o + 1632 + 10) i.val) i.val from fun i hi => this ⟨i, hi⟩
  intro i
  fin_cases i <;> (simp only [extractPC, Nat.add_assoc]; relocFacts h)

private theorem reloc_absorb {code : ByteArray} {o : Nat}
    (ho : o + 4298 < 65536) (h : ShakeReloc code o) :
    AbsorbAt code (o + 23) (o + 3140) := by
  refine ⟨reloc_byte h (i := 23) (by decide) (by decide +kernel) (by decide +kernel), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, reloc_mix h, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (simp only [Nat.add_assoc]; relocFacts h)

private theorem reloc_squeeze {code : ByteArray} {o : Nat}
    (ho : o + 4298 < 65536) (h : ShakeReloc code o) :
    SqueezeAt code (o + 1632) (o + 3140) := by
  refine ⟨reloc_byte h (i := 1632) (by decide) (by decide +kernel) (by decide +kernel), ?_, reloc_extract h, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (simp only [Nat.add_assoc]; relocFacts h)

/-- Position-independent `ShakeAt` certificate for ANY bytecode containing the relocated
    3,141-byte `Shake256.shake` prefix at offset `o`. -/
theorem shakeAt_of_relocated {code : ByteArray} {o : Nat}
    (ho : o + 4298 < 65536) (h : ShakeReloc code o) :
    ShakeAt code o :=
  ⟨reloc_entry h, reloc_absorb ho h, reloc_squeeze ho h,
   reloc_byte h (i := 3138) (by decide) (by decide +kernel) (by decide +kernel),
   reloc_byte h (i := 3139) (by decide) (by decide +kernel) (by decide +kernel)⟩


open EvmShakeSlhDsa.Asm in
private theorem permBytesAt_head_reloc (o : Nat) (i : Nat) (hi : i < 3) :
    byteAtOrZero (permBytesAt o) i = byteAtOrZero ([0x5b, 0x5f, 0x5b] : List UInt8).toByteArray i := by
  unfold permBytesAt
  have hbody_sz : (flatBytes (raw [0x5b, 0x5f, 0x5b] ++ many 5 parity ++ many 5 delta ++
      many 5 row ++ raw (List.replicate 10 0x50) ++ iotaCopyCode o ++ loopStepCode o ++
      raw [0x50, 0x56])).size = 1158 := by
    have hhdr : (flatBytes (raw [0x5b, 0x5f, 0x5b])).size = 3 := rfl
    have hpop : (flatBytes (raw (List.replicate 10 (0x50 : UInt8)))).size = 10 := rfl
    have hexit : (flatBytes (raw [0x50, 0x56])).size = 2 := rfl
    simp only [flatBytes_append, ByteArray.size_append, hhdr, size_flatBytes_many5_parity,
      size_flatBytes_many5_delta, size_flatBytes_many5_row, hpop, size_iotaCopyCode,
      size_loopStepCode, hexit]
  have hba : ∀ (a b : ByteArray) (k : Nat), k < a.size → byteAtOrZero (a ++ b) k = byteAtOrZero a k := by
    intro a b k hk
    have hlt : k < (a ++ b).size := by rw [ByteArray.size_append]; omega
    simp only [byteAtOrZero, hlt, hk, ↓reduceDIte]
    exact ByteArray.getElem_append_left hk
  rw [hba _ _ i (by omega)]
  simp only [List.append_assoc, flatBytes_append]
  rw [hba _ _ i (by simpa [flatBytes_raw] using hi), flatBytes_raw]

private theorem boundaryFrom_trans_reloc {code : ByteArray} {a b c : Nat}
    (h1 : BoundaryFrom code a b) (h2 : BoundaryFrom code b c) : BoundaryFrom code a c := by
  induction h1 with
  | here _ => exact h2
  | step lt rest ih => exact .step lt (ih h2)

open EvmShakeSlhDsa.Asm in
/-- Derive `HasPerm code (o + 3140)` from `ShakeReloc code o` and `Holds code (o + 3140) (permBytesAt (o + 3140))`. -/
theorem hasPerm_of_relocated {code : ByteArray} {o : Nat}
    (ho : o + 4298 < 65536) (h : ShakeReloc code o)
    (hperm : Holds code (o + 3140) (permBytesAt (o + 3140))) :
    HasPerm code (o + 3140) := by
  have vperm : isValidJumpDest (validJumpDestinations code) (o + 3140) = true :=
    h.dest 3140 (by rw [size_shakeBlock]; decide) (by decide +kernel)
  have hsz_perm : (permBytesAt (o + 3140)).size = 1374 := by
    unfold permBytesAt
    rw [ByteArray.size_append, size_rcTableBytes]
    have hhdr : (flatBytes (raw [0x5b, 0x5f, 0x5b])).size = 3 := rfl
    have hpop : (flatBytes (raw (List.replicate 10 (0x50 : UInt8)))).size = 10 := rfl
    have hexit : (flatBytes (raw [0x50, 0x56])).size = 2 := rfl
    simp only [flatBytes_append, ByteArray.size_append, hhdr, size_flatBytes_many5_parity,
      size_flatBytes_many5_delta, size_flatBytes_many5_row, hpop, size_iotaCopyCode,
      size_loopStepCode, hexit]
  have hbound : o + 3140 + 1374 ≤ code.size := by have := hperm.1; rw [hsz_perm] at this; exact this
  have vround : isValidJumpDest (validJumpDestinations code) (o + 3140 + 2) = true := by
    obtain ⟨bd, _⟩ := isValidJumpDest_iff_boundaryFrom.mp vperm
    have hbyte : ∀ j < 3, byteAtOrZero code (o + 3140 + j) =
        byteAtOrZero ([0x5b, 0x5f, 0x5b] : List UInt8).toByteArray j := by
      intro j hj
      have e := hperm.byteAtOrZero_eq (i := j) (by rw [hsz_perm]; omega)
      exact e.trans (permBytesAt_head_reloc (o + 3140) j hj)
    have b0 : byteAtOrZero code (o + 3140) = 0x5b := (hbyte 0 (by decide)).trans (by decide)
    have b1 : byteAtOrZero code (o + 3140 + 1) = 0x5f := (hbyte 1 (by decide)).trans (by decide)
    have b2 : byteAtOrZero code (o + 3140 + 2) = 0x5b := (hbyte 2 (by decide)).trans (by decide)
    have hstep : BoundaryFrom code (o + 3140) (o + 3140 + 2) := by
      refine .step (by omega) ?_
      rw [show nextOpcode code (o + 3140) = o + 3140 + 1 by rw [nextOpcode_eq, b0]; simp]
      refine .step (by omega) ?_
      rw [show nextOpcode code (o + 3140 + 1) = o + 3140 + 2 by rw [nextOpcode_eq, b1]; simp]
      exact .here (by omega)
    exact isValidJumpDest_iff_boundaryFrom.mpr ⟨boundaryFrom_trans_reloc bd hstep, b2⟩
  exact ⟨by omega, hperm, vperm, vround⟩

/-- Complete relocated `PermAt` certificate at offset `o + 3140`. -/
theorem permAt_of_relocated {fork : Fork} (hf : .dencun ≤ fork)
    {code rd : ByteArray} {msg : Message fork}
    {st : EthLib.Execution.State.TransactionState} {ss : Substate} {o : Nat}
    (ho : o + 4298 < 65536) (h : ShakeReloc code o)
    (hperm : Holds code (o + 3140) (permBytesAt (o + 3140))) :
    PermAt code (o + 3140) msg st ss rd := by
  intro m g A ret xs vret hA space room fuel
  have hp := perm_spec hf (code := code) (mem := m) (rd := rd) (msg := msg)
    (st := st) (ss := ss) (o := o + 3140) (gas := g) (A := A) (ret := ret) (rest := xs)
    (hasPerm_of_relocated ho h hperm) vret hA space room fuel
  refine hp.consequence (fun _ h => h) ?_
  intro e ⟨m', ⟨hsz, hS, hfr⟩, hat⟩
  exact ⟨m', hat, hsz, hS, hfr⟩


/-- Combined relocated `SHAKE256` subroutine theorem (growing memory) for ANY contract
    embedding `Shake256.shake` at offset `o` (`o + 4298 < 65536`). -/
theorem relocated_shake_growing_spec {fork : Fork} (hf : .dencun ≤ fork)
    {code mem rd : ByteArray} {msg : Message fork}
    {st : EthLib.Execution.State.TransactionState} {ss : Substate}
    {o gas s d n : Nat} {m : ByteArray} {ret : U256} {rest : List U256}
    (ho : o + 4298 < 65536) (h : ShakeReloc code o)
    (hperm : Holds code (o + 3140) (permBytesAt (o + 3140)))
    (hd : msg.data.size < 2 ^ 256)
    (valid : Dest code ret.toNat) (hs : 1920 ≤ s) (hd_lo : 1920 ≤ d)
    (hu : s + m.size < 2 ^ 256) (hv : d + n < 2 ^ 256)
    (data : Placed mem s m) (align : mem.size % 32 = 0)
    (hr : rest.length + 21 ≤ STACK_LIMIT) (hg : shakeCost mem.size m.size d n ≤ gas) :
    Hoare fork (At code msg o (W s :: W m.size :: W d :: W n :: ret :: rest) mem gas st ss rd)
      (fun e => ∃ b, At code msg ret.toNat rest b (gas - shakeCost mem.size m.size d n) st ss rd e ∧
        b.size = high (boot mem.size) d n ∧ Placed b d (shake256 m n) ∧ Preserved mem b d n) :=
  shake_growing_spec hf (shakeAt_of_relocated ho h) (permAt_of_relocated hf ho h hperm)
    hd valid hs hd_lo hu hv data align hr hg

/-- Combined relocated `SHAKE256` subroutine theorem (in-place, no memory growth) for ANY contract
    embedding `Shake256.shake` at offset `o` (`o + 4298 < 65536`). -/
theorem relocated_shake_subroutine_spec {fork : Fork} (hf : .dencun ≤ fork)
    {code mem rd : ByteArray} {msg : Message fork}
    {st : EthLib.Execution.State.TransactionState} {ss : Substate}
    {o gas s d n : Nat} {m : ByteArray} {ret : U256} {rest : List U256}
    (ho : o + 4298 < 65536) (h : ShakeReloc code o)
    (hperm : Holds code (o + 3140) (permBytesAt (o + 3140)))
    (hd : msg.data.size < 2 ^ 256)
    (valid : Dest code ret.toNat) (hs : 1920 ≤ s) (hd_lo : 1920 ≤ d)
    (hu : s + m.size < 2 ^ 256) (hv : d + n < 2 ^ 256)
    (data : Holds mem s m) (fit : d + n ≤ mem.size) (align : mem.size % 32 = 0)
    (hr : rest.length + 21 ≤ STACK_LIMIT)
    (hg : 110 + absorbCost m.size + squeezeCost n + 9 ≤ gas) :
    Hoare fork (At code msg o (W s :: W m.size :: W d :: W n :: ret :: rest) mem gas st ss rd)
      (fun e => ∃ b, At code msg ret.toNat rest b
          (gas - (110 + absorbCost m.size + squeezeCost n + 9)) st ss rd e ∧
        b.size = mem.size ∧ Holds b d (shake256 m n) ∧ Preserved mem b d n) :=
  shake_subroutine_spec hf (shakeAt_of_relocated ho h) (permAt_of_relocated hf ho h hperm)
    hd valid hs hd_lo hu hv data fit align hr hg

end EvmShakeSlhDsa.Shake256.Proofs
