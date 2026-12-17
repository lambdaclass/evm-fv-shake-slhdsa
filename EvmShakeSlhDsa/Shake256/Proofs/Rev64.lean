import EthLib.Execution.Proofs.Evm.Logic.RunsOk
import Mathlib.Tactic.FinCases
import EthLib.Cryptography.Proofs.Hash.Keccak.Lanes
import EthLib.Cryptography.Proofs.Hash.Keccak.Shake
import EthLib.Execution.Proofs.Evm.Logic.Known
import EthLib.Execution.Proofs.Evm.Logic.Loop
import EthLib.Execution.Proofs.Evm.Logic.Template
import EthLib.Execution.Proofs.Evm.Logic.Stack


/-!
Reverse the eight low bytes of an EVM word with the three emitted masks.

The shifts follow EIP-145 and the little-endian lanes follow FIPS 202 Appendix B.1.
-/

namespace EvmShakeSlhDsa.Shake256.Proofs

open EthLib.Base (Fork U256)
open EthLib.Execution.Evm EthLib.Execution.Evm.Logic

/-- One exchange of adjacent groups of bits, in EVM operand order. -/
def exchange (s m x : U256) : U256 :=
  bitwiseOr (bitwiseAnd m (bitwiseShr s x)) (bitwiseShl s (bitwiseAnd m x))

def reverseLane (x : U256) : U256 :=
  exchange 32 0xffffffff (exchange 16 0x0000ffff0000ffff
    (exchange 8 0x00ff00ff00ff00ff x))

-- Index 256 supplies a zero bit.
private def source (s m : U256) (i : Nat) : Nat :=
  if m.getLsbD i then s.toNat + i
  else if i < 256 ∧ s.toNat ≤ i ∧ m.getLsbD (i - s.toNat) then i - s.toNat
  else 256

private def ValidMask (s m : U256) : Prop :=
  s.toNat < 256 ∧ ∀ j : Fin 257,
    source s m j ≤ 256 ∧
    (m.getLsbD j → s.toNat ≤ j.val → m.getLsbD (j.val - s.toNat) = false)

private theorem exchange_bit (s m x : U256) (h : ValidMask s m) {i : Nat} (hi : i ≤ 256) :
    (exchange s m x).getLsbD i = x.getLsbD (source s m i) := by
  have hd := (h.2 ⟨i, by omega⟩).2
  change m.getLsbD i → s.toNat ≤ i → m.getLsbD (i - s.toNat) = false at hd
  have hz : x.getLsbD 256 = false := by simp
  simp only [exchange, bitwiseOr, bitwiseAnd, bitwiseShl, bitwiseShr, ite_eq_left h.1,
    BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_shiftLeft, source]
  by_cases a : m.getLsbD i = true
  · by_cases b : s.toNat ≤ i
    · simp [a, hd a b]
    · simp [a, Nat.lt_of_not_ge b]
  · replace a := Bool.eq_false_iff.mpr a
    rw [a]
    by_cases b : s.toNat ≤ i
    · cases d : m.getLsbD (i - s.toNat) <;> by_cases c : i < 256 <;>
        simp [b, Nat.not_lt_of_le b, c]
    · simp [b, Nat.lt_of_not_ge b]

set_option maxHeartbeats 600000 in
/-- Reverse the low eight bytes and clear all higher bits. -/
theorem rev64_word (x : U256) (i : Nat) (hi : i < 256) :
    (reverseLane x).getLsbD i =
      if i < 64 then x.getLsbD (8 * (7 - i / 8) + i % 8) else false := by
  have h8 : ValidMask 8 0x00ff00ff00ff00ff := by unfold ValidMask; decide +kernel
  have h16 : ValidMask 16 0x0000ffff0000ffff := by unfold ValidMask; decide +kernel
  have h32 : ValidMask 32 0xffffffff := by unfold ValidMask; decide +kernel
  have map : ∀ j : Fin 256, source 8 0x00ff00ff00ff00ff
      (source 16 0x0000ffff0000ffff (source 32 0xffffffff j)) =
      if j.val < 64 then 8 * (7 - j.val / 8) + j.val % 8 else 256 := by decide +kernel
  have b := (h32.2 ⟨i, by omega⟩).1
  have c := (h16.2 ⟨_, Nat.lt_succ_of_le b⟩).1
  unfold reverseLane
  rw [exchange_bit _ _ _ h32 (by omega), exchange_bit _ _ _ h16 b,
    exchange_bit _ _ _ h8 c, map ⟨i, hi⟩]
  split <;> simp_all

/-- The three stages use PUSH7, PUSH6 and PUSH4 for their masks. -/
def revBytes : ByteArray :=
  ⟨#[128, 102, 255, 0, 255, 0, 255, 0, 255, 22, 96, 8, 27, 144, 96, 8, 28, 102, 255, 0,
     255, 0, 255, 0, 255, 22, 23, 128, 101, 255, 255, 0, 0, 255, 255, 22, 96, 16, 27, 144,
     96, 16, 28, 101, 255, 255, 0, 0, 255, 255, 22, 23, 128, 99, 255, 255, 255, 255, 22,
     96, 32, 27, 144, 96, 32, 28, 99, 255, 255, 255, 255, 22, 23]⟩

variable {fork : Fork} {code mem rd : ByteArray} {msg : Message fork}
  {st : EthLib.Execution.State.TransactionState} {ss : Substate}
  {o gas : Nat} {rest : List U256}

local macro "opAt " h:ident i:num t:term : tactic =>
  `(tactic| refine Triple.seq
    ($t (($h).lt (i := $i) (by decide)) (($h).getElem (i := $i) (by decide)) (by omega)) ?_)

local macro "immAt " h:ident i:num n:num w:num : tactic =>
  `(tactic| refine Triple.seq (Logic.push (n := $n) (word := $w)
    (by decide) (($h).lt (i := $i) (by decide)) (($h).getElem (i := $i) (by decide))
    (by rfl) (($h).pushData (i := $i) (k := $n) (by decide))
    (by omega) (by simp; omega)) ?_)

theorem revBytes_size : revBytes.size = 73 := rfl

set_option maxHeartbeats 800000 in
theorem rev64_spec (hf : .constantinople ≤ fork) {x : U256}
    (h : Holds code o revBytes) (hr : rest.length + 3 ≤ STACK_LIMIT) (hg : 99 ≤ gas) :
    Hoare fork (At code msg o (x :: rest) mem gas st ss rd)
      (At code msg (o + 73) (reverseLane x :: rest) mem (gas - 99) st ss rd) := by
  refine Triple.seq (dup1 (h.lt (i := 0) (by decide)) (h.getElem (i := 0) (by decide))
    (by omega) (by simp; omega)) ?_
  immAt h 1 7 0xff00ff00ff00ff
  opAt h 9 and_rule
  immAt h 10 1 8
  opAt h 12 (shl_rule hf)
  refine Triple.seq (Logic.swap 0 (h.lt (i := 13) (by decide))
    (h.getElem (i := 13) (by decide)) rfl (by omega)) ?_
  immAt h 14 1 8
  opAt h 16 (shr_rule hf)
  immAt h 17 7 0xff00ff00ff00ff
  opAt h 25 and_rule
  opAt h 26 or_rule
  refine Triple.seq (dup1 (h.lt (i := 27) (by decide)) (h.getElem (i := 27) (by decide))
    (by omega) (by simp; omega)) ?_
  immAt h 28 6 0xffff0000ffff
  opAt h 35 and_rule
  immAt h 36 1 16
  opAt h 38 (shl_rule hf)
  refine Triple.seq (Logic.swap 0 (h.lt (i := 39) (by decide))
    (h.getElem (i := 39) (by decide)) rfl (by omega)) ?_
  immAt h 40 1 16
  opAt h 42 (shr_rule hf)
  immAt h 43 6 0xffff0000ffff
  opAt h 50 and_rule
  opAt h 51 or_rule
  refine Triple.seq (dup1 (h.lt (i := 52) (by decide)) (h.getElem (i := 52) (by decide))
    (by omega) (by simp; omega)) ?_
  immAt h 53 4 0xffffffff
  opAt h 58 and_rule
  immAt h 59 1 32
  opAt h 61 (shl_rule hf)
  refine Triple.seq (Logic.swap 0 (h.lt (i := 62) (by decide))
    (h.getElem (i := 62) (by decide)) rfl (by omega)) ?_
  immAt h 63 1 32
  opAt h 65 (shr_rule hf)
  immAt h 66 4 0xffffffff
  opAt h 71 and_rule
  opAt h 72 or_rule
  simp only [Nat.sub_sub]
  exact fun e he => ⟨e, .refl _, he⟩

open EthLib.Cryptography.Hash.Keccak
open EthLib.Base (byteAtOrZero)

def wide (v : UInt64) : U256 := v.toBitVec.setWidth 256

def read32 (m : ByteArray) (a : Nat) : U256 :=
  loadWord (memoryReadBytes m a 32) 0 32

theorem read32_bytes {m : ByteArray} {a : Nat} (h : a + 32 ≤ m.size) :
    wordBytes (read32 m a) = memoryReadBytes m a 32 := by
  have hs := size_memoryReadBytes h
  exact (wordBytes_loadWord hs.ge).trans (memoryReadBytes_of_size hs)

theorem word_bit (x : U256) (j t : Nat) (hj : j < 32) (ht : t < 8) :
    (byteAtOrZero (wordBytes x) j).toNat.testBit t =
      x.getLsbD (8 * (31 - j) + t) := by
  rw [byteAtOrZero_wordBytes x hj, show 256 ^ (31-j) = 2 ^ (8 * (31-j)) by rw [Nat.pow_mul]]
  exact (testBit_byte x.toNat (31 - j) t ht).trans (BitVec.testBit_toNat x)

/-- The first eight bytes of MLOAD form one little-endian lane. -/
theorem read_lane {m : ByteArray} {a : Nat} (h : a + 32 ≤ m.size) :
    reverseLane (bitwiseShr 192 (read32 m a)) = wide (Internal.laneAt m a) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [rev64_word _ i hi, wide, BitVec.getLsbD_setWidth, decide_eq_true hi, Bool.true_and]
  split
  · rename_i h64
    have e := word_bit (read32 m a) (i / 8) (i % 8) (by omega) (by omega)
    rw [read32_bytes h, byteAtOrZero_memoryReadBytes h, ite_eq_left (by omega)] at e
    rw [Internal.laneAt_testBit _ _ _ h64, e]
    change (read32 m a >>> (192 : Nat)).getLsbD _ = _
    rw [BitVec.getLsbD_ushiftRight]
    congr 1
    omega
  · exact (BitVec.getLsbD_of_ge _ _ (by omega)).symm

/-- Only the first eight bytes of each 32-byte store survive the next store. -/
theorem store_lane (v : UInt64) (j : Nat) (hj : j < 8) :
    byteAtOrZero (wordBytes (bitwiseShl 192 (reverseLane (wide v)))) j =
      (v >>> (8 * j).toUInt64).toUInt8 := by
  apply UInt8.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro t ht
  change (byteAtOrZero _ _).toNat.testBit t = ((v >>> (8 * j).toUInt64).toUInt8).toNat.testBit t
  rw [word_bit _ _ _ (by omega) ht, ← getD_bytesOfLane _ _ hj,
    testBit_getD_bytesOfLane _ _ _ hj ht, testBit_toNat_lane]
  change (reverseLane (wide v) <<< (192 : Nat)).getLsbD _ = _
  rw [BitVec.getLsbD_shiftLeft, decide_eq_true (by omega), decide_eq_false (by omega),
    rev64_word _ _ (by omega), ite_eq_left (by omega), wide, BitVec.getLsbD_setWidth,
    decide_eq_true (by omega)]
  simp only [Bool.not_false, Bool.true_and]
  exact congrArg v.toBitVec.getLsbD (by omega)

end EvmShakeSlhDsa.Shake256.Proofs
