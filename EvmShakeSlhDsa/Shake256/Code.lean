import EvmShakeSlhDsa.Asm
import EthLib.Cryptography.Hash.Keccak.Shake

/-!
# EVM Bytecode Emitter for Keccak-f[1600] and SHAKE256 (FIPS 202)

Memory map (Layout A, Dencun+ using `MCOPY`):
- `0x0000..0x031f` (0..799):    25 state lanes (each in low 64 bits of a 32-byte EVM word)
- `0x0320..0x063f` (800..1599): 25 next-state lanes
- `0x0640..0x065f` (1600..1631): round constant scratch word (`CODECOPY` target)
- `0x0660..0x06ff` (1632..1791): 160-byte rate buffer (136-byte rate + 24-byte MSTORE tail)
- `0x0700..0x077f` (1792..1919): SHAKE pointers (`src`, `left`, `dst`, `want`)
-/

namespace EvmShakeSlhDsa.Shake256

open EvmShakeSlhDsa.Asm
open EthLib.Cryptography.Hash.Keccak

/-- Rotate a 64-bit lane left by `n` bits (`0 ≤ n < 64`). -/
def rol (n : Nat) : Code :=
  if n = 0 then [] else dup 1 ++ shl n ++ raw [0x90] ++ shr (64 - n) ++ raw [0x17] ++ mask 64

/-- Compute column parity `C[x] = A[x,0] ⊕ A[x,1] ⊕ A[x,2] ⊕ A[x,3] ⊕ A[x,4]`. -/
def parity (x : Nat) : Code :=
  rd (32 * x) ++ many 4 fun y => rd (32 * (x + 5 * (y + 1))) ++ raw [0x18]

/-- Compute `D[x] = C[(x-1)%5] ⊕ rotl(C[(x+1)%5], 1)` on the stack above `D[0..x-1], C[0..4]`. -/
def delta (x : Nat) : Code :=
  dup (x + 5 - (x + 1) % 5) ++ rol 1 ++ dup (x + 6 - (x + 4) % 5) ++ raw [0x18]

/-- Compute one row `y` of `χ ∘ π ∘ ρ ∘ θ` and store into bank 1 (`800 + 32 * (x + 5*y)`). -/
def row (y : Nat) : Code :=
  let lanes := many 5 fun x =>
    let col := (x + 3 * y) % 5
    let i : Fin LANES := ⟨col + 5 * (x % 5), by unfold LANES; unfold col; omega⟩
    rd (32 * i.val) ++ dup (6 + x - col) ++ raw [0x18] ++ rol (RHO[i]).toNat
  let chiRow := many 5 fun x =>
    dup (5 - (x + 1) % 5) ++ raw [0x19] ++ dup (6 - (x + 2) % 5) ++ raw [0x16] ++
    dup (6 - x) ++ raw [0x18] ++ wr (800 + 32 * (x + 5 * y))
  lanes ++ chiRow ++ raw (List.replicate 5 0x50)

/-- Keccak-f[1600] subroutine (`perm`): 24-round loop, 52,285 gas, stack `[ret, ...] → [...]`. -/
def perm : Code :=
  lab "perm" ++ push 0 ++ lab "round" ++
  many 5 parity ++ many 5 delta ++ many 5 row ++ raw (List.replicate 10 0x50) ++
  push 8 ++ dup 2 ++ ref "rc" ++ raw [0x01] ++ add 1 ++ push 1600 ++ raw [0x39] ++
  rd 1600 ++ shr 192 ++ rd 800 ++ raw [0x18] ++ wr 800 ++ copy 0 800 800 ++
  add 9 ++ dup 1 ++ push 216 ++ raw [0x14, 0x15] ++ br "round" ++ raw [0x50, 0x56] ++
  [.mark "rc"] ++ RC.toList.flatMap fun c => raw (0x67 :: be 8 c.toNat)

/-- Reverse the low eight bytes (FIPS 202 Appendix B.1 little-endian ↔ EVM big-endian). -/
def swapStage (n m : Nat) : Code :=
  dup 1 ++ push m ++ raw [0x16] ++ shl n ++ raw [0x90] ++ shr n ++
  push m ++ raw [0x16, 0x17]

def rev64 : Code :=
  swapStage 8 0x00ff00ff00ff00ff ++ swapStage 16 0x0000ffff0000ffff ++ swapStage 32 0xffffffff

def rateBuf : Nat := 0x660
def srcPtr  : Nat := 0x700
def leftLen : Nat := 0x720
def dstPtr  : Nat := 0x740
def wantLen : Nat := 0x760

/-- SHAKE256 subroutine (`shake`): stack `[src, left, dst, want, ret, ...] → [...]`. -/
def shake : Code :=
  lab "shake" ++ wr srcPtr ++ wr leftLen ++ wr dstPtr ++ wr wantLen ++ clr 0 800 ++
  lab "absorb" ++ push 136 ++ rd leftLen ++ raw [0x10] ++ br "tail" ++
  push 136 ++ rd srcPtr ++ push rateBuf ++ raw [0x5e] ++ go "mix" ++
  lab "tail" ++ clr rateBuf 136 ++ rd leftLen ++ rd srcPtr ++ push rateBuf ++ raw [0x5e] ++
  push 31 ++ rd leftLen ++ add rateBuf ++ raw [0x53] ++
  rd (rateBuf + 104) ++ push 128 ++ raw [0x17] ++ wr (rateBuf + 104) ++
  lab "mix" ++ (many 17 fun i =>
    rd (rateBuf + 8 * i) ++ shr 192 ++ rev64 ++ rd (32 * i) ++ raw [0x18] ++ wr (32 * i)) ++
  call "perm" "mixed" ++ push 136 ++ rd leftLen ++ raw [0x10] ++ br "squeeze" ++
  inc srcPtr 136 ++ dec leftLen 136 ++ go "absorb" ++
  lab "squeeze" ++ rd wantLen ++ raw [0x15] ++ br "done" ++
  (many 17 fun i => rd (32 * i) ++ rev64 ++ shl 192 ++ wr (rateBuf + 8 * i)) ++
  push 136 ++ rd wantLen ++ raw [0x10] ++ br "last" ++
  push 136 ++ push rateBuf ++ rd dstPtr ++ raw [0x5e] ++
  dec wantLen 136 ++ inc dstPtr 136 ++ rd wantLen ++ raw [0x15] ++ br "done" ++
  call "perm" "more" ++ go "squeeze" ++
  lab "last" ++ rd wantLen ++ push rateBuf ++ rd dstPtr ++ raw [0x5e] ++
  lab "done" ++ raw [0x56] ++ perm

/-- Standalone SHAKE256 contract (`xof`): calldata = `outLen (32B BE) || msg`. -/
def xof : Code :=
  push 32 ++ raw [0x36, 0x10] ++ br "bad" ++
  push 32 ++ raw [0x36, 0x03] ++ push 32 ++ push 0x2000 ++ raw [0x37] ++
  ref "return" ++ push 0 ++ raw [0x35] ++ push 0x2000 ++
  push 32 ++ raw [0x36, 0x03] ++ push 0x2000 ++ go "shake" ++
  lab "return" ++ push 0 ++ raw [0x35] ++ push 0x2000 ++ raw [0xf3] ++
  lab "bad" ++ push 0 ++ push 0 ++ raw [0xfd] ++ shake

end EvmShakeSlhDsa.Shake256
