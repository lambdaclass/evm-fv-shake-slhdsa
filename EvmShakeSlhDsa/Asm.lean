import EthLib.Execution.Proofs.Evm.Logic.Template

/-!
# Two-Pass Legacy EVM Bytecode Assembler

All label operands assemble to `PUSH2` (`0x61 hi lo`), giving deterministic offsets
and EIP-170 (24,576-byte) enforcement at link time.
-/

namespace EvmShakeSlhDsa.Asm

inductive Piece where
  | bytes (b : List UInt8)
  | mark (s : String)
  | addr (s : String)
  deriving DecidableEq, Repr

abbrev Code := List Piece

def raw (b : List UInt8) : Code := [.bytes b]

def be (n x : Nat) : List UInt8 :=
  (List.range n).reverse.map fun i => (x >>> (8 * i)).toUInt8

def push (x : Nat) : Code :=
  let n := if x = 0 then 0 else x.log2 / 8 + 1
  raw ((0x5f + n).toUInt8 :: be n x)

def lab (s : String) : Code := [.mark s, .bytes [0x5b]]
def ref (s : String) : Code := [.addr s]
def go (s : String) : Code := ref s ++ raw [0x56]
def br (s : String) : Code := ref s ++ raw [0x57]
def call (s ret : String) : Code := ref ret ++ go s ++ lab ret

def link (xs : Code) : Except String ByteArray := do
  let mut pc := 0
  let mut labels : List (String × Nat) := []
  for piece in xs do
    match piece with
    | .mark name =>
      if labels.any (·.1 == name) then throw ("duplicate " ++ name)
      labels := (name, pc) :: labels
    | .bytes bs => pc := pc + bs.length
    | .addr _ => pc := pc + 3
  if pc > 24576 then throw "EIP-170"
  let mut out := ByteArray.empty
  for piece in xs do
    match piece with
    | .mark _ => pure ()
    | .bytes bs => out := out ++ bs.toByteArray
    | .addr name =>
      let some (_, dest) := labels.find? (·.1 == name) | throw ("undefined " ++ name)
      out := out ++ (0x61 :: be 2 dest).toByteArray
  return out

def linkLabels (xs : Code) : Except String (List (String × Nat) × Nat) := do
  let mut pc := 0
  let mut labels : List (String × Nat) := []
  for piece in xs do
    match piece with
    | .mark name =>
      if labels.any (·.1 == name) then throw ("duplicate " ++ name)
      labels := (name, pc) :: labels
    | .bytes bs => pc := pc + bs.length
    | .addr _ => pc := pc + 3
  if pc > 24576 then throw "EIP-170"
  return (labels.reverse, pc)

def hexBytes (bs : ByteArray) : String :=
  String.ofList (bs.toList.flatMap fun x => (Nat.toDigits 16 (256 + x.toNat)).drop 1)

def hexCode (xs : Code) : String :=
  match link xs with
  | .error e => e
  | .ok bs => hexBytes bs

def many (n : Nat) (f : Nat → Code) : Code := (List.range n).flatMap f
def dup (n : Nat) : Code := raw [(0x7f + n).toUInt8]
def rd (a : Nat) : Code := push a ++ raw [0x51]
def wr (a : Nat) : Code := push a ++ raw [0x52]
def set (a v : Nat) : Code := push v ++ wr a
def add (x : Nat) : Code := push x ++ raw [0x01]
def inc (a x : Nat) : Code := rd a ++ add x ++ wr a
def dec (a x : Nat) : Code := push x ++ rd a ++ raw [0x03] ++ wr a
def shl (n : Nat) : Code := push n ++ raw [0x1b]
def shr (n : Nat) : Code := push n ++ raw [0x1c]
def mask (n : Nat) : Code := push (2 ^ n - 1) ++ raw [0x16]
def clr (a n : Nat) : Code := push n ++ raw [0x36] ++ push a ++ raw [0x37]
def copy (dst src n : Nat) : Code := push n ++ push src ++ push dst ++ raw [0x5e]

end EvmShakeSlhDsa.Asm
