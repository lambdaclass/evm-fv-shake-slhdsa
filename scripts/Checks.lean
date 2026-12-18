import EvmShakeSlhDsa

/-!
# Checks of the trusted base

The theorems are about the bytecode constants, so neither the assembler nor the test files are trusted.
`lake env lean scripts/Checks.lean` fails unless:

- each proved constant is exactly what `Asm.link` emits from its source;
- `foundry/bytecodes.txt` and the Foundry tests hold the proved bytes;
- the main theorems rest only on Lean's three standard axioms.
-/

open EvmShakeSlhDsa EvmShakeSlhDsa.Shake256.Proofs EvmShakeSlhDsa.SlhDsa.Proofs

/-- Whether the assembler emits exactly the given bytes. -/
def assemblesTo (code : Asm.Code) (expected : ByteArray) : Bool :=
  match Asm.link code with
  | .ok actual => actual == expected
  | .error _ => false

-- The standalone SHAKE256 runtime.
#guard assemblesTo Shake256.xof xofBytecode

-- The seven verifier runtimes: leanSPHINCS and the six FIPS 205 sets.
#guard EthLib.Cryptography.SlhDsa.profiles.length == 7
#guard EthLib.Cryptography.SlhDsa.profiles.all fun v => assemblesTo (SlhDsa.verifier v) (verifiedBytecode v)

/-- info: 'EvmShakeSlhDsa.Shake256.Proofs.xofBytecode_runFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms xofBytecode_runFrame

/-- info: 'EvmShakeSlhDsa.Shake256.Proofs.xofBytecode_short_reverts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms xofBytecode_short_reverts

/-- info: 'EvmShakeSlhDsa.SlhDsa.Proofs.all_profiles_verify_runFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms all_profiles_verify_runFrame

/-- info: 'EvmShakeSlhDsa.SlhDsa.Proofs.all_profiles_verify_runsOk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms all_profiles_verify_runsOk

/-- The lowercase hexadecimal form of bytes. -/
def hex (bytes : ByteArray) : String :=
  String.join (bytes.toList.map fun b =>
    let s := String.ofList (Nat.toDigits 16 b.toNat)
    if s.length = 1 then "0" ++ s else s)

/-- The runtime that each entry of `foundry/bytecodes.txt` names. -/
def manifest : List (String × ByteArray) :=
  [("XOF", xofBytecode), ("PERM", permBytesAt 0), ("LEAN160", leanSphincsCode),
   ("SLH128S", fips128sCode), ("SLH128F", fips128fCode), ("SLH192S", fips192sCode),
   ("SLH192F", fips192fCode), ("SLH256S", fips256sCode), ("SLH256F", fips256fCode)]

-- `foundry/bytecodes.txt`, which the replay of the README runs, holds the proved bytes.
#eval show IO Unit from do
  let text ← IO.FS.readFile "foundry/bytecodes.txt"
  let entries := (text.splitOn "\n").filter (· ≠ "") |>.map fun line =>
    match line.splitOn "=" with
    | [name, code] => (name, code)
    | _ => (line, "")
  unless entries.length == manifest.length do
    throw (IO.userError "foundry/bytecodes.txt: unexpected entries")
  for (name, code) in manifest do
    unless entries.lookup name == some (hex code) do
      throw (IO.userError s!"foundry/bytecodes.txt: {name} differs from the proved bytecode")

/-- The runtimes that each Foundry test file deploys. -/
def tests : List (String × List ByteArray) :=
  [("foundry/test/Shake256.t.sol", [xofBytecode]),
   ("foundry/test/LeanSphincs.t.sol", [leanSphincsCode]),
   ("foundry/test/SlhDsaFips205.t.sol",
    [fips128sCode, fips128fCode, fips192sCode, fips192fCode, fips256sCode, fips256fCode])]

-- The Foundry tests embed the proved bytes.
#eval show IO Unit from do
  for (file, codes) in tests do
    let text ← IO.FS.readFile file
    for code in codes do
      unless (text.splitOn s!"hex\"{hex code}\"").length > 1 do
        throw (IO.userError s!"{file} does not deploy a proved bytecode")
