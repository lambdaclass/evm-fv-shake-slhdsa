# evm-fv-shake-slhdsa

`evm-fv-shake-slhdsa` provides eight concrete EVM runtime bytecodes: standalone `SHAKE256`,
leanSPHINCS, and all six NIST FIPS 205 `SLH-DSA-SHAKE` parameter sets.
Lean 4.36.0 proves their behavior directly against `EthLib.Execution.Evm.runFrame` on Dencun and later modeled forks, with no Solidity/Yul compiler in the trusted computing base.

Verifying a 40-byte message with leanSPHINCS
costs 282,073 measured frame gas. Standalone `SHAKE256` costs 54,982 gas for empty input and
output. These workloads fit Ethereum mainnet gas budgets; arbitrary SHAKE lengths need separate budgeting.

**The six FIPS 205 verifiers do not fit a mainnet transaction:** positive fixtures consume
117.9M–532.1M frame gas, exceeding the 16,777,216-gas transaction cap in [EIP-7825](https://eips.ethereum.org/EIPS/eip-7825).
They target high-gas EVM environments, including L2s/devnets without that cap.
This implementation needs native `SHAKE256`/`KECCAK-F` support for mainnet FIPS 205; leanSPHINCS is an alternative scheme, not a FIPS 205 parameter set.

## Proof guarantees

All 28 exported top-level theorems use only Lean's standard axioms:
`[propext, Classical.choice, Quot.sound]`. There are no `sorry`, custom axioms,
`native_decide`, or `bv_decide`, and no remaining layout, subroutine, or assembler hypotheses.

| Exported theorem family | Count | Contract |
| --- | ---: | --- |
| `xofBytecode_{spec,runFrame,runsOk,short_reverts}` | 4 | Exact SHAKE output and gas; clean short-input revert |
| `leanSphincs_verify_{spec,runFrame,runsOk}` | 3 | Concrete `leanSphincsCode` implements `verifyData .leanSphincs` |
| `fips{128s,128f,192s,192f,256s,256f}_verify_{spec,runFrame,runsOk}` | 18 | Each concrete FIPS runtime implements its profile |
| `all_profiles_verify_{spec,runFrame,runsOk}` | 3 | Uniform guarantee over `verifiedBytecode v` |

The proofs preserve the specified outputs: SHAKE returns `shake256 msg outLen`;
verifiers return the 32-byte word `1` iff `verifyData v calldata = true`, otherwise `0`.
State and substate remain unchanged, as expressed by the final `Halted` predicates: the runtimes are `STATICCALL`-safe.

`verifierGas` is both a proved sufficient starting budget and an explicit spent-gas upper bound:
the exported `Answer` postcondition records remaining gas `g ≤ gas` together with
`gas - g ≤ verifierGas (plan profile) (messageSize (plan profile) msg.data.size) cost`
for any starting frame gas `gas ≥ verifierGas`.

## Main theorems in plain English

All EVM execution claims below assume a Dencun+ fork. Concrete runtime claims start at
PC zero with empty stack/memory and calldata size `< 2^256`; `runFrame` also requires
a driver bound covering the starting frame.

### SHAKE256

Theorems in `EvmShakeSlhDsa.Shake256.Proofs`:

- **Permutation — `perm_spec` (`Perm.lean`).** With `HasPerm code o`, state `A` in `[0, 1600)`,
  `mem.size ≥ 1632`, at least 20 free stack slots, a valid return destination `ret`,
  and `gas ≥ 52,285`, execution from the relocated block returns to `ret` after all 24 rounds.
  It writes `keccakF A` to `[0, 1600)`, preserves memory at offsets `≥ 1632` and
  state/substate, and consumes exactly **52,285 gas**.

- **Embedded SHAKE — `relocated_shake_subroutine_spec` (`Relocated.lean`).** The 4,515-byte subroutine
  requires `ShakeReloc code o`, `permBytesAt (o + 3140)`, and `o + 4298 < 65536`.
  With input `m` stored at `s ≥ 1920`, an `n`-byte output buffer at `d ≥ 1920`,
  memory size a multiple of 32 and already covering `d + n`, 21 free stack slots, a valid
  return destination `ret`, and sufficient gas, it returns to `ret` with `shake256 m n`
  in `[d, d + n)`. It preserves memory outside `[0, 1920)` and `[d, d + n)` and
  consumes exactly `shakeSubCost m.size n` gas. Input and output may overlap:
  absorption finishes before squeezing.

- **Standalone SHAKE — `xofBytecode_{spec,runFrame,runsOk}` (`EndToEnd.lean`).**
  The 4,562-byte runtime handles calldata `outLen (32B BE) || msg` when
  `calldata.size ≥ 32`, `8192 + max(msgLen, outLen) < 2^256`, and
  `gas ≥ xofCost msgLen outLen`. It terminates without error (`RunsOk`), returns
  `EthLib.Cryptography.Hash.Keccak.shake256 msg outLen`, preserves state/substate,
  and consumes exactly `xofCost msgLen outLen` gas.

- **Short SHAKE input — `xofBytecode_short_reverts` (`EndToEnd.lean`).** With
  `calldata.size < 32` and `gas ≥ 26`, it cleanly reverts (`Halted true .empty`)
  in exactly **26 gas**, with empty return data and unchanged state/substate.

### SLH-DSA / leanSPHINCS

The wire-level domain-separation context prefix in `EthLib.Cryptography.SlhDsa.Plan.frame` is the fixed constant `"leanSPHINCS:160-v1"`, matching `ethereum/lean-sphincs` (`evm/sphincs.py`). The runtime bytecode `leanSphincsCode` is 1,509 bytes (SHA-256 `bd8c37dce4e86f26011e964b4cfb562423d0afc8ba01ef987e758d81e8f5b5b0`).

Theorems in `EvmShakeSlhDsa.SlhDsa.Proofs`:

- **Packed input — `verifyData_encode` (`Verifier.lean`).** If `pk` has length
  `2 * (plan v).n` and `sig` has length `(plan v).sigBytes`, then `verifyData v`
  on `pk ++ sig ++ msg` equals `EthLib.Cryptography.SlhDsa.verify v pk msg sig`.

- **Wrong lengths — `wrong_length_verify_spec` (`Verifier.lean`).** For calldata
  smaller than `2^256` bytes, leanSPHINCS rejects any length other than 6,852; FIPS 205
  rejects lengths below `2*n + sigBytes`. Given sufficient gas, rejection returns
  the 32-byte zero word without reverting in exactly **40 gas** (leanSPHINCS) or
  **37 gas** (FIPS 205).

- **Concrete leanSPHINCS — `leanSphincs_verify_{spec,runFrame,runsOk}` (`EndToEnd.lean`).**
  The 1,509-byte `leanSphincsCode` handles any calldata size `< 2^256`
  with `gas ≥ leanSphincsGas msg.data.size` (585,289 for 6,852 bytes). It terminates
  without error, preserves state/substate, and returns the 32-byte word `1` iff
  `verifyData .leanSphincs msg.data.toList = true`, else `0`, spending at most that budget.

- **Six concrete FIPS runtimes — `fips{128s,128f,192s,192f,256s,256f}_verify_{spec,runFrame,runsOk}`
  (`FipsEndToEnd.lean`).** Each of `fips128sCode` through `fips256fCode` has the same
  clean termination, unchanged state/substate, and exact 32-byte boolean guarantee
  for its profile, under `InputFits` and `gas ≥ fips*Gas msg.data.size`.
  Each calls its embedded relocated SHAKE256 subroutine and spends at most its gas budget.

- **All seven profiles — `all_profiles_verify_{spec,runFrame,runsOk}` (`FipsEndToEnd.lean`).**
  For every `v : Profile`, executing `verifiedBytecode v` under
  `InputFits (plan v) msg.data.size` and `gas ≥ verifierGas ...` terminates without
  error (`RunsOk`), preserves state/substate, and returns the exact 32-byte ABI word
  `1` iff `verifyData v msg.data.toList = true`, else `0`. Remaining gas `g` satisfies
  `gas - g ≤ verifierGas ...`.

## Results

Measured gas below is **execution-frame gas**, using Geth `evm` 1.16.4 and the runtime bytes
identified by the SHA-256 digests below. Verifier rows use positive fixtures with 40-byte
messages for leanSPHINCS, 33-byte messages for the measured FIPS 205 fixtures, and 32-byte messages for the tabulated FIPS 205 Lean budgets.
The Lean column gives sufficient worst-case budgets, not measured typical costs.

| Concrete constant | Algorithm | Runtime bytes | Measured frame gas | Proved sufficient gas |
| --- | --- | ---: | ---: | ---: |
| `xofBytecode` | SHAKE256, 0B → 0B | 4,562 | 54,982 | Exact `xofCost` |
| `leanSphincsCode` | leanSPHINCS | 1,509 | 282,073 | 585,289 |
| `fips128sCode` | SLH-DSA-SHAKE-128s | 5,804 | 117,928,627 | 234,822,842 |
| `fips128fCode` | SLH-DSA-SHAKE-128f | 5,805 | 348,400,132 | 718,179,355 |
| `fips192sCode` | SLH-DSA-SHAKE-192s | 5,806 | 175,391,797 | 336,744,291 |
| `fips192fCode` | SLH-DSA-SHAKE-192f | 5,805 | 530,231,696 | 1,029,111,336 |
| `fips256sCode` | SLH-DSA-SHAKE-256s | 5,803 | 249,322,219 | 499,638,124 |
| `fips256fCode` | SLH-DSA-SHAKE-256f | 5,804 | 532,111,811 | 1,041,408,067 |

A 24-round Keccak-f[1600] permutation costs 52,285 gas; SHAKE costs roughly another 54.5k gas
per 136-byte block, with exact accounting in `xofCost`. At this permutation cost, `128s`
has a permutation-only floor of 29.28M gas: removing wrapper overhead cannot bring it below the transaction cap.

These are deterministic frame costs, not latency benchmarks. Host hardware, repeat counts,
p50/p99 latency, RAM, disk, and build-resource measurements are not reported.
Deployment, intrinsic calldata charges, and caller-side cold/warm access and call overhead are excluded.

The digests cover decoded runtime bytes, not hexadecimal text. All eight match `Asm.link` byte-for-byte.

| Constant | SHA-256 |
| --- | --- |
| `xofBytecode` | `b11ce58384c024a7fc6370062db05a700f23f9055c73d1012729d321cc8817b3` |
| `leanSphincsCode` | `bd8c37dce4e86f26011e964b4cfb562423d0afc8ba01ef987e758d81e8f5b5b0` |
| `fips128sCode` | `d72650fa0a421f3625ef80a125b963f428cd894840ac4e7c6b9f123841de5204` |
| `fips128fCode` | `4e7cc7ba14aa8185b4b79f60fc9dd92c0dc907ac0b19f689fa09c89f39102c45` |
| `fips192sCode` | `fb2bb1c5a4a42992765eb84037cfd9cdfedac7e5211da13a98fc86e2bb74d64f` |
| `fips192fCode` | `b066243d54fd2eaca227ddc2b45feae9e1972f0d8714631842682500c01adc22` |
| `fips256sCode` | `4d45395538bf8c5d2245da3cd859d0605828bad86a7edcb718e104183c37ef15` |
| `fips256fCode` | `1246545ac99b9b1d15ec6495a05e016606ef89d8b65b35ff28b80a970d79d38a` |

## Alternatives

Reference implementations include the EVM work in [ethereum/lean-sphincs](https://github.com/ethereum/lean-sphincs). The comparison concerns implementation approaches, not a pinned third-party gas benchmark.

| Property | This repository | Solidity/Yul verifiers or Solidity/Huff prototypes | Native SHAKE/KECCAK-F precompile |
| --- | --- | --- | --- |
| Correctness evidence | Lean-kernel proof over concrete runtime bytes and `runFrame` | Compiler/assembler and tests; no raw-bytecode Lean proof assumed | Client implementation needs its own correctness evidence |
| Authoring and tooling | Explicit bytecode, memory, control-flow, and proof obligations | Easier authoring and broader contract tooling | Native-language tooling; integration across clients |
| FIPS 205 execution cost | 117.9M–532.1M measured frame gas | Depends on implementation; software SHAKE remains costly | Far lower gas by executing permutations natively; no proposed tariff benchmarked here |
| Deployment | Deploy runtime bytes on compatible EVMs; FIPS needs sufficient gas limits | Ordinary contract deployment | Requires protocol adoption and a hard fork on Ethereum |

Source-language implementations offer easier authoring and broader contract tooling.
Native execution addresses the dominant FIPS permutation cost; this repository supplies a concrete verified baseline.

## Implementation

`Asm.link` performs two-pass assembly with `PUSH2` label relocation.
SHAKE represents each 64-bit lane in an EVM word, implements the permutation, and absorbs/squeezes at a 136-byte rate.
The parametric verifier reconstructs FORS and hypertree roots and compares the result with the public key.
leanSPHINCS uses the existing EVM Keccak-256 opcode; the FIPS profiles include the software SHAKE implementation.

## Call contract

**SHAKE256:** calldata is `outLen (32-byte big-endian integer) || msg`, with no selector.
For calldata of at least 32 bytes, `xofBytecode` halts cleanly with exactly
`shake256 msg outLen`, consuming exactly `xofCost msgLen outLen` under the theorem premises.

Calldata shorter than 32 bytes reverts with empty output in exactly 26 gas,
provided that gas is available; this is `xofBytecode_short_reverts`.

**Verifiers:** calldata is packed `pk || sig || msg`, with no selector or dynamic-field offsets.
For leanSPHINCS, the total must be exactly 6,852 bytes: 40-byte key, 6,772-byte signature, 40-byte message.
For FIPS 205, calldata must contain at least `2*n + sigBytes` bytes; the remainder is the message.
FIPS verification uses empty-context pure SLH-DSA framing, internally adding `0x00 || 0x00 || msg`.
Wrong lengths return the 32-byte zero word in 40 gas for leanSPHINCS, or 37 gas for FIPS.

Callers accepting separate dynamic `(pk, sig, msg)` fields must validate canonical key and
signature lengths before packing, plus the 40-byte message requirement for leanSPHINCS.
`verifyData_encode` requires those key/signature lengths; concatenation alone cannot preserve field boundaries.

## Reproduce

Run commands from the repository root with Lean `v4.36.0`, Foundry, Python 3, and Geth `evm` 1.16.4.
`lakefile.lean` resolves `EthLib` through sibling path `../EthLib`, including its package directory.
Use the EthLib implementation in [`ethereum/EthLib#6646`](https://github.com/ethereum/EthLib/pull/6646); an arbitrary upstream checkout is insufficient.
The required modules include `EthLib.Cryptography.SlhDsa` and `EthLib.Cryptography.Proofs.Hash.Keccak.Squeeze`.

```sh
test -f ../EthLib/EthLib/Cryptography/SlhDsa.lean
test -f ../EthLib/EthLib/Cryptography/Proofs/Hash/Keccak/Squeeze.lean
lake build
(cd foundry && forge test --gas-limit 2000000000 -vv)
```

The recorded Lean build completed 2,534 jobs. Incremental job counts depend on cached artifacts.

Check assembler parity and print representative axiom reports; the parity check is outside the proof TCB:

```sh
lake env lean --stdin <<'LEAN'
import EvmShakeSlhDsa
open EvmShakeSlhDsa
open EvmShakeSlhDsa.Shake256.Proofs
open EvmShakeSlhDsa.SlhDsa.Proofs
#eval show IO Unit from do
  let check (code : Asm.Code) (expected : ByteArray) : IO Unit := do
    match Asm.link code with
    | .error e => throw (IO.userError e)
    | .ok actual =>
      unless actual == expected do
        throw (IO.userError "bytecode mismatch")
  check Shake256.xof xofBytecode
  for v in ([.leanSphincs, profile128s, profile128f, profile192s, profile192f, profile256s, profile256f] : List EthLib.Cryptography.SlhDsa.Profile) do
    check (SlhDsa.verifier v) (verifiedBytecode v)
  IO.println "8 bytecodes match"
#print axioms xofBytecode_runFrame
#print axioms all_profiles_verify_runFrame
LEAN
```

Replay the eight measured rows on Geth; assertions check exact output bytes and frame gas:

```sh
python3 - <<'PY'
from pathlib import Path
import re, subprocess
codes = dict(line.split("=", 1) for line in Path("foundry/bytecodes.txt").read_text().splitlines())
cases = [("XOF", "00" * 32, "", 54982)]
lean = Path("foundry/test/LeanSphincs.t.sol").read_text()
m = re.search(r'_verify\(hex"([0-9a-f]+)", hex"([0-9a-f]+)", hex"([0-9a-f]+)", true\)', lean)
pk, msg, sig = m.groups()
cases.append(("LEAN160", pk + sig + msg, "00" * 31 + "01", 282073))
fips = Path("foundry/test/SlhDsaFips205.t.sol").read_text()
gas = [117928627, 348400132, 175391797, 530231696, 249322219, 532111811]
pattern = r'function test_openssl_fips205_shake_(\w+)_valid_and_reject\(\).*?bytes memory pk = hex"([0-9a-f]+)";.*?bytes memory sig = hex"([0-9a-f]+)";.*?bytes memory m = hex"([0-9a-f]+)";'
rows = re.findall(pattern, fips, re.S)
assert len(rows) == 6
for (suffix, pk, sig, msg), spent in zip(rows, gas):
    cases.append(("SLH" + suffix.upper(), pk + sig + msg, "00" * 31 + "01", spent))
for name, data, expected, spent in cases:
    p = subprocess.run(["evm", "run", "--statdump", "--gas", "2000000000",
                        "--input", data, codes[name]], text=True, capture_output=True, check=True)
    actual = p.stdout.strip().removeprefix("0x")
    used = int(re.search(r"EVM gas used:\s*(\d+)", p.stderr).group(1))
    assert actual == expected and used == spent, (name, actual, used)
    print(name, used, "PASS")
PY
```

## Validation

Recorded Foundry/revm validation: **45/45 tests pass** with Cancun EVM configuration. Independent Geth `evm` 1.16.4 replay of all fixtures matched expected outputs and gas.

| Test file | Coverage |
| --- | --- |
| `foundry/test/Shake256.t.sol` | 97 NIST FIPS 202 SHAKE256 boundary cases, permutation gas check, short-calldata reverts |
| `foundry/test/LeanSphincs.t.sol` | 36 official `ethereum/lean-sphincs` vectors: 9 valid, 27 invalid; exact return words |
| `foundry/test/SlhDsaFips205.t.sol` | Six profile tests using OpenSSL 3.5.7 pure FIPS 205 fixtures, each covering valid, tampered-message, and short-calldata inputs |

FIPS tests require 32-byte returns with exact word `1` for valid inputs and exact word `0` for both tampered-message and short-calldata inputs (`callVerify` rejects any non-boolean 32-byte word).
OpenSSL fixtures are embedded; `forge test` does not generate signatures live.

A recorded differential campaign using [pae-labs/Diffo](https://github.com/pae-labs/Diffo) produced **359/359 agreements, with zero discrepancies**:

| Unit | Agreements |
| --- | ---: |
| `shake256_evm` | 207 |
| `slhdsa_fips205` | 37 |
| `lean_sphincs` | 61 |
| `lean_sphincs_evm` | 41 |
| `slhdsa_fips205_evm` | 13 |

Oracles were OpenSSL 3.5.7, `hashlib.shake_256`, and the `ethereum/lean-sphincs` Python implementation.
A planted +1-gas mutant was detected and rejected.
The Diffo campaign configuration is not bundled here; reproducing that campaign requires its external harness.

## Trust and limitations

- The TCB includes the Lean 4.36.0 kernel and the standard axioms listed above.
- Specification trust rests on `EthLib.Execution.Evm`, `EthLib.Cryptography.Hash.Keccak.Shake`, and `EthLib.Cryptography.SlhDsa`.
- `Asm.link` is outside the TCB. Deploy `xofBytecode` or `verifiedBytecode v`, or check assembler parity on every release.
- Theorems require `fork ≥ .dencun`, entry at PC zero with empty stack/memory, and `calldata.size < 2^256`.
- FIPS additionally requires `InputFits`, including fit of the message-buffer endpoint in 256-bit addressing.
- SHAKE requires `8192 + max(msgLen, outLen) < 2^256`.
- Starting frame gas must meet `verifierGas` or `xofCost`; the `runFrame` driver bound must cover the starting frame.
- Transaction admission, call-depth limits, gas forwarding, and incoming value transfer happen outside `runFrame`.
- Raising a local test gas limit does not bypass mainnet EIP-7825. These proofs establish implementation correctness relative to specifications, not production readiness or cryptographic security of the schemes.

## Repository layout

| Path | Role |
| --- | --- |
| `EvmShakeSlhDsa/Asm.lean` | Minimal two-pass assembler with `PUSH2` relocation |
| `EvmShakeSlhDsa/Shake256/Code.lean` | Permutation and standalone SHAKE emitter |
| `EvmShakeSlhDsa/Shake256/Proofs/` | `StateMem`, `LaneOps`, `Round`, `Perm`, `Rev64`, `Absorb`, `Squeeze`, `Xof`, `EndToEnd`, `Relocated` |
| `EvmShakeSlhDsa/SlhDsa/Code.lean` | Parametric SLH-DSA / leanSPHINCS emitter |
| `EvmShakeSlhDsa/SlhDsa/Proofs/` | `Common`, `ClimbFors`, `WotsHt`, `Verifier`, `AddressClimb`, `Fors`, `Wots`, `Hypertree`, `Start`, `EndToEnd`, `FipsLayout`, `FipsBytecodes`, `FipsEndToEnd` |
| `foundry/` | Solidity test harnesses and `bytecodes.txt`; the manifest also includes the permutation subroutine |
| `lakefile.lean`, `lean-toolchain` | Sibling dependency resolution and Lean version |

## License

No repository-wide `LICENSE` file is present. Test files carry Apache-2.0 or MIT SPDX notices.