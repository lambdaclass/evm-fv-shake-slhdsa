# evm-fv-shake-slhdsa

`evm-fv-shake-slhdsa` provides eight concrete EVM runtimes implementing SHAKE256, leanSPHINCS,
and the six FIPS 205 SLH-DSA-SHAKE profiles. Lean 4.36.0 proves their outputs, state preservation,
and gas bounds against `EthLib.Execution.Evm.runFrame` on Dencun and later modeled forks.

The proved leanSPHINCS budget is **284,641 gas**, with **zero runtime bytecode changes** across all eight runtimes.
`EvmShakeSlhDsa/Checks/Bytecode.lean` pins their complete bytes, lengths, and Keccak-256 digests during `lake build`.

A 40-byte leanSPHINCS fixture consumes 282,073 frame gas; the heaviest of 36 official vectors
consumes 282,173. Standalone SHAKE256 with empty input and output consumes 54,982 gas.

**The six FIPS 205 verifiers exceed Ethereum's 16,777,216-gas transaction cap:**
positive fixtures consume 117.9M–532.1M frame gas. They require environments with sufficient gas limits;
raising a local test limit does not bypass [EIP-7825](https://eips.ethereum.org/EIPS/eip-7825).
leanSPHINCS is a separate scheme, not a FIPS 205 parameter set.

## Proof guarantees

The checked theorem API and its transitive dependencies use only Lean's standard axioms:
`[propext, Classical.choice, Quot.sound]`. The default build checks 244 names for this restriction.
Concrete runtime proofs discharge the layout, subroutine, and assembler hypotheses;
no Solidity/Yul compiler or `Asm.link` execution is in the proof's trusted computing base.

SHAKE returns `shake256 msg outLen`; verifiers return exactly the 32-byte word `1` iff
`verifyData v calldata = true`, otherwise `0`. State and substate remain unchanged:
the runtimes are `STATICCALL`-safe under the theorem premises.

`verifierGas` is both a sufficient starting budget and a spent-gas upper bound.
For starting gas `gas ≥ verifierGas ...`, the `Answer` postcondition records remaining gas
`g ≤ gas` and `gas - g ≤ verifierGas ...`. A sufficient budget need not be the minimum required gas.

## Main theorems in plain English

Runtime claims assume Dencun+, entry at PC zero with empty stack/memory, and calldata size
`< 2^256`; `runFrame` also requires a driver bound covering the starting frame.
The constructor theorem covers every fork; the EIP-8037 meter extension applies on Glamsterdam+.

### SHAKE256

Theorems below are in `EvmShakeSlhDsa.Shake256.Proofs`.

- **Permutation — `perm_spec` (`Perm.lean`).** Given `HasPerm code o`, state `A` in `[0, 1600)`,
  memory size at least 1,632, 20 free stack slots, a valid return destination, and 52,285 gas,
  the relocated block returns after all 24 rounds with `keccakF A` in `[0, 1600)`.
  It preserves memory at offsets `≥ 1632` and state/substate, consuming exactly **52,285 gas**.

- **Embedded SHAKE — `relocated_shake_subroutine_spec` (`Relocated.lean`).** The 4,514-byte subroutine
  requires `ShakeReloc code o`, `permBytesAt (o + 3140)`, and `o + 4298 < 65536`.
  Given input at `s ≥ 1920`, an output buffer at `d ≥ 1920`, word-aligned memory covering
  `d + n`, 21 free stack slots, a valid return destination, and sufficient gas, it writes
  `shake256 m n` to `[d, d + n)` in exactly `shakeSubCost m.size n` gas.
  Memory outside `[0, 1920)` and the output buffer is preserved, as are state/substate.
  Input and output may overlap because absorption finishes before squeezing.

- **Standalone SHAKE — `xofBytecode_{spec,runFrame,runsOk}` (`EndToEnd.lean`).** The 4,562-byte runtime
  accepts `outLen (32B BE) || msg` when calldata has at least 32 bytes,
  `8192 + max(msgLen, outLen) < 2^256`, and `gas ≥ xofCost msgLen outLen`.
  It terminates without error, returns `EthLib.Cryptography.Hash.Keccak.shake256 msg outLen`,
  preserves state/substate, and consumes exactly `xofCost msgLen outLen` gas.

- **Short input — `xofBytecode_short_reverts` (`EndToEnd.lean`).** Calldata shorter than 32 bytes
  cleanly reverts with empty return data and unchanged state/substate in exactly **26 gas**,
  provided that gas is available.

### SLH-DSA / leanSPHINCS

Theorems below are in `EvmShakeSlhDsa.SlhDsa.Proofs`.
The leanSPHINCS domain-separation prefix in `EthLib.Cryptography.SlhDsa.Plan.frame` is
`"leanSPHINCS:160-v1"`, matching `ethereum/lean-sphincs` (`evm/sphincs.py`).

- **Packed input — `verifyData_encode` (`Verifier.lean`).** If `pk` has length `2 * (plan v).n`
  and `sig` has length `(plan v).sigBytes`, then `verifyData v` on `pk ++ sig ++ msg`
  equals `EthLib.Cryptography.SlhDsa.verify v pk msg sig`.

- **Wrong lengths — `wrong_length_verify_spec` (`Verifier.lean`).** leanSPHINCS rejects any
  calldata length other than 6,852; FIPS 205 rejects lengths below `2*n + sigBytes`.
  With sufficient gas, rejection returns the 32-byte zero word without reverting,
  in exactly **40 gas** for leanSPHINCS or **37 gas** for FIPS 205.

- **Concrete leanSPHINCS — `leanSphincs_verify_{spec,runFrame,runsOk}` (`EndToEnd.lean`).**
  `leanSphincsGas_required` and `leanSphincs_verify_spec_max` establish the sufficient bound
  `leanSphincsMaxGas = 284641` for any calldata size `< 2^256`.
  The 1,509-byte runtime terminates without error, preserves state/substate, and returns
  exactly `1` iff `verifyData .leanSphincs msg.data.toList = true`, otherwise `0`.

  The tighter proof uses WOTS+C's accepted digit sum `T = 375`, bounding each accepted layer
  to `600 - 375 = 225` chain steps, and the exact hypertree heights `5 + 5 + 20 = 30`.
  The runtime bytes and measured execution costs did not change.

- **Six FIPS runtimes — `fips{128s,128f,192s,192f,256s,256f}_verify_{spec,runFrame,runsOk}`
  (`FipsEndToEnd.lean`).** Each concrete runtime implements its profile under `InputFits`
  and `gas ≥ fips*Gas msg.data.size`, with clean termination, unchanged state/substate,
  the exact boolean return word, and spent gas bounded by its profile budget.

- **All seven profiles — `all_profiles_verify_{spec,runFrame,runsOk}` (`FipsEndToEnd.lean`).**
  For every `v : Profile`, `verifiedBytecode v` implements `verifyData v` under
  `InputFits (plan v) msg.data.size` and `gas ≥ verifierGas ...`.
  It terminates without error, preserves state/substate, returns the exact verdict word,
  and leaves remaining gas `g` satisfying `gas - g ≤ verifierGas ...`.

### Message calls and the state gas meter

`Supported.lean` proves `SupportedCode` by a kernel-checked single-pass walk over all eight
runtimes: none contains `GAS`, `CREATE`, or `CREATE2`. This supports lifting their execution
contracts to EthLib's EIP-8037 state gas meter on modeled Glamsterdam+ forks.

`Shake256/Proofs/Calls.lean` and `SlhDsa/Proofs/Calls.lean` provide `processMessage_answers`,
`meets_answers`, and `meets_answers_meter` theorem families for standalone SHAKE256 and
all seven profiles through `verifiedBytecode`. Under the applicable input/gas premises,
no value transfer, and a non-precompile target, they lift frame proofs to `processMessage`
and EthLib's caller/meter contracts. `Answer` preserves exact output or verdict words,
unchanged state/substate, and the spent-gas bound; verifier contracts retain `WordAnswer` compatibility.
The specialized `leanSphincs_*` forms use `leanSphincsMaxGas = 284641` for any calldata `< 2^256`.

### Deployment constructor

`initCode_returns` (`SlhDsa/Proofs/Constructor.lean`) covers the 14-byte wrapper
`PUSH2 n; PUSH1 0x0e; PUSH1 0; CODECOPY; PUSH2 n; PUSH1 0; RETURN`, followed by any runtime
shorter than `2^16` bytes. With sufficient starting gas, it halts cleanly on every fork,
returns the runtime byte-for-byte, and preserves state/substate.
It works for every `CALLVALUE` because the wrapper never executes `CALLVALUE`.

Exact **init-frame execution gas through `RETURN`** is **310** for `leanSphincsCode`,
**915** for `xofBytecode`, and **1,174** for each FIPS 205 runtime.

These costs exclude EIP-3860's initcode word charge, the base `CREATE` fee,
fork-specific code-deposit charges, and `CREATE`'s checks on returned code.
The FIPS Foundry harness deploys through `CREATE` using this wrapper.
The leanSPHINCS and SHAKE256 harnesses load their runtimes with `vm.etch`.

### Default-build checks

- **Statements — `Checks/Statements.lean`.** **233 `#guard_msgs` pins** freeze public theorem
  signatures, literal gas bounds, and supporting definitions, including `perm_spec`,
  `relocated_shake_subroutine_spec`, `verifyData_encode`, `wrong_length_verify_spec`,
  all six literal FIPS gas bounds, `leanSphincsMaxGas`, and `verifierGas` helpers.

- **Axioms — `Checks/Axioms.lean`.** `Lean.collectAxioms` checks **244 names** and fails
  `lake build` for missing constants or any dependency outside
  `[propext, Classical.choice, Quot.sound]`, rejecting `sorryAx`, `native_decide`, and custom axioms.

- **Runtime bytes — `Checks/Bytecode.lean`.** **24 kernel-checked theorems** pin all eight
  complete runtime `ByteArray`s: 16 proved with `decide +kernel` for their exact literal
  32-byte-word bytes and exact EthLib `keccak256` digests, and 8 size proofs via
  `NatCode.size_ofNat` for their exact byte lengths.
  With these pins fixed, a one-bit change in a prefix, `permBytesAt`, or round constants fails `lake build`.

## Results

Recorded results cover the decoded runtime bytes below.
Measured costs are **execution-frame gas**, replayed with Geth `evm` 1.16.4 and exact output/gas assertions.
Verifier fixtures use 40-byte leanSPHINCS messages and 33-byte FIPS messages.
FIPS proved budgets instead use **32-byte messages**; each theorem's numeric suffix is total calldata
size, `2*n + sigBytes + 32`. Those literal bounds are in `FipsEndToEnd.lean`.

| Runtime | Bytes | Measured frame gas | Proved sufficient gas | Bound |
| --- | ---: | ---: | ---: | --- |
| `xofBytecode` | 4,562 | 54,982 | 54,982 for 0B → 0B | Exact `xofCost` |
| `leanSphincsCode` | 1,509 | 282,073 | 284,641 | `leanSphincsMaxGas` |
| `fips128sCode` | 5,804 | 117,928,627 | 225,635,699 | `fips128sGas_7920` |
| `fips128fCode` | 5,805 | 348,400,132 | 681,773,161 | `fips128fGas_17152` |
| `fips192sCode` | 5,806 | 175,391,797 | 327,556,665 | `fips192sGas_16304` |
| `fips192fCode` | 5,805 | 530,231,696 | 992,703,228 | `fips192fGas_35744` |
| `fips256sCode` | 5,803 | 249,322,219 | 488,681,452 | `fips256sGas_29888` |
| `fips256fCode` | 5,804 | 532,111,811 | 1,014,244,651 | `fips256fGas_49952` |

The leanSPHINCS table row is one fixture. Across all **36 official vectors**, the heaviest
uses **282,173 gas** and fails at **282,172** in both Foundry and Lean's EVM interpreter.
Wrong-length calldata returns zero in 40 gas.

A Keccak-f[1600] permutation costs 52,285 gas. At this cost, `128s` has a permutation-only
floor of 29.28M gas; eliminating wrapper overhead alone cannot meet the transaction cap.

These are deterministic frame costs, not latency measurements. Host hardware, repeat counts,
p50/p99 latency, RAM, disk, and build-resource measurements are not reported.
Deployment, intrinsic calldata charges, and caller-side cold/warm access and call overhead are excluded.

The digests cover decoded runtime bytes, not hexadecimal text. All eight match `Asm.link`
byte-for-byte. The Keccak-256 column is pinned by `Checks/Bytecode.lean`.

| Constant | SHA-256 | Keccak-256 |
| --- | --- | --- |
| `xofBytecode` | `b11ce58384c024a7fc6370062db05a700f23f9055c73d1012729d321cc8817b3` | `0x0052dd7ff6344f30f1e92a8922aad5789b927e9f8a68a4f9b5519b205a59a2be` |
| `leanSphincsCode` | `bd8c37dce4e86f26011e964b4cfb562423d0afc8ba01ef987e758d81e8f5b5b0` | `0x7cc2d448b4ea929b795b22b5f4e6027b18cc2fd044a58808472215fb4630d8b1` |
| `fips128sCode` | `d72650fa0a421f3625ef80a125b963f428cd894840ac4e7c6b9f123841de5204` | `0xc70a924381e884a25e78497f133df17fd6f06f58a62501e6651b5781585c6fec` |
| `fips128fCode` | `4e7cc7ba14aa8185b4b79f60fc9dd92c0dc907ac0b19f689fa09c89f39102c45` | `0xa154d8d4453c5b06fd07a4481c39dd130ec19cbb48bf34da676878c9df02bb72` |
| `fips192sCode` | `fb2bb1c5a4a42992765eb84037cfd9cdfedac7e5211da13a98fc86e2bb74d64f` | `0x2353070d2039772588851457bd2259909bf346b7d451689890c85f75fa8ff8f9` |
| `fips192fCode` | `b066243d54fd2eaca227ddc2b45feae9e1972f0d8714631842682500c01adc22` | `0xfb9966723b133aeb3d1bd37cc61c2fbd24913aa78f508994b94d3113cef8a952` |
| `fips256sCode` | `4d45395538bf8c5d2245da3cd859d0605828bad86a7edcb718e104183c37ef15` | `0x53002f2290701ea4882d0212e889078de1536f408d10ec3701757e6098490a7c` |
| `fips256fCode` | `1246545ac99b9b1d15ec6495a05e016606ef89d8b65b35ff28b80a970d79d38a` | `0x264e2fc96257fa48dfbb83ea04453ae283f159c65cf64035fe772203f150d70a` |

## Alternatives

Reference implementations include [ethereum/lean-sphincs](https://github.com/ethereum/lean-sphincs).
This compares implementation approaches; it is not a pinned third-party gas benchmark.

| Property | This repository | Solidity/Yul verifiers or Solidity/Huff prototypes | Native SHAKE/KECCAK-F precompile |
| --- | --- | --- | --- |
| Correctness evidence | Lean-kernel proofs over concrete runtime bytes and EVM execution | Compiler/assembler and tests; no raw-bytecode Lean proof assumed | Client implementation needs its own correctness evidence |
| Authoring and tooling | Explicit bytecode, memory, control flow, and proof obligations | Easier authoring and broader contract tooling | Native-language tooling; integration across clients |
| FIPS execution cost | 117.9M–532.1M measured frame gas | Implementation-dependent; software SHAKE remains costly | Removes software permutation execution; no tariff benchmarked here |
| Deployment | Compatible EVMs; FIPS requires sufficient gas limits | Ordinary contract deployment | Requires protocol adoption and a hard fork on Ethereum |

## Implementation

`Asm.link` performs two-pass assembly with `PUSH2` label relocation.
SHAKE stores each 64-bit lane in an EVM word and absorbs/squeezes at a 136-byte rate.
The verifier reconstructs FORS and hypertree roots and compares the result with the public key.
leanSPHINCS uses the EVM Keccak-256 opcode; FIPS profiles embed the software SHAKE implementation.

## Call contract

**SHAKE256:** calldata is `outLen (32-byte big-endian integer) || msg`, with no selector.
Under the theorem premises, the result is exactly `shake256 msg outLen`.
Calldata shorter than 32 bytes reverts with empty output in exactly 26 gas when that gas is available.

**Verifiers:** calldata is packed `pk || sig || msg`, with no selector or dynamic-field offsets.
leanSPHINCS requires exactly 6,852 bytes: 40-byte key, 6,772-byte signature, and 40-byte message.
FIPS requires at least `2*n + sigBytes` bytes; the remainder is the message.
FIPS uses empty-context pure SLH-DSA framing, internally adding `0x00 || 0x00 || msg`.

Callers accepting separate dynamic fields must validate canonical key and signature lengths
before packing, plus leanSPHINCS's 40-byte message requirement.
`verifyData_encode` requires those lengths; concatenation alone cannot preserve field boundaries.

## Reproduce

Use Lean `v4.36.0`, Foundry, Python 3, and Geth `evm` 1.16.4.
From the repository root, clone EthLib into `../EthLib` and check out the pinned commit (`feat/evm-fv-shake-slhdsa-pin`, parent `929732abba`; upstream `pq` / `#6818` uses a newer `Callee.lean` interface and takes `Params` directly without `Profile`):

```sh
git clone https://github.com/lambdaclass/EthLib ../EthLib
git -C ../EthLib checkout --detach 5717ba9731ed2d88d1cba7b189b06e85ccd2973b
test "$(git -C ../EthLib rev-parse HEAD)" = "5717ba9731ed2d88d1cba7b189b06e85ccd2973b"
test -f ../EthLib/EthLib/Cryptography/SlhDsa.lean
test -f ../EthLib/EthLib/Cryptography/Proofs/Hash/Keccak/Squeeze.lean
test -f ../EthLib/EthLib/Execution/Proofs/Evm/Logic/CallMeter.lean
lake build
(cd foundry && forge test --gas-limit 2000000000 -vv)
```

`lake build` includes all three `Checks/` modules. Check assembler parity separately:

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

Recorded Foundry/revm validation: **48/48 tests pass** with Cancun EVM configuration:
45 existing tests plus three runtime-parity tests.
Independent Geth `evm` 1.16.4 replay matched expected outputs and gas.

| Test file | Coverage |
| --- | --- |
| `foundry/test/Bytecodes.t.sol` | Checks all eight complete runtime lines in `foundry/bytecodes.txt` |
| `foundry/test/Shake256.t.sol` | 97 NIST FIPS 202 boundary cases, permutation gas, short-input reverts; `test_runtime_matches_lean` checks etched `xofBytecode` |
| `foundry/test/LeanSphincs.t.sol` | 36 official vectors: 9 valid, 27 invalid; exact return words; `test_runtime_matches_lean` checks etched `leanSphincsCode` |
| `foundry/test/SlhDsaFips205.t.sol` | Six OpenSSL 3.5.7 profile fixtures, each with valid, tampered-message, and short-input cases; `requireRuntime` checks each `CREATE`-deployed runtime's size and `codehash` |

FIPS `callVerify` requires exactly 32 output bytes and rejects non-boolean words.
OpenSSL fixtures are embedded; tests do not generate signatures live.
Lean and Foundry maintain independent digest lists; their agreement was checked separately,
outside the individual builds.

Recorded [Diffo](https://github.com/pae-labs/Diffo) validation produced **359/359 agreements,
0 discrepancies**, with `lean_sphincs_evm` running at the **284,641-gas** bound.
Per-unit agreements were `shake256_evm`: 207; `slhdsa_fips205`: 37; `lean_sphincs`: 61;
`lean_sphincs_evm`: 41; and `slhdsa_fips205_evm`: 13.

Oracles were OpenSSL 3.5.7, `hashlib.shake_256`, and the `ethereum/lean-sphincs` Python implementation.
A planted +1-gas mutant was detected and rejected.
The Diffo configuration is not bundled here; reproducing that campaign requires its external harness.

## Trust and limitations

- The proof TCB includes the Lean 4.36.0 kernel and `[propext, Classical.choice, Quot.sound]`.
- Specification trust rests on EthLib's EVM semantics, message-call/meter contracts, SHAKE specification, and `EthLib.Cryptography.SlhDsa`.
- `Checks/` runs on default `lake build`. Older helpers `headCost`, `shakeCost`, and `supportedList` are transitively axiom-checked but not yet individually printed in `Statements.lean`.
- `Asm.link` is outside the proof TCB. Deploy the pinned runtimes or check assembler parity; Lean and Foundry's separate digest lists require an external cross-check.
- Runtime proofs require Dencun+, calldata size `< 2^256`, the stated gas budget, and the applicable entry/driver conditions. Meter lifting covers modeled Glamsterdam+ behavior.
- FIPS requires `InputFits`, including the message-buffer endpoint fitting 256-bit addressing. SHAKE requires `8192 + max(msgLen, outLen) < 2^256`.
- Message-call guarantees assume no value transfer and a non-precompile target. They do not establish transaction admission or sufficient gas forwarding from an arbitrary caller.
- `initCode_returns` covers init-frame execution through `RETURN` only. It excludes EIP-3860 charges, the base `CREATE` fee, code deposit, and returned-code checks.
- Measured fixtures and differential tests supplement the proofs; they do not establish behavior outside the theorem premises.
- These proofs establish implementation correctness relative to specifications, not cryptographic security of the schemes or production readiness.

## Repository layout

| Path | Role |
| --- | --- |
| `EvmShakeSlhDsa/Asm.lean` | Two-pass assembler with `PUSH2` relocation |
| `EvmShakeSlhDsa/Supported.lean` | Kernel-checked runtime support for the state gas meter |
| `EvmShakeSlhDsa/Shake256/Code.lean` | Permutation and standalone SHAKE emitter |
| `EvmShakeSlhDsa/Shake256/Proofs/` | Permutation, absorption, squeezing, relocation, and concrete runtime proofs |
| `EvmShakeSlhDsa/Shake256/Proofs/Calls.lean` | SHAKE message-call and caller/meter contracts |
| `EvmShakeSlhDsa/SlhDsa/Code.lean` | Parametric SLH-DSA / leanSPHINCS emitter |
| `EvmShakeSlhDsa/SlhDsa/Proofs/` | FORS, WOTS, hypertree, input framing, concrete runtimes, and gas bounds |
| `EvmShakeSlhDsa/SlhDsa/Proofs/Calls.lean` | All-profile and specialized leanSPHINCS call contracts |
| `EvmShakeSlhDsa/SlhDsa/Proofs/Constructor.lean` | Deployment wrapper correctness and exact init-frame gas |
| `EvmShakeSlhDsa/Checks/{Statements,Axioms,Bytecode}.lean` | Default-build statement, axiom, and runtime-byte pins |
| `foundry/test/Bytecodes.t.sol` | Parity checks for all eight runtime manifest entries |
| `foundry/` | Solidity harnesses and `bytecodes.txt`; the manifest also includes the permutation subroutine |
| `lakefile.lean`, `lean-toolchain` | Sibling EthLib dependency and Lean version |

## License

No repository-wide `LICENSE` file is present. Test files carry Apache-2.0 or MIT SPDX notices.