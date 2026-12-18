import Lake
open Lake DSL

package «EvmShakeSlhDsa» where
  version := v!"0.1.0"

-- The EVM semantics, Keccak/SHAKE and the SLH-DSA specification: the branch of ethereum/EthLib#6646.
require «EthLib» from git "https://github.com/lambdaclass/EthLib" @ "28960e257c7985da9324aecb5f12660231dd52c8"

@[default_target]
lean_lib «EvmShakeSlhDsa»
