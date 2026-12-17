import Lake
open Lake DSL

package «EvmShakeSlhDsa» where
  version := v!"0.1.0"
  packagesDir := "../EthLib/.lake/packages"

require «EthLib» from "../EthLib"

@[default_target]
lean_lib «EvmShakeSlhDsa» where
  precompileModules := false
