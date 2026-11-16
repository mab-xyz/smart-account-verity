import Lake
open Lake DSL

package «arbitrary-executor» where
  version := v!"0.1.0"

-- Verity, mab-xyz fork: `ours` + `feat/copybytes-struct-member` + `feat/proof-toolkit-memory` (Contracts.ProofKit).
require verity from git
  "https://github.com/mab-xyz/verity.git"@"14de06991310fa43edf1193e81262fd737d3f95d"

@[default_target]
lean_lib «ArbitraryExecutor» where
  globs := #[.andSubmodules `ArbitraryExecutor]

/-- Emits Yul + ABI: `lake exe ae-compile OUT_DIR`. -/
lean_exe «ae-compile» where
  root := `AECompile
  supportInterpreter := true
