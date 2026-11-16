import Lake
open Lake DSL

package «arbitrary-executor» where
  version := v!"0.1.0"

-- Verity, mab-xyz fork: branch `ours` + `feat/copybytes-struct-member` (copyBytes on a struct member).
require verity from git
  "https://github.com/mab-xyz/verity.git"@"56702299ff47d95d0b71b7a5d699c050f1a9db17"

@[default_target]
lean_lib «ArbitraryExecutor» where
  globs := #[.andSubmodules `ArbitraryExecutor]

/-- Emits Yul + ABI: `lake exe ae-compile OUT_DIR`. -/
lean_exe «ae-compile» where
  root := `AECompile
  supportInterpreter := true
