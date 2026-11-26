import Lake
open Lake DSL

package «arbitrary-executor» where
  version := v!"0.1.0"

-- Verity: upstream main 8276bdf40 plus the mab-xyz fork feature
-- `feat/copybytes-struct-member` (branch int/upstream-2026-11-26).
require verity from git
  "https://github.com/mab-xyz/verity.git"@"21be0ae5ddbb9f6e3dc9ba0450f2bb04b3d3ab05"

@[default_target]
lean_lib «ArbitraryExecutor» where
  globs := #[.andSubmodules `ArbitraryExecutor]

/-- Emits Yul + ABI: `lake exe ae-compile OUT_DIR`. -/
lean_exe «ae-compile» where
  root := `AECompile
  supportInterpreter := true
