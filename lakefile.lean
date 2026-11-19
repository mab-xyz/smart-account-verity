import Lake
open Lake DSL

package «arbitrary-executor» where
  version := v!"0.1.0"

-- Verity: upstream main 76d25f370 plus the mab-xyz fork features, incl.
-- `feat/copybytes-struct-member` (branch int/upstream-2026-11-19; Contracts.ProofKit is upstream).
require verity from git
  "https://github.com/mab-xyz/verity.git"@"96f7c02f1d63c4e999052fcbc31be6208a5baf2d"

@[default_target]
lean_lib «ArbitraryExecutor» where
  globs := #[.andSubmodules `ArbitraryExecutor]

/-- Emits Yul + ABI: `lake exe ae-compile OUT_DIR`. -/
lean_exe «ae-compile» where
  root := `AECompile
  supportInterpreter := true
