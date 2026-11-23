import Lake
open Lake DSL

package «arbitrary-executor» where
  version := v!"0.1.0"

-- Verity: upstream main 76d25f370 plus the mab-xyz fork features, incl.
-- `feat/copybytes-struct-member`, plus the ProofKit frames of lfglabs-dev/verity#2889
-- (branch int/upstream-2026-11-19-proofkit).
require verity from git
  "https://github.com/mab-xyz/verity.git"@"6ef744c0c62ccd38e794ffd45ef661bec97bc9d1"

@[default_target]
lean_lib «ArbitraryExecutor» where
  globs := #[.andSubmodules `ArbitraryExecutor]

/-- Emits Yul + ABI: `lake exe ae-compile OUT_DIR`. -/
lean_exe «ae-compile» where
  root := `AECompile
  supportInterpreter := true
