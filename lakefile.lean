import Lake
open Lake DSL

package «arbitrary-executor» where
  version := v!"0.1.0"

-- Verity: upstream lfglabs-dev/verity main dfc997f60 (includes #2978, copyBytes/bytesLength
-- on a Bytes member of a struct parameter, and #2984/#2987, a failed ECM call reverts with
-- its module's compiled payload in the EDSL and the source semantics, and #2994, EVMYulLean
-- 36c20dd, whose executables no longer run Python at start-up).
require verity from git
  "https://github.com/lfglabs-dev/verity.git"@"dfc997f605b29661de37a0a0698e8a4b2a064e82"

@[default_target]
lean_lib «ArbitraryExecutor» where
  globs := #[.andSubmodules `ArbitraryExecutor]

/-- Emits Yul + ABI: `lake exe ae-compile OUT_DIR`. -/
lean_exe «ae-compile» where
  root := `AECompile
  supportInterpreter := true
