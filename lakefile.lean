import Lake
open Lake DSL

package «arbitrary-executor» where
  version := v!"0.1.0"

-- Verity: upstream lfglabs-dev/verity main 8f2188d25 (includes #2978, copyBytes/bytesLength
-- on a Bytes member of a struct parameter, and #2984, a failed ECM call reverts with its
-- module's compiled payload).
require verity from git
  "https://github.com/lfglabs-dev/verity.git"@"8f2188d25e76865e151d58a5f7ae999e4ff7682c"

@[default_target]
lean_lib «ArbitraryExecutor» where
  globs := #[.andSubmodules `ArbitraryExecutor]

/-- Emits Yul + ABI: `lake exe ae-compile OUT_DIR`. -/
lean_exe «ae-compile» where
  root := `AECompile
  supportInterpreter := true
