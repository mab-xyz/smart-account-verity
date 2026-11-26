import Lake
open Lake DSL

package «arbitrary-executor» where
  version := v!"0.1.0"

-- Verity: upstream lfglabs-dev/verity main 01de7e3cb (includes #2978, copyBytes/bytesLength
-- on a Bytes member of a struct parameter).
require verity from git
  "https://github.com/lfglabs-dev/verity.git"@"01de7e3cb74fa7f55ffd9663ed6752ecfc22c8c6"

@[default_target]
lean_lib «ArbitraryExecutor» where
  globs := #[.andSubmodules `ArbitraryExecutor]

/-- Emits Yul + ABI: `lake exe ae-compile OUT_DIR`. -/
lean_exe «ae-compile» where
  root := `AECompile
  supportInterpreter := true
