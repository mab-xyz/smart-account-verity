import Lake
open Lake DSL

package «arbitrary-executor» where
  version := v!"0.1.0"

-- Verity: upstream lfglabs-dev/verity main 1bf275399 (includes #2978, copyBytes/bytesLength
-- on a Bytes member of a struct parameter, and #2984/#2987, a failed ECM call reverts with
-- its module's compiled payload in the EDSL and the source semantics).
require verity from git
  "https://github.com/lfglabs-dev/verity.git"@"1bf2753994b1a233ed1abd501fa7a5cbadfd28cb"

@[default_target]
lean_lib «ArbitraryExecutor» where
  globs := #[.andSubmodules `ArbitraryExecutor]

/-- Emits Yul + ABI: `lake exe ae-compile OUT_DIR`. -/
lean_exe «ae-compile» where
  root := `AECompile
  supportInterpreter := true
