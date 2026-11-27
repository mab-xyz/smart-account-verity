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

-- EIP-712: mab-xyz/eip712-lean, a model of EIP-712 proved injective up to a keccak collision and
-- cross-checked against eth-account and viem. Spec.digest is proved equal to its digest.
-- It requires the same Verity commit as above.
require eip712 from git
  "https://github.com/mab-xyz/eip712-lean.git"@"3b83b20932236f1297706697bba1e39e52d91470"

@[default_target]
lean_lib «ArbitraryExecutor» where
  globs := #[.andSubmodules `ArbitraryExecutor]

/-- Emits Yul + ABI: `lake exe ae-compile OUT_DIR`. -/
lean_exe «ae-compile» where
  root := `AECompile
  supportInterpreter := true
