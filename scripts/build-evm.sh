#!/bin/bash
# Compile the Verity contract to Yul (lake exe ae-compile) and the Yul to EVM creation
# bytecode in out/ArbitraryExecutor.bin (read by the Foundry suite).
set -euo pipefail
cd "$(dirname "$0")/.."
SOLC=${SOLC:-solc}
lake exe ae-compile out >/dev/null 2>&1 || { echo "ae-compile failed" >&2; exit 1; }
for yul in out/*.yul; do
  name=$(basename "$yul" .yul)
  "$SOLC" --strict-assembly --evm-version shanghai --optimize --bin "$yul" \
    2>/dev/null | awk '/Binary representation:/{getline; print; exit}' | tr -d '\n' > "out/$name.bin"
  [ -s "out/$name.bin" ] || { echo "no bytecode for $name" >&2; exit 1; }
done
