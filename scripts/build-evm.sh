#!/bin/bash
# Compile the Verity contract to Yul (lake exe ae-compile) and the Yul to EVM creation
# bytecode in out/ArbitraryExecutor.bin (read by the Foundry suite).
#
# Silent on success; any output of ae-compile or solc on stderr (a PANIC, a warning) fails.
set -euo pipefail
cd "$(dirname "$0")/.."
root=$PWD
SOLC=${SOLC:-solc}

lake build ae-compile >/dev/null 2>&1 || { echo "lake build ae-compile failed" >&2; exit 1; }
mkdir -p out
err=$("$root/.lake/build/bin/ae-compile" "$root/out" 2>&1 >/dev/null) \
  || { echo "ae-compile failed: $err" >&2; exit 1; }
if [ -n "$err" ]; then
  echo "ae-compile: $err" >&2
  exit 1
fi

for yul in out/*.yul; do
  name=$(basename "$yul" .yul)
  solc_err=$(mktemp)
  solc_out=$("$SOLC" --strict-assembly --evm-version shanghai --optimize --bin "$yul" 2>"$solc_err") \
    || { echo "solc $yul failed:" >&2; cat "$solc_err" >&2; exit 1; }
  if [ -s "$solc_err" ]; then
    echo "solc $yul:" >&2
    cat "$solc_err" >&2
    exit 1
  fi
  rm -f "$solc_err"
  printf '%s\n' "$solc_out" | awk '/Binary representation:/{getline; print; exit}' | tr -d '\n' > "out/$name.bin"
  [ -s "out/$name.bin" ] || { echo "no bytecode for $name" >&2; exit 1; }
done
