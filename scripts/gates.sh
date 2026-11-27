#!/usr/bin/env bash
# Runs every check the repository promises, in order:
#   pins        scripts/check-pins.py; outside CI, the pre-commit hook is enabled
#   lake-build  lake build of the library and ae-compile (whose imports the per-file step
#               needs), and no `sorry`
#   lean        every tracked .lean file recompiled with `lake env lean`: any output
#               (a warning, an info) fails; a cached build does not replay warnings
#   axioms      scripts/Axioms.lean: standard axioms only, README theorems present
#   build-evm   scripts/build-evm.sh, which fails on any ae-compile or solc stderr
#   forge-build forge build --force: any warning fails
#   forge-lint  forge lint: any finding fails
#   forge       forge test
#   mutate      scripts/mutate.py
# Silent and exit 0 when all pass; otherwise prints one line per failed check and exits 1.
# Logs go to $GATES_LOG_DIR (default .gates/).
set -uo pipefail

cd "$(dirname "$0")/.."
log_dir=${GATES_LOG_DIR:-.gates}
mkdir -p "$log_dir"
failed=0

fail() {
  echo "FAIL $1 (see $log_dir/$2.log)"
  failed=1
}

run() { # run NAME CMD...: log to $log_dir/NAME.log, fail on a non-zero exit
  local name=$1
  shift
  "$@" >"$log_dir/$name.log" 2>&1
  local rc=$?
  if [ "$rc" -ne 0 ]; then
    fail "$name (exit $rc)" "$name"
  fi
  return 0
}

# Lines Lake prints for packages deduplicated by turbo-lean: local .lake state, not the project.
lake_noise='^warning: [^ ]+: repository .* has local changes$'

run pins python3 scripts/check-pins.py
if [ -z "${CI:-}" ] && [ "$(git config --get core.hooksPath)" != ".githooks" ]; then
  echo "FAIL hook: run 'git config core.hooksPath .githooks' once in this clone"
  failed=1
fi

run lake-build lake build ArbitraryExecutor ae-compile
if grep -q "declaration uses .sorry." "$log_dir/lake-build.log"; then
  fail sorry lake-build
fi

: >"$log_dir/lean.log"
while IFS= read -r f; do
  lake env lean "$f" 2>&1 | grep -Ev "$lake_noise" | sed "s|^|$f: |" >>"$log_dir/lean.log"
done < <(git ls-files '*.lean' | grep -Ev '^(lakefile\.lean|scripts/)')
if [ -s "$log_dir/lean.log" ]; then
  fail "lean (warnings or errors)" lean
fi

run axioms lake env lean scripts/Axioms.lean
run build-evm ./scripts/build-evm.sh

run forge-build forge build --force
if grep -qi 'warning' "$log_dir/forge-build.log"; then
  fail "forge-build (warnings)" forge-build
fi
run forge-lint forge lint
if [ -s "$log_dir/forge-lint.log" ]; then
  fail "forge-lint (findings)" forge-lint
fi

run forge forge test
run mutate python3 scripts/mutate.py

exit "$failed"
