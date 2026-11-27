#!/usr/bin/env bash
# Runs every check the repository promises, in order:
#   lake build, no `sorry`, scripts/Axioms.lean (standard axioms only, README theorems present),
#   scripts/build-evm.sh, forge test, scripts/mutate.py.
# Silent and exit 0 when all pass; otherwise prints one line per failed check and exits 1.
# Logs go to $GATES_LOG_DIR (default .gates/).
set -uo pipefail

cd "$(dirname "$0")/.."
log_dir=${GATES_LOG_DIR:-.gates}
mkdir -p "$log_dir"
failed=0

run() { # run NAME CMD...: log to $log_dir/NAME.log, report on failure
  local name=$1
  shift
  "$@" >"$log_dir/$name.log" 2>&1
  local rc=$?
  if [ "$rc" -ne 0 ]; then
    echo "FAIL $name (exit $rc, see $log_dir/$name.log)"
    failed=1
  fi
  return 0
}

run lake-build lake build
if grep -q "declaration uses .sorry." "$log_dir/lake-build.log"; then
  echo "FAIL sorry (see $log_dir/lake-build.log)"
  failed=1
fi
run axioms lake env lean scripts/Axioms.lean
run build-evm ./scripts/build-evm.sh
run forge forge test
run mutate python3 scripts/mutate.py

exit "$failed"
