#!/usr/bin/env python3
"""Mutation check of the Foundry suite: each mutant weakens one check of the Verity contract;
the suite run on the Verity build must fail on every mutant. Prints only surviving mutants
and exits 1 if any survive. The source file is always restored."""
from __future__ import annotations

import pathlib
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
SRC = ROOT / "ArbitraryExecutor" / "Contract.lean"

MUTANTS = {
    "no nonce increment": ("setStorage nonce (add n 1)", "setStorage nonce n"),
    "no nonce check": ('require (message.nonce == n) "Bad Nonce"', 'require true "Bad Nonce"'),
    "no owner check": ('require (signer == addressToWord o) "Invalid signature"', 'require true "Invalid signature"'),
    "no low-s check": ('require (s <= halfOrder) "Invalid signature"', 'require true "Invalid signature"'),
    "no length check": ('require (bytesLength signature == 65) "Invalid signature"', 'require true "Invalid signature"'),
    "domain without this": ("mstore (add base 128) (addressToWord self)", "mstore (add base 128) 0"),
    "domain without chainid": ("mstore (add base 96) cid", "mstore (add base 96) 1"),
    "data not signed": ("mstore (add base 96) dataHash", "mstore (add base 96) 0"),
    "value not signed": ("mstore (add base 64) message.value", "mstore (add base 64) 0"),
    "target not signed": ("mstore (add base 32) (addressToWord message.target)", "mstore (add base 32) 0"),
    "value not sent": ("[addressToWord message.target, message.value, base", "[addressToWord message.target, 0, base"),
}


def run(cmd: list[str]) -> bool:
    return subprocess.run(cmd, cwd=ROOT, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL).returncode == 0


def main() -> int:
    original = SRC.read_text()
    survivors = []
    try:
        for name, (old, new) in MUTANTS.items():
            if original.count(old) != 1:
                print(f"mutant '{name}': pattern not found exactly once", file=sys.stderr)
                return 2
            SRC.write_text(original.replace(old, new))
            if not run(["./scripts/build-evm.sh"]):
                survivors.append(f"{name} (build failed: not a valid mutant)")
                continue
            if run(["forge", "test", "--match-contract", "VerityExecutorTest"]):
                survivors.append(name)
    finally:
        SRC.write_text(original)
        run(["./scripts/build-evm.sh"])
    for s in survivors:
        print(f"SURVIVED: {s}")
    return 1 if survivors else 0


if __name__ == "__main__":
    sys.exit(main())
