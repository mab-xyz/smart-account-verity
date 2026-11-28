# smart-account-verity

A minimal smart account, formally verified. `ArbitraryExecutor.sol` is a contract that holds
assets and executes any call (target, ETH value, calldata) once its owner has signed that call
as EIP-712 typed data. Anyone can relay the signed message: a keeper, a bot, any address. The
relayer pays the gas, but it cannot change what was signed. This repository has three things:

- an implementation of the same contract in [Verity](https://github.com/lfglabs-dev/verity), a Lean 4
  language for smart contracts;
- Lean proofs of its security properties;
- one Foundry test suite that runs, unchanged, against both the solc build and the Verity build.

| Path | What it is |
|---|---|
| `ArbitraryExecutor.sol` | Solidity reference (solc 0.8.20, OpenZeppelin 5.4 `EIP712` + `ECDSA`) |
| `ArbitraryExecutor/Contract.lean` | The Verity contract |
| `ArbitraryExecutor/Spec.lean` | The specification: the EIP-712 digest over byte strings, checked against `cast` |
| `ArbitraryExecutor/Standard.lean` | `Spec.digest` is the digest of [eip712-lean](https://github.com/mab-xyz/eip712-lean)'s EIP-712 model |
| `ArbitraryExecutor/Proofs.lean` | Properties P1–P4, built on Verity's `Contracts.ProofKit` (stepping, memory/hash, storage frames, external calls) |
| `ArbitraryExecutor/Liveness.lean` | When `doIt` succeeds, and every way it reverts |
| `test/ExecutorSuite.sol` | 26 tests, instantiated once per build |
| `test/SolcExecutor.t.sol`, `test/VerityExecutor.t.sol` | The suite against the solc build and the Verity build |
| `test/Target.sol`, `test/IExecutor.sol` | The call target the tests use, and the executor's interface |
| `scripts/build-evm.sh` | Verity → Yul → bytecode (`out/ArbitraryExecutor.bin`) |
| `scripts/mutate.py` | Mutation check of the test suite |
| `scripts/Axioms.lean` | Every theorem uses only the standard axioms; the theorems below exist |
| `scripts/gates.sh` | Runs every check below; silent, exit 0 = all pass |
| `scripts/bump-verity.sh` | Moves the Verity pin to a commit, then runs `gates.sh` |
| `scripts/check-pins.py`, `.githooks/pre-commit` | Fails when lakefile and lake-manifest, foundry.lock and a submodule, or a submodule and its checkout disagree |

## The contract

Both builds have the same ABI: `doIt((address,uint256,bytes,uint256),bytes)`, `owner()`,
`getNonce()`, `eip712Domain()` and `receive()`. They also share selectors, revert strings
(`"Bad Nonce"`, `"Invalid signature"`) and storage slots (owner in slot 2, nonce in slot 3).

When `doIt(message, signature)` runs:

1. It checks `message.nonce` against the stored nonce.
2. It computes the EIP-712 digest of `Execute(target, value, data, nonce)` under the domain
   `("ArbitraryExecutor", "1", chainid, address(this))`.
3. It checks that the signature is `r ‖ s ‖ v`, 65 bytes long, with a low `s`, and that ecrecover
   returns the owner.
4. It increments the nonce.
5. It calls `target` with `value` and `data`. If that call fails, `doIt` reverts with the target's
   revert data, byte for byte.

## Proved properties

Each theorem holds for every state, every argument and every call context `ctx`. In Verity,
`ctx.adversary` answers every external call. That covers the ecrecover precompile (so the
signature check is proved for any ecrecover function, i.e. ecrecover is an oracle) and the
target call (any behaviour, including reentrancy).

| | Theorem | Statement |
|---|---|---|
| P1 | `constructor_sets_owner` | The owner is the deployer. |
| P1 | `doIt_keeps_owner` | `doIt` never changes the owner. ¹ |
| P1, P4 | `views_keep_state` | `owner()`, `getNonce()` and `eip712Domain()` change nothing. `eip712Domain()` returns this chain id and this address. |
| P4 | `receive_keeps_state` | `receive()` succeeds and changes nothing. |
| P4 | `eip712Domain_value` | `eip712Domain()` returns all 12 words of the ERC-5267 encoding: fields `0x0f`, name "ArbitraryExecutor", version "1", this chain id, this address, salt 0, no extensions. |
| P2 | `doIt_requires_owner_signature` | A successful `doIt` had the current nonce, a 65-byte signature with low `s`, and the oracle, queried at `(digest, v, r, s)`, answered the owner, which is non-zero. `digest` is `Spec.digest chainid this message`: the standard EIP-712 digest of exactly this target, value, data and nonce. `r`, `s` and `v` are the signature's bytes. |
| P3 | `doIt_increments_nonce_before_call` | The target call starts from a state where the nonce is one higher and all other storage is unchanged. Its calldata in memory is exactly `message.data`, and it sends `message.value` to `message.target`. This holds for every adversary. |
| P3 | `doIt_increments_nonce` | After `doIt`, the nonce is one higher and nothing else in storage has changed. ¹ |
| P3 | `doIt_consumes_nonce` | Once a message with nonce `n` has executed, no message with nonce `n` can execute on the resulting state, whatever its target, value, data or signature. ¹ |
| P3 | `doIt_no_replay` | The special case of the same message and signature. ¹ |

The theorems above say what a *successful* `doIt` implies; a contract that always reverts would
satisfy them too. `Liveness.lean` proves the other direction:

| Theorem | Statement |
|---|---|
| `doIt_succeeds` | With the current nonce, a 65-byte low-`s` signature, an oracle that answers the (non-zero) owner for the digest of this message, and a target call that succeeds from a state with this contract's balance, `doIt` succeeds. |
| `doIt_can_succeed` | These hypotheses hold together: for an honest world and a message sending 1 wei, `doIt` succeeds. So no theorem here is vacuous. |
| `doIt_revert_cases` | `doIt` reverts only with "Bad Nonce" (wrong nonce), with "Invalid signature" (wrong length, high `s`, or an oracle answer that is zero or not the owner), when the ecrecover call reverts, or when the target call reverts. |
| `doIt_bad_nonce` | A wrong nonce reverts with "Bad Nonce", leaving the state unchanged. |
| `doIt_rejects_signature` | With the current nonce, a wrong length, a high `s`, or an oracle answer that is zero or not the owner reverts with "Invalid signature". |
| `doIt_fails_if_target_fails` | If the target call cannot succeed, `doIt` cannot succeed: the nonce increment is undone with it. |
| `doIt_bubbles_target_revert` | If the target reverts, `doIt` reverts with the target's revert bytes, unchanged (all other hypotheses as in `doIt_succeeds`). |
| `doIt_can_bubble` | For a world whose target reverts with the bytes `[1, 2, 3]`, `doIt` reverts with exactly `[1, 2, 3]`. |

The oracle hypotheses say what the ecrecover precompile answers from every state: it is a pure
function of its input.

### EIP-712 conformance

`ArbitraryExecutor/Standard.lean`, against [eip712-lean](https://github.com/mab-xyz/eip712-lean),
a Lean model of EIP-712 that is proved injective up to a keccak collision and cross-checked against
eth-account and viem:

| Theorem | Statement |
|---|---|
| `digest_eq_eip712` | `Spec.digest chainId this m` is the EIP-712 digest of the `Execute` message `m` in the domain (name "ArbitraryExecutor", version "1", `chainId`, `this`). |
| `digest_inj` | Equal digests have the same chain id, contract and message, or keccak256 has a collision: an owner signature is valid for no other chain, contract or message. |

Both assume `HashConstants`: the contract's constants `executeTypeHash`, `domainTypeHash`,
`nameHash` and `versionHash` are the keccak256 hashes they stand for. Verity's `keccakString`
computed these numerals by evaluating its Keccak engine. The kernel cannot evaluate keccak in
reasonable time, so `#guard`s in the same file check them by evaluating that engine again.

¹ These assume `NonInterfering ctx.adversary`: the outside world does not write this contract's
storage directly. On the EVM only the contract's own code writes its storage. A reentrant
`doIt` runs that code, and by `doIt_increments_nonce_before_call` it only increments the nonce.

Every `doIt` theorem also assumes two bounds:

- `hmem`: the free-memory pointer plus the length of the data is below 2^256. On the EVM,
  memory that large cannot be paid for.
- `hsig`: the signature is shorter than 2^256 bytes.

Every theorem depends only on Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
There is no `sorry`. `native_decide` appears only in `Spec.lean`, where it checks the
specification against a reference vector computed with `cast keccak` / `cast abi-encode`; it is in
`example`s, so no theorem depends on it.

## Tested, not proved

The Foundry suite checks these on both builds:

- **Revert data in the bytecode.** `Error(string)`, `Panic` and custom errors reach the caller
  unchanged, and an empty revert stays empty. `doIt_bubbles_target_revert` proves the same of
  the Verity source.
- **The real ecrecover.** The proofs treat ecrecover as an oracle. The tests sign with real keys
  (`vm.sign`) and cover wrong signer, high `s`, wrong `v`, lengths 0, 64 and 66, and an all-zero
  signature.
- **Compilation.** The proofs are about the Verity source. The tests run the bytecode that the
  Verity compiler produces.
- **Scenarios.** Cross-instance replay, cross-chain replay, value forwarding, insufficient balance,
  a failed call leaving its nonce reusable, and fuzzing over data, value and keys.

`scripts/mutate.py` makes 11 mutants of the Verity source. Each one weakens a single check (the
nonce check or increment, the owner check, low `s`, the length check, any one signed field,
chain id, `this`, the forwarded value). The suite kills all 11.

## Trust base

- **Lean and Verity.** Verity is pinned in `lakefile.lean` to upstream `lfglabs-dev/verity` main
  `7a4409fe3`, with no fork commits. `copyBytes`/`bytesLength` on a `bytes` member of a struct
  parameter came from lfglabs-dev/verity#2978, and the callee's revert bytes on a failed ECM call
  from lfglabs-dev/verity#2984 (EDSL) and #2987 (source semantics). Since #2994 (EVMYulLean
  `36c20dd`), `ae-compile` no longer runs Python at start-up. `Contracts.ProofKit`, the stepping,
  memory/hash, storage-frame and external-call lemmas the proofs use, is upstream
  (lfglabs-dev/verity#2751, #2889).
- **The Verity compiler**, from source to Yul. The differential tests cover it; this repository
  does not prove it.
- **solc `--strict-assembly`**, from Yul to bytecode.
- **eip712-lean's reading of EIP-712**, pinned in `lakefile.lean`. Its vectors check it against
  eth-account and viem; `HashConstants` is checked by `#guard` (see above).
- **The contract's `local_obligations` entry `free_memory_scratch`.** It states that hash inputs
  are written at the free-memory pointer without advancing it. The proofs reason about the words
  written there.

## Out of scope

These are assumed, not proved, and this repository does not plan to prove them:

- **Compilation correctness.** No proof relates the bytecode to the Lean source. Verity's
  preservation theorem does not cover raw calls or memory, which `doIt` uses. The differential
  tests are the only link.
- **Equivalence with `ArbitraryExecutor.sol`.** Tested on both builds, not proved.
- **ECDSA.** "The owner signed" means real ECDSA only if the ecrecover precompile computes ECDSA
  recovery. Lean has no secp256k1 model here; the proofs treat ecrecover as an oracle.
- **The hypotheses** `NonInterfering ctx.adversary`, `hmem`, `hsig`, and the `local_obligations`
  entry `free_memory_scratch`. Each is stated where it is used and never discharged.

One choice in `Contract.lean` matters for the proofs: signatures are verified through
`ecmCall Precompiles.ecrecoverModule`, not Verity's `ecrecover`. Both compile to the same Yul.
But Verity's `ecrecover` reads its answer from the world state's call oracle, while the ECM's
answer comes from the call context's adversary. The theorems quantify over that adversary, so they
hold for any ecrecover.

## Reproduce

```sh
git config core.hooksPath .githooks   # once per clone: check-pins.py before every commit
scripts/gates.sh                      # silent, exit 0 = every check below passed
```

`scripts/gates.sh` runs, logging to `.gates/`, and fails on any warning:
- `scripts/check-pins.py`, and the hook is enabled (outside CI);
- `lake build ArbitraryExecutor ae-compile`, no `sorry`, and every `.lean` file recompiled with no output (a cached build
  does not replay warnings);
- `scripts/Axioms.lean`: standard axioms only, the theorems above present;
- `scripts/build-evm.sh`: `out/ArbitraryExecutor.bin`, with no output from `ae-compile` or solc
  (a `PANIC` at start-up, for instance);
- `forge build --force` with no warning, and `forge lint` with no finding;
- `forge test`: 26 tests × 2 builds;
- `scripts/mutate.py`: every mutant killed.

`scripts/bump-verity.sh <commit>` moves the Verity pin, rewrites the SHA in `lakefile.lean` and
here, prints the lines whose PR list needs a manual edit, and runs the gates.
