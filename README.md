# smart-account-verity

A minimal smart account, formally verified. `ArbitraryExecutor.sol` is a contract that holds
assets and executes any call (target, ETH value, calldata) once its owner has signed that call
as EIP-712 typed data. Anyone can relay the signed message: a keeper, a bot, any address. The
relayer pays the gas, but it cannot change what was signed. This repository has three things:

- an implementation of the same contract in [Verity](https://github.com/mab-xyz/verity), a Lean 4
  language for smart contracts;
- Lean proofs of its security properties;
- one Foundry test suite that runs, unchanged, against both the solc build and the Verity build.

| Path | What it is |
|---|---|
| `ArbitraryExecutor.sol` | Solidity reference (solc 0.8.20, OpenZeppelin 5.4 `EIP712` + `ECDSA`) |
| `ArbitraryExecutor/Contract.lean` | The Verity contract |
| `ArbitraryExecutor/Spec.lean` | The specification: the EIP-712 digest over byte strings, checked against `cast` |
| `ArbitraryExecutor/Proofs.lean` | Properties P1–P4, built on Verity's `Contracts.ProofKit` (stepping, memory/hash, storage frames, external calls) |
| `test/ArbitraryExecutor.t.sol` | 26 tests, instantiated once per build |
| `scripts/build-evm.sh` | Verity → Yul → bytecode (`out/ArbitraryExecutor.bin`) |
| `scripts/mutate.py` | Mutation check of the test suite |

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
| P2 | `doIt_requires_owner_signature` | A successful `doIt` had the current nonce, a 65-byte signature with low `s`, and the oracle, queried at `(digest, v, r, s)`, answered the owner, which is non-zero. `digest` is `Spec.digest chainid this message`: the standard EIP-712 digest of exactly this target, value, data and nonce. `r`, `s` and `v` are the signature's bytes. |
| P3 | `doIt_increments_nonce_before_call` | The target call starts from a state where the nonce is one higher and all other storage is unchanged. Its calldata in memory is exactly `message.data`, and it sends `message.value` to `message.target`. This holds for every adversary. |
| P3 | `doIt_increments_nonce` | After `doIt`, the nonce is one higher and nothing else in storage has changed. ¹ |
| P3 | `doIt_no_replay` | Once a signed message has executed, the same message can never execute again on the resulting state. ¹ |

¹ These assume `NonInterfering ctx.adversary`: the outside world does not write this contract's
storage directly. On the EVM only the contract's own code writes its storage. A reentrant
`doIt` runs that code, and by `doIt_increments_nonce_before_call` it only increments the nonce.

Every `doIt` theorem also assumes two bounds:

- `hmem`: the free-memory pointer plus the length of the data is below 2^256. On the EVM,
  memory that large cannot be paid for.
- `hsig`: the signature is shorter than 2^256 bytes.

Every theorem depends only on Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
There is no `sorry`. `native_decide` appears only in `Spec.lean`, where it checks the
specification against a reference vector computed with `cast keccak` / `cast abi-encode`.

## Tested, not proved

The Foundry suite checks these on both builds:

- **Revert data.** `Error(string)`, `Panic` and custom errors reach the caller unchanged. An empty
  revert stays empty. Verity's proof semantics cannot observe revert payloads yet.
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

- **Lean and the Verity fork.** The fork is pinned in `lakefile.lean` to commit `6ef744c0c`
  (branch `int/upstream-2026-11-19-proofkit`): upstream `lfglabs-dev/verity` main plus the fork's
  features, including `feat/copybytes-struct-member` (lets `copyBytes` take a `bytes` member of a
  struct parameter), plus lfglabs-dev/verity#2889. `Contracts.ProofKit`, the stepping,
  memory/hash, storage-frame and external-call lemmas the proofs use, is upstream
  (lfglabs-dev/verity#2751, #2889).
- **The Verity compiler**, from source to Yul. The differential tests cover it; this repository
  does not prove it.
- **solc `--strict-assembly`**, from Yul to bytecode.
- **The contract's `local_obligations` entry `free_memory_scratch`.** It states that hash inputs
  are written at the free-memory pointer without advancing it. The proofs reason about the words
  written there.

One choice in `Contract.lean` matters for the proofs: signatures are verified through
`ecmCall Precompiles.ecrecoverModule`, not Verity's `ecrecover`. Both compile to the same Yul.
But in this fork the semantics of `ecrecover` is a placeholder that returns the sum of its
arguments, so a proof about it would describe a fake function. The ECM's answer comes from the
adversary, so the proofs hold for any ecrecover.

## Reproduce

```sh
lake build                       # contract, spec and proofs
./scripts/build-evm.sh           # out/ArbitraryExecutor.bin
forge test                       # 26 tests × 2 builds
python3 scripts/mutate.py        # silent, exit 0 = every mutant killed
```
