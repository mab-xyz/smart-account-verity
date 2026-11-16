import ArbitraryExecutor.Contract
import ArbitraryExecutor.Bytes

/-!
# Specification

What an owner signature authorizes, written from the EIP-712 standard over byte strings,
independently of how `doIt` lays the bytes out in memory.

- `structHash m = keccak256(abi.encode(EXECUTE_TYPEHASH, target, value, keccak256(data), nonce))`
- `domainSeparator c a = keccak256(abi.encode(EIP712DOMAIN_TYPEHASH, keccak256("ArbitraryExecutor"),
  keccak256("1"), c, a))`
- `digest c a m = keccak256("\x19\x01" ‖ domainSeparator c a ‖ structHash m)`

A 65-byte signature is `r ‖ s ‖ v`. Storage: the owner is slot 2, the nonce slot 3.
-/

namespace ArbitraryExecutor.Spec

open AEBytes
open Verity

/-- Keccak-256 of a byte string, as a word. -/
def keccak (bytes : List UInt8) : Nat :=
  KeccakEngine.byteArrayToNatBE (KeccakEngine.keccak256 ⟨bytes.toArray⟩) % 2 ^ 256

/-- `abi.encode` of static words. -/
def encode (words : List Nat) : List UInt8 := words.flatMap (toBE 32)

def structHash (m : ArbitraryExecutor.ExecuteMessage) : Nat :=
  keccak (encode [ArbitraryExecutor.executeTypeHash.val, (addressToWord m.target).val, m.value.val,
    keccak m.data.data.toList, m.nonce.val])

def domainSeparator (chainId : Nat) (verifyingContract : Address) : Nat :=
  keccak (encode [ArbitraryExecutor.domainTypeHash.val, ArbitraryExecutor.nameHash.val,
    ArbitraryExecutor.versionHash.val, chainId, (addressToWord verifyingContract).val])

/-- The EIP-712 digest the owner signs for message `m` sent to `verifyingContract` on `chainId`. -/
def digest (chainId : Nat) (verifyingContract : Address) (m : ArbitraryExecutor.ExecuteMessage) : Nat :=
  keccak ([0x19, 0x01] ++ toBE 32 (domainSeparator chainId verifyingContract) ++ toBE 32 (structHash m))

/-- The signature's `r`, `s` and `v` (bytes 0–31, 32–63 and 64). -/
def sigR (sig : ByteArray) : Nat := Contracts.byteArrayWordBE sig 0
def sigS (sig : ByteArray) : Nat := Contracts.byteArrayWordBE sig 32
def sigV (sig : ByteArray) : Nat := (sig.get! 64).toNat

/-- Storage slots. -/
def ownerSlot : Nat := 2
def nonceSlot : Nat := 3

/-- The call `doIt` makes to the ecrecover precompile for `(hash, v, r, s)`: the site
`Contracts.ecmCallTypedWords` builds for the precompile's ECM. Its answer is
`ctx.adversary.result site state`, an oracle every theorem quantifies over. -/
def ecrecoverSite (hash v r s : Verity.Core.Uint256) :
    Compiler.CompilationModel.DenoteExternalCalls.CallSite :=
  let mod := Compiler.Modules.Precompiles.ecrecoverModule "__verity_ecm_result"
  let args := [hash, v, r, s]
  Contracts.linkedCallSite mod.summaryName args mod.resultVars.length
    (if mod.summaryMutability == Compiler.ECM.StatefulExternal.Mutability.staticcall then .staticcall
      else .call)
    (Contracts.ecmTargetWord mod args) (Contracts.ecmValueWord mod args) [] 0

/-- It is a static call (no state change, no ETH) returning one word. -/
example (h v r s : Verity.Core.Uint256) :
    (ecrecoverSite h v r s).kind = .staticcall ∧ (ecrecoverSite h v r s).value = 0 ∧
      (ecrecoverSite h v r s).returnArity = 1 := by
  refine ⟨rfl, rfl, rfl⟩

/-! Checks of the specification against an independent reference: `cast keccak` /
`cast abi-encode` (Foundry) on a 35-byte message to 0x5615…b72f on chain 31337. -/

private def vectorMessage : ArbitraryExecutor.ExecuteMessage :=
  { target := 0x1234567890abcdef1234567890abcdef12345678, value := 1000000000000000000,
    data := ⟨#[0xde, 0xad, 0xbe, 0xef, 0x00, 0x11, 0x22, 0x33, 0x44, 0x55, 0x66, 0x77, 0x88, 0x99, 0xaa, 0xbb, 0xcc, 0xdd, 0xee, 0xff, 0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08, 0x09, 0x0a, 0x0b, 0x0c, 0x0d, 0x0e, 0x0f]⟩, nonce := 7 }

example : structHash vectorMessage =
    0x9f43dc026a4c4e0ce5fd1a3eb97ed9d650437fb21021b770fc6db631f00cc6c5 := by native_decide

example : domainSeparator 31337 0x5615dEB798BB3E4dFa0139dFa1b3D433Cc23b72f =
    0x439dc5d0cab373435a0a657bb15da446df254c2160827972ebab83c3603c0453 := by native_decide

example : digest 31337 0x5615dEB798BB3E4dFa0139dFa1b3D433Cc23b72f vectorMessage =
    0xb3f3e89ba9556abe06c3b4dba5fc632990ee91af00d0c4953c0a5d93713a3048 := by native_decide

end ArbitraryExecutor.Spec
