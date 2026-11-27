import ArbitraryExecutor.Spec
import Eip712

/-!
# `Spec.digest` is the EIP-712 digest

`Spec.digest` is written by hand from the standard. `digest_eq_eip712` proves it equal to the
digest of the `Execute` message under `Eip712`, the model of EIP-712 in
[eip712-lean](https://github.com/mab-xyz/eip712-lean). That model is proved injective up to a
keccak collision and cross-checked against eth-account and viem.

The contract's four hash constants (`executeTypeHash`, `domainTypeHash`, `nameHash`,
`versionHash`) are numerals that Verity's `keccakString` macro computed by evaluating its Keccak
engine. The kernel cannot evaluate keccak in reasonable time, so `HashConstants` states them as a
hypothesis, and the `#guard`s below check them by evaluating the same engine. This adds no trust
beyond the contract's own constants.

`digest_inj` follows: an owner signature over one (chain, contract, message) is valid for no
other, unless keccak256 has a collision.
-/

namespace ArbitraryExecutor.Spec

open Verity Contracts.ProofKit

/-- The `Execute` struct type. -/
def executeDefs : Eip712.Types :=
  [⟨"Execute", [⟨.address, "target"⟩, ⟨.uint 256, "value"⟩, ⟨.bytes, "data"⟩, ⟨.uint 256, "nonce"⟩]⟩]

/-- The contract's domain: name, version, chain id and its own address. -/
def eip712Domain (chainId : Nat) (verifyingContract : Address) : Eip712.Domain :=
  { name := some "ArbitraryExecutor", version := some "1", chainId := some chainId,
    verifyingContract := some (addressToWord verifyingContract).val }

/-- The message as an EIP-712 `Execute` instance. -/
def eip712Message (m : ExecuteMessage) : Eip712.Message :=
  { defs := executeDefs, primary := "Execute",
    fields := [.address (addressToWord m.target).val, .uint m.value.val,
      .bytes m.data.data.toList, .uint m.nonce.val] }

/-- The `EIP712Domain` type of the contract's domain. -/
def domainDefs : Eip712.Types :=
  [⟨"EIP712Domain", [⟨.string, "name"⟩, ⟨.string, "version"⟩, ⟨.uint 256, "chainId"⟩,
    ⟨.address, "verifyingContract"⟩]⟩]

theorem eip712Domain_defs (c : Nat) (a : Address) : (eip712Domain c a).defs = domainDefs := by
  simp [eip712Domain, Eip712.Domain.defs, Eip712.Domain.fields, domainDefs]

/-- The contract's hash constants are the EIP-712 hashes they stand for. -/
structure HashConstants : Prop where
  execute : executeTypeHash.val = Eip712.typeHash executeDefs "Execute"
  domain : domainTypeHash.val = Eip712.typeHash domainDefs "EIP712Domain"
  name : nameHash.val = Eip712.keccak (Eip712.utf8 "ArbitraryExecutor")
  version : versionHash.val = Eip712.keccak (Eip712.utf8 "1")

/-! Evaluated by `lake build`: the hypothesis holds. -/
#guard executeTypeHash.val == Eip712.typeHash executeDefs "Execute"
#guard domainTypeHash.val == Eip712.typeHash domainDefs "EIP712Domain"
#guard nameHash.val == Eip712.keccak (Eip712.utf8 "ArbitraryExecutor")
#guard versionHash.val == Eip712.keccak (Eip712.utf8 "1")

theorem structHash_eq_eip712 (hc : HashConstants) (m : ExecuteMessage) :
    structHash m = (eip712Message m).hash := by
  simp [structHash, encode, encodeWords, Eip712.Message.hash, Eip712.hashStruct, Eip712.encodeData,
    eip712Message, executeDefs, Eip712.Types.members, Eip712.encodeFields, Eip712.encodeValue,
    hc.execute]

theorem domainSeparator_eq_eip712 (hc : HashConstants) (c : Nat) (a : Address) :
    domainSeparator c a = Eip712.domainSeparator (eip712Domain c a) := by
  simp [domainSeparator, encode, encodeWords, Eip712.domainSeparator, Eip712.hashStruct,
    Eip712.encodeData, eip712Domain, Eip712.Domain.defs, Eip712.Domain.fields,
    Eip712.Types.members, Eip712.encodeFields, Eip712.encodeValue, hc.name, hc.version,
    hc.domain.trans (by rw [← eip712Domain_defs c a])]

/-- `Spec.digest` is the EIP-712 digest of the `Execute` message in the contract's domain. -/
theorem digest_eq_eip712 (hc : HashConstants) (c : Nat) (a : Address) (m : ExecuteMessage) :
    digest c a m = Eip712.digest (eip712Domain c a) (eip712Message m) := by
  rw [digest, Eip712.digest, domainSeparator_eq_eip712 hc, structHash_eq_eip712 hc]

theorem address_lt (a : Address) : a.val < 2 ^ 160 := a.isLt

theorem uint256_lt (x : Uint256) : x.val < 2 ^ 256 := x.isLt

theorem addressToWord_val (a : Address) : (addressToWord a).val = a.val := by
  have : a.val < 2 ^ 256 := Nat.lt_trans (address_lt a) (by decide)
  simp [addressToWord, Verity.Core.Address.toNat, Verity.Core.Uint256.modulus,
    Verity.Core.UINT256_MODULUS]
  exact this

/-- No replay: a digest determines the chain id, the verifying contract and the message, unless
keccak256 has a collision. -/
theorem digest_inj (hc : HashConstants) {c₁ c₂ : Nat} {a₁ a₂ : Address} {m₁ m₂ : ExecuteMessage}
    (hc₁ : c₁ < 2 ^ 256) (hc₂ : c₂ < 2 ^ 256) (h : digest c₁ a₁ m₁ = digest c₂ a₂ m₂) :
    (c₁ = c₂ ∧ a₁ = a₂ ∧ m₁ = m₂) ∨ Eip712.Collision := by
  rw [digest_eq_eip712 hc, digest_eq_eip712 hc] at h
  have hd : ∀ c a, c < 2 ^ 256 → (eip712Domain c a).WellTyped := fun c a hc' =>
    { chainId := by intro x hx; simp only [eip712Domain, Option.some.injEq] at hx; omega
      verifyingContract := by
        intro x hx
        simp only [eip712Domain, Option.some.injEq, addressToWord_val] at hx
        rw [← hx]; exact address_lt a
      salt := by simp [eip712Domain] }
  have hm : ∀ m, (eip712Message m).WellTyped := fun m =>
    { defs := by show Eip712.wellFormed executeDefs = true; decide
      primary := by show Eip712.structName "Execute" = true; decide
      fields := by
        simp only [eip712Message, executeDefs, Eip712.Types.members, List.find?, beq_self_eq_true,
          Eip712.FieldsHave, Eip712.HasType, addressToWord_val]
        exact ⟨address_lt _, ⟨trivial, by decide, by decide, uint256_lt _⟩, trivial,
          ⟨trivial, by decide, by decide, uint256_lt _⟩, trivial⟩ }
  rcases Eip712.digest_inj (hd c₁ a₁ hc₁) (hd c₂ a₂ hc₂) (hm m₁) (hm m₂) h with ⟨hdom, hmsg⟩ | hcol
  · simp only [eip712Domain, Eip712.Domain.mk.injEq, Option.some.injEq, true_and,
      addressToWord_val] at hdom
    obtain ⟨_, _, hf⟩ := hmsg
    simp only [eip712Message, List.cons.injEq, Eip712.Val.address.injEq, Eip712.Val.uint.injEq,
      Eip712.Val.bytes.injEq, and_true, addressToWord_val] at hf
    refine .inl ⟨hdom.1, ?_, ?_⟩
    · cases a₁; cases a₂; simp_all
    · obtain ⟨t₁, v₁, d₁, n₁⟩ := m₁
      obtain ⟨t₂, v₂, d₂, n₂⟩ := m₂
      cases t₁; cases t₂; cases v₁; cases v₂; cases n₁; cases n₂; cases d₁; cases d₂
      simp_all
  · exact .inr hcol

end ArbitraryExecutor.Spec
