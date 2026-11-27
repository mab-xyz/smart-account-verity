import ArbitraryExecutor.Proofs

/-!
# When `doIt` succeeds and how it reverts

`Proofs.lean` proves what a *successful* `doIt` implies. A contract that always reverts would
satisfy those theorems too. This file proves the converse direction:

- `doIt_revert_cases`: every way `doIt` can revert. A wrong nonce gives "Bad Nonce". A bad
  signature gives "Invalid signature": a wrong length, a high `s`, or an oracle answer that is
  zero or not the owner. Otherwise the ecrecover call or the target call reverted.
- `doIt_succeeds`: with the current nonce, a 65-byte low-`s` signature, an oracle that answers
  the owner, and a target call that succeeds, `doIt` succeeds.
- `doIt_bad_nonce`, `doIt_rejects_signature`: the revert, and its message, in each rejection case.
- `doIt_fails_if_target_fails`: if the target call cannot succeed, neither can `doIt`.
- `doIt_bubbles_target_revert`: if the target reverts, `doIt` reverts with the target's
  revert bytes, unchanged; `doIt_can_bubble` instantiates it.
- `doIt_can_succeed`: the hypotheses of `doIt_succeeds` hold together for a concrete world,
  message (sending 1 wei), signature and state, so none of these theorems is vacuous.

The ecrecover precompile is a pure function of its input, so the hypotheses about the oracle
say what it answers from every state.
-/

namespace ArbitraryExecutor.Proofs

open Verity Contracts Contracts.ProofKit ArbitraryExecutor

/-! ## Stepping through a revert -/

theorem bind_revert {α β : Type} {x : Contract α} {f : α → Contract β} {s s' : ContractState}
    {p : Verity.Core.RevertPayload} (h : (x >>= f) s = .revert p s') :
    (∃ s1, x s = .revert p s1) ∨ ∃ a s1, x s = .success a s1 ∧ f a s1 = .revert p s' := by
  change Verity.bind x f s = _ at h
  unfold Verity.bind at h
  cases hx : x s with
  | success a s1 => rw [hx] at h; exact .inr ⟨a, s1, rfl, h⟩
  | «revert» q s1 =>
    rw [hx] at h
    injection h with hq _
    subst hq
    exact .inl ⟨s1, rfl⟩

/-- A step that always succeeds passes a revert on to its continuation. -/
theorem step_total {α β : Type} {x : Contract α} {f : α → Contract β} {s s' : ContractState}
    {p : Verity.Core.RevertPayload} (h : (x >>= f) s = .revert p s')
    (hx : ∃ a s1, x s = .success a s1) :
    ∃ a s1, x s = .success a s1 ∧ f a s1 = .revert p s' := by
  obtain ⟨a, s1, hx⟩ := hx
  exact ⟨a, s1, hx, by rwa [bind_step hx] at h⟩

theorem require_revert {β : Type} {c : Bool} {msg : String} {f : Unit → Contract β}
    {s s' : ContractState} {p : Verity.Core.RevertPayload}
    (h : (Verity.require c msg >>= f) s = .revert p s') :
    (c = false ∧ p = .errorString msg) ∨ (c = true ∧ f () s = .revert p s') := by
  change Verity.bind (Verity.require c msg) f s = _ at h
  unfold Verity.bind Verity.require at h
  cases c
  · simp only [Bool.false_eq_true, if_false] at h
    injection h with hp _
    exact .inl ⟨rfl, hp.symm⟩
  · exact .inr ⟨rfl, h⟩

/-- The ecrecover call succeeds with `w` when the oracle answers `[w]` from every state. -/
theorem ecrecover_call_ok {adv : Compiler.CompilationModel.DenoteExternalCalls.AdversaryModel}
    {args : List Uint256} {w : Nat}
    (hres : ∀ st, adv.result (ecmSite (Compiler.Modules.Precompiles.ecrecoverModule "__verity_ecm_result")
      args) st = .success [w]) (st : ContractState) :
    ∃ st', Contracts.ecmCallWords (Compiler.Modules.Precompiles.ecrecoverModule "__verity_ecm_result")
      adv args 0 st = .success (Verity.Core.Uint256.ofNat w) st' := by
  have hv : Contracts.ecmValueWord (Compiler.Modules.Precompiles.ecrecoverModule "__verity_ecm_result")
      args = 0 := rfl
  unfold Contracts.ecmCallWords Contracts.ecmCallTypedWords
  dsimp only
  split
  · rename_i hdeb
    exfalso
    unfold Compiler.CompilationModel.DenoteFunctionCalls.debitEcmSelfBalance at hdeb
    rw [hv] at hdeb
    split_ifs at hdeb with h0
    exact h0 (Nat.zero_le _)
  · rename_i paid _
    have hr := hres paid
    unfold ecmSite ecmKind at hr
    unfold Contracts.commonExternalCall
    rw [Compiler.CompilationModel.DenoteExternalCalls.externalCall_run]
    simp only [hr]
    exact ⟨_, rfl⟩

/-! ## The steps before the target call keep this contract's balance -/

theorem selfBalance_of_mstore {o v : Uint256} {s t : ContractState} {u : Unit}
    (h : Contracts.mstore o v s = .success u t) : t.selfBalance = s.selfBalance := by
  unfold Contracts.mstore at h; injection h with _ e; subst e; rfl
theorem selfBalance_of_copyBytes {d : ByteArray} {o : Uint256} {s t : ContractState} {u : Unit}
    (h : Contracts.copyBytes d o s = .success u t) : t.selfBalance = s.selfBalance := by
  rw [copyBytes_run] at h; injection h with _ e; subst e; rfl
theorem selfBalance_of_ecrecover {adv : Compiler.CompilationModel.DenoteExternalCalls.AdversaryModel}
    {args : List Uint256} {s t : ContractState} {x : Uint256}
    (h : Contracts.ecmCallWords (Compiler.Modules.Precompiles.ecrecoverModule "__verity_ecm_result")
      adv args 0 s = .success x t) : t.selfBalance = s.selfBalance := by
  have hv : Contracts.ecmValueWord (Compiler.Modules.Precompiles.ecrecoverModule "__verity_ecm_result")
      args = 0 := rfl
  unfold Contracts.ecmCallWords Contracts.ecmCallTypedWords at h
  dsimp only at h
  split at h
  · cases h
  · rename_i paid hpaid
    unfold Compiler.CompilationModel.DenoteFunctionCalls.debitEcmSelfBalance at hpaid
    rw [hv] at hpaid
    unfold Contracts.commonExternalCall at h
    rw [Compiler.CompilationModel.DenoteExternalCalls.externalCall_run] at h
    split at h
    · split at h
      · injection h with _ e; subst e
        injection ‹ContractResult.success _ _ = ContractResult.success _ _› with _ hpost
        subst hpost
        have hk : (if ((Compiler.Modules.Precompiles.ecrecoverModule "__verity_ecm_result").summaryMutability ==
            Compiler.ECM.StatefulExternal.Mutability.staticcall) = true then
            Compiler.CompilationModel.DenoteExternalCalls.CallKind.staticcall
            else Compiler.CompilationModel.DenoteExternalCalls.CallKind.call) = .staticcall := rfl
        simp only [hk, Compiler.CompilationModel.DenoteExternalCalls.denoteCallJournaled,
          Compiler.CompilationModel.DenoteExternalCalls.denoteCall]
        show paid.selfBalance = s.selfBalance
        split_ifs at hpaid
        · injection hpaid with e; subst e; rfl
        · injection hpaid with e; subst e
          exact Verity.Core.Uint256.sub_zero _
      · cases h
    all_goals cases h
theorem selfBalance_of_setStorage {sl : StorageSlot Uint256} {v : Uint256} {s t : ContractState} {u : Unit}
    (h : Verity.setStorage sl v s = .success u t) : t.selfBalance = s.selfBalance := by
  unfold Verity.setStorage at h; injection h with _ e; subst e; rfl

/-! ## Every way `doIt` reverts -/

/-- The oracle answered `owner` (non-zero) for `(digest, v, r, s)` from a state that keeps `s`'s
storage. -/
def OracleAnswersOwner (ctx : ExecutableCallContext) (m : ExecuteMessage) (sig : ByteArray)
    (s : ContractState) : Prop :=
  ∃ mid ws, KeepsStorage s mid ∧
    ctx.adversary.result (Spec.ecrecoverSite
      (Verity.Core.Uint256.ofNat (Spec.digest s.chainId.val s.thisAddress m))
      (Verity.Core.Uint256.ofNat (Spec.sigV sig)) (Verity.Core.Uint256.ofNat (Spec.sigR sig))
      (Verity.Core.Uint256.ofNat (Spec.sigS sig))) mid = .success ws ∧
    ws.length = 1 ∧ Verity.Core.Uint256.ofNat (ws.headD 0) ≠ 0 ∧
    Verity.Core.Uint256.ofNat (ws.headD 0) = addressToWord (s.storageAddr Spec.ownerSlot)

theorem doIt_revert_cases (ctx : ExecutableCallContext) (m : ExecuteMessage) (sig : ByteArray)
    (s s' : ContractState) (p : Verity.Core.RevertPayload)
    (h : ArbitraryExecutor.doIt ctx m sig s = .revert p s')
    (hmem : (s.memory 64).val + m.data.size + 128 < 2 ^ 256) (hsig : sig.size < 2 ^ 256) :
    -- the nonce
    (m.nonce ≠ s.storage Spec.nonceSlot ∧ p = .errorString "Bad Nonce") ∨
    -- the signature
    (m.nonce = s.storage Spec.nonceSlot ∧ p = .errorString "Invalid signature" ∧
      (sig.size ≠ 65 ∨ ¬ Spec.sigS sig ≤ ArbitraryExecutor.halfOrder.val ∨
        ∃ mid ws, KeepsStorage s mid ∧
          ctx.adversary.result (Spec.ecrecoverSite
            (Verity.Core.Uint256.ofNat (Spec.digest s.chainId.val s.thisAddress m))
            (Verity.Core.Uint256.ofNat (Spec.sigV sig)) (Verity.Core.Uint256.ofNat (Spec.sigR sig))
            (Verity.Core.Uint256.ofNat (Spec.sigS sig))) mid = .success ws ∧
          ws.length = 1 ∧ (Verity.Core.Uint256.ofNat (ws.headD 0) = 0 ∨
            Verity.Core.Uint256.ofNat (ws.headD 0) ≠ addressToWord (s.storageAddr Spec.ownerSlot)))) ∨
    -- the ecrecover call itself
    (m.nonce = s.storage Spec.nonceSlot ∧ sig.size = 65 ∧
      Spec.sigS sig ≤ ArbitraryExecutor.halfOrder.val ∧
      ∃ mid q, KeepsStorage s mid ∧
        Contracts.ecmCallWords (Compiler.Modules.Precompiles.ecrecoverModule "__verity_ecm_result")
          ctx.adversary [Verity.Core.Uint256.ofNat (Spec.digest s.chainId.val s.thisAddress m),
            Verity.Core.Uint256.ofNat (Spec.sigV sig), Verity.Core.Uint256.ofNat (Spec.sigR sig),
            Verity.Core.Uint256.ofNat (Spec.sigS sig)] 0 mid = .revert p q) ∨
    -- the target call
    (m.nonce = s.storage Spec.nonceSlot ∧ sig.size = 65 ∧
      Spec.sigS sig ≤ ArbitraryExecutor.halfOrder.val ∧ OracleAnswersOwner ctx m sig s ∧
      ∃ sCall, sCall.selfBalance = s.selfBalance ∧
        Contracts.ecmDoWords Compiler.Modules.Calls.callWithValueModule ctx.adversary
          [addressToWord m.target, m.value, s.memory 64, Contracts.bytesLength m.data] 0 sCall =
          .revert p s') := by
  unfold ArbitraryExecutor.doIt at h
  obtain ⟨n, s1, h1, h⟩ := step_total h ⟨_, _, rfl⟩
  rw [getStorage_eq] at h1; injection h1 with e1 hs1; subst hs1 e1
  rcases require_revert h with ⟨hn, hp⟩ | ⟨hn, h⟩
  · exact .inl ⟨fun e => by simp [e] at hn; exact hn rfl, hp⟩
  have hnn : m.nonce = s.storage Spec.nonceSlot := beq_iff_eq.mp hn
  obtain ⟨base, s2, h2, h⟩ := step_total h ⟨_, _, rfl⟩
  obtain ⟨_, s3, h3, h⟩ := step_total h ⟨_, _, rfl⟩
  obtain ⟨dh, s4, h4, h⟩ := step_total h ⟨_, _, rfl⟩
  obtain ⟨_, s5, h5, h⟩ := step_total h ⟨_, _, rfl⟩
  obtain ⟨_, s6, h6, h⟩ := step_total h ⟨_, _, rfl⟩
  obtain ⟨_, s7, h7, h⟩ := step_total h ⟨_, _, rfl⟩
  obtain ⟨_, s8, h8, h⟩ := step_total h ⟨_, _, rfl⟩
  obtain ⟨_, s9, h9, h⟩ := step_total h ⟨_, _, rfl⟩
  obtain ⟨sh, s10, h10, h⟩ := step_total h ⟨_, _, rfl⟩
  obtain ⟨cid, s11, h11, h⟩ := step_total h ⟨_, _, rfl⟩
  obtain ⟨self, s12, h12, h⟩ := step_total h ⟨_, _, rfl⟩
  obtain ⟨_, s13, h13, h⟩ := step_total h ⟨_, _, rfl⟩
  obtain ⟨_, s14, h14, h⟩ := step_total h ⟨_, _, rfl⟩
  obtain ⟨_, s15, h15, h⟩ := step_total h ⟨_, _, rfl⟩
  obtain ⟨_, s16, h16, h⟩ := step_total h ⟨_, _, rfl⟩
  obtain ⟨_, s17, h17, h⟩ := step_total h ⟨_, _, rfl⟩
  obtain ⟨ds, s18, h18, h⟩ := step_total h ⟨_, _, rfl⟩
  obtain ⟨_, s19, h19, h⟩ := step_total h ⟨_, _, rfl⟩
  obtain ⟨_, s20, h20, h⟩ := step_total h ⟨_, _, rfl⟩
  obtain ⟨_, s21, h21, h⟩ := step_total h ⟨_, _, rfl⟩
  obtain ⟨dg, s22, h22, h⟩ := step_total h ⟨_, _, rfl⟩
  rw [mloadLive_eq] at h2; injection h2 with e2 hs2; subst hs2 e2
  rw [keccak256Live_eq] at h4; injection h4 with e4 hs4; subst hs4
  rw [keccak256Live_eq] at h10; injection h10 with e10 hs10; subst hs10
  rw [chainid_eq] at h11; injection h11 with e11 hs11; subst hs11 e11
  rw [contractAddress_eq] at h12; injection h12 with e12 hs12; subst hs12 e12
  rw [keccak256Live_eq] at h18; injection h18 with e18 hs18; subst hs18
  rw [keccak256Live_eq] at h22; injection h22 with e22 hs22; subst hs22
  have f9 : KeepsStorage s s9 := ((((((keepsStorage_of_copyBytes h3).trans (keepsStorage_of_mstore h5)).trans (keepsStorage_of_mstore h6)).trans
    (keepsStorage_of_mstore h7)).trans (keepsStorage_of_mstore h8)).trans (keepsStorage_of_mstore h9))
  have f17 : KeepsStorage s s17 := (((((f9.trans (keepsStorage_of_mstore h13)).trans (keepsStorage_of_mstore h14)).trans
    (keepsStorage_of_mstore h15)).trans (keepsStorage_of_mstore h16)).trans (keepsStorage_of_mstore h17))
  have f21 : KeepsStorage s s21 := ((f17.trans (keepsStorage_of_mstore h19)).trans (keepsStorage_of_mstore h20)).trans
    (keepsStorage_of_mstore h21)
  have hmem' : (s.memory (Verity.Core.Uint256.val 64)).val + m.data.size + 128 < 2 ^ 256 := hmem
  rw [show Verity.Core.Uint256.val 160 = 160 from rfl] at e10 e18
  rw [show Verity.Core.Uint256.val 66 = 66 from rfl] at e22
  have hdh : dh.val = keccakBytes m.data.data.toList := by
    rw [← e4, keccak_after_copyBytes h3 (by omega), val_ofNat_keccakBytes]
  have hsh : sh.val = Spec.structHash m := by
    rw [← e10, hash5 h5 h6 h7 h8 h9, val_ofNat_keccakBytes, hdh]; rfl
  have hds : ds.val = Spec.domainSeparator s.chainId.val s.thisAddress := by
    rw [← e18, hash5 h13 h14 h15 h16 h17, val_ofNat_keccakBytes, f9.chainId, f9.thisAddress]; rfl
  have hdg : dg.val = Spec.digest s.chainId.val s.thisAddress m := by
    rw [← e22, hash_digest h19 h20 h21, val_ofNat_keccakBytes, hds, hsh]; rfl
  have hdg' : dg = Verity.Core.Uint256.ofNat (Spec.digest s.chainId.val s.thisAddress m) := by
    rw [← hdg, ofNat_val]
  -- the length check
  rcases require_revert h with ⟨hl, hp⟩ | ⟨hlen, h⟩
  · refine .inr (.inl ⟨hnn, hp, .inl fun e => ?_⟩)
    simp [Contracts.bytesLength, e] at hl
    exact hl rfl
  have hsize : sig.size = 65 := by
    have h65 : Contracts.bytesLength sig = 65 := by simpa using hlen
    have := congrArg Verity.Core.Uint256.val h65
    rw [bytesLength_val sig hsig] at this; exact this
  obtain ⟨_, s23, h23, h⟩ := step_total h ⟨_, _, rfl⟩
  obtain ⟨r, s24, h24, h⟩ := step_total h ⟨_, _, rfl⟩
  obtain ⟨sS, s25, h25, h⟩ := step_total h ⟨_, _, rfl⟩
  obtain ⟨vW, s26, h26, h⟩ := step_total h ⟨_, _, rfl⟩
  rw [mloadLive_eq] at h24; injection h24 with e24 hs24; subst hs24 e24
  rw [mloadLive_eq] at h25; injection h25 with e25 hs25; subst hs25 e25
  rw [mloadLive_eq] at h26; injection h26 with e26 hs26; subst hs26 e26
  have f23 : KeepsStorage s s23 := f21.trans (keepsStorage_of_copyBytes h23)
  obtain ⟨hr, hsv, hv⟩ := sig_words h23 hsize (by omega)
  have hv' : EVM.Uint256.shr 248 (s23.memory (EVM.Uint256.add (s.memory (Verity.Core.Uint256.val 64)) 64).val) =
      Verity.Core.Uint256.ofNat (Spec.sigV sig) := by rw [← hv, ofNat_val]
  have hr' : s23.memory (s.memory (Verity.Core.Uint256.val 64)).val = Verity.Core.Uint256.ofNat (Spec.sigR sig) := by
    rw [← hr, ofNat_val]
  have hs' : s23.memory (EVM.Uint256.add (s.memory (Verity.Core.Uint256.val 64)) 32).val =
      Verity.Core.Uint256.ofNat (Spec.sigS sig) := by rw [← hsv, ofNat_val]
  -- the low-`s` check
  rcases require_revert h with ⟨hl, hp⟩ | ⟨hlow, h⟩
  · refine .inr (.inl ⟨hnn, hp, .inr (.inl fun hle => ?_)⟩)
    rw [← hsv] at hle
    simp at hl
    exact absurd hle (not_le.mpr hl)
  have hlowS : Spec.sigS sig ≤ ArbitraryExecutor.halfOrder.val := by rw [← hsv]; simpa using hlow
  -- the ecrecover call
  rcases bind_revert h with ⟨q, h27⟩ | ⟨signer, s27, h27, h⟩
  · refine .inr (.inr (.inl ⟨hnn, hsize, hlowS, s23, q, f23, ?_⟩))
    have h27' : Contracts.ecmCallWords (Compiler.Modules.Precompiles.ecrecoverModule "__verity_ecm_result")
        ctx.adversary [dg, EVM.Uint256.shr 248 (s23.memory (EVM.Uint256.add (s.memory (Verity.Core.Uint256.val 64)) 64).val),
          s23.memory (s.memory (Verity.Core.Uint256.val 64)).val,
          s23.memory (EVM.Uint256.add (s.memory (Verity.Core.Uint256.val 64)) 32).val] 0 s23 = .revert p q := h27
    rwa [hdg', hv', hr', hs'] at h27'
  obtain ⟨mid, ws, fmid, hres, hl1, hw, -⟩ := ecmCallTypedWords_success h27
  have f27 := ecmCallTypedWords_keepsStorage_of_staticcall rfl h27
  have hl1 : ws.length = 1 := hl1
  replace hw : signer = Verity.Core.Uint256.ofNat (ws.headD 0) := by
    rw [hw]; match ws, hl1 with | [_], _ => rfl
  rw [hdg', hv', hr', hs'] at hres
  have fo : KeepsStorage s s27 := f23.trans f27
  obtain ⟨o, s28, h28, h⟩ := step_total h ⟨_, _, rfl⟩
  rw [getStorageAddr_eq] at h28; injection h28 with e28 hs28; subst hs28 e28
  have howner : s27.storageAddr ArbitraryExecutor.ownerAddr.slot = s.storageAddr Spec.ownerSlot := by
    unfold ContractState.storageAddr; rw [fo.storageWords]; rfl
  -- the signer checks
  rcases require_revert h with ⟨hz, hp⟩ | ⟨hz, h⟩
  · refine .inr (.inl ⟨hnn, hp, .inr (.inr ⟨mid, ws, f23.trans fmid, hres, hl1, .inl ?_⟩)⟩)
    rw [← hw]; simpa using hz
  rcases require_revert h with ⟨ho, hp⟩ | ⟨ho, h⟩
  · refine .inr (.inl ⟨hnn, hp, .inr (.inr ⟨mid, ws, f23.trans fmid, hres, hl1, .inr ?_⟩)⟩)
    rw [← hw, ← howner]; simpa using ho
  have hor : OracleAnswersOwner ctx m sig s :=
    ⟨mid, ws, f23.trans fmid, hres, hl1, by rw [← hw]; simpa using hz,
      by rw [← hw, ← howner]; simpa using ho⟩
  -- the effects, then the target call
  obtain ⟨_, s29, h29, h⟩ := step_total h ⟨_, _, rfl⟩
  obtain ⟨_, s30, h30, h⟩ := step_total h ⟨_, _, rfl⟩
  have hbal : s30.selfBalance = s.selfBalance := by
    rw [selfBalance_of_copyBytes h30, selfBalance_of_setStorage h29, selfBalance_of_ecrecover h27,
      selfBalance_of_copyBytes h23, selfBalance_of_mstore h21, selfBalance_of_mstore h20,
      selfBalance_of_mstore h19, selfBalance_of_mstore h17, selfBalance_of_mstore h16,
      selfBalance_of_mstore h15, selfBalance_of_mstore h14, selfBalance_of_mstore h13,
      selfBalance_of_mstore h9, selfBalance_of_mstore h8, selfBalance_of_mstore h7,
      selfBalance_of_mstore h6, selfBalance_of_mstore h5, selfBalance_of_copyBytes h3]
  exact .inr (.inr (.inr ⟨hnn, hsize, hlowS, hor, s30, hbal, h⟩))

/-! ## Consequences -/

/-- A wrong nonce reverts with "Bad Nonce", before anything else happens. -/
theorem doIt_bad_nonce (ctx : ExecutableCallContext) (m : ExecuteMessage) (sig : ByteArray)
    (s : ContractState) (hn : m.nonce ≠ s.storage Spec.nonceSlot) :
    ArbitraryExecutor.doIt ctx m sig s = .revert (.errorString "Bad Nonce") s := by
  unfold ArbitraryExecutor.doIt
  rw [bind_step (getStorage_eq _ _)]
  show Verity.bind (Verity.require _ _) _ s = _
  have : (m.nonce == s.storage ArbitraryExecutor.nonce.slot) = false := beq_eq_false_iff_ne.mpr hn
  simp only [Verity.bind, Verity.require, this, Bool.false_eq_true, if_false]

/-- A result is a success or a revert. -/
theorem success_or_revert {α : Type} (r : ContractResult α) :
    (∃ a s, r = .success a s) ∨ ∃ p s, r = .revert p s := by
  cases r with
  | success a s => exact .inl ⟨a, s, rfl⟩
  | «revert» p s => exact .inr ⟨p, s, rfl⟩

/-- Liveness: with the current nonce, a 65-byte low-`s` signature, an oracle that recovers the
(non-zero) owner from the digest of this message, and a target call that succeeds from a state
with this contract's balance (the ETH it sends must be there), `doIt` succeeds. -/
theorem doIt_succeeds (ctx : ExecutableCallContext) (m : ExecuteMessage) (sig : ByteArray)
    (s : ContractState)
    (hmem : (s.memory 64).val + m.data.size + 128 < 2 ^ 256) (hsig : sig.size < 2 ^ 256)
    (hn : m.nonce = s.storage Spec.nonceSlot) (hlen : sig.size = 65)
    (hlow : Spec.sigS sig ≤ ArbitraryExecutor.halfOrder.val)
    (hnz : addressToWord (s.storageAddr Spec.ownerSlot) ≠ 0)
    (horacle : ∀ st, ctx.adversary.result (Spec.ecrecoverSite
      (Verity.Core.Uint256.ofNat (Spec.digest s.chainId.val s.thisAddress m))
      (Verity.Core.Uint256.ofNat (Spec.sigV sig)) (Verity.Core.Uint256.ofNat (Spec.sigR sig))
      (Verity.Core.Uint256.ofNat (Spec.sigS sig))) st =
        .success [(addressToWord (s.storageAddr Spec.ownerSlot)).val])
    (hcall : ∀ st, st.selfBalance = s.selfBalance → ∃ st', Contracts.ecmDoWords Compiler.Modules.Calls.callWithValueModule
      ctx.adversary [addressToWord m.target, m.value, s.memory 64, Contracts.bytesLength m.data] 0 st =
        .success () st') :
    ∃ s', ArbitraryExecutor.doIt ctx m sig s = .success () s' := by
  rcases success_or_revert (ArbitraryExecutor.doIt ctx m sig s) with ⟨u, s', h⟩ | ⟨p, s', h⟩
  · exact ⟨s', h⟩
  exfalso
  rcases doIt_revert_cases ctx m sig s s' p h hmem hsig with
    ⟨hn', -⟩ | ⟨-, -, hbad⟩ | ⟨-, -, -, mid, q, -, hq⟩ | ⟨-, -, -, -, sCall, hb, hq⟩
  · exact hn' hn
  · rcases hbad with hb | hb | ⟨mid, ws, -, hres, -, hw⟩
    · exact hb hlen
    · exact hb hlow
    · rw [horacle mid] at hres
      injection hres with hws
      subst hws
      simp only [List.headD_cons, ofNat_val] at hw
      exact hw.elim hnz (· rfl)
  · obtain ⟨st', hst⟩ := ecrecover_call_ok horacle mid
    cases hst.symm.trans hq
  · obtain ⟨st', hst⟩ := hcall sCall hb
    cases hst.symm.trans hq

/-- With the current nonce, a signature of the wrong length, with a high `s`, or for which the
oracle answers zero or another address than the owner, makes `doIt` revert with
"Invalid signature". -/
theorem doIt_rejects_signature (ctx : ExecutableCallContext) (m : ExecuteMessage) (sig : ByteArray)
    (s : ContractState)
    (hmem : (s.memory 64).val + m.data.size + 128 < 2 ^ 256) (hsig : sig.size < 2 ^ 256)
    (hn : m.nonce = s.storage Spec.nonceSlot)
    (hbad : sig.size ≠ 65 ∨ ¬ Spec.sigS sig ≤ ArbitraryExecutor.halfOrder.val ∨
      ∃ w, (∀ st, ctx.adversary.result (Spec.ecrecoverSite
        (Verity.Core.Uint256.ofNat (Spec.digest s.chainId.val s.thisAddress m))
        (Verity.Core.Uint256.ofNat (Spec.sigV sig)) (Verity.Core.Uint256.ofNat (Spec.sigR sig))
        (Verity.Core.Uint256.ofNat (Spec.sigS sig))) st = .success [w]) ∧
        (Verity.Core.Uint256.ofNat w = 0 ∨
          Verity.Core.Uint256.ofNat w ≠ addressToWord (s.storageAddr Spec.ownerSlot))) :
    ∃ s', ArbitraryExecutor.doIt ctx m sig s = .revert (.errorString "Invalid signature") s' := by
  -- the oracle cannot answer the owner
  have hnot : sig.size = 65 → Spec.sigS sig ≤ ArbitraryExecutor.halfOrder.val →
      ¬ OracleAnswersOwner ctx m sig s := by
    rintro hl hlo ⟨mid, ws, -, hres, -, hz, ho⟩
    rcases hbad with hb | hb | ⟨w, hw, hb⟩
    · exact hb hl
    · exact hb hlo
    · rw [hw mid] at hres
      injection hres with hws
      subst hws
      exact hb.elim hz (· ho)
  rcases success_or_revert (ArbitraryExecutor.doIt ctx m sig s) with ⟨u, s', h⟩ | ⟨p, s', h⟩
  · exfalso
    obtain ⟨-, hl, hlo, hor⟩ := doIt_requires_owner_signature ctx m sig s s' h hmem hsig
    exact hnot hl hlo hor
  rcases doIt_revert_cases ctx m sig s s' p h hmem hsig with
    ⟨hn', -⟩ | ⟨-, hp, -⟩ | ⟨-, hl, hlo, mid, q, -, hq⟩ | ⟨-, hl, hlo, hor, -⟩
  · exact absurd hn hn'
  · exact ⟨s', hp ▸ h⟩
  · exfalso
    rcases hbad with hb | hb | ⟨w, hw, -⟩
    · exact hb hl
    · exact hb hlo
    · obtain ⟨st', hst⟩ := ecrecover_call_ok hw mid
      cases hst.symm.trans hq
  · exact absurd hor (hnot hl hlo)

/-- If the target call cannot succeed, `doIt` cannot succeed: a failed call reverts the whole
execution, nonce increment included. `doIt_bubbles_target_revert` gives the payload. -/
theorem doIt_fails_if_target_fails (ctx : ExecutableCallContext) (m : ExecuteMessage)
    (sig : ByteArray) (s : ContractState)
    (hmem : (s.memory 64).val + m.data.size + 128 < 2 ^ 256) (hsig : sig.size < 2 ^ 256)
    (hfail : ∀ st st', Contracts.ecmDoWords Compiler.Modules.Calls.callWithValueModule ctx.adversary
      [addressToWord m.target, m.value, s.memory 64, Contracts.bytesLength m.data] 0 st ≠ .success () st') :
    ∀ s', ArbitraryExecutor.doIt ctx m sig s ≠ .success () s' := by
  intro s' h
  obtain ⟨sCall, -, -, -, hcall⟩ := doIt_increments_nonce_before_call ctx m sig s s' h hmem hsig
  exact hfail sCall s' hcall

/-! ## The hypotheses of `doIt_succeeds` can all hold

So `doIt_succeeds` is not vacuous, and neither are the "on success" theorems of `Proofs.lean`:
here is a world, a message sending 1 wei, a signature and a state for which `doIt` succeeds. -/

/-- An honest world: the one-word call (the ecrecover precompile) recovers `owner`; every other
call succeeds with no return data and changes nothing. -/
def honestAdversary (owner : Nat) : Compiler.CompilationModel.DenoteExternalCalls.AdversaryModel where
  stateTransition := fun _ st => st
  result := fun site _ => if site.returnArity = 1 then .success [owner] else .success []
  gasUsed := fun _ _ => 0

/-- The owner is `0xA11CE`; the contract holds 1 wei; the nonce is 0. -/
def witnessState : ContractState :=
  { Verity.defaultState with
    storageWords := fun k => if k = .addr 2 then addressToWord (Verity.Core.Address.ofNat 0xA11CE) else 0
    selfBalance := 1 }

def witnessMessage : ExecuteMessage :=
  ArbitraryExecutor.ExecuteMessage.mk (Verity.Core.Address.ofNat 0xB0B) 1 ByteArray.empty 0

/-- 65 zero bytes: `s = 0` is low. -/
def witnessSig : ByteArray := ⟨Array.replicate 65 0⟩

/-- `doIt` can succeed: a message sending 1 wei to `0xB0B` executes. -/
theorem doIt_can_succeed : ∃ ctx m sig s s',
    ArbitraryExecutor.doIt ctx m sig s = .success () s' := by
  let owner := (addressToWord (witnessState.storageAddr Spec.ownerSlot)).val
  obtain ⟨s', h⟩ := doIt_succeeds (ExecutableCallContext.ofAdversary (honestAdversary owner))
    witnessMessage witnessSig witnessState (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl (by decide +kernel) (by decide +kernel)
    (fun st => by simp only [ExecutableCallContext.ofAdversary, honestAdversary]; exact if_pos rfl)
    (fun st hst => by
      have hv : Contracts.ecmValueWord Compiler.Modules.Calls.callWithValueModule
          [addressToWord witnessMessage.target, witnessMessage.value, witnessState.memory 64,
            Contracts.bytesLength witnessMessage.data] = 1 := rfl
      have hb : 1 ≤ st.selfBalance.val := by rw [hst]; decide
      unfold Contracts.ecmDoWords Contracts.ecmCallTypedWords
        Compiler.CompilationModel.DenoteFunctionCalls.debitEcmSelfBalance
      dsimp only
      rw [hv, if_pos hb]
      split_ifs <;> exact ⟨_, rfl⟩)
  exact ⟨_, _, _, _, s', h⟩
/-! ## A reverting target: its bytes reach the caller -/

/-- The target call, when its callee reverts with words `data` (and, if the adversary gives
them, exact bytes `rb`) from every state, and this contract can fund it, reverts with the
callee's bytes. -/
theorem target_call_reverts {adv : Compiler.CompilationModel.DenoteExternalCalls.AdversaryModel}
    {args : List Uint256} {data : List Nat} {rb : Option (List UInt8)} {st : ContractState}
    (hbal : Contracts.ecmValueWord Compiler.Modules.Calls.callWithValueModule args ≤ st.selfBalance.val)
    (hres : ∀ w, adv.result (ecmSite Compiler.Modules.Calls.callWithValueModule args) w = .revert data)
    (hrb : ∀ w, adv.revertBytes (ecmSite Compiler.Modules.Calls.callWithValueModule args) w = rb) :
    Contracts.ecmDoWords Compiler.Modules.Calls.callWithValueModule adv args 0 st =
      .revert (.raw (rb.getD (Compiler.CompilationModel.Denote.returndataRevertBytes data))) st := by
  unfold Contracts.ecmDoWords Contracts.ecmCallTypedWords
  dsimp only
  split
  · rename_i hdeb
    exfalso
    unfold Compiler.CompilationModel.DenoteFunctionCalls.debitEcmSelfBalance at hdeb
    rw [if_pos hbal] at hdeb
    split_ifs at hdeb
  · rename_i paid _
    have hr := hres paid
    have hb := hrb paid
    unfold ecmSite ecmKind at hr hb
    unfold Contracts.commonExternalCall
    rw [Compiler.CompilationModel.DenoteExternalCalls.externalCall_run]
    simp only [hr]
    simp only [Contracts.ecmFailedPayload, Contracts.failedCallPayload,
      Compiler.CompilationModel.DenoteExternalCalls.AdversaryModel.rawReturndataAfter, hr, hb]
    rfl

/-- A target call whose callee always reverts never succeeds: funded, it re-raises the
callee's bytes; unfunded, the EVM call fails. -/
theorem target_call_never_succeeds {adv : Compiler.CompilationModel.DenoteExternalCalls.AdversaryModel}
    {args : List Uint256} {data : List Nat} {rb : Option (List UInt8)}
    (hres : ∀ w, adv.result (ecmSite Compiler.Modules.Calls.callWithValueModule args) w = .revert data)
    (hrb : ∀ w, adv.revertBytes (ecmSite Compiler.Modules.Calls.callWithValueModule args) w = rb)
    (st st' : ContractState) :
    Contracts.ecmDoWords Compiler.Modules.Calls.callWithValueModule adv args 0 st ≠ .success () st' := by
  intro h
  by_cases hbal : Contracts.ecmValueWord Compiler.Modules.Calls.callWithValueModule args ≤ st.selfBalance.val
  · rw [target_call_reverts hbal hres hrb] at h; cases h
  · unfold Contracts.ecmDoWords Contracts.ecmCallTypedWords at h
    dsimp only at h
    unfold Compiler.CompilationModel.DenoteFunctionCalls.debitEcmSelfBalance at h
    rw [if_neg hbal] at h
    cases h

/-- P5: if the target reverts, `doIt` reverts with the target's revert bytes, unchanged: the
adversary's exact bytes `rb` when it gives them, else the bytes of its returned words. The
other hypotheses are those of `doIt_succeeds`: everything else about the message is valid. -/
theorem doIt_bubbles_target_revert (ctx : ExecutableCallContext) (m : ExecuteMessage)
    (sig : ByteArray) (s : ContractState)
    (hmem : (s.memory 64).val + m.data.size + 128 < 2 ^ 256) (hsig : sig.size < 2 ^ 256)
    (hn : m.nonce = s.storage Spec.nonceSlot) (hlen : sig.size = 65)
    (hlow : Spec.sigS sig ≤ ArbitraryExecutor.halfOrder.val)
    (hnz : addressToWord (s.storageAddr Spec.ownerSlot) ≠ 0)
    (horacle : ∀ st, ctx.adversary.result (Spec.ecrecoverSite
      (Verity.Core.Uint256.ofNat (Spec.digest s.chainId.val s.thisAddress m))
      (Verity.Core.Uint256.ofNat (Spec.sigV sig)) (Verity.Core.Uint256.ofNat (Spec.sigR sig))
      (Verity.Core.Uint256.ofNat (Spec.sigS sig))) st =
        .success [(addressToWord (s.storageAddr Spec.ownerSlot)).val])
    (hbal : m.value.val ≤ s.selfBalance.val) (data : List Nat) (rb : Option (List UInt8))
    (hres : ∀ w, ctx.adversary.result (ecmSite Compiler.Modules.Calls.callWithValueModule
      [addressToWord m.target, m.value, s.memory 64, Contracts.bytesLength m.data]) w = .revert data)
    (hrb : ∀ w, ctx.adversary.revertBytes (ecmSite Compiler.Modules.Calls.callWithValueModule
      [addressToWord m.target, m.value, s.memory 64, Contracts.bytesLength m.data]) w = rb) :
    ∃ s', ArbitraryExecutor.doIt ctx m sig s =
      .revert (.raw (rb.getD (Compiler.CompilationModel.Denote.returndataRevertBytes data))) s' := by
  rcases success_or_revert (ArbitraryExecutor.doIt ctx m sig s) with ⟨u, s', h⟩ | ⟨p, s', h⟩
  · exact absurd h (doIt_fails_if_target_fails ctx m sig s hmem hsig
      (target_call_never_succeeds hres hrb) s')
  rcases doIt_revert_cases ctx m sig s s' p h hmem hsig with
    ⟨hn', -⟩ | ⟨-, -, hbad⟩ | ⟨-, -, -, mid, q, -, hq⟩ | ⟨-, -, -, -, sCall, hb, hq⟩
  · exact absurd hn hn'
  · exfalso
    rcases hbad with hb | hb | ⟨mid, ws, -, hres', -, hw⟩
    · exact hb hlen
    · exact hb hlow
    · rw [horacle mid] at hres'
      injection hres' with hws
      subst hws
      simp only [List.headD_cons, ofNat_val] at hw
      exact hw.elim hnz (· rfl)
  · exfalso
    obtain ⟨st', hst⟩ := ecrecover_call_ok horacle mid
    cases hst.symm.trans hq
  · have hfund : Contracts.ecmValueWord Compiler.Modules.Calls.callWithValueModule
        [addressToWord m.target, m.value, s.memory 64, Contracts.bytesLength m.data] ≤
        sCall.selfBalance.val := by rw [hb]; exact hbal
    rw [target_call_reverts hfund hres hrb] at hq
    injection hq with hp hs
    exact ⟨s', hp ▸ h⟩

/-- A world whose ecrecover recovers `owner` and whose other calls revert with the bytes
`[1, 2, 3]`. -/
def revertingTargetAdversary (owner : Nat) :
    Compiler.CompilationModel.DenoteExternalCalls.AdversaryModel where
  stateTransition := fun _ st => st
  result := fun site _ => if site.returnArity = 1 then .success [owner] else .revert [5]
  gasUsed := fun _ _ => 0
  revertBytes := fun site _ => if site.returnArity = 1 then none else some [1, 2, 3]

/-- The hypotheses of `doIt_bubbles_target_revert` hold together: a valid message whose
target reverts with `[1, 2, 3]` makes `doIt` revert with exactly `[1, 2, 3]`. -/
theorem doIt_can_bubble : ∃ ctx m sig s s',
    ArbitraryExecutor.doIt ctx m sig s = .revert (.raw [1, 2, 3]) s' := by
  let owner := (addressToWord (witnessState.storageAddr Spec.ownerSlot)).val
  obtain ⟨s', h⟩ := doIt_bubbles_target_revert
    (ExecutableCallContext.ofAdversary (revertingTargetAdversary owner))
    witnessMessage witnessSig witnessState (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl (by decide +kernel) (by decide +kernel)
    (fun st => by
      simp only [ExecutableCallContext.ofAdversary, revertingTargetAdversary]; exact if_pos rfl)
    (by decide +kernel) [5] (some [1, 2, 3])
    (fun w => by
      simp only [ExecutableCallContext.ofAdversary, revertingTargetAdversary]; exact if_neg (by decide))
    (fun w => by
      simp only [ExecutableCallContext.ofAdversary, revertingTargetAdversary]; exact if_neg (by decide))
  exact ⟨_, _, _, _, s', h⟩

end ArbitraryExecutor.Proofs
