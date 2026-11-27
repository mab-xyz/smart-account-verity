import ArbitraryExecutor.Spec

/-!
# Properties of `ArbitraryExecutor`, proved on the executable semantics

Every theorem quantifies over the call context `ctx`, whose adversary answers every external
call: the ecrecover precompile and the target call. So the signature check is proved for every
behaviour of `ecrecover` (an oracle), and the call for every behaviour of the target.

- **P1** the owner is the deployer and never changes (`constructor_sets_owner`,
  `doIt_keeps_owner`, `views_keep_state`).
- **P2** `doIt` succeeds only if the oracle recovers the owner from exactly the EIP-712 digest of
  `(target, value, data, nonce)` on this chain at this address, with a 65-byte low-`s`
  signature (`doIt_requires_owner_signature`).
- **P3** on success the nonce was the message's and is incremented before the target call; no
  message with that nonce, the same one included, can then execute again
  (`doIt_increments_nonce_before_call`, `doIt_increments_nonce`, `doIt_consumes_nonce`,
  `doIt_no_replay`).
- **P4** only `doIt` writes the nonce (`views_keep_state`, `receive_keeps_state`, P3);
  `eip712Domain()` returns the ERC-5267 domain of this contract (`eip712Domain_value`).

`Liveness.lean` proves the other direction: when `doIt` succeeds, and how it reverts.

Two hypotheses recur. `hmem`: the free-memory pointer plus the message data stays below 2^256
(on the EVM, memory that large cannot be paid for). `NonInterfering ctx.adversary`: the world
does not write this contract's storage directly, which holds on the EVM, where only the
contract's own code writes its storage. A reentrant `doIt` runs this same code, so it too
only increments the nonce; the boundary theorem (`doIt_increments_nonce_before_call`) holds
for every adversary.
-/

namespace ArbitraryExecutor.Proofs

open Verity Contracts Contracts.ProofKit ArbitraryExecutor


/-- Five `mstore`s at `b, b+32, …, b+128`, then `keccak256(b, 160)`, hash `abi.encode` of the words. -/
theorem hash5 {b w0 w1 w2 w3 w4 : Uint256} {s0 s1 s2 s3 s4 s5 : ContractState} {u0 u1 u2 u3 u4 : Unit}
    (h0 : Contracts.mstore b w0 s0 = .success u0 s1)
    (h1 : Contracts.mstore (EVM.Uint256.add b 32) w1 s1 = .success u1 s2)
    (h2 : Contracts.mstore (EVM.Uint256.add b 64) w2 s2 = .success u2 s3)
    (h3 : Contracts.mstore (EVM.Uint256.add b 96) w3 s3 = .success u3 s4)
    (h4 : Contracts.mstore (EVM.Uint256.add b 128) w4 s4 = .success u4 s5) :
    Compiler.Keccak.MemorySlice.keccak (fun a => (s5.memory a).val) b.val 160 =
      keccakBytes (Spec.encode [w0.val, w1.val, w2.val, w3.val, w4.val]) := by
  exact keccak_after_mstores b [w0, w1, w2, w3, w4]
    (fun i => [s0, s1, s2, s3, s4, s5].getD i s0)
    (fun i => [b, EVM.Uint256.add b 32, EVM.Uint256.add b 64, EVM.Uint256.add b 96,
      EVM.Uint256.add b 128].getD i 0)
    (by
      intro i hi; simp only [List.length_cons, List.length_nil] at hi
      interval_cases i
      · exact (Nat.mod_eq_of_lt b.isLt).symm
      all_goals exact add_val b _ (by norm_num))
    (by intro i hi; simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> assumption)
    (by norm_num)

theorem shl240_val (x : Uint256) : (EVM.Uint256.shl 240 x).val = x.val % 2 ^ 16 * 2 ^ 240 :=
  shl_val 240 (by norm_num) x

theorem shr16_val (x : Uint256) : (EVM.Uint256.shr 16 x).val = x.val / 2 ^ 16 := shr_val 16 x

theorem shr248_val (x : Uint256) : (EVM.Uint256.shr 248 x).val = x.val / 2 ^ 248 := shr_val 248 x

theorem pack_val (a b : Uint256) :
    (bitOr (EVM.Uint256.shl 240 a) (EVM.Uint256.shr 16 b)).val =
      a.val % 2 ^ 16 * 2 ^ 240 + b.val / 2 ^ 16 := by
  have hb : (EVM.Uint256.shr 16 b).val < 2 ^ 240 := by
    rw [shr16_val]; have : b.val < 2 ^ 256 := b.isLt; omega
  rw [bitOr_val_of_lt _ _ 240 (a.val % 2 ^ 16) (shl240_val a) hb, shl240_val, shr16_val]

/-- The three `mstore`s and the `keccak256(b, 66)` of `doIt`'s last hashing step compute
`keccak256("\x19\x01" ‖ ds ‖ sh)`. -/
theorem hash_digest {b ds sh : Uint256} {s0 s1 s2 s3 : ContractState} {u0 u1 u2 : Unit}
    (h0 : Contracts.mstore b (bitOr (EVM.Uint256.shl 240 6401) (EVM.Uint256.shr 16 ds)) s0 = .success u0 s1)
    (h1 : Contracts.mstore (EVM.Uint256.add b 32)
      (bitOr (EVM.Uint256.shl 240 ds) (EVM.Uint256.shr 16 sh)) s1 = .success u1 s2)
    (h2 : Contracts.mstore (EVM.Uint256.add b 64) (EVM.Uint256.shl 240 sh) s2 = .success u2 s3) :
    Compiler.Keccak.MemorySlice.keccak (fun a => (s3.memory a).val) b.val 66 =
      keccakBytes ([0x19, 0x01] ++ toBE 32 ds.val ++ toBE 32 sh.val) := by
  apply keccak_eq_keccakBytes
  rw [mstore_ok h2, mstore_ok h1, mstore_ok h0]
  have hb := b.isLt
  simp only [Verity.Core.UINT256_MODULUS] at hb
  have e1 := add_val b 32 (by norm_num)
  have e2 := add_val b 64 (by norm_num)
  simp only [show (32 : Uint256) = Verity.Core.Uint256.ofNat 32 from rfl,
    show (64 : Uint256) = Verity.Core.Uint256.ofNat 64 from rfl, e1, e2]
  rw [bytesBE_of_words _ _ _ [(bitOr (EVM.Uint256.shl 240 6401) (EVM.Uint256.shr 16 ds)).val,
    (bitOr (EVM.Uint256.shl 240 ds) (EVM.Uint256.shr 16 sh)).val, (EVM.Uint256.shl 240 sh).val] rfl]
  · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, ← List.append_assoc]
    rw [pack_val, pack_val, shl240_val,
      show (6401 : Uint256).val % 2 ^ 16 * 2 ^ 240 = 0x1901 * 2 ^ 240 from rfl,
      eip712_pack _ _ ds.isLt sh.isLt]
    rfl
  · intro i hi
    simp at hi
    interval_cases i <;> simp <;> simp only [Compiler.Constants.evmModulus] <;>
      (try split_ifs) <;> (try intro) <;> omega

/-- After `copyBytes sig b` with a 65-byte `sig`, the words at `b`, `b + 32` are `r`, `s`, and the
top byte of the word at `b + 64` is `v`. -/
theorem sig_words {sig : ByteArray} {b : Uint256} {s0 s1 : ContractState} {u : Unit}
    (h0 : Contracts.copyBytes sig b s0 = .success u s1) (hlen : sig.size = 65)
    (hb : b.val + 128 < 2 ^ 256) :
    (s1.memory b.val).val = Spec.sigR sig ∧
      (s1.memory (EVM.Uint256.add b 32).val).val = Spec.sigS sig ∧
      (EVM.Uint256.shr 248 (s1.memory (EVM.Uint256.add b 64).val)).val = Spec.sigV sig := by
  rw [copyBytes_ok h0]
  have e1 := add_val b 32 (by norm_num)
  have e2 := add_val b 64 (by norm_num)
  simp only [show (32 : Uint256) = Verity.Core.Uint256.ofNat 32 from rfl,
    show (64 : Uint256) = Verity.Core.Uint256.ofNat 64 from rfl, e1, e2,
    Nat.mod_eq_of_lt (show b.val + 32 < 2 ^ 256 by omega),
    Nat.mod_eq_of_lt (show b.val + 64 < 2 ^ 256 by omega)]
  refine ⟨?_, ?_, ?_⟩
  · simp only [copyMem, hlen, Spec.sigR, Verity.Core.Uint256.val_ofNat]
    rw [if_neg (by omega), if_pos ⟨le_refl _, by omega, by simp⟩, Nat.sub_self]
    exact Nat.mod_eq_of_lt (byteArrayWordBE_lt _ _)
  · simp only [copyMem, hlen, Spec.sigS, Verity.Core.Uint256.val_ofNat]
    rw [if_neg (by omega), if_pos ⟨by omega, by omega, by omega⟩,
      show b.val + 32 - b.val = 32 by omega]
    exact Nat.mod_eq_of_lt (byteArrayWordBE_lt _ _)
  · rw [shr248_val]
    simp only [copyMem, hlen, Spec.sigV, Verity.Core.Uint256.val_ofNat]
    rw [if_pos ⟨by decide, by norm_num⟩, show 65 / 32 * 32 = 64 from rfl,
      show 8 * (32 - 65 % 32) = 248 from rfl]
    have hW := byteArrayWordBE_lt sig 64
    have hlow := Nat.mod_lt (s0.memory (b.val + 64)).val (show 2 ^ 248 > 0 by norm_num)
    have hV : byteArrayWordBE sig 64 / 2 ^ 248 * 2 ^ 248 + (s0.memory (b.val + 64)).val % 2 ^ 248
        < Verity.Core.Uint256.modulus := by
      have := Nat.div_mul_le_self (byteArrayWordBE sig 64) (2 ^ 248)
      have : byteArrayWordBE sig 64 / 2 ^ 248 < 2 ^ 8 := by
        rw [Nat.div_lt_iff_lt_mul (by norm_num)]; norm_num at hW ⊢; exact hW
      show _ < 2 ^ 256
      norm_num at *; omega
    rw [Nat.mod_eq_of_lt hV, digit_of_truncated _ _ _ _ hlow (le_refl _)]
    have := digit_byteArrayWordBE sig 64 0 (by norm_num)
    simp only [Nat.sub_zero, Nat.add_zero] at this
    rw [← this]
    have hq : byteArrayWordBE sig 64 / 2 ^ 248 < 256 := by
      rw [Nat.div_lt_iff_lt_mul (by norm_num)]; norm_num at hW ⊢; exact hW
    rw [show (256 : Nat) ^ 31 = 2 ^ 248 by norm_num, Nat.mod_eq_of_lt hq]
    simp only [UInt8.toNat_ofNat', Nat.mod_eq_of_lt hq]

/-- What a successful `doIt` implies, read off one execution. -/
theorem doIt_success (ctx : ExecutableCallContext) (m : ArbitraryExecutor.ExecuteMessage) (sig : ByteArray)
    (s s' : ContractState) (h : ArbitraryExecutor.doIt ctx m sig s = .success () s')
    (hmem : (s.memory 64).val + m.data.size + 128 < 2 ^ 256) (hsig : sig.size < 2 ^ 256) :
    m.nonce = s.storage Spec.nonceSlot ∧ sig.size = 65 ∧ Spec.sigS sig ≤ ArbitraryExecutor.halfOrder.val ∧
    (∃ mid ws, KeepsStorage s mid ∧
      ctx.adversary.result (Spec.ecrecoverSite
        (Verity.Core.Uint256.ofNat (Spec.digest s.chainId.val s.thisAddress m))
        (Verity.Core.Uint256.ofNat (Spec.sigV sig)) (Verity.Core.Uint256.ofNat (Spec.sigR sig))
        (Verity.Core.Uint256.ofNat (Spec.sigS sig))) mid = .success ws ∧
      ws.length = 1 ∧ Verity.Core.Uint256.ofNat (ws.headD 0) ≠ 0 ∧
      Verity.Core.Uint256.ofNat (ws.headD 0) = addressToWord (s.storageAddr Spec.ownerSlot)) ∧
    (∃ sCall : ContractState,
      sCall.storage Spec.nonceSlot = EVM.Uint256.add (s.storage Spec.nonceSlot) 1 ∧
      (∀ k, k ≠ .slot Spec.nonceSlot → sCall.storageWords k = s.storageWords k) ∧
      sCall.chainId = s.chainId ∧ sCall.thisAddress = s.thisAddress ∧
      (Compiler.Keccak.MemorySlice.bytesBE (fun a => (sCall.memory a).val) (s.memory 64).val
        m.data.size).data.toList = m.data.data.toList ∧
      Contracts.ecmDoWords Compiler.Modules.Calls.callWithValueModule ctx.adversary
        [addressToWord m.target, m.value, s.memory 64, Contracts.bytesLength m.data] 0 sCall =
        .success () s') := by
  unfold ArbitraryExecutor.doIt at h
  obtain ⟨n, s1, h1, h⟩ := bind_success h
  obtain ⟨hn, h⟩ := require_step h
  obtain ⟨base, s2, h2, h⟩ := bind_success h
  obtain ⟨_, s3, h3, h⟩ := bind_success h
  obtain ⟨dh, s4, h4, h⟩ := bind_success h
  obtain ⟨_, s5, h5, h⟩ := bind_success h
  obtain ⟨_, s6, h6, h⟩ := bind_success h
  obtain ⟨_, s7, h7, h⟩ := bind_success h
  obtain ⟨_, s8, h8, h⟩ := bind_success h
  obtain ⟨_, s9, h9, h⟩ := bind_success h
  obtain ⟨sh, s10, h10, h⟩ := bind_success h
  obtain ⟨cid, s11, h11, h⟩ := bind_success h
  obtain ⟨self, s12, h12, h⟩ := bind_success h
  obtain ⟨_, s13, h13, h⟩ := bind_success h
  obtain ⟨_, s14, h14, h⟩ := bind_success h
  obtain ⟨_, s15, h15, h⟩ := bind_success h
  obtain ⟨_, s16, h16, h⟩ := bind_success h
  obtain ⟨_, s17, h17, h⟩ := bind_success h
  obtain ⟨ds, s18, h18, h⟩ := bind_success h
  obtain ⟨_, s19, h19, h⟩ := bind_success h
  obtain ⟨_, s20, h20, h⟩ := bind_success h
  obtain ⟨_, s21, h21, h⟩ := bind_success h
  obtain ⟨dg, s22, h22, h⟩ := bind_success h
  obtain ⟨hlen, h⟩ := require_step h
  obtain ⟨_, s23, h23, h⟩ := bind_success h
  obtain ⟨r, s24, h24, h⟩ := bind_success h
  obtain ⟨sS, s25, h25, h⟩ := bind_success h
  obtain ⟨vW, s26, h26, h⟩ := bind_success h
  obtain ⟨hlow, h⟩ := require_step h
  obtain ⟨signer, s27, h27, h⟩ := bind_success h
  obtain ⟨o, s28, h28, h⟩ := bind_success h
  obtain ⟨hz, h⟩ := require_step h
  obtain ⟨ho, h⟩ := require_step h
  obtain ⟨_, s29, h29, h⟩ := bind_success h
  obtain ⟨_, s30, h30, hcall⟩ := bind_success h
  -- read-only steps: the state is unchanged, the value is known
  rw [getStorage_eq] at h1; injection h1 with e1 hs1; subst hs1 e1
  rw [mloadLive_eq] at h2; injection h2 with e2 hs2; subst hs2 e2
  rw [keccak256Live_eq] at h4; injection h4 with e4 hs4; subst hs4
  rw [keccak256Live_eq] at h10; injection h10 with e10 hs10; subst hs10
  rw [chainid_eq] at h11; injection h11 with e11 hs11; subst hs11 e11
  rw [contractAddress_eq] at h12; injection h12 with e12 hs12; subst hs12 e12
  rw [keccak256Live_eq] at h18; injection h18 with e18 hs18; subst hs18
  rw [keccak256Live_eq] at h22; injection h22 with e22 hs22; subst hs22
  rw [mloadLive_eq] at h24; injection h24 with e24 hs24; subst hs24 e24
  rw [mloadLive_eq] at h25; injection h25 with e25 hs25; subst hs25 e25
  rw [mloadLive_eq] at h26; injection h26 with e26 hs26; subst hs26 e26
  rw [getStorageAddr_eq] at h28; injection h28 with e28 hs28; subst hs28 e28
  -- frames: memory writes keep storage, chain id and address
  have f9 : KeepsStorage s s9 := ((((((keepsStorage_of_copyBytes h3).trans (keepsStorage_of_mstore h5)).trans (keepsStorage_of_mstore h6)).trans
    (keepsStorage_of_mstore h7)).trans (keepsStorage_of_mstore h8)).trans (keepsStorage_of_mstore h9))
  have f17 : KeepsStorage s s17 := (((((f9.trans (keepsStorage_of_mstore h13)).trans (keepsStorage_of_mstore h14)).trans
    (keepsStorage_of_mstore h15)).trans (keepsStorage_of_mstore h16)).trans (keepsStorage_of_mstore h17))
  have f23 : KeepsStorage s s23 := (((f17.trans (keepsStorage_of_mstore h19)).trans (keepsStorage_of_mstore h20)).trans
    (keepsStorage_of_mstore h21)).trans (keepsStorage_of_copyBytes h23)
  -- the hashes are the specification's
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
  -- the signature
  have hsize : sig.size = 65 := by
    have h65 : Contracts.bytesLength sig = 65 := by simpa using hlen
    have := congrArg Verity.Core.Uint256.val h65
    rw [bytesLength_val sig hsig] at this; exact this
  obtain ⟨hr, hsv, hv⟩ := sig_words h23 hsize (by omega)
  -- the oracle's answer
  obtain ⟨mid, ws, fmid, hres, hl1, hw, -⟩ := ecmCallTypedWords_success h27
  have f27 := ecmCallTypedWords_keepsStorage_of_staticcall rfl h27
  have hl1 : ws.length = 1 := hl1
  replace hw : signer = Verity.Core.Uint256.ofNat (ws.headD 0) := by
    rw [hw]; match ws, hl1 with | [_], _ => rfl
  have hdg' : dg = Verity.Core.Uint256.ofNat (Spec.digest s.chainId.val s.thisAddress m) := by
    rw [← hdg, ofNat_val]
  have hv' : EVM.Uint256.shr 248 (s23.memory (EVM.Uint256.add (s.memory (Verity.Core.Uint256.val 64)) 64).val) =
      Verity.Core.Uint256.ofNat (Spec.sigV sig) := by rw [← hv, ofNat_val]
  have hr' : s23.memory (s.memory (Verity.Core.Uint256.val 64)).val = Verity.Core.Uint256.ofNat (Spec.sigR sig) := by
    rw [← hr, ofNat_val]
  have hs' : s23.memory (EVM.Uint256.add (s.memory (Verity.Core.Uint256.val 64)) 32).val =
      Verity.Core.Uint256.ofNat (Spec.sigS sig) := by rw [← hsv, ofNat_val]
  rw [hdg', hv', hr', hs'] at hres
  have fo : KeepsStorage s s27 := f23.trans f27
  have howner : s27.storageAddr ArbitraryExecutor.ownerAddr.slot = s.storageAddr Spec.ownerSlot := by
    unfold ContractState.storageAddr; rw [fo.storageWords]; rfl
  refine ⟨by have := beq_iff_eq.mp hn; exact this, hsize, ?_, ⟨mid, ws, f23.trans fmid, hres, hl1, ?_, ?_⟩, ?_⟩
  · rw [← hsv]; simpa using hlow
  · rw [← hw]; simpa using hz
  · rw [← hw, ← howner]; simpa using ho
  · -- effects before the interaction
    have h29' : s29 = s27.writeSlot ArbitraryExecutor.nonce.slot
        (EVM.Uint256.add (s.storage ArbitraryExecutor.nonce.slot) 1) := by
      injection h29 with _ h29; exact h29.symm
    have h30' := copyBytes_ok h30
    refine ⟨s30, ?_, ?_, ?_, ?_, ?_, hcall⟩
    · rw [h30', h29']; simp [ContractState.storage, ContractState.writeSlot]; rfl
    · intro k hk
      rw [h30', h29']
      simp only [ContractState.writeSlot]
      rw [if_neg (by intro e; exact hk (by have := beq_iff_eq.mp e; exact this)), fo.storageWords]
    · rw [h30', h29']; exact fo.chainId
    · rw [h30', h29']; exact fo.thisAddress
    · rw [h30']; exact bytesBE_copyMem _ _ _ (by omega)

/-! ## P1–P4 -/

/-- P1: the constructor records the deployer as owner. -/
theorem constructor_sets_owner (s : ContractState) :
    ∃ s', ArbitraryExecutor.constructor s = .success () s' ∧ s'.storageAddr Spec.ownerSlot = s.sender := by
  refine ⟨_, rfl, ?_⟩
  show wordToAddress (if (StorageKey.addr 2 == StorageKey.addr 2) = true then
    writeAddressWord (s.storageWords (.addr 2)) s.sender else s.storageWords (.addr 2)) = s.sender
  simp

/-- P1, P4: `owner()`, `getNonce()` and `eip712Domain()` return their values and change nothing. -/
theorem views_keep_state (s : ContractState) :
    ArbitraryExecutor.owner s = .success (s.storageAddr Spec.ownerSlot) s ∧
    ArbitraryExecutor.getNonce s = .success (s.storage Spec.nonceSlot) s ∧
    ∃ v, ArbitraryExecutor.eip712Domain s = .success v s ∧ v.2.2.2.1 = s.chainId ∧
      v.2.2.2.2.1 = addressToWord s.thisAddress :=
  ⟨rfl, rfl, _, rfl, rfl, rfl⟩

/-- P4: `receive()` accepts ETH and changes nothing. -/
theorem receive_keeps_state (s : ContractState) :
    ArbitraryExecutor.__verity_receive s = .success () s := rfl

/-- `eip712Domain()` returns ERC-5267's encoding of this contract's domain, as OpenZeppelin
`EIP712` does: fields `0x0f` (name, version, chainId, verifyingContract), the head offsets of
name, version and extensions, this chain id, this address, salt 0, then name = the 17 bytes
"ArbitraryExecutor", version = the 1 byte "1", and no extensions. -/
theorem eip712Domain_value (s : ContractState) :
    ArbitraryExecutor.eip712Domain s = .success
      (EVM.Uint256.shl 248 0x0f, 224, 288, s.chainId, addressToWord s.thisAddress, 0, 352,
        17, 0x4172626974726172794578656375746f72000000000000000000000000000000,
        1, 0x3100000000000000000000000000000000000000000000000000000000000000, 0) s := rfl

/-- P2: a successful `doIt` had the current nonce, a 65-byte signature with low `s`, and the
ecrecover oracle, asked about `(digest, v, r, s)` of exactly this message on this chain at this
address, answered the owner (a non-zero address). -/
theorem doIt_requires_owner_signature (ctx : ExecutableCallContext) (m : ExecuteMessage)
    (sig : ByteArray) (s s' : ContractState) (h : ArbitraryExecutor.doIt ctx m sig s = .success () s')
    (hmem : (s.memory 64).val + m.data.size + 128 < 2 ^ 256) (hsig : sig.size < 2 ^ 256) :
    m.nonce = s.storage Spec.nonceSlot ∧ sig.size = 65 ∧ Spec.sigS sig ≤ ArbitraryExecutor.halfOrder.val ∧
    ∃ mid ws, KeepsStorage s mid ∧
      ctx.adversary.result (Spec.ecrecoverSite
        (Verity.Core.Uint256.ofNat (Spec.digest s.chainId.val s.thisAddress m))
        (Verity.Core.Uint256.ofNat (Spec.sigV sig)) (Verity.Core.Uint256.ofNat (Spec.sigR sig))
        (Verity.Core.Uint256.ofNat (Spec.sigS sig))) mid = .success ws ∧
      ws.length = 1 ∧ Verity.Core.Uint256.ofNat (ws.headD 0) ≠ 0 ∧
      Verity.Core.Uint256.ofNat (ws.headD 0) = addressToWord (s.storageAddr Spec.ownerSlot) := by
  obtain ⟨h1, h2, h3, h4, -⟩ := doIt_success ctx m sig s s' h hmem hsig
  exact ⟨h1, h2, h3, h4⟩

/-- P3, at the call boundary, for every adversary: the target call starts from a state whose
nonce is one more than before, whose other storage (the owner included) is unchanged, and whose
memory holds exactly `m.data` as calldata; the call sends `m.value` to `m.target`. -/
theorem doIt_increments_nonce_before_call (ctx : ExecutableCallContext) (m : ExecuteMessage)
    (sig : ByteArray) (s s' : ContractState) (h : ArbitraryExecutor.doIt ctx m sig s = .success () s')
    (hmem : (s.memory 64).val + m.data.size + 128 < 2 ^ 256) (hsig : sig.size < 2 ^ 256) :
    ∃ sCall : ContractState,
      sCall.storage Spec.nonceSlot = EVM.Uint256.add (s.storage Spec.nonceSlot) 1 ∧
      (∀ k, k ≠ .slot Spec.nonceSlot → sCall.storageWords k = s.storageWords k) ∧
      (Compiler.Keccak.MemorySlice.bytesBE (fun a => (sCall.memory a).val) (s.memory 64).val
        m.data.size).data.toList = m.data.data.toList ∧
      Contracts.ecmDoWords Compiler.Modules.Calls.callWithValueModule ctx.adversary
        [addressToWord m.target, m.value, s.memory 64, Contracts.bytesLength m.data] 0 sCall =
        .success () s' := by
  obtain ⟨-, -, -, -, sCall, h1, h2, -, -, h5, h6⟩ := doIt_success ctx m sig s s' h hmem hsig
  exact ⟨sCall, h1, h2, h5, h6⟩

/-- P3 end to end, when the world does not write this contract's storage: the nonce went up by
one and nothing else in storage changed. -/
theorem doIt_increments_nonce (ctx : ExecutableCallContext) (m : ExecuteMessage)
    (sig : ByteArray) (s s' : ContractState) (h : ArbitraryExecutor.doIt ctx m sig s = .success () s')
    (hmem : (s.memory 64).val + m.data.size + 128 < 2 ^ 256) (hsig : sig.size < 2 ^ 256)
    (hadv : NonInterfering ctx.adversary) :
    s'.storage Spec.nonceSlot = EVM.Uint256.add (s.storage Spec.nonceSlot) 1 ∧
      ∀ k, k ≠ .slot Spec.nonceSlot → s'.storageWords k = s.storageWords k := by
  obtain ⟨sCall, h1, h2, -, h4⟩ := doIt_increments_nonce_before_call ctx m sig s s' h hmem hsig
  have f := ecmCallTypedWords_keepsStorage hadv h4
  refine ⟨?_, fun k hk => ?_⟩
  · show s'.storageWords _ = _; rw [f.storageWords]; exact h1
  · rw [f.storageWords]; exact h2 k hk

/-- P1 for `doIt`: the owner does not change. -/
theorem doIt_keeps_owner (ctx : ExecutableCallContext) (m : ExecuteMessage)
    (sig : ByteArray) (s s' : ContractState) (h : ArbitraryExecutor.doIt ctx m sig s = .success () s')
    (hmem : (s.memory 64).val + m.data.size + 128 < 2 ^ 256) (hsig : sig.size < 2 ^ 256)
    (hadv : NonInterfering ctx.adversary) :
    s'.storageAddr Spec.ownerSlot = s.storageAddr Spec.ownerSlot := by
  obtain ⟨-, h2⟩ := doIt_increments_nonce ctx m sig s s' h hmem hsig hadv
  unfold ContractState.storageAddr
  rw [h2 _ (by simp)]

/-- P3: once a message with nonce `n` has executed, no message with nonce `n` can execute on the
resulting state, whatever its target, value, data or signature: the stored nonce is now
`n + 1 ≠ n` in 256-bit arithmetic. -/
theorem doIt_consumes_nonce (ctx ctx' : ExecutableCallContext) (m m' : ExecuteMessage)
    (sig sig' : ByteArray) (s s' : ContractState) (h : ArbitraryExecutor.doIt ctx m sig s = .success () s')
    (hmem : (s.memory 64).val + m.data.size + 128 < 2 ^ 256) (hsig : sig.size < 2 ^ 256)
    (hadv : NonInterfering ctx.adversary) (hm' : m'.nonce = m.nonce)
    (hmem' : (s'.memory 64).val + m'.data.size + 128 < 2 ^ 256) (hsig' : sig'.size < 2 ^ 256) :
    ∀ s'', ArbitraryExecutor.doIt ctx' m' sig' s' ≠ .success () s'' := by
  intro s'' h'
  have hn := (doIt_success ctx m sig s s' h hmem hsig).1
  have hn' := (doIt_success ctx' m' sig' s' s'' h' hmem' hsig').1
  have hinc := (doIt_increments_nonce ctx m sig s s' h hmem hsig hadv).1
  rw [hinc, ← hn, hm'] at hn'
  have hv := congrArg Verity.Core.Uint256.val hn'
  rw [show (1 : Verity.Core.Uint256) = Verity.Core.Uint256.ofNat 1 from rfl,
    add_val m.nonce 1 (by norm_num)] at hv
  have hlt : m.nonce.val < 2 ^ 256 := m.nonce.isLt
  omega

/-- P3: a signed message that executed cannot execute again on the resulting state. -/
theorem doIt_no_replay (ctx ctx' : ExecutableCallContext) (m : ExecuteMessage)
    (sig : ByteArray) (s s' : ContractState) (h : ArbitraryExecutor.doIt ctx m sig s = .success () s')
    (hmem : (s.memory 64).val + m.data.size + 128 < 2 ^ 256) (hsig : sig.size < 2 ^ 256)
    (hadv : NonInterfering ctx.adversary) (hmem' : (s'.memory 64).val + m.data.size + 128 < 2 ^ 256) :
    ∀ s'', ArbitraryExecutor.doIt ctx' m sig s' ≠ .success () s'' :=
  doIt_consumes_nonce ctx ctx' m m sig sig s s' h hmem hsig hadv rfl hmem' hsig

end ArbitraryExecutor.Proofs
