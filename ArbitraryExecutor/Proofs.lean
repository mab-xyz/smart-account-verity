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
- **P3** on success the nonce was the message's and is incremented before the target call; the
  same signed message can then not execute again (`doIt_increments_nonce_before_call`,
  `doIt_increments_nonce`, `doIt_no_replay`).
- **P4** only `doIt` writes the nonce (`views_keep_state`, P3).

Two hypotheses recur. `hmem`: the free-memory pointer plus the message data stays below 2^256
(on the EVM, memory that large cannot be paid for). `NonInterfering ctx.adversary`: the world
does not write this contract's storage directly, which holds on the EVM, where only the
contract's own code writes its storage. A reentrant `doIt` runs this same code, so it too
only increments the nonce; the boundary theorem (`doIt_increments_nonce_before_call`) holds
for every adversary.
-/

namespace ArbitraryExecutor.Proofs

open Verity Contracts AEBytes ArbitraryExecutor


theorem bind_step {α β : Type} {x : Contract α} {f : α → Contract β} {s s1 : ContractState} {a : α}
    (hx : x s = .success a s1) : (x >>= f) s = f a s1 := by
  show Verity.bind x f s = _
  simp [Verity.bind, hx]

theorem require_step {β : Type} {c : Bool} {msg : String} {f : Unit → Contract β}
    {s s' : ContractState} {b : β}
    (h : (Verity.require c msg >>= f) s = .success b s') : c = true ∧ f () s = .success b s' := by
  change Verity.bind (Verity.require c msg) f s = _ at h
  unfold Verity.bind Verity.require at h
  cases c <;> simp_all

theorem getStorage_run' (sl : StorageSlot Uint256) (s : ContractState) :
    Verity.getStorage sl s = .success (s.storage sl.slot) s := rfl
theorem getStorageAddr_run' (sl : StorageSlot Address) (s : ContractState) :
    Verity.getStorageAddr sl s = .success (s.storageAddr sl.slot) s := rfl
theorem mloadLive_run (o : Uint256) (s : ContractState) :
    Contracts.mloadLive o s = .success (s.memory o.val) s := rfl
theorem keccak256Live_run (o z : Uint256) (s : ContractState) :
    Contracts.keccak256Live o z s = .success (Verity.Core.Uint256.ofNat
      (Compiler.Keccak.MemorySlice.keccak (fun a => (s.memory a).val) o.val z.val)) s := rfl
theorem chainid_run' (s : ContractState) : Verity.chainid s = .success s.chainId s := rfl
theorem contractAddress_run' (s : ContractState) :
    Verity.contractAddress s = .success s.thisAddress s := rfl

theorem bind_success {α β : Type} {x : Contract α} {f : α → Contract β} {s s' : ContractState}
    {b : β} (h : (x >>= f) s = .success b s') :
    ∃ a s1, x s = .success a s1 ∧ f a s1 = .success b s' := by
  change Verity.bind x f s = _ at h
  unfold Verity.bind at h
  cases hx : x s with
  | success a s1 => rw [hx] at h; exact ⟨a, s1, rfl, h⟩
  | «revert» _ _ => rw [hx] at h; simp at h


theorem memslice_keccak_eq (mem : Nat → Nat) (o z : Nat) (l : List UInt8)
    (h : (Compiler.Keccak.MemorySlice.bytesBE mem o z).data.toList = l) :
    Compiler.Keccak.MemorySlice.keccak mem o z = Spec.keccak l := by
  unfold Compiler.Keccak.MemorySlice.keccak Spec.keccak
  congr 3
  cases hb : Compiler.Keccak.MemorySlice.bytesBE mem o z with
  | mk d => rw [hb] at h; simp at h; subst h; simp

theorem mstore_ok {o v : Uint256} {s s1 : ContractState} {u : Unit}
    (h : Contracts.mstore o v s = .success u s1) :
    s1 = { s with memory := fun k => if k = o.val then v else s.memory k } := by
  rw [mstore_run] at h; injection h with _ h; exact h.symm

theorem add_val (b : Uint256) (c : Nat) (hc : c < 2 ^ 256) :
    (EVM.Uint256.add b (Verity.Core.Uint256.ofNat c)).val = (b.val + c) % 2 ^ 256 := by
  show (Verity.Core.Uint256.ofNat (b.val + (Verity.Core.Uint256.ofNat c).val)).val = _
  rw [Verity.Core.Uint256.val_ofNat, Verity.Core.Uint256.val_ofNat,
    Nat.mod_eq_of_lt (show c < Verity.Core.Uint256.modulus from hc)]
  rfl

/-- Five `mstore`s at `b, b+32, …, b+128`, then `keccak256(b, 160)`, hash `abi.encode` of the words. -/
theorem hash5 {b w0 w1 w2 w3 w4 : Uint256} {s0 s1 s2 s3 s4 s5 : ContractState} {u0 u1 u2 u3 u4 : Unit}
    (h0 : Contracts.mstore b w0 s0 = .success u0 s1)
    (h1 : Contracts.mstore (EVM.Uint256.add b 32) w1 s1 = .success u1 s2)
    (h2 : Contracts.mstore (EVM.Uint256.add b 64) w2 s2 = .success u2 s3)
    (h3 : Contracts.mstore (EVM.Uint256.add b 96) w3 s3 = .success u3 s4)
    (h4 : Contracts.mstore (EVM.Uint256.add b 128) w4 s4 = .success u4 s5) :
    Compiler.Keccak.MemorySlice.keccak (fun a => (s5.memory a).val) b.val 160 =
      Spec.keccak (Spec.encode [w0.val, w1.val, w2.val, w3.val, w4.val]) := by
  apply memslice_keccak_eq
  rw [mstore_ok h4, mstore_ok h3, mstore_ok h2, mstore_ok h1, mstore_ok h0]
  have hb := b.isLt
  simp only [Verity.Core.Uint256.modulus, Verity.Core.UINT256_MODULUS] at hb
  have e1 := add_val b 32 (by norm_num)
  have e2 := add_val b 64 (by norm_num)
  have e3 := add_val b 96 (by norm_num)
  have e4 := add_val b 128 (by norm_num)
  simp only [show (32 : Uint256) = Verity.Core.Uint256.ofNat 32 from rfl,
    show (64 : Uint256) = Verity.Core.Uint256.ofNat 64 from rfl,
    show (96 : Uint256) = Verity.Core.Uint256.ofNat 96 from rfl,
    show (128 : Uint256) = Verity.Core.Uint256.ofNat 128 from rfl, e1, e2, e3, e4]
  rw [bytesBE_five _ _ ![w0.val, w1.val, w2.val, w3.val, w4.val]]
  · simp [Spec.encode]
  · intro i
    fin_cases i <;> simp <;> simp only [Compiler.Constants.evmModulus] <;>
      (try split_ifs) <;> (try intro) <;> first | rfl | omega

theorem shl240_val (x : Uint256) : (EVM.Uint256.shl 240 x).val = x.val % 2 ^ 16 * 2 ^ 240 := by
  show (Verity.Core.Uint256.ofNat (x.val <<< (240 : Uint256).val)).val = _
  rw [Verity.Core.Uint256.val_ofNat, Nat.shiftLeft_eq]
  show x.val * 2 ^ 240 % 2 ^ 256 = _
  rw [show (2 : Nat) ^ 256 = 2 ^ 16 * 2 ^ 240 by norm_num, Nat.mul_mod_mul_right]

theorem shr16_val (x : Uint256) : (EVM.Uint256.shr 16 x).val = x.val / 2 ^ 16 := by
  show (Verity.Core.Uint256.ofNat (x.val >>> (16 : Uint256).val)).val = _
  rw [Verity.Core.Uint256.val_ofNat, Nat.shiftRight_eq_div_pow]
  apply Nat.mod_eq_of_lt
  have := x.isLt
  show x.val / 2 ^ 16 < 2 ^ 256
  have : x.val / 2 ^ 16 ≤ x.val := Nat.div_le_self _ _
  simp only [Verity.Core.Uint256.modulus, Verity.Core.UINT256_MODULUS] at *
  omega

theorem shr248_val (x : Uint256) : (EVM.Uint256.shr 248 x).val = x.val / 2 ^ 248 := by
  show (Verity.Core.Uint256.ofNat (x.val >>> (248 : Uint256).val)).val = _
  rw [Verity.Core.Uint256.val_ofNat, Nat.shiftRight_eq_div_pow]
  apply Nat.mod_eq_of_lt
  have := x.isLt
  show x.val / 2 ^ 248 < 2 ^ 256
  have : x.val / 2 ^ 248 ≤ x.val := Nat.div_le_self _ _
  simp only [Verity.Core.Uint256.modulus, Verity.Core.UINT256_MODULUS] at *
  omega

theorem pack_val (a b : Uint256) :
    (bitOr (EVM.Uint256.shl 240 a) (EVM.Uint256.shr 16 b)).val =
      a.val % 2 ^ 16 * 2 ^ 240 + b.val / 2 ^ 16 := by
  show (Verity.Core.Uint256.ofNat (Nat.lor (EVM.Uint256.shl 240 a).val (EVM.Uint256.shr 16 b).val)).val = _
  rw [shl240_val, shr16_val, Verity.Core.Uint256.val_ofNat]
  have hb : b.val / 2 ^ 16 < 2 ^ 240 := by
    have := b.isLt
    simp only [Verity.Core.Uint256.modulus, Verity.Core.UINT256_MODULUS] at this
    omega
  have hor : a.val % 2 ^ 16 * 2 ^ 240 ||| b.val / 2 ^ 16 = a.val % 2 ^ 16 * 2 ^ 240 + b.val / 2 ^ 16 := by
    rw [← Nat.shiftLeft_eq, Nat.shiftLeft_add_eq_or_of_lt hb]
  rw [show Nat.lor _ _ = _ ||| _ from rfl, hor]
  apply Nat.mod_eq_of_lt
  have := Nat.mod_lt a.val (show 2 ^ 16 > 0 by norm_num)
  show _ < 2 ^ 256
  omega

/-- The three `mstore`s and the `keccak256(b, 66)` of `doIt`'s last hashing step compute
`keccak256("\x19\x01" ‖ ds ‖ sh)`. -/
theorem hash_digest {b ds sh : Uint256} {s0 s1 s2 s3 : ContractState} {u0 u1 u2 : Unit}
    (h0 : Contracts.mstore b (bitOr (EVM.Uint256.shl 240 6401) (EVM.Uint256.shr 16 ds)) s0 = .success u0 s1)
    (h1 : Contracts.mstore (EVM.Uint256.add b 32)
      (bitOr (EVM.Uint256.shl 240 ds) (EVM.Uint256.shr 16 sh)) s1 = .success u1 s2)
    (h2 : Contracts.mstore (EVM.Uint256.add b 64) (EVM.Uint256.shl 240 sh) s2 = .success u2 s3) :
    Compiler.Keccak.MemorySlice.keccak (fun a => (s3.memory a).val) b.val 66 =
      Spec.keccak ([0x19, 0x01] ++ toBE 32 ds.val ++ toBE 32 sh.val) := by
  apply memslice_keccak_eq
  rw [mstore_ok h2, mstore_ok h1, mstore_ok h0]
  have hb := b.isLt
  simp only [Verity.Core.Uint256.modulus, Verity.Core.UINT256_MODULUS] at hb
  have e1 := add_val b 32 (by norm_num)
  have e2 := add_val b 64 (by norm_num)
  simp only [show (32 : Uint256) = Verity.Core.Uint256.ofNat 32 from rfl,
    show (64 : Uint256) = Verity.Core.Uint256.ofNat 64 from rfl, e1, e2]
  rw [bytesBE_three _ _ _ (by norm_num) (by norm_num)
    (bitOr (EVM.Uint256.shl 240 6401) (EVM.Uint256.shr 16 ds)).val
    (bitOr (EVM.Uint256.shl 240 ds) (EVM.Uint256.shr 16 sh)).val (EVM.Uint256.shl 240 sh).val]
  · rw [pack_val, pack_val, shl240_val,
      show (6401 : Uint256).val % 2 ^ 16 * 2 ^ 240 = 0x1901 * 2 ^ 240 from rfl,
      eip712_pack _ _ ds.isLt sh.isLt]
    rfl
  all_goals simp only [Compiler.Constants.evmModulus]
  all_goals (try split_ifs) <;> (try intro) <;> first | omega | rfl

theorem copyBytes_ok {data : ByteArray} {b : Uint256} {s s1 : ContractState} {u : Unit}
    (h : Contracts.copyBytes data b s = .success u s1) :
    s1 = { s with memory := copyMem data b.val s.memory } := by
  rw [copyBytes_run] at h; injection h with _ h; exact h.symm

theorem bytesLength_val (data : ByteArray) (h : data.size < 2 ^ 256) :
    (Contracts.bytesLength data).val = data.size := by
  show (Verity.Core.Uint256.ofNat data.size).val = _
  rw [Verity.Core.Uint256.val_ofNat]; exact Nat.mod_eq_of_lt h

/-- `copyBytes data b` then `keccak256(b, len)` is `keccak256(data)`. -/
theorem hash_data {data : ByteArray} {b : Uint256} {s0 s1 : ContractState} {u : Unit}
    (h0 : Contracts.copyBytes data b s0 = .success u s1) (hb : b.val + data.size + 32 < 2 ^ 256) :
    Compiler.Keccak.MemorySlice.keccak (fun a => (s1.memory a).val) b.val
        (Contracts.bytesLength data).val = Spec.keccak data.data.toList := by
  rw [bytesLength_val data (by omega)]
  apply memslice_keccak_eq
  rw [copyBytes_ok h0]
  exact bytesBE_copyMem data b.val s0.memory hb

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

/-- `t` has `s`'s storage, chain id and address (it may differ in memory, balance, journal). -/
def Frame (s t : ContractState) : Prop :=
  t.storageWords = s.storageWords ∧ t.chainId = s.chainId ∧ t.thisAddress = s.thisAddress

theorem Frame.refl (s : ContractState) : Frame s s := ⟨rfl, rfl, rfl⟩
theorem Frame.trans {a b c : ContractState} (h1 : Frame a b) (h2 : Frame b c) : Frame a c :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩

theorem ecrecover_ok {adv : Compiler.CompilationModel.DenoteExternalCalls.AdversaryModel}
    {a b c d w : Uint256} {s s' : ContractState}
    (h : Contracts.ecmCallWords (Compiler.Modules.Precompiles.ecrecoverModule "__verity_ecm_result") adv
      [ExternalArg.toWords a, ExternalArg.toWords b, ExternalArg.toWords c, ExternalArg.toWords d].flatten
      0 s = .success w s') :
    ∃ mid ws, Frame s mid ∧ adv.result (Spec.ecrecoverSite a b c d) mid = .success ws ∧
      ws.length = 1 ∧ w = Verity.Core.Uint256.ofNat (ws.headD 0) ∧ Frame s s' := by
  have hargs : [ExternalArg.toWords a, ExternalArg.toWords b, ExternalArg.toWords c,
      ExternalArg.toWords d].flatten = [a, b, c, d] := rfl
  rw [hargs] at h
  unfold Contracts.ecmCallWords Contracts.ecmCallTypedWords at h
  have hv : Contracts.ecmValueWord (Compiler.Modules.Precompiles.ecrecoverModule "__verity_ecm_result")
      [a, b, c, d] = 0 := rfl
  simp only [hv] at h
  split at h
  · simp at h
  · rename_i paid hpaid
    have hframe : Frame s paid := by
      unfold Compiler.CompilationModel.DenoteFunctionCalls.debitEcmSelfBalance at hpaid
      split_ifs at hpaid <;> (injection hpaid with hpaid; subst hpaid; exact ⟨rfl, rfl, rfl⟩)
    split at h
    · rename_i rd post hcall
      split at h
      · rename_i hlen
        injection h with hw hs'
        unfold Contracts.commonExternalCall at hcall
        change (Compiler.CompilationModel.DenoteExternalCalls.externalCall adv _).run paid = _ at hcall
        rw [Compiler.CompilationModel.DenoteExternalCalls.externalCall_run] at hcall
        injection hcall with hres hpost
        have hw' : w = Verity.Core.Uint256.ofNat (rd.headD 0) := by
          rw [← hw]
          match rd, hlen with
          | [_], _ => rfl
        refine ⟨paid, rd, hframe, hres, hlen, hw', ?_⟩
        subst hs' hpost
        exact Frame.trans hframe ⟨rfl, rfl, rfl⟩
      · simp at h
    · simp at h
    · simp at h
    · simp at h

theorem mstore_frame {o v : Uint256} {a b : ContractState} {u : Unit}
    (h : Contracts.mstore o v a = .success u b) : Frame a b := by
  rw [mstore_ok h]; exact ⟨rfl, rfl, rfl⟩

theorem copyBytes_frame {d : ByteArray} {o : Uint256} {a b : ContractState} {u : Unit}
    (h : Contracts.copyBytes d o a = .success u b) : Frame a b := by
  rw [copyBytes_ok h]; exact ⟨rfl, rfl, rfl⟩

theorem keccak_lt (l : List UInt8) : Spec.keccak l < 2 ^ 256 := Nat.mod_lt _ (by norm_num)

theorem val_ofNat_keccak (l : List UInt8) :
    (Verity.Core.Uint256.ofNat (Spec.keccak l)).val = Spec.keccak l :=
  Nat.mod_eq_of_lt (keccak_lt l)

theorem ofNat_val (x : Uint256) : Verity.Core.Uint256.ofNat x.val = x :=
  Verity.Core.Uint256.ext (Nat.mod_eq_of_lt x.isLt)

/-- What a successful `doIt` implies, read off one execution. -/
theorem doIt_success (ctx : ExecutableCallContext) (m : ArbitraryExecutor.ExecuteMessage) (sig : ByteArray)
    (s s' : ContractState) (h : ArbitraryExecutor.doIt ctx m sig s = .success () s')
    (hmem : (s.memory 64).val + m.data.size + 128 < 2 ^ 256) (hsig : sig.size < 2 ^ 256) :
    m.nonce = s.storage Spec.nonceSlot ∧ sig.size = 65 ∧ Spec.sigS sig ≤ ArbitraryExecutor.halfOrder.val ∧
    (∃ mid ws, Frame s mid ∧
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
  rw [getStorage_run'] at h1; injection h1 with e1 hs1; subst hs1 e1
  rw [mloadLive_run] at h2; injection h2 with e2 hs2; subst hs2 e2
  rw [keccak256Live_run] at h4; injection h4 with e4 hs4; subst hs4
  rw [keccak256Live_run] at h10; injection h10 with e10 hs10; subst hs10
  change Verity.chainid _ = _ at h11; rw [chainid_run'] at h11; injection h11 with e11 hs11; subst hs11 e11
  change Verity.contractAddress _ = _ at h12; rw [contractAddress_run'] at h12; injection h12 with e12 hs12; subst hs12 e12
  rw [keccak256Live_run] at h18; injection h18 with e18 hs18; subst hs18
  rw [keccak256Live_run] at h22; injection h22 with e22 hs22; subst hs22
  rw [mloadLive_run] at h24; injection h24 with e24 hs24; subst hs24 e24
  rw [mloadLive_run] at h25; injection h25 with e25 hs25; subst hs25 e25
  rw [mloadLive_run] at h26; injection h26 with e26 hs26; subst hs26 e26
  rw [getStorageAddr_run'] at h28; injection h28 with e28 hs28; subst hs28 e28
  -- frames: memory writes keep storage, chain id and address
  have f9 : Frame s s9 := ((((((copyBytes_frame h3).trans (mstore_frame h5)).trans (mstore_frame h6)).trans
    (mstore_frame h7)).trans (mstore_frame h8)).trans (mstore_frame h9))
  have f17 : Frame s s17 := (((((f9.trans (mstore_frame h13)).trans (mstore_frame h14)).trans
    (mstore_frame h15)).trans (mstore_frame h16)).trans (mstore_frame h17))
  have f23 : Frame s s23 := (((f17.trans (mstore_frame h19)).trans (mstore_frame h20)).trans
    (mstore_frame h21)).trans (copyBytes_frame h23)
  -- the hashes are the specification's
  have hmem' : (s.memory (Verity.Core.Uint256.val 64)).val + m.data.size + 128 < 2 ^ 256 := hmem
  rw [show Verity.Core.Uint256.val 160 = 160 from rfl] at e10 e18
  rw [show Verity.Core.Uint256.val 66 = 66 from rfl] at e22
  have hdh : dh.val = Spec.keccak m.data.data.toList := by
    rw [← e4, hash_data h3 (by omega), val_ofNat_keccak]
  have hsh : sh.val = Spec.structHash m := by
    rw [← e10, hash5 h5 h6 h7 h8 h9, val_ofNat_keccak, hdh]; rfl
  have hds : ds.val = Spec.domainSeparator s.chainId.val s.thisAddress := by
    rw [← e18, hash5 h13 h14 h15 h16 h17, val_ofNat_keccak, f9.2.1, f9.2.2]; rfl
  have hdg : dg.val = Spec.digest s.chainId.val s.thisAddress m := by
    rw [← e22, hash_digest h19 h20 h21, val_ofNat_keccak, hds, hsh]; rfl
  -- the signature
  have hsize : sig.size = 65 := by
    have h65 : Contracts.bytesLength sig = 65 := by simpa using hlen
    have := congrArg Verity.Core.Uint256.val h65
    rw [bytesLength_val sig hsig] at this; exact this
  obtain ⟨hr, hsv, hv⟩ := sig_words h23 hsize (by omega)
  -- the oracle's answer
  obtain ⟨mid, ws, fmid, hres, hl1, hw, f27⟩ := ecrecover_ok h27
  have hdg' : dg = Verity.Core.Uint256.ofNat (Spec.digest s.chainId.val s.thisAddress m) := by
    rw [← hdg, ofNat_val]
  have hv' : EVM.Uint256.shr 248 (s23.memory (EVM.Uint256.add (s.memory (Verity.Core.Uint256.val 64)) 64).val) =
      Verity.Core.Uint256.ofNat (Spec.sigV sig) := by rw [← hv, ofNat_val]
  have hr' : s23.memory (s.memory (Verity.Core.Uint256.val 64)).val = Verity.Core.Uint256.ofNat (Spec.sigR sig) := by
    rw [← hr, ofNat_val]
  have hs' : s23.memory (EVM.Uint256.add (s.memory (Verity.Core.Uint256.val 64)) 32).val =
      Verity.Core.Uint256.ofNat (Spec.sigS sig) := by rw [← hsv, ofNat_val]
  rw [hdg', hv', hr', hs'] at hres
  have fo : Frame s s27 := f23.trans f27
  have howner : s27.storageAddr ArbitraryExecutor.ownerAddr.slot = s.storageAddr Spec.ownerSlot := by
    unfold ContractState.storageAddr; rw [fo.1]; rfl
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
      rw [if_neg (by intro e; exact hk (by have := beq_iff_eq.mp e; exact this)), fo.1]
    · rw [h30', h29']; exact fo.2.1
    · rw [h30', h29']; exact fo.2.2
    · rw [h30']; exact bytesBE_copyMem _ _ _ (by omega)

/-- The world never writes this contract's storage, chain id or address directly (on the EVM,
only this contract's own code writes its storage). -/
def NonInterfering (adv : Compiler.CompilationModel.DenoteExternalCalls.AdversaryModel) : Prop :=
  ∀ site w, Frame w (adv.stateTransition site w)

theorem call_frame {adv : Compiler.CompilationModel.DenoteExternalCalls.AdversaryModel}
    {args : List Uint256} {s s' : ContractState} (hadv : NonInterfering adv)
    (h : Contracts.ecmDoWords Compiler.Modules.Calls.callWithValueModule adv args 0 s = .success () s') :
    Frame s s' := by
  unfold Contracts.ecmDoWords Contracts.ecmCallTypedWords at h
  have hk : (Compiler.Modules.Calls.callWithValueModule.summaryMutability ==
      Compiler.ECM.StatefulExternal.Mutability.staticcall) = false := rfl
  simp only [hk] at h
  split at h
  · simp at h
  · rename_i paid hpaid
    have hframe : Frame s paid := by
      unfold Compiler.CompilationModel.DenoteFunctionCalls.debitEcmSelfBalance at hpaid
      split_ifs at hpaid <;> (injection hpaid with hpaid; subst hpaid; exact ⟨rfl, rfl, rfl⟩)
    split at h
    · rename_i rd post hcall
      split at h
      · injection h with _ hs'
        unfold Contracts.commonExternalCall at hcall
        change (Compiler.CompilationModel.DenoteExternalCalls.externalCall adv _).run paid = _ at hcall
        rw [Compiler.CompilationModel.DenoteExternalCalls.externalCall_run] at hcall
        injection hcall with hres hpost
        subst hs' hpost
        refine hframe.trans ?_
        simp only [Compiler.CompilationModel.DenoteExternalCalls.denoteCallJournaled,
          Compiler.CompilationModel.DenoteExternalCalls.denoteCall, hres]
        exact hadv _ paid
      · simp at h
    · simp at h
    · simp at h
    · simp at h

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

/-- P2: a successful `doIt` had the current nonce, a 65-byte signature with low `s`, and the
ecrecover oracle, asked about `(digest, v, r, s)` of exactly this message on this chain at this
address, answered the owner (a non-zero address). -/
theorem doIt_requires_owner_signature (ctx : ExecutableCallContext) (m : ExecuteMessage)
    (sig : ByteArray) (s s' : ContractState) (h : ArbitraryExecutor.doIt ctx m sig s = .success () s')
    (hmem : (s.memory 64).val + m.data.size + 128 < 2 ^ 256) (hsig : sig.size < 2 ^ 256) :
    m.nonce = s.storage Spec.nonceSlot ∧ sig.size = 65 ∧ Spec.sigS sig ≤ ArbitraryExecutor.halfOrder.val ∧
    ∃ mid ws, Frame s mid ∧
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
  have f := call_frame hadv h4
  refine ⟨?_, fun k hk => ?_⟩
  · show s'.storageWords _ = _; rw [f.1]; exact h1
  · rw [f.1]; exact h2 k hk

/-- P1 for `doIt`: the owner does not change. -/
theorem doIt_keeps_owner (ctx : ExecutableCallContext) (m : ExecuteMessage)
    (sig : ByteArray) (s s' : ContractState) (h : ArbitraryExecutor.doIt ctx m sig s = .success () s')
    (hmem : (s.memory 64).val + m.data.size + 128 < 2 ^ 256) (hsig : sig.size < 2 ^ 256)
    (hadv : NonInterfering ctx.adversary) :
    s'.storageAddr Spec.ownerSlot = s.storageAddr Spec.ownerSlot := by
  obtain ⟨-, h2⟩ := doIt_increments_nonce ctx m sig s s' h hmem hsig hadv
  unfold ContractState.storageAddr
  rw [h2 _ (by simp)]

/-- P3: a signed message that executed cannot execute again on the resulting state: its nonce
is now stale (`x + 1 ≠ x` in 256-bit arithmetic). -/
theorem doIt_no_replay (ctx ctx' : ExecutableCallContext) (m : ExecuteMessage)
    (sig : ByteArray) (s s' : ContractState) (h : ArbitraryExecutor.doIt ctx m sig s = .success () s')
    (hmem : (s.memory 64).val + m.data.size + 128 < 2 ^ 256) (hsig : sig.size < 2 ^ 256)
    (hadv : NonInterfering ctx.adversary) (hmem' : (s'.memory 64).val + m.data.size + 128 < 2 ^ 256) :
    ∀ s'', ArbitraryExecutor.doIt ctx' m sig s' ≠ .success () s'' := by
  intro s'' h'
  have hn := (doIt_success ctx m sig s s' h hmem hsig).1
  have hn' := (doIt_success ctx' m sig s' s'' h' hmem' hsig).1
  have hinc := (doIt_increments_nonce ctx m sig s s' h hmem hsig hadv).1
  rw [hinc, ← hn] at hn'
  have hv := congrArg Verity.Core.Uint256.val hn'
  rw [show (1 : Verity.Core.Uint256) = Verity.Core.Uint256.ofNat 1 from rfl,
    add_val m.nonce 1 (by norm_num)] at hv
  have hlt : m.nonce.val < 2 ^ 256 := m.nonce.isLt
  omega

end ArbitraryExecutor.Proofs
