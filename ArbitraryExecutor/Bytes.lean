import Contracts.Common
import Mathlib.Tactic

/-!
# Byte-level facts about the executable EDSL memory

`keccak256Live offset size` hashes `Compiler.Keccak.MemorySlice.bytesBE`: the words at
`offset, offset + 32, …` serialized big-endian and cut to `size` bytes. These lemmas say which
bytes that is after the writes `doIt` performs:

- `bytesBE_copyMem`: after `copyBytes data dest`, the `data.size` bytes at `dest` are `data`;
- `bytesBE_five`, `bytesBE_three`: words written with `mstore` (`mstore_run`);
- `eip712_pack`: the three aligned words `doIt` writes for `"\x19\x01" ‖ a ‖ b` read as 66
  bytes are that string.

`toBE n x` is the `n`-byte big-endian encoding of `x mod 256^n`, `fromBE` its inverse.
-/

namespace AEBytes

/-- `n`-byte big-endian encoding of `x mod 256^n`. -/
def toBE : Nat → Nat → List UInt8
  | 0, _ => []
  | n + 1, x => toBE n (x / 256) ++ [UInt8.ofNat (x % 256)]

@[simp] theorem toBE_length (n x : Nat) : (toBE n x).length = n := by
  induction n generalizing x <;> simp [toBE, *]

theorem toBE_append (a b x : Nat) : toBE (a + b) x = toBE a (x / 256 ^ b) ++ toBE b x := by
  induction b generalizing x with
  | zero => simp [toBE]
  | succ b ih =>
    rw [show a + (b + 1) = (a + b) + 1 by omega, toBE, ih, toBE, List.append_assoc,
      Nat.div_div_eq_div_mul, pow_succ, Nat.mul_comm (256 ^ b)]

theorem toBE_congr (n : Nat) : ∀ x y, x % 256 ^ n = y % 256 ^ n → toBE n x = toBE n y := by
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro x y h
    simp only [toBE]
    have hd : (x / 256) % 256 ^ n = (y / 256) % 256 ^ n := by
      rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self, ← pow_succ', h]
    have hm : x % 256 = y % 256 := by
      have hd2 : 256 ∣ 256 ^ (n + 1) := dvd_pow_self 256 (by omega)
      rw [← Nat.mod_mod_of_dvd x hd2, h, Nat.mod_mod_of_dvd y hd2]
    rw [ih _ _ hd, hm]

/-- `wordToBytesBE` is the 32-byte big-endian encoding. -/
theorem range_map_eq_toBE (n x : Nat) :
    (List.range n).map (fun i => UInt8.ofNat (x / 256 ^ (n - 1 - i) % 256)) = toBE n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.map_append, toBE, ← ih (x / 256)]
    simp only [List.map_cons, List.map_nil, Nat.sub_self, pow_zero, Nat.div_one, Nat.add_sub_cancel]
    congr 1
    apply List.map_congr_left
    intro i hi
    rw [List.mem_range] at hi
    have : n - i = (n - 1 - i) + 1 := by omega
    rw [this, pow_succ', Nat.div_div_eq_div_mul]

theorem wordToBytesBE_data (w : Nat) :
    (Compiler.Keccak.MemorySlice.wordToBytesBE w).data.toList = toBE 32 w := by
  rw [← range_map_eq_toBE]
  simp [Compiler.Keccak.MemorySlice.wordToBytesBE]

theorem toBE_concat (a b x y : Nat) (hy : y < 256 ^ b) :
    toBE a x ++ toBE b y = toBE (a + b) (x * 256 ^ b + y) := by
  rw [toBE_append]
  have hpos : 0 < 256 ^ b := by positivity
  congr 1
  · congr 1
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hy, Nat.zero_add]
  · apply toBE_congr
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy]

set_option maxRecDepth 20000 in
/-- The three aligned words `doIt` writes for `"\x19\x01" ‖ ds ‖ sh`, read as 66 bytes, are
that byte string. -/
theorem eip712_pack (ds sh : Nat) (hds : ds < 2 ^ 256) (hsh : sh < 2 ^ 256) :
    (toBE 32 (0x1901 * 2 ^ 240 + ds / 2 ^ 16) ++ toBE 32 (ds % 2 ^ 16 * 2 ^ 240 + sh / 2 ^ 16) ++
        toBE 32 (sh % 2 ^ 16 * 2 ^ 240)).take 66 =
      toBE 2 0x1901 ++ toBE 32 ds ++ toBE 32 sh := by
  have h1 : ds % 2 ^ 16 * 2 ^ 240 + sh / 2 ^ 16 < 256 ^ 32 := by
    have := Nat.mod_lt ds (show 2 ^ 16 > 0 by norm_num)
    have := Nat.div_lt_iff_lt_mul (show 2 ^ 16 > 0 by norm_num) |>.mpr (show sh < 2 ^ 240 * 2 ^ 16 by norm_num; omega)
    norm_num at *; omega
  have h2 : sh % 2 ^ 16 * 2 ^ 240 < 256 ^ 32 := by
    have := Nat.mod_lt sh (show 2 ^ 16 > 0 by norm_num)
    clear h1 hds hsh
    norm_num at *; omega
  rw [toBE_concat _ _ _ _ h1, toBE_concat _ _ _ _ h2,
    toBE_concat 2 32 _ _ (by norm_num; omega), toBE_concat _ 32 _ _ (by norm_num; omega)]
  have hx : ((0x1901 * 2 ^ 240 + ds / 2 ^ 16) * 256 ^ 32 + (ds % 2 ^ 16 * 2 ^ 240 + sh / 2 ^ 16)) *
        256 ^ 32 + sh % 2 ^ 16 * 2 ^ 240 =
      ((0x1901 * 256 ^ 32 + ds) * 256 ^ 32 + sh) * 256 ^ 30 := by
    have e1 := Nat.div_add_mod ds (2 ^ 16)
    have e2 := Nat.div_add_mod sh (2 ^ 16)
    norm_num at *
    omega
  rw [hx, show 32 + 32 + 32 = 66 + 30 by rfl, toBE_append, Nat.mul_div_cancel _ (by positivity),
    List.take_left' (by simp)]

open Compiler.Keccak.MemorySlice in
theorem foldl_wordBytes (ws : List Nat) (acc : ByteArray) :
    (ws.foldl (fun acc w => acc ++ wordToBytesBE w) acc).data.toList =
      acc.data.toList ++ ws.flatMap (toBE 32) := by
  induction ws generalizing acc with
  | nil => simp
  | cons w ws ih =>
    rw [List.foldl_cons, ih]
    simp [ByteArray.data_append, wordToBytesBE_data]

open Compiler.Keccak.MemorySlice in
/-- The bytes `keccak256(offset, size)` hashes, as a list. -/
theorem bytesBE_toList (mem : Nat → Nat) (offset size : Nat) :
    (bytesBE mem offset size).data.toList =
      ((words mem offset size).flatMap (toBE 32)).take size := by
  unfold bytesBE
  simp [ByteArray.data_extract, foldl_wordBytes]

/-- Big-endian value of a byte list. -/
def fromBE (l : List UInt8) : Nat := l.foldl (fun acc b => acc * 256 + b.toNat) 0

theorem toBE_fromBE (l : List UInt8) : toBE l.length (fromBE l) = l := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l b ih =>
    rw [List.length_append, List.length_singleton, toBE]
    unfold fromBE at *
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hb := b.toNat_lt
    congr 1
    · rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by norm_num), Nat.div_eq_of_lt hb, Nat.zero_add, ih]
    · simp [Nat.mod_eq_of_lt hb]

theorem getElem_toBE (n x j : Nat) (hj : j < n) :
    (toBE n x)[j]'(by simp [hj]) = UInt8.ofNat (x / 256 ^ (n - 1 - j) % 256) := by
  simp [← range_map_eq_toBE]

theorem length_flatMap_range {α : Type} (f : Nat → List α) (hf : ∀ i, (f i).length = 32)
    (m : Nat) : ((List.range m).flatMap f).length = 32 * m := by
  induction m with
  | zero => simp
  | succ m ih => rw [List.range_succ, List.flatMap_append, List.length_append, ih]; simp [hf]; ring

theorem getElem_flatMap_range {α : Type} (f : Nat → List α) (hf : ∀ i, (f i).length = 32)
    (m k : Nat) (hk : k < ((List.range m).flatMap f).length) :
    ((List.range m).flatMap f)[k] = (f (k / 32))[k % 32]'(by rw [hf]; omega) := by
  induction m with
  | zero => simp at hk
  | succ m ih =>
    have hl := length_flatMap_range f hf
    simp only [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    rw [hl] at hk
    by_cases h : k < 32 * m
    · rw [List.getElem_append_left (by rw [hl]; exact h)]
      exact ih (by rw [hl]; exact h)
    · rw [List.getElem_append_right (by rw [hl]; omega)]
      have hq : k / 32 = m := by omega
      simp only [hl, hq]
      congr 1; omega

open Compiler.Keccak.MemorySlice in
theorem bytesBE_eq_flatMap (mem : Nat → Nat) (offset size : Nat) :
    (bytesBE mem offset size).data.toList =
      ((List.range (byteWordCount size)).flatMap
        (fun i => toBE 32 (mem ((offset + i * 32) % Compiler.Constants.evmModulus)))).take size := by
  rw [bytesBE_toList, words, List.flatMap_map]

open Compiler.Keccak.MemorySlice in
/-- Byte `k` of `keccak256(offset, size)`'s input is byte `k % 32` of the word at
`offset + 32 * (k / 32)`. -/
theorem getElem_bytesBE (mem : Nat → Nat) (offset size k : Nat)
    (hk' : k < (bytesBE mem offset size).data.toList.length) :
    (bytesBE mem offset size).data.toList[k] =
      UInt8.ofNat (mem ((offset + k / 32 * 32) % Compiler.Constants.evmModulus) /
        256 ^ (31 - k % 32) % 256) := by
  simp only [bytesBE_eq_flatMap, List.getElem_take]
  rw [getElem_flatMap_range _ (fun i => toBE_length 32 _), getElem_toBE _ _ _ (by omega)]

open Compiler.Keccak.MemorySlice in
theorem length_bytesBE (mem : Nat → Nat) (offset size : Nat) :
    (bytesBE mem offset size).data.toList.length = size := by
  rw [bytesBE_eq_flatMap, List.length_take, length_flatMap_range _ (fun i => toBE_length 32 _)]
  unfold byteWordCount; omega

theorem fromBE_lt (l : List UInt8) : fromBE l < 256 ^ l.length := by
  induction l using List.reverseRecOn with
  | nil => simp [fromBE]
  | append_singleton l b ih =>
    unfold fromBE at *
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append,
      List.length_singleton, pow_succ]
    have := b.toNat_lt
    omega

theorem byteArrayWordBE_eq (data : ByteArray) (start : Nat) :
    Contracts.byteArrayWordBE data start =
      fromBE ((List.range 32).map (fun j => data.get! (start + j))) := by
  unfold Contracts.byteArrayWordBE fromBE
  rw [List.foldl_map]

theorem byteArrayWordBE_lt (data : ByteArray) (start : Nat) :
    Contracts.byteArrayWordBE data start < 2 ^ 256 := by
  rw [byteArrayWordBE_eq]
  have := fromBE_lt ((List.range 32).map (fun j => data.get! (start + j)))
  simp at this
  norm_num at this ⊢
  exact this

theorem digit_byteArrayWordBE (data : ByteArray) (start j : Nat) (hj : j < 32) :
    UInt8.ofNat (Contracts.byteArrayWordBE data start / 256 ^ (31 - j) % 256) =
      data.get! (start + j) := by
  rw [byteArrayWordBE_eq]
  have h := getElem_toBE 32 (fromBE ((List.range 32).map (fun j => data.get! (start + j)))) j hj
  have hl := toBE_fromBE ((List.range 32).map (fun j => data.get! (start + j)))
  simp only [List.length_map, List.length_range] at hl
  simp only [hl, List.getElem_map, List.getElem_range] at h
  rw [← h]

/-- The memory `Contracts.copyBytes data dest` leaves (its definition, verbatim). -/
def copyMem (data : ByteArray) (d : Nat) (mem : Nat → Verity.Core.Uint256) : Nat → Verity.Core.Uint256 :=
  fun offset => Verity.Core.Uint256.ofNat
    (if data.size % 32 ≠ 0 ∧ offset = d + (data.size / 32) * 32 then
      let shift := 8 * (32 - data.size % 32)
      (Contracts.byteArrayWordBE data ((data.size / 32) * 32) / 2 ^ shift) * 2 ^ shift +
        (mem offset).val % 2 ^ shift
    else if d ≤ offset ∧ offset < d + 32 * (data.size / 32) ∧ (offset - d) % 32 = 0 then
      Contracts.byteArrayWordBE data (offset - d)
    else (mem offset).val)

theorem copyBytes_run (data : ByteArray) (dest : Verity.Core.Uint256) (st : Verity.ContractState) :
    Contracts.copyBytes data dest st = .success () { st with memory := copyMem data dest.val st.memory } :=
  rfl

/-- Keeping only the top bytes of a word: a digit above the cut is unchanged. -/
theorem digit_of_truncated (W low sh e : Nat) (hlow : low < 2 ^ sh) (he : sh ≤ e) :
    ((W / 2 ^ sh) * 2 ^ sh + low) / 2 ^ e = W / 2 ^ e := by
  have hP : 0 < 2 ^ sh := by positivity
  have hsplit : 2 ^ e = 2 ^ sh * 2 ^ (e - sh) := by rw [← pow_add]; congr 1; omega
  rw [hsplit, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
  congr 1
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hP, Nat.div_eq_of_lt hlow, Nat.zero_add]

open Compiler.Keccak.MemorySlice in
/-- `keccak256(dest, data.size)` after `copyBytes data dest` reads exactly `data`. -/
theorem bytesBE_copyMem (data : ByteArray) (d : Nat) (mem : Nat → Verity.Core.Uint256)
    (hd : d + data.size + 32 < 2 ^ 256) :
    (bytesBE (fun a => (copyMem data d mem a).val) d data.size).data.toList = data.data.toList := by
  apply List.ext_getElem
  · rw [length_bytesBE]; simp
  intro k hk _
  rw [getElem_bytesBE]
  rw [length_bytesBE] at hk
  have hkey : (d + k / 32 * 32) % Compiler.Constants.evmModulus = d + k / 32 * 32 := by
    apply Nat.mod_eq_of_lt; unfold Compiler.Constants.evmModulus; omega
  rw [hkey]
  simp only [copyMem, Verity.Core.Uint256.val_ofNat]
  have hj : k % 32 < 32 := Nat.mod_lt _ (by norm_num)
  have hget : data.data.toList[k] = data.get! (k / 32 * 32 + k % 32) := by
    rw [show k / 32 * 32 + k % 32 = k by omega]
    simp [ByteArray.get!]
    rw [getElem!_pos data.data k (show k < data.data.size from hk)]
  rw [hget]
  by_cases hq : k / 32 < data.size / 32
  · have hlt : Contracts.byteArrayWordBE data (k / 32 * 32) % Verity.Core.Uint256.modulus =
        Contracts.byteArrayWordBE data (k / 32 * 32) := Nat.mod_eq_of_lt (byteArrayWordBE_lt _ _)
    rw [if_neg (by omega), if_pos ⟨by omega, by omega, by omega⟩,
      show d + k / 32 * 32 - d = k / 32 * 32 by omega, hlt]
    rw [← digit_byteArrayWordBE _ _ _ hj]
  · have hr : data.size % 32 ≠ 0 := by omega
    have hqe : k / 32 = data.size / 32 := by omega
    rw [if_pos ⟨hr, by rw [hqe]⟩]
    set W := Contracts.byteArrayWordBE data (data.size / 32 * 32)
    set sh := 8 * (32 - data.size % 32)
    have hP : 0 < 2 ^ sh := by positivity
    have hlow : (mem (d + k / 32 * 32)).val % 2 ^ sh < 2 ^ sh := Nat.mod_lt _ hP
    have hV : W / 2 ^ sh * 2 ^ sh + (mem (d + k / 32 * 32)).val % 2 ^ sh < Verity.Core.Uint256.modulus := by
      have hW : W < 2 ^ 256 := byteArrayWordBE_lt _ _
      have hdvd : 2 ^ sh ∣ 2 ^ 256 := pow_dvd_pow 2 (by omega)
      have h1 : W / 2 ^ sh < 2 ^ 256 / 2 ^ sh := Nat.div_lt_div_of_lt_of_dvd hdvd hW
      have h2 : (W / 2 ^ sh + 1) * 2 ^ sh ≤ 2 ^ 256 / 2 ^ sh * 2 ^ sh :=
        Nat.mul_le_mul_right _ h1
      rw [Nat.div_mul_cancel hdvd] at h2
      show _ < 2 ^ 256
      nlinarith
    rw [Nat.mod_eq_of_lt hV]
    have hjr : k % 32 < data.size % 32 := by omega
    rw [show (256 : Nat) ^ (31 - k % 32) = 2 ^ (8 * (31 - k % 32)) by rw [pow_mul]; norm_num,
      digit_of_truncated _ _ _ _ hlow (by omega),
      show (2 : Nat) ^ (8 * (31 - k % 32)) = 256 ^ (31 - k % 32) by rw [pow_mul]; norm_num,
      ← digit_byteArrayWordBE data (k / 32 * 32) _ hj, hqe]

theorem mstore_run (o v : Verity.Core.Uint256) (st : Verity.ContractState) :
    Contracts.mstore o v st =
      .success () { st with memory := fun k => if k = o.val then v else st.memory k } := by
  simp only [Contracts.mstore, Compiler.CompilationModel.DenoteFunctionCalls.writeMemoryWords]
  congr; funext k; split
  · cases v with | mk n hn => simp only [Verity.Core.Uint256.ofNat]; congr; exact Nat.mod_eq_of_lt hn
  · rfl

open Compiler.Keccak.MemorySlice in
/-- Five words at `b, b + 32, …, b + 128` hash as their concatenation. -/
theorem bytesBE_five (mem : Nat → Nat) (b : Nat) (w : Fin 5 → Nat)
    (h : ∀ i : Fin 5, mem ((b + i.val * 32) % Compiler.Constants.evmModulus) = w i) :
    (bytesBE mem b 160).data.toList =
      toBE 32 (w 0) ++ toBE 32 (w 1) ++ toBE 32 (w 2) ++ toBE 32 (w 3) ++ toBE 32 (w 4) := by
  rw [bytesBE_eq_flatMap]
  have := h 0; have := h 1; have := h 2; have := h 3; have := h 4
  simp_all [byteWordCount, List.range_succ]

open Compiler.Keccak.MemorySlice in
/-- Three words at `b, b + 32, b + 64`, read as `size ≤ 96` bytes. -/
theorem bytesBE_three (mem : Nat → Nat) (b size : Nat) (hs1 : 64 < size) (hs2 : size ≤ 96)
    (w0 w1 w2 : Nat)
    (h0 : mem (b % Compiler.Constants.evmModulus) = w0)
    (h1 : mem ((b + 32) % Compiler.Constants.evmModulus) = w1)
    (h2 : mem ((b + 64) % Compiler.Constants.evmModulus) = w2) :
    (bytesBE mem b size).data.toList = (toBE 32 w0 ++ toBE 32 w1 ++ toBE 32 w2).take size := by
  rw [bytesBE_eq_flatMap]
  have hc : byteWordCount size = 3 := by unfold byteWordCount; omega
  simp_all [List.range_succ]

end AEBytes
