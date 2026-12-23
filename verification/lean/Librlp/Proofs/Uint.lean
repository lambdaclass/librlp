module
public import Librlp.Proofs.UintDecode
@[expose] public section

/-!
# Integers

`u8`, `u16`, `u32`, `u64`, `u128` and `usize` encode and decode as EthLib's scalars: `BE(n)`,
without leading zeros, as a byte string. The six are one Rust macro, so the six proofs are the same
text. The common part comes first.
-/

open Aeneas Aeneas.Std Result
open EthLib.Serialization.Rlp
open librlp
open Librlp.StdModel (byte u8 byteArray)

set_option maxRecDepth 2048

namespace Librlp.Proofs

/-! ## The common part -/

/-- The encoding of a scalar. -/
def uintEnc (n : Nat) : List Std.U8 :=
  if n = 0 then [128#u8]
  else if n < 0x80 then [ofNat8 n]
  else ofNat8 (0x80 + (digits n).length) :: digits n

theorem digits_small {n : Nat} (h0 : n ≠ 0) (h : n < 256) : digits n = [ofNat8 n] := by
  have : HasDigits n 1 := ⟨Nat.le_refl _, by simp; omega, by simpa using h⟩
  rw [this.digits_eq]
  simp [beDigits]

theorem enc_scalar {n : Nat} (h : n < 2 ^ 128) : Enc (.scalar n) (uintEnc n) := by
  have hk : (digits n).length ≤ 16 := digits_length_le (by
    rwa [show 256 ^ 16 = 2 ^ 128 by decide])
  have he := enc_bytes (d := digits n) (by omega)
  rw [byteArray_digits] at he
  have : strEnc (digits n) = uintEnc n := by
    unfold uintEnc
    by_cases h0 : n = 0
    · subst h0
      simp only [digits_zero, ↓reduceIte]
      rfl
    by_cases h80 : n < 0x80
    · have hv : (ofNat8 n).val < 0x80 := by rw [ofNat8_val]; omega
      simp only [h0, h80, ↓reduceIte, digits_small h0 (show n < 256 by omega), strEnc, isLow, hv,
        decide_true]
    · have hl : isLow (digits n) = false := by
        by_cases h256 : n < 256
        · have hv : ¬ (ofNat8 n).val < 0x80 := by rw [ofNat8_val]; omega
          rw [digits_small h0 h256]
          simp only [isLow, hv, decide_false]
        · have hd := hasDigits_digits h0
          have : (digits n).length ≠ 1 := by
            intro h1
            have := hd.2.2
            rw [h1] at this
            omega
          by_contra hc
          exact this (isLow_iff.mp (by simpa using hc)).1
      simp only [h0, h80, ↓reduceIte]
      rw [strEnc_of_not_low hl, hdr, ite_eq_left (by omega)]
      rfl
  rw [← this]
  exact he

/-- The encoding of a scalar is the only one of its item. -/
theorem Enc.scalar_eq {n : Nat} {e : List Std.U8} (h : Enc (.scalar n) e) (hn : n < 2 ^ 128) :
    e = uintEnc n :=
  h.inj (enc_scalar hn)

theorem uintEnc_length (n : Nat) :
    (uintEnc n).length = if n < 0x80 then 1 else 1 + (digits n).length := by
  unfold uintEnc
  by_cases h0 : n = 0
  · simp [h0]
  by_cases h80 : n < 0x80
  · simp [h0, h80]
  · simp [h0, h80, Nat.add_comm]

/-- `BITS - leading_zeros`, rounded up to bytes, counts the digits. `leading_zeros / 8` counts the
zero bytes before them. -/
theorem digits_of_leading_zeros {w n lz : Nat} (h0 : n ≠ 0) (hn : n < 2 ^ w) (hw : w % 8 = 0)
    (hlz : lz = w - Nat.log 2 n - 1) :
    (w - lz) ⌈/⌉ 8 = (digits n).length ∧ lz / 8 = w / 8 - (digits n).length ∧
      (digits n).length ≤ w / 8 := by
  have hlog := log_lt h0 hn
  rw [(hasDigits_of_log h0).length, Nat.ceilDiv_eq_add_pred_div]
  omega

/-- What `encoded_length` of an integer has computed. -/
theorem uint_length_eq {n k : Nat} (h80 : ¬ n < 0x80) (hk : k = (digits n).length) :
    1 + k = (uintEnc n).length := by
  rw [uintEnc_length, ite_eq_right h80, hk]

end Librlp.Proofs
