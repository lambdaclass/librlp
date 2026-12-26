module
public import Librlp.Proofs.RoundTrip
@[expose] public section

/-!
# `ruint::Uint<BITS, LIMBS>`

The codec of the integers of `ruint`, which `alloy` uses for `U256`. They are written as the
scalars of EthLib: the bytes of the value without leading zeros. `ruint` compiles a `Uint` only if
`LIMBS` is `ceil(BITS / 64)` (`LimbsFit`). The round trip needs it: with fewer limbs, a value
below `2^BITS` can be cut to its low limbs when it is decoded.

`Uint<256, 4>` is EthLib's `U256` (`uint256_eq_ethlib`).
-/

open Aeneas Aeneas.Std Result
open EthLib.Serialization.Rlp
open librlp
open Librlp.StdModel (byte u8 byteArray)

namespace Librlp.Proofs

/-- The number of limbs that `ruint` asks for `BITS` bits. -/
def LimbsFit (BITS LIMBS : Std.Usize) : Prop := LIMBS.val = (BITS.val + 63) / 64

/-- A limb is below `2^64`. -/
theorem u64_lt (a : Std.U64) : a.val < 2 ^ 64 := by
  have := a.hBounds
  simpa using this

/-- The value of a limb followed by the limbs above it. -/
theorem limbsValue_cons (a : Std.U64) (l : List Std.U64) :
    StdModel.limbsValue (a :: l) = a.val + 2 ^ 64 * StdModel.limbsValue l := rfl

/-- The value of `k` limbs is below `2^(64 * k)`. -/
theorem limbsValue_lt (l : List Std.U64) : StdModel.limbsValue l < 2 ^ (64 * l.length) := by
  induction l with
  | nil => simp [StdModel.limbsValue]
  | cons a l ih =>
    rw [limbsValue_cons, List.length_cons, Nat.mul_add, Nat.pow_add, Nat.mul_one]
    have := u64_lt a
    calc a.val + 2 ^ 64 * StdModel.limbsValue l
        < 2 ^ 64 + 2 ^ 64 * StdModel.limbsValue l := by omega
      _ = 2 ^ 64 * (StdModel.limbsValue l + 1) := by ring
      _ ≤ 2 ^ 64 * 2 ^ (64 * l.length) := Nat.mul_le_mul_left _ ih
      _ = 2 ^ (64 * l.length) * 2 ^ 64 := Nat.mul_comm _ _

/-- A limb is the digit of the value at its place. -/
theorem limbsValue_getElem (l : List Std.U64) (j : Nat) (h : j < l.length) :
    (l[j]).val = StdModel.limbsValue l / 2 ^ (64 * j) % 2 ^ 64 := by
  induction l generalizing j with
  | nil => simp at h
  | cons a l ih =>
    have ha := u64_lt a
    rw [limbsValue_cons]
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero, Nat.mul_zero, Nat.pow_zero, Nat.div_one]
      omega
    | succ j =>
      have h' : j < l.length := by simpa using h
      have e : (a.val + 2 ^ 64 * StdModel.limbsValue l) / 2 ^ (64 * (j + 1)) =
          StdModel.limbsValue l / 2 ^ (64 * j) := by
        rw [show 64 * (j + 1) = 64 + 64 * j by ring, Nat.pow_add, ← Nat.div_div_eq_div_mul,
          show (a.val + 2 ^ 64 * StdModel.limbsValue l) / 2 ^ 64 = StdModel.limbsValue l by omega]
      rw [List.getElem_cons_succ, ih j h', e]

/-- A number has `byteCount` digits. -/
theorem byteCount_hasDigits (n : Nat) (h : n ≠ 0) : HasDigits n (StdModel.byteCount n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [StdModel.byteCount]
    simp only [h, ↓reduceIte]
    by_cases h256 : n < 256
    · rw [Nat.div_eq_of_lt h256, StdModel.byteCount]
      simp only [↓reduceIte]
      exact ⟨Nat.le_refl _, by simp; omega, by simpa using h256⟩
    · have hq : n / 256 ≠ 0 := by omega
      obtain ⟨h1, h2, h3⟩ := ih (n / 256) (by omega) hq
      refine ⟨by omega, ?_, ?_⟩
      · rw [Nat.add_sub_cancel]
        have := (Nat.le_div_iff_mul_le (by omega)).mp h2
        have e : 256 ^ StdModel.byteCount (n / 256) =
            256 ^ (StdModel.byteCount (n / 256) - 1) * 256 := by
          rw [← Nat.pow_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel h1]
        rwa [e]
      · rw [Nat.pow_succ]
        exact (Nat.div_lt_iff_lt_mul (by omega)).mp h3

/-- `byteCount` is the number of digits. -/
theorem byteCount_eq_digits (n : Nat) : StdModel.byteCount n = (digits n).length := by
  by_cases h : n = 0
  · subst h
    rw [StdModel.byteCount]
    simp
  · exact ((byteCount_hasDigits n h).length).symm

/-- A number below `2^B` has at most `ceil(B / 8)` digits. -/
theorem digits_length_le_bits {n B : Nat} (h : n < 2 ^ B) : (digits n).length ≤ (B + 7) / 8 := by
  refine digits_length_le (Nat.lt_of_lt_of_le h ?_)
  rw [show (256 : Nat) = 2 ^ 8 by rfl, ← Nat.pow_mul]
  exact Nat.pow_le_pow_right (by omega) (by omega)

/-- `Uint::byte_len` is the number of digits of the value. -/
theorem byte_len.spec {BITS LIMBS : Std.Usize} (x : ruint.Uint BITS LIMBS) :
    ruint.bits.Uint.byte_len x ⦃ k => k.val = (digits (StdModel.Uint.value x)).length ⦄ := by
  unfold ruint.bits.Uint.byte_len StdModel.uint_byte_len
  rw [WP.spec_ok]
  have h1 := digits_length_le_bits (B := BITS.val) (n := StdModel.Uint.value x) x.lt
  have h2 := BITS.hBounds
  show (BitVec.ofNat _ _).toNat = _
  rw [BitVec.toNat_ofNat, byteCount_eq_digits]
  exact Nat.mod_eq_of_lt (by omega)

/-- `Uint::as_limbs` returns the limbs. -/
theorem as_limbs.spec {BITS LIMBS : Std.Usize} (x : ruint.Uint BITS LIMBS) :
    ruint.Uint.as_limbs x ⦃ a => a = x.limbs ⦄ := by
  unfold ruint.Uint.as_limbs StdModel.uint_as_limbs
  exact (WP.spec_ok (x := x.limbs)).mpr rfl

/-- The one digit of a value is its first limb. -/
theorem limb0 {BITS LIMBS : Std.Usize} (x : ruint.Uint BITS LIMBS)
    (h : (digits (StdModel.Uint.value x)).length = 1) :
    ∃ hl : 0 < x.limbs.val.length, (x.limbs.val[0]).val = StdModel.Uint.value x := by
  have hn : StdModel.Uint.value x ≠ 0 := by
    intro h0
    rw [h0] at h
    simp at h
  have h256 := (hasDigits_digits hn).2.2
  rw [h] at h256
  have hl : 0 < x.limbs.val.length := by
    by_contra hc
    have : x.limbs.val = [] := List.length_eq_zero_iff.mp (by omega)
    exact hn (by simp [StdModel.Uint.value, this, StdModel.limbsValue])
  refine ⟨hl, ?_⟩
  rw [limbsValue_getElem _ 0 hl]
  show StdModel.Uint.value x / 2 ^ (64 * 0) % 2 ^ 64 = _
  rw [Nat.mul_zero, Nat.pow_zero, Nat.div_one]
  exact Nat.mod_eq_of_lt (by omega)

/-- A number of one digit is a single byte below `0x80` exactly when it is below `0x80`. -/
theorem isLow_digits_of_one {n : Nat} (h : (digits n).length = 1) :
    isLow (digits n) = true ↔ n < 0x80 := by
  have hn : n ≠ 0 := by
    intro h0
    rw [h0] at h
    simp at h
  have h256 := (hasDigits_digits hn).2.2
  rw [h] at h256
  rw [digits_small hn (by omega)]
  simp only [isLow, decide_eq_true_eq, ofNat8_val]
  omega

/-- A byte string that is not one byte is not a single low byte. -/
theorem isLow_of_length_ne {d : List Std.U8} (h : d.length ≠ 1) : isLow d = false := by
  match d with
  | [] => rfl
  | [b] => exact absurd rfl h
  | a :: b :: l => rfl

/-- What `encoded_length` of a `Uint` has computed. -/
theorem Ruint.encoded_length.spec {BITS LIMBS : Std.Usize} (x : ruint.Uint BITS LIMBS)
    (h : (strEnc (digits (StdModel.Uint.value x))).length ≤ Usize.max) :
    ruint.Uint.Insts.LibrlpEncodeRlpEncode.encoded_length x ⦃ n =>
      n.val = (strEnc (digits (StdModel.Uint.value x))).length ⦄ := by
  unfold ruint.Uint.Insts.LibrlpEncodeRlpEncode.encoded_length
  step with byte_len.spec x as ⟨ len, hlen ⟩
  by_cases h1 : len = 1#usize
  · have hd1 : (digits (StdModel.Uint.value x)).length = 1 := by rw [← hlen, h1]; rfl
    obtain ⟨hl, hv⟩ := limb0 x hd1
    simp only [h1, ↓reduceIte]
    step with as_limbs.spec x as ⟨ a, ha ⟩
    subst ha
    step as ⟨ i, hi ⟩
    by_cases h80 : i < 128#u64
    · have : isLow (digits (StdModel.Uint.value x)) = true := by
        refine (isLow_digits_of_one hd1).mpr ?_
        rw [← hv, ← hi]
        scalar_tac
      simp only [h80, ↓reduceIte, WP.spec_ok]
      rw [strEnc_low this, hd1]
      rfl
    · have hnl : isLow (digits (StdModel.Uint.value x)) = false := by
        by_contra hc
        have := (isLow_digits_of_one hd1).mp (by simpa using hc)
        rw [← hv, ← hi] at this
        exact h80 (by scalar_tac)
      simp only [h80, ↓reduceIte]
      rw [strEnc_of_not_low hnl, List.length_append] at h ⊢
      step as ⟨ k, hk ⟩
      step as ⟨ r, hr ⟩
      rw [hr, hk, hd1]
  · have hne : len.val ≠ 1 := fun hh => h1 (by scalar_tac)
    have hnl : isLow (digits (StdModel.Uint.value x)) = false :=
      isLow_of_length_ne (by rw [← hlen]; exact hne)
    simp only [h1, ↓reduceIte]
    rw [strEnc_of_not_low hnl, List.length_append] at h ⊢
    step as ⟨ k, hk ⟩
    step as ⟨ r, hr ⟩
    rw [hr, hk, hlen]

/-- Indexing an array of bytes from `j` on, as the translation of `a[j..]` reads. -/
theorem array_index_from.spec {N : Std.Usize} (a : Std.Array Std.U8 N) (j : Std.Usize)
    (h : j.val ≤ a.val.length) :
    core.slice.index.SliceIndexRangeFromUsizeSlice.index { start := j } a.to_slice
      ⦃ s => s.val = a.val.drop j.val ⦄ := by
  unfold core.slice.index.SliceIndexRangeFromUsizeSlice.index
  have : j.val ≤ a.to_slice.length := by simpa [Array.to_slice, Slice.length] using h
  simp only [this, ↓reduceIte]
  rw [WP.spec_ok]
  simp [Slice.drop, Array.to_slice]

/-- The bytes of a limb. -/
theorem u64_to_be_bytes_val (x : Std.U64) :
    (core.num.U64.to_be_bytes x).val = beDigits 8 x.val := by
  unfold core.num.U64.to_be_bytes
  rw [Array.from_val]
  exact toBEBytes_eq 8 x.bv rfl

/-- The digits of `n` below `256^k` are those of `n`. -/
theorem beDigits_mod (k n : Nat) : beDigits k (n % 256 ^ k) = beDigits k n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [beDigits, beDigits, Nat.pow_succ', Nat.mod_mul_right_div_self, ih (n / 256)]
    congr 1
    refine congrArg (fun b => [b]) (eq_ofNat8 ?_)
    rw [ofNat8_val, Nat.mod_mod_of_dvd _ (Dvd.intro _ rfl)]

/-- The 8 digits of `n` that sit above the lowest `8 * i`, and the lowest `8 * i`. -/
theorem beDigits_chunk (a i n : Nat) :
    (beDigits (a + (8 + 8 * i)) n).drop a = beDigits 8 (n / 256 ^ (8 * i)) ++ beDigits (8 * i) n ∧
      (beDigits (a + (8 + 8 * i)) n).drop (a + 8) = beDigits (8 * i) n := by
  have h := beDigits_add 8 (8 * i) n
  rw [beDigits_add a (8 + 8 * i) n, h]
  refine ⟨?_, ?_⟩
  · rw [List.drop_left' (by simp)]
  · rw [List.drop_append, List.drop_eq_nil_of_le (by simp), List.nil_append, beDigits_length,
      show a + 8 - a = 8 by omega, List.drop_left' (by simp)]

/-- The loop of `encode_to_slice` writes the digits of the limbs from the back of the slice. -/
theorem Ruint.loop0.spec {LIMBS : Std.Usize} (limbs : Std.Array Std.U64 LIMBS)
    (bytes : Slice Std.U8) («end» i : Std.Usize) (len : Nat) (hbl : bytes.val.length = len)
    (hlen : len ≤ 8 * LIMBS.val) (hend : «end».val + 8 * i.val = len)
    (hv : bytes.val.drop «end».val =
      (beDigits len (StdModel.limbsValue limbs.val)).drop «end».val) :
    ruint.Uint.Insts.LibrlpEncodeRlpEncode.encode_to_slice_loop0 limbs bytes «end» i ⦃ r =>
      r.1.val.length = len ∧ r.2.1.val < 8 ∧ r.2.1.val + 8 * r.2.2.val = len ∧
        r.1.val.drop r.2.1.val = (beDigits len (StdModel.limbsValue limbs.val)).drop r.2.1.val ⦄ := by
  rw [ruint.Uint.Insts.LibrlpEncodeRlpEncode.encode_to_slice_loop0]
  by_cases h : «end» >= 8#usize
  · have h8 : 8 ≤ «end».val := by scalar_tac
    simp only [h, ↓reduceIte, lift, bind_ok]
    step as ⟨ i1, hi1 ⟩
    step with core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec
      { start := i1, «end» } bytes (by scalar_tac) (by scalar_tac) as ⟨ s, back, hs, hsl, hback ⟩
    step as ⟨ i2, hi2 ⟩
    have hli : i.val < limbs.val.length := by have := limbs.property; omega
    have hi2v : i2.val = StdModel.limbsValue limbs.val / 2 ^ (64 * i.val) % 2 ^ 64 := by
      rw [hi2, limbsValue_getElem _ _ hli]
    have hbe : (core.num.U64.to_be_bytes i2).val = beDigits 8 i2.val := u64_to_be_bytes_val i2
    have hbl8 : s.length = (core.num.U64.to_be_bytes i2).to_slice.length := by
      rw [hsl, Array.length_to_slice]
      show _ = 8
      omega
    step with core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 s _ hbl8 as ⟨ s2, hs2 ⟩
    step as ⟨ i3, hi3 ⟩
    obtain ⟨a, ha⟩ : ∃ a, len = a + (8 + 8 * i.val) := ⟨i1.val, by omega⟩
    have hi1a : i1.val = a := by omega
    have hbk : (back s2).val = bytes.val.take a ++ s2.val ++ bytes.val.drop («end».val) := by
      rw [hback, Slice.setSlice!_val, setSlice_eq _ _ _ (by
        rw [hs2, Array.val_to_slice, hbe]; simp; omega), hs2, Array.val_to_slice, hbe]
      simp [hi1a]
      omega
    apply Ruint.loop0.spec limbs (back s2) i1 i3 len
    · rw [hbk]
      simp [hs2, Array.val_to_slice, hbe]
      omega
    · exact hlen
    · omega
    · rw [hbk, hi1a, hs2, Array.val_to_slice, hbe]
      rw [ha]
      obtain ⟨c1, c2⟩ := beDigits_chunk a i.val (StdModel.limbsValue limbs.val)
      have hend' : «end».val = a + 8 := by omega
      have hb2 : bytes.val.drop «end».val = beDigits (8 * i.val) (StdModel.limbsValue limbs.val) := by
        rw [hv, ha, hend', c2]
      have hb1 : beDigits 8 i2.val = beDigits 8 (StdModel.limbsValue limbs.val / 256 ^ (8 * i.val)) := by
        rw [hi2v, show (2 : Nat) ^ 64 = 256 ^ 8 by decide, show 2 ^ (64 * i.val) = 256 ^ (8 * i.val) by
          rw [show (256 : Nat) = 2 ^ 8 by rfl, ← Nat.pow_mul]; ring_nf, beDigits_mod]
      rw [c1, List.append_assoc, List.drop_left' (by simp; omega), hb2, hb1]
  · have h8 : «end».val < 8 := by scalar_tac
    simp only [h, ↓reduceIte, WP.spec_ok]
    exact ⟨hbl, h8, hend, hv⟩
termination_by «end».val
decreasing_by scalar_decr_tac

/-- The second loop of `encode_to_slice` writes the digits of the limbs from the back of the slice. -/
theorem Ruint.loop1.spec {LIMBS : Std.Usize} (limbs : Std.Array Std.U64 LIMBS)
    (bytes : Slice Std.U8) («end» i : Std.Usize) (len : Nat) (hbl : bytes.val.length = len)
    (hlen : len ≤ 8 * LIMBS.val) (hend : «end».val + 8 * i.val = len)
    (hv : bytes.val.drop «end».val =
      (beDigits len (StdModel.limbsValue limbs.val)).drop «end».val) :
    ruint.Uint.Insts.LibrlpEncodeRlpEncode.encode_to_slice_loop1 limbs bytes «end» i ⦃ r =>
      r.1.val.length = len ∧ r.2.1.val < 8 ∧ r.2.1.val + 8 * r.2.2.val = len ∧
        r.1.val.drop r.2.1.val = (beDigits len (StdModel.limbsValue limbs.val)).drop r.2.1.val ⦄ := by
  rw [ruint.Uint.Insts.LibrlpEncodeRlpEncode.encode_to_slice_loop1]
  by_cases h : «end» >= 8#usize
  · have h8 : 8 ≤ «end».val := by scalar_tac
    simp only [h, ↓reduceIte, lift, bind_ok]
    step as ⟨ i1, hi1 ⟩
    step with core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec
      { start := i1, «end» } bytes (by scalar_tac) (by scalar_tac) as ⟨ s, back, hs, hsl, hback ⟩
    step as ⟨ i2, hi2 ⟩
    have hli : i.val < limbs.val.length := by have := limbs.property; omega
    have hi2v : i2.val = StdModel.limbsValue limbs.val / 2 ^ (64 * i.val) % 2 ^ 64 := by
      rw [hi2, limbsValue_getElem _ _ hli]
    have hbe : (core.num.U64.to_be_bytes i2).val = beDigits 8 i2.val := u64_to_be_bytes_val i2
    have hbl8 : s.length = (core.num.U64.to_be_bytes i2).to_slice.length := by
      rw [hsl, Array.length_to_slice]
      show _ = 8
      omega
    step with core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 s _ hbl8 as ⟨ s2, hs2 ⟩
    step as ⟨ i3, hi3 ⟩
    obtain ⟨a, ha⟩ : ∃ a, len = a + (8 + 8 * i.val) := ⟨i1.val, by omega⟩
    have hi1a : i1.val = a := by omega
    have hbk : (back s2).val = bytes.val.take a ++ s2.val ++ bytes.val.drop («end».val) := by
      rw [hback, Slice.setSlice!_val, setSlice_eq _ _ _ (by
        rw [hs2, Array.val_to_slice, hbe]; simp; omega), hs2, Array.val_to_slice, hbe]
      simp [hi1a]
      omega
    apply Ruint.loop1.spec limbs (back s2) i1 i3 len
    · rw [hbk]
      simp [hs2, Array.val_to_slice, hbe]
      omega
    · exact hlen
    · omega
    · rw [hbk, hi1a, hs2, Array.val_to_slice, hbe]
      rw [ha]
      obtain ⟨c1, c2⟩ := beDigits_chunk a i.val (StdModel.limbsValue limbs.val)
      have hend' : «end».val = a + 8 := by omega
      have hb2 : bytes.val.drop «end».val = beDigits (8 * i.val) (StdModel.limbsValue limbs.val) := by
        rw [hv, ha, hend', c2]
      have hb1 : beDigits 8 i2.val = beDigits 8 (StdModel.limbsValue limbs.val / 256 ^ (8 * i.val)) := by
        rw [hi2v, show (2 : Nat) ^ 64 = 256 ^ 8 by decide, show 2 ^ (64 * i.val) = 256 ^ (8 * i.val) by
          rw [show (256 : Nat) = 2 ^ 8 by rfl, ← Nat.pow_mul]; ring_nf, beDigits_mod]
      rw [c1, List.append_assoc, List.drop_left' (by simp; omega), hb2, hb1]
  · have h8 : «end».val < 8 := by scalar_tac
    simp only [h, ↓reduceIte, WP.spec_ok]
    exact ⟨hbl, h8, hend, hv⟩
termination_by «end».val
decreasing_by scalar_decr_tac

/-- The top digits of a limb are the next digits of the number. -/
theorem beDigits_top (e j n m : Nat) (he : e ≤ 8) (hm : m = n / 256 ^ (8 * j) % 2 ^ 64) :
    (beDigits 8 m).drop (8 - e) = (beDigits (e + 8 * j) n).take e := by
  have e1 : (beDigits 8 m).drop (8 - e) = beDigits e m := by
    have := beDigits_add (8 - e) e m
    rw [show 8 - e + e = 8 by omega] at this
    rw [this, List.drop_left' (by simp)]
  rw [e1, beDigits_add e (8 * j) n, List.take_left' (by simp), ← beDigits_mod e m, hm,
    show (2 : Nat) ^ 64 = 256 ^ 8 by decide, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 256 he)]
  exact beDigits_mod e _

/-- The last, partial limb of `encode_to_slice`. -/
theorem Ruint.tail.spec {LIMBS : Std.Usize} (limbs : Std.Array Std.U64 LIMBS)
    (bytes1 : Slice Std.U8) («end» i2 : Std.Usize) (len : Nat) (hbl : bytes1.val.length = len)
    (hlen : len ≤ 8 * LIMBS.val) (h8 : «end».val < 8) (hend : «end».val + 8 * i2.val = len)
    (hv : bytes1.val.drop «end».val =
      (beDigits len (StdModel.limbsValue limbs.val)).drop «end».val) :
    (if «end» > 0#usize then
      do
      let (s, index_mut_back1) ←
        core.slice.index.SliceIndexRangeToUsizeSlice.index_mut { «end» := «end» } bytes1
      let i3 ← limbs.index_usize i2
      let a ← lift (core.num.U64.to_be_bytes i3)
      let i4 ← 8#usize - «end»
      let s1 ← core.slice.index.SliceIndexRangeFromUsizeSlice.index { start := i4 } a.to_slice
      let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
      ok (index_mut_back1 s2)
    else ok bytes1) ⦃ bytes2 => bytes2.val = beDigits len (StdModel.limbsValue limbs.val) ⦄ := by
  by_cases hpos : «end» > 0#usize
  · have hp : 0 < «end».val := by scalar_tac
    simp only [hpos, ↓reduceIte, lift, bind_ok]
    step with core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec { «end» } bytes1
      (by scalar_tac) as ⟨ s, back1, hs, hsl, hback1 ⟩
    step as ⟨ i3, hi3 ⟩
    step as ⟨ i4, hi4 ⟩
    have hli : i2.val < limbs.val.length := by have := limbs.property; omega
    have hbe : (core.num.U64.to_be_bytes i3).val = beDigits 8 i3.val := u64_to_be_bytes_val i3
    step with array_index_from.spec (core.num.U64.to_be_bytes i3) i4 (by
      rw [hbe]; simp; omega) as ⟨ s1, hs1 ⟩
    have hi3v : i3.val = StdModel.limbsValue limbs.val / 2 ^ (64 * i2.val) % 2 ^ 64 := by
      rw [hi3, limbsValue_getElem _ _ hli]
    have hs1' : s1.val = (beDigits («end».val + 8 * i2.val) (StdModel.limbsValue limbs.val)).take
        «end».val := by
      rw [hs1, hbe, hi4, beDigits_top _ i2.val _ i3.val h8.le (by
        rw [hi3v, show (256 : Nat) ^ (8 * i2.val) = 2 ^ (64 * i2.val) by
          rw [show (256 : Nat) = 2 ^ 8 by rfl, ← Nat.pow_mul]; ring_nf])]
    have hs1l : s1.val.length = «end».val := by
      rw [hs1', List.length_take, beDigits_length]
      omega
    have hl8 : s.length = s1.length := by
      show s.length = s1.val.length
      omega
    step with core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 s s1 hl8 as ⟨ s2, hs2 ⟩
    show (back1 s2).val = _
    rw [hs2, hback1, setSlice_eq _ _ _ (by omega), List.take_zero, List.nil_append, Nat.zero_add,
      hs1l, hs1', hv, ← hend, List.take_append_drop]
  · have h0 : «end».val = 0 := by scalar_tac
    simp only [hpos, ↓reduceIte, WP.spec_ok]
    have := hv
    rw [h0, List.drop_zero, List.drop_zero] at this
    exact this

/-- A value is written by the digits that `beDigits` gives for its length. -/
theorem digits_eq_beDigits (n : Nat) : digits n = beDigits (digits n).length n := by
  by_cases h : n = 0
  · subst h
    rfl
  · exact (hasDigits_digits h).digits_eq

/-- The digits of the value of some limbs are at most as many as 8 per limb. -/
theorem digits_length_le_limbs (l : List Std.U64) :
    (digits (StdModel.limbsValue l)).length ≤ 8 * l.length := by
  have := digits_length_le_bits (limbsValue_lt l)
  omega

/-- The long form of `encode_to_slice`, whichever of its two loops it runs. -/
theorem Ruint.long.spec {LIMBS : Std.Usize} (limbs : Std.Array Std.U64 LIMBS) (len : Std.Usize)
    (hlen : len.val = (digits (StdModel.limbsValue limbs.val)).length)
    (hnl : isLow (digits (StdModel.limbsValue limbs.val)) = false)
    (loop : Std.Array Std.U64 LIMBS → Slice Std.U8 → Std.Usize → Std.Usize →
      Result (Slice Std.U8 × Std.Usize × Std.Usize))
    (hloop : ∀ (bytes : Slice Std.U8) («end» i : Std.Usize) (k : Nat), bytes.val.length = k →
      k ≤ 8 * LIMBS.val → «end».val + 8 * i.val = k →
      bytes.val.drop «end».val = (beDigits k (StdModel.limbsValue limbs.val)).drop «end».val →
      loop limbs bytes «end» i ⦃ r =>
        r.1.val.length = k ∧ r.2.1.val < 8 ∧ r.2.1.val + 8 * r.2.2.val = k ∧
          r.1.val.drop r.2.1.val = (beDigits k (StdModel.limbsValue limbs.val)).drop r.2.1.val ⦄)
    (out : Slice Std.U8)
    (h : (strEnc (digits (StdModel.limbsValue limbs.val))).length ≤ out.val.length) :
    (do
      let (start, out1) ←
        header.Header.encode_to { list := false, payload_length := len } out
      let i ← start + len
      let (bytes, index_mut_back) ←
        core.slice.index.Slice.index_mut
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) out1 { start, «end» := i }
      let (bytes1, «end», i1) ← loop limbs bytes len 0#usize
      let bytes2 ←
        if «end» > 0#usize
        then
          do
          let (s, index_mut_back1) ←
            core.slice.index.Slice.index_mut
              (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) bytes1 { «end» }
          let i2 ← Array.index_usize limbs i1
          let a ← lift (core.num.U64.to_be_bytes i2)
          let i3 ← 8#usize - «end»
          let s1 ←
            core.array.Array.index (core.ops.index.IndexSlice
              (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)) a { start := i3 }
          let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
          ok (index_mut_back1 s2)
        else ok bytes1
      let i2 ← start + len
      let out2 := index_mut_back bytes2
      ok (i2, out2)) ⦃ n out' =>
        n.val = (strEnc (digits (StdModel.limbsValue limbs.val))).length ∧
          out'.val = strEnc (digits (StdModel.limbsValue limbs.val)) ++
            out.val.drop (strEnc (digits (StdModel.limbsValue limbs.val))).length ⦄ := by
  rw [strEnc_of_not_low hnl, List.length_append] at h ⊢
  step with encode_to.spec .bytes { list := false, payload_length := len } out rfl
    (by
      show (hdr .bytes len.val).length ≤ out.val.length
      rw [hlen]; omega) as ⟨ start, out1, hstart, hout1 ⟩
  simp only [hlen] at hstart hout1
  have hout1l : out1.val.length = out.val.length := by
    rw [hout1, List.length_append, List.length_drop]; omega
  step as ⟨ fin, hfin ⟩
  step with core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec
    { start, «end» := fin } out1 (by scalar_tac) (by scalar_tac) as ⟨ bytes, back, hbytes, hbl, hback ⟩
  have hbl' : bytes.val.length = len.val := by
    show bytes.length = _
    omega
  have hLl := limbs.property
  have hk8 := digits_length_le_limbs limbs.val
  step with hloop bytes len 0#usize len.val hbl' (by omega) (by simp) (by
    rw [List.drop_of_length_le (by omega), List.drop_of_length_le (by simp)])
    as ⟨ bytes1, e, i1, hr1, hr2, hr3, hr4 ⟩
  step with Ruint.tail.spec limbs bytes1 e i1 len.val hr1 (by omega) hr2 hr3 hr4 as ⟨ bytes2, hbytes2 ⟩
  step as ⟨ i2, hi2 ⟩
  have hb2 : bytes2.val = digits (StdModel.limbsValue limbs.val) := by
    rw [hbytes2, hlen]
    exact (digits_eq_beDigits _).symm
  have hb2l : bytes2.val.length = len.val := by rw [hb2, hlen]
  refine ⟨by omega, ?_⟩
  show (back bytes2).val = _
  rw [hback, Slice.setSlice!_val, setSlice_eq _ _ _ (by omega), hb2, hout1, hstart]
  have := splice (hdr .bytes (digits (StdModel.limbsValue limbs.val)).length)
    (digits (StdModel.limbsValue limbs.val)) out.val
  exact this

/-- What `encode_to_slice` of a `Uint` has written. -/
theorem Ruint.encode_to_slice.spec {BITS LIMBS : Std.Usize} (x : ruint.Uint BITS LIMBS)
    (out : Slice Std.U8)
    (h : (strEnc (digits (StdModel.Uint.value x))).length ≤ out.val.length) :
    ruint.Uint.Insts.LibrlpEncodeRlpEncode.encode_to_slice x out ⦃ n out' =>
      n.val = (strEnc (digits (StdModel.Uint.value x))).length ∧
        out'.val = strEnc (digits (StdModel.Uint.value x)) ++
          out.val.drop (strEnc (digits (StdModel.Uint.value x))).length ⦄ := by
  unfold ruint.Uint.Insts.LibrlpEncodeRlpEncode.encode_to_slice
  step with as_limbs.spec x as ⟨ a, ha ⟩
  subst ha
  step with byte_len.spec x as ⟨ len, hlen ⟩
  by_cases h1 : len = 1#usize
  · have hd1 : (digits (StdModel.Uint.value x)).length = 1 := by rw [← hlen, h1]; rfl
    have hc : (len = 1#usize) = True := eq_true h1
    obtain ⟨hl, hv⟩ := limb0 x hd1
    simp only [hc, ↓reduceIte]
    step as ⟨ i, hi ⟩
    by_cases h80 : i < 128#u64
    · have hlow : isLow (digits (StdModel.Uint.value x)) = true := by
        refine (isLow_digits_of_one hd1).mpr ?_
        rw [← hv, ← hi]
        scalar_tac
      have hn0 : StdModel.Uint.value x ≠ 0 := by
        intro h0
        rw [h0] at hd1
        simp at hd1
      have h256 := (hasDigits_digits hn0).2.2
      rw [hd1] at h256
      have hdv := digits_small hn0 (by omega)
      simp only [h80, ↓reduceIte, lift, bind_ok]
      rw [strEnc_low hlow, hdv] at h ⊢
      step as ⟨ out1, hout1 ⟩
      refine ⟨rfl, ?_⟩
      rw [hout1, Slice.set_val_eq, cast_u8, hi, hv]
      exact set_zero_eq (by simpa using h) _
    · have hnl : isLow (digits (StdModel.Uint.value x)) = false := by
        by_contra hc
        have := (isLow_digits_of_one hd1).mp (by simpa using hc)
        rw [← hv, ← hi] at this
        exact h80 (by scalar_tac)
      simp only [h80, ↓reduceIte]
      exact Ruint.long.spec x.limbs len hlen hnl _ (fun bytes e i' k hk hk8 hend hv' =>
        Ruint.loop0.spec x.limbs bytes e i' k hk hk8 hend hv') out h
  · have hne : len.val ≠ 1 := fun hh => h1 (by scalar_tac)
    have hnl : isLow (digits (StdModel.Uint.value x)) = false :=
      isLow_of_length_ne (by rw [← hlen]; exact hne)
    simp only [h1, ↓reduceIte]
    exact Ruint.long.spec x.limbs len hlen hnl _ (fun bytes e i' k hk hk8 hend hv' =>
      Ruint.loop1.spec x.limbs bytes e i' k hk hk8 hend hv') out h

/-- What `encode_to_vec` of a `Uint` has appended. -/
theorem Ruint.encode_to_vec.spec {BITS LIMBS : Std.Usize} (x : ruint.Uint BITS LIMBS)
    (out : alloc.vec.Vec Std.U8)
    (h : out.val.length + (strEnc (digits (StdModel.Uint.value x))).length ≤ Usize.max) :
    ruint.Uint.Insts.LibrlpEncodeRlpEncode.encode_to_vec x out ⦃ out' =>
      out'.val = out.val ++ strEnc (digits (StdModel.Uint.value x)) ⦄ := by
  unfold ruint.Uint.Insts.LibrlpEncodeRlpEncode.encode_to_vec
  have hol : (alloc.vec.Vec.len out).val = out.val.length := alloc.vec.Vec.len_val _
  step with Ruint.encoded_length.spec x (by omega) as ⟨ k, hk ⟩
  step as ⟨ i, hi ⟩
  step as ⟨ out1, hout1 ⟩
  have hout1' : out1.val = out.val ++ List.replicate (strEnc (digits (StdModel.Uint.value x))).length 0#u8 := by
    rw [hout1, resize_grow _ _ _ (by omega), show i.val - out.val.length =
      (strEnc (digits (StdModel.Uint.value x))).length by omega]
  step as ⟨ s, back, hsv, _, hback ⟩
  have hsv' : s.val = List.replicate (strEnc (digits (StdModel.Uint.value x))).length 0#u8 := by
    rw [hsv, hout1', hol]
    exact List.drop_left' rfl
  step with Ruint.encode_to_slice.spec x s (by rw [hsv']; simp) as ⟨ n, s1, hn, hs1 ⟩
  rw [hback, hs1, hsv', hout1', hol, setSlice_eq _ _ _ (by simp)]
  simp

/-- **`Uint<BITS, LIMBS>` encodes as an EthLib scalar.** -/
theorem Ruint.encodes (BITS LIMBS : Std.Usize) :
    Encodes (Spec.uint BITS LIMBS) (ruint.Uint.Insts.LibrlpEncodeRlpEncode BITS LIMBS) := by
  refine Encodes.of_bytes (fun x => digits (StdModel.Uint.value x)) (fun x => ?_) ?_ ?_ ?_ ?_ ?_
    (fun _ => rfl) (fun _ _ => rfl)
  · show Item.scalar _ = _
    rw [byteArray_digits]
    rfl
  · intro x hx
    exact Ruint.encoded_length.spec x hx
  · intro x _
    simp [encode.RlpEncode.ENCODED_LEN.default]
  · intro x b hr
    show ruint.Uint.Insts.LibrlpEncodeRlpEncode.encode x b ⦃ _ ⦄
    unfold ruint.Uint.Insts.LibrlpEncodeRlpEncode.encode buf.RlpBuf.payload_mut
    simp only [bind_ok]
    unfold Room at hr
    step with Ruint.encode_to_vec.spec x b.data (by omega) as ⟨ v, hv ⟩
    exact appends_data b v _ hv
  · intro x out h
    exact Ruint.encode_to_vec.spec x out h
  · intro x out h
    exact Ruint.encode_to_slice.spec x out h

/-- A byte string holds the scalar of its digits below `2^BITS` if they have no leading zero and
fit in `ceil(BITS / 8)` bytes. -/
theorem uint_below_iff (BITS : Nat) (d : List Std.U8) (n : Nat) :
    (Item.bytes (byteArray d)).toScalarBelow BITS = .ok n ↔
      (∀ b ∈ d.head?, b.val ≠ 0) ∧ d.length ≤ (BITS + 7) / 8 ∧ n = beValue 0 d ∧ n < 2 ^ BITS := by
  have h8 := toScalarBelow_iff ((BITS + 7) / 8) d n
  rw [Item.toScalarBelow_eq_ok_iff] at h8 ⊢
  have hle : 2 ^ BITS ≤ 2 ^ (8 * ((BITS + 7) / 8)) := Nat.pow_le_pow_right (by omega) (by omega)
  constructor
  · intro h
    obtain ⟨h1, h2, h3⟩ := h8.mp ⟨h.1, Nat.lt_of_lt_of_le h.2 hle⟩
    exact ⟨h1, h2, h3, h.2⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨(h8.mpr ⟨h1, h2, h3⟩).1, h4⟩

/-- The value that the spec reads from a byte string. -/
theorem uint_ofItem_bytes (BITS LIMBS : Std.Usize) (d : List Std.U8) (v : ruint.Uint BITS LIMBS) :
    (Spec.uint BITS LIMBS).ofItem (.bytes (byteArray d)) = .ok v ↔
      ∃ h : beValue 0 d < 2 ^ BITS.val, (∀ b ∈ d.head?, b.val ≠ 0) ∧
        d.length ≤ (BITS.val + 7) / 8 ∧ v = StdModel.Uint.ofNat BITS LIMBS (beValue 0 d) h := by
  show (do
      let n ← (Item.bytes (byteArray d)).toScalarBelow BITS.val
      if h : n < 2 ^ BITS.val then .ok (StdModel.Uint.ofNat BITS LIMBS n h)
      else .error (.scalarTooLarge n BITS.val) : Except RlpError _) = _ ↔ _
  cases ht : (Item.bytes (byteArray d)).toScalarBelow BITS.val with
  | error e =>
    simp only [Bind.bind, Except.bind]
    constructor
    · intro h; cases h
    · rintro ⟨h, h1, h2, -⟩
      have := (uint_below_iff BITS.val d (beValue 0 d)).mpr ⟨h1, h2, rfl, h⟩
      rw [ht] at this
      cases this
  | ok n =>
    obtain ⟨h1, h2, h3, h4⟩ := (uint_below_iff BITS.val d n).mp ht
    simp only [Bind.bind, Except.bind, h4, ↓reduceDIte]
    subst h3
    constructor
    · intro h; exact ⟨h4, h1, h2, (Except.ok.inj h).symm⟩
    · rintro ⟨_, -, -, h⟩; rw [h]; rfl

/-- **`Uint<BITS, LIMBS>` decodes as an EthLib scalar below `2^BITS`.** -/
theorem Ruint.decodes (BITS LIMBS : Std.Usize) :
    Decodes (Spec.uint BITS LIMBS) (ruint.Uint.Insts.LibrlpDecodeRlpDecode BITS LIMBS) := by
  intro buf
  show ruint.Uint.Insts.LibrlpDecodeRlpDecode.decode BITS LIMBS buf ⦃ _ ⦄
  unfold ruint.Uint.Insts.LibrlpDecodeRlpDecode.decode
  have hlist : ∀ xs v, (Spec.uint BITS LIMBS).ofItem (.list xs) ≠ .ok v := by
    intro xs v h
    cases h
  step as ⟨ r, rest, hr ⟩
  cases r with
  | Err e =>
    reduce_try
    exact DecodePost.of_string_err hr hlist
  | Ok d =>
    reduce_try
    have hdone : ∀ r : core.result.Result (ruint.Uint BITS LIMBS) error.RlpError,
        (∀ v, (Spec.uint BITS LIMBS).ofItem (.bytes (byteArray d.val)) = .ok v ↔ r = .Ok v) →
        DecodePost (Spec.uint BITS LIMBS) buf.val r rest.val := fun r h => DecodePost.of_string hr h
    have hzero : ruint.Uint.ZERO BITS LIMBS ⦃ u =>
        u = (StdModel.Uint.ofNat BITS LIMBS 0 (Nat.two_pow_pos _) : ruint.Uint BITS LIMBS) ⦄ :=
      WP.spec_ok (x := (StdModel.Uint.ofNat BITS LIMBS 0 (Nat.two_pow_pos _) :
        ruint.Uint BITS LIMBS)) |>.mpr rfl
    step as ⟨ b, hb ⟩
    rcases hs : d.val with _ | ⟨c, tl⟩
    · have : b = true := by rw [hb]; simp [Slice.length, hs]
      simp only [this, ↓reduceIte]
      step with hzero as ⟨ u, hu ⟩
      refine hdone _ fun v => ?_
      rw [hs, uint_ofItem_bytes]
      constructor
      · rintro ⟨h, -, -, rfl⟩
        rw [hu]
        rfl
      · intro h
        cases h
        exact ⟨Nat.two_pow_pos _, by simp, by simp, hu⟩
    · have : ¬ b = true := by rw [hb]; simp [Slice.length, hs]
      simp only [this, Bool.false_eq_true, ↓reduceIte]
      step as ⟨ i, hi ⟩
      have hic : i = c := by simp [hi, hs]
      subst hic
      have hlen : d.len.val = (i :: tl).length := by rw [Slice.len_val, Slice.length, hs]
      by_cases h0 : i = 0#u8
      · simp only [h0, ↓reduceIte, WP.spec_ok]
        show DecodePost (Spec.uint BITS LIMBS) buf.val (.Err error.RlpError.LeadingZero) rest.val
        refine hdone _ fun v => ?_
        rw [hs, uint_ofItem_bytes]
        constructor
        · rintro ⟨_, h1, -⟩
          exact absurd (h1 i (by simp)) (by simp [h0])
        · intro h
          cases h
      have h0' : ¬ i.val = 0 := by scalar_tac
      simp only [h0, ↓reduceIte]
      have hd : core.num.Usize.div_ceil BITS 8#usize ⦃ i2 => i2.val = BITS.val ⌈/⌉ 8 ⦄ :=
        UScalar.div_ceil.spec BITS 8#usize (by simp)
      step with hd as ⟨ i2, hi2 ⟩
      have hk : i2.val = (BITS.val + 7) / 8 := by rw [hi2, Nat.ceilDiv_eq_add_pred_div]; omega
      by_cases hbig : d.len > i2
      · simp only [hbig, ↓reduceIte, WP.spec_ok]
        show DecodePost (Spec.uint BITS LIMBS) buf.val (.Err error.RlpError.Overflow) rest.val
        refine hdone _ fun v => ?_
        rw [hs, uint_ofItem_bytes]
        constructor
        · rintro ⟨_, -, h2, -⟩
          have : ¬ (i :: tl).length ≤ (BITS.val + 7) / 8 := by scalar_tac
          exact absurd h2 this
        · intro h
          cases h
      · simp only [hbig, ↓reduceIte]
        have hle : (i :: tl).length ≤ (BITS.val + 7) / 8 := by scalar_tac
        have hnk : ¬ (BITS.val + 7) / 8 < d.val.length := by rw [hs]; omega
        have hf : List.foldl (fun acc (b : Std.U8) => 256 * acc + b.val) 0 d.val = beValue 0 d.val :=
          rfl
        have hhead : ∀ b ∈ d.val.head?, b.val ≠ 0 := by rw [hs]; simpa using h0'
        have hle' : d.val.length ≤ (BITS.val + 7) / 8 := by rw [hs]; exact hle
        by_cases hlt : beValue 0 d.val < 2 ^ BITS.val
        · have hpos : ruint.bytes.Uint.try_from_be_slice BITS LIMBS d ⦃ o =>
              o = some (StdModel.Uint.ofNat BITS LIMBS (beValue 0 d.val) hlt :
                ruint.Uint BITS LIMBS) ⦄ := by
            unfold ruint.bytes.Uint.try_from_be_slice StdModel.uint_try_from_be_slice
            simp only [hnk, hf, hlt, ↓reduceIte, ↓reduceDIte]
            exact (WP.spec_ok (x := (some (StdModel.Uint.ofNat BITS LIMBS (beValue 0 d.val) hlt :
              ruint.Uint BITS LIMBS)))).mpr rfl
          step with hpos as ⟨ o, ho ⟩
          subst ho
          simp only [core.option.Option.ok_or, bind_ok, WP.spec_ok]
          show DecodePost (Spec.uint BITS LIMBS) buf.val (core.result.Result.Ok _) rest.val
          refine hdone _ fun v => ?_
          rw [uint_ofItem_bytes]
          constructor
          · rintro ⟨_, -, -, h⟩
            rw [h]
          · intro h
            cases h
            exact ⟨hlt, hhead, hle', rfl⟩
        · have hneg : ruint.bytes.Uint.try_from_be_slice BITS LIMBS d ⦃ o => o = none ⦄ := by
            unfold ruint.bytes.Uint.try_from_be_slice StdModel.uint_try_from_be_slice
            simp only [hnk, hf, hlt, ↓reduceIte, ↓reduceDIte]
            exact (WP.spec_ok (x := (none : Option (ruint.Uint BITS LIMBS)))).mpr rfl
          step with hneg as ⟨ o, ho ⟩
          subst ho
          simp only [core.option.Option.ok_or, bind_ok, WP.spec_ok]
          show DecodePost (Spec.uint BITS LIMBS) buf.val (.Err error.RlpError.Overflow) rest.val
          refine hdone _ fun v => ?_
          rw [uint_ofItem_bytes]
          constructor
          · rintro ⟨h, -⟩
            exact absurd h hlt
          · intro h
            cases h

/-- The low limbs of the value of some limbs are those limbs. -/
theorem limbsList_limbsValue (l : List Std.U64) :
    StdModel.limbsList l.length (StdModel.limbsValue l) = l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ha := u64_lt a
    have hq : (a.val + 2 ^ 64 * StdModel.limbsValue l) / 2 ^ 64 = StdModel.limbsValue l := by omega
    rw [limbsValue_cons, List.length_cons, StdModel.limbsList, hq, ih]
    congr 1
    apply UScalar.eq_of_val_eq
    show (BitVec.ofNat 64 _).toNat = a.val
    rw [BitVec.toNat_ofNat]
    omega

/-- A `Uint` is the limbs of its value. -/
theorem uint_ofNat_value {BITS LIMBS : Std.Usize} (x : StdModel.Uint BITS LIMBS) :
    StdModel.Uint.ofNat BITS LIMBS (StdModel.Uint.value x) x.lt = x := by
  obtain ⟨limbs, lt⟩ := x
  show (⟨StdModel.limbsOf LIMBS (StdModel.limbsValue limbs.val), _⟩ : StdModel.Uint BITS LIMBS) =
    ⟨limbs, lt⟩
  congr 1
  apply Std.Array.ext
  rw [StdModel.limbsOf, Std.Array.make_val]
  have h := limbsList_limbsValue limbs.val
  rw [limbs.property] at h
  exact h

/-- The limbs of a number that fits are the limbs of that number. -/
theorem uint_value_ofNat {BITS LIMBS : Std.Usize} (hfit : BITS.val ≤ 64 * LIMBS.val) (n : Nat)
    (hn : n < 2 ^ BITS.val) :
    StdModel.Uint.value (StdModel.Uint.ofNat BITS LIMBS n hn) = n := by
  show StdModel.limbsValue (StdModel.limbsOf LIMBS n).val = n
  rw [StdModel.limbsOf, Std.Array.make_val, StdModel.limbsValue_limbsList]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hn (Nat.pow_le_pow_right (by omega) hfit))

/-- The reading of an item as a `Uint` and the item of a `Uint` undo each other. -/
theorem uint_lawful_aux (BITS LIMBS : Std.Usize) (hfit : BITS.val ≤ 64 * LIMBS.val) (item : Item)
    (x : StdModel.Uint BITS LIMBS) :
    (do
      let n ← item.toScalarBelow BITS.val
      if h : n < 2 ^ BITS.val then .ok (StdModel.Uint.ofNat BITS LIMBS n h)
      else .error (.scalarTooLarge n BITS.val) : Except RlpError _) = .ok x ↔
    Item.scalar (StdModel.Uint.value x) = item := by
  constructor
  · intro hx
    cases ht : item.toScalarBelow BITS.val with
    | error e => rw [ht] at hx; cases hx
    | ok n =>
      obtain ⟨rfl, hn⟩ := Item.eq_scalar_of_toScalarBelow ht
      rw [ht] at hx
      simp only [Bind.bind, Except.bind, hn, ↓reduceDIte] at hx
      rw [← Except.ok.inj hx, uint_value_ofNat hfit]
  · rintro rfl
    have hlt : StdModel.Uint.value x < 2 ^ BITS.val := x.lt
    rw [Item.toScalarBelow_scalar hlt]
    simp only [Bind.bind, Except.bind, hlt, ↓reduceDIte]
    exact congrArg Except.ok (uint_ofNat_value x)

/-- An item holds a `Uint` exactly when it is the item of that `Uint`, if its limbs fit its bits. -/
theorem uint_lawful_of_fit (BITS LIMBS : Std.Usize) (hfit : BITS.val ≤ 64 * LIMBS.val) :
    Lawful (Spec.uint BITS LIMBS) :=
  fun item x => uint_lawful_aux BITS LIMBS hfit item x

/-- `Uint.ofNat` of equal numbers is the same `Uint`. -/
theorem uint_ofNat_congr {BITS LIMBS : Std.Usize} {n m : Nat} (h : n = m) (hn : n < 2 ^ BITS.val)
    (hm : m < 2 ^ BITS.val) :
    StdModel.Uint.ofNat BITS LIMBS n hn = StdModel.Uint.ofNat BITS LIMBS m hm := by
  subst h
  rfl

/-- An item holds a `Uint` exactly when it is the item of that `Uint`, if `LIMBS` is the number of
limbs that `ruint` asks for. -/
theorem uint_lawful (BITS LIMBS : Std.Usize) (h : LimbsFit BITS LIMBS) :
    Lawful (Spec.uint BITS LIMBS) :=
  uint_lawful_of_fit BITS LIMBS (by unfold LimbsFit at h; omega)

/-- **`Uint<BITS, LIMBS>` round-trips**, if its encoding fits in 1 GiB, as it does up to `2^20`
bits. -/
theorem Ruint.roundtrip (BITS LIMBS : Std.Usize) (h : LimbsFit BITS LIMBS)
    (hbits : BITS.val ≤ 2 ^ 20) (x : ruint.Uint BITS LIMBS) :
    RoundTrips (ruint.Uint.Insts.LibrlpEncodeRlpEncode BITS LIMBS)
      (ruint.Uint.Insts.LibrlpDecodeRlpDecode BITS LIMBS) x := by
  have hfit : BITS.val ≤ 64 * LIMBS.val := by unfold LimbsFit at h; omega
  have hd := digits_length_le_bits (B := BITS.val) (n := StdModel.Uint.value x) x.lt
  have hf : Fits (Spec.uint BITS LIMBS) x ((digits (StdModel.Uint.value x)).length + 9) :=
    fits_bytes (c := Spec.uint BITS LIMBS) (digits (StdModel.Uint.value x))
      (by
        show Item.scalar _ = _
        rw [byteArray_digits]
        rfl) (by omega)
  exact Librlp.Proofs.roundtrip (Ruint.encodes BITS LIMBS) (Ruint.decodes BITS LIMBS) hf
    (by have := maxPayload_lt; unfold maxPayload; omega)
    ((uint_lawful_of_fit BITS LIMBS hfit _ x).mpr rfl)

/-- **`Uint<BITS, LIMBS>` is canonical.** -/
theorem Ruint.canonical (BITS LIMBS : Std.Usize) (h : LimbsFit BITS LIMBS) :
    IsCanonical (ruint.Uint.Insts.LibrlpEncodeRlpEncode BITS LIMBS)
      (ruint.Uint.Insts.LibrlpDecodeRlpDecode BITS LIMBS) := by
  have hfit : BITS.val ≤ 64 * LIMBS.val := by unfold LimbsFit at h; omega
  exact Librlp.Proofs.canonical (Ruint.encodes BITS LIMBS) (Ruint.decodes BITS LIMBS)
    (uint_lawful_of_fit BITS LIMBS hfit).canonical

/-- **`Uint<256, 4>` has EthLib's codec of `U256`**, through its value. -/
theorem uint256_eq_ethlib :
    Spec.uint 256#usize 4#usize =
      Spec.via (inferInstanceAs (Codec EthLib.Base.U256))
        (fun x => BitVec.ofNat 256 (StdModel.Uint.value x))
        (fun w => StdModel.Uint.ofNat 256#usize 4#usize w.toNat (by simpa using w.isLt)) := by
  have hv : ∀ x : StdModel.Uint 256#usize 4#usize, StdModel.Uint.value x < 2 ^ 256 := fun x => by
    have h : StdModel.Uint.value x < 2 ^ (256#usize).val := x.lt
    simpa using h
  have hw : ∀ n : Nat, n < 2 ^ 256 → (BitVec.ofNat 256 n).toNat = n := fun n hn => by
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt hn
  show Codec.mk _ _ = Codec.mk _ _
  congr 1
  · funext x
    show Item.scalar _ = Item.scalar (BitVec.ofNat 256 _).toNat
    rw [hw _ (hv x)]
  · funext item
    show (do
        let n ← item.toScalarBelow 256
        if h : n < 2 ^ 256 then .ok (StdModel.Uint.ofNat 256#usize 4#usize n h)
        else .error (.scalarTooLarge n 256) : Except RlpError _) = _
    have hU : (Codec.ofItem item : Except RlpError EthLib.Base.U256) =
        (do let n ← item.toScalarBelow 256; pure (BitVec.ofNat 256 n)) := rfl
    rw [hU]
    cases ht : item.toScalarBelow 256 with
    | error e => rfl
    | ok n =>
      obtain ⟨-, hn⟩ := Item.eq_scalar_of_toScalarBelow ht
      simp only [Bind.bind, Except.bind, hn, ↓reduceDIte, Functor.map, Except.map, pure,
        Except.pure]
      exact congrArg Except.ok (uint_ofNat_congr (hw n hn).symm _ _)

end Librlp.Proofs
