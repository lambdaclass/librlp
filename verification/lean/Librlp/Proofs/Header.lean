module
public import Librlp.Proofs.Enc
@[expose] public section

/-!
# Headers and lengths

`hdr kind n` is EthLib's `lengthPrefix kind n` (`lengthPrefix_eq`). Every function of librlp that
writes a header writes it, and every one that gives the length of a header gives its length.
-/

open Aeneas Aeneas.Std Result
open EthLib.Serialization.Rlp
open librlp
open Librlp.StdModel (byte u8 byteArray)

namespace Librlp.Proofs

/-! ## The number of bytes of an integer -/

/-- `leading_zeros` counts the bits above the highest one. -/
theorem leadingZeros_eq {w : Nat} (x : BitVec w) (h : x.toNat ≠ 0) :
    BitVec.leadingZeros x = w - Nat.log 2 x.toNat - 1 := by
  unfold BitVec.leadingZeros
  rw [ite_eq_right]
  intro h0
  subst h0
  simp at h

theorem log_lt {w n : Nat} (h0 : n ≠ 0) (h : n < 2 ^ w) : Nat.log 2 n < w :=
  Nat.log_lt_of_lt_pow h0 h

/-- `value.leading_zeros()`, as a number. -/
theorem usize_leading_zeros (v : Std.Usize) (h : v.val ≠ 0) :
    (core.num.Usize.leading_zeros v).val = System.Platform.numBits - Nat.log 2 v.val - 1 := by
  show (BitVec.ofNat 32 (BitVec.leadingZeros v.bv)).toNat = _
  rw [leadingZeros_eq _ h, BitVec.toNat_ofNat]
  apply Nat.mod_eq_of_lt
  rcases System.Platform.numBits_eq with h | h <;> simp only [UScalarTy.Usize_numBits_eq,
    h] <;> omega

theorem usize_lt (v : Std.Usize) : v.val < 2 ^ System.Platform.numBits := v.hBounds

/-- `byte_length` is the number of digits in base 256. -/
@[step]
theorem byte_length.spec (v : Std.Usize) :
    header.byte_length v ⦃ k => k.val = (digits v.val).length ⦄ := by
  unfold header.byte_length
  by_cases h : v = 0#usize
  · simp [h]
  · have h0 : v.val ≠ 0 := by scalar_tac
    simp only [h, ↓reduceIte]
    have hz := usize_leading_zeros v h0
    have hlog := log_lt h0 (usize_lt v)
    have hb := System.Platform.numBits_eq
    have hbits : (core.num.Usize.BITS).val = System.Platform.numBits := by
      simp [core.num.Usize.BITS]
    step as ⟨ i, hi ⟩
    step as ⟨ i1, hi1 ⟩
    step as ⟨ i2, hi2 ⟩
    step as ⟨ i3, hi3 ⟩
    step as ⟨ k, hk ⟩
    rw [(hasDigits_of_log h0).length, hk, Nat.ceilDiv_eq_add_pred_div]
    have h1 : i.val = System.Platform.numBits := by rw [hi, U32.cast_Usize_val_eq, hbits]
    have h2 : i2.val = System.Platform.numBits - Nat.log 2 v.val - 1 := by
      rw [hi2, U32.cast_Usize_val_eq, hi1, hz]
    omega

/-- `Header::list_header_len`, which `string_header_len` also is. -/
@[step]
theorem list_header_len.spec (kind : PayloadKind) (n : Std.Usize) :
    header.Header.list_header_len n ⦃ k => k.val = (hdr kind n.val).length ⦄ := by
  unfold header.Header.list_header_len
  rw [hdr_length]
  by_cases h : n < 56#usize
  · have : n.val < 56 := by scalar_tac
    simp [h, this]
  · have h56 : ¬ n.val < 56 := by scalar_tac
    simp only [h, h56, ↓reduceIte]
    step as ⟨ i, hi ⟩
    have := digits_length_le (n := n.val) (k := 8) (by
      have := usize_lt n
      rcases System.Platform.numBits_eq with h | h <;> rw [h] at this <;> omega)
    step as ⟨ k, hk ⟩
    omega

/-- `add_len` adds two lengths whose sum fits in a `usize`. -/
@[step]
theorem add_len.spec (a b : Std.Usize) (h : a.val + b.val ≤ Usize.max) :
    encode.add_len a b ⦃ c => c.val = a.val + b.val ⦄ := by
  unfold encode.add_len
  step as ⟨ o, ho ⟩
  split at ho <;> simp_all
  scalar_tac

/-- `add_len` panics if the sum does not fit in a `usize`. -/
theorem add_len_overflow (a b : Std.Usize) (h : Usize.max < a.val + b.val) :
    encode.add_len a b = fail .panic := by
  unfold encode.add_len
  have hc := Usize.checked_add_bv_spec a b
  split at hc
  · omega
  · rename_i hn
    simp [hn, lift]

/-- `string_header_len` gives the length of the header with the other kind. -/
@[step]
theorem string_header_len.spec (n : Std.Usize) :
    header.Header.string_header_len n ⦃ k => k.val = (hdr .bytes n.val).length ⦄ :=
  list_header_len.spec .bytes n

/-- `string_header_len_for_slice` is exact: a single byte below `0x80` has no header. -/
@[step]
theorem string_header_len_for_slice.spec (s : Slice Std.U8) :
    header.Header.string_header_len_for_slice s ⦃ k =>
      k.val + s.length = (strEnc s.val).length ⦄ := by
  unfold header.Header.string_header_len_for_slice strEnc
  have hs := s.len_val
  by_cases h1 : s.len = 1#usize
  · obtain ⟨b, hb⟩ := List.length_eq_one_iff.mp (show s.val.length = 1 by scalar_tac)
    simp only [h1, ↓reduceIte]
    step as ⟨ i, hi ⟩
    have hib : i = b := by simp [hi, hb]
    subst hib
    by_cases hlow : i < 128#u8
    · have : i.val < 0x80 := by scalar_tac
      simp [hlow, hb, isLow, this]
    · have : ¬ i.val < 0x80 := by scalar_tac
      simp only [hlow, ↓reduceIte]
      step as ⟨ k, hk ⟩
      simp [hb, isLow, this, hk]
  · have hl : isLow s.val = false := by
      match hv : s.val with
      | [] => rfl
      | [b] => simp [Slice.length, hv] at hs; scalar_tac
      | _ :: _ :: _ => rfl
    simp only [h1, ↓reduceIte]
    step as ⟨ k, hk ⟩
    simp [hl, hk]

/-- `write_header`, with the offset of a kind, appends the header. -/
@[step]
theorem write_header.spec (kind : PayloadKind) (offset : Std.U8) (n : Std.Usize)
    (out : alloc.vec.Vec Std.U8) (ho : offset.val = kind.offset)
    (h : out.length + (hdr kind n.val).length ≤ Usize.max) :
    encode.write_header offset n out ⦃ out' => out'.val = out.val ++ hdr kind n.val ⦄ := by
  have hko : kind.offset ≤ 192 := by cases kind <;> decide
  unfold encode.write_header
  by_cases h56 : n < 56#usize
  · have hn : n.val < 56 := by scalar_tac
    simp only [h56, ↓reduceIte]
    simp only [hdr, hn, ↓reduceIte] at h ⊢
    step as ⟨ i, hi ⟩
    step as ⟨ i1, hi1 ⟩
    step as ⟨ out', hout ⟩
    rw [hout, show i1 = ofNat8 (kind.offset + n.val) from eq_ofNat8 (by
      rw [hi1, hi, cast_u8, ofNat8_val, ho]; omega)]
  · have hn : ¬ n.val < 56 := by scalar_tac
    simp only [h56, ↓reduceIte]
    simp only [hdr, hn, ↓reduceIte] at h ⊢
    step as ⟨ len, hlen ⟩
    step as ⟨ i, hi ⟩
    step as ⟨ i1, hi1 ⟩
    have hd := hasDigits_digits (n := n.val) (by omega)
    have h8 := digits_length_le (n := n.val) (k := System.Platform.numBits / 8) (by
      have := usize_lt n
      rcases System.Platform.numBits_eq with h | h <;> rw [h] at this ⊢ <;> omega)
    have hb : System.Platform.numBits / 8 ≤ 8 := by
      rcases System.Platform.numBits_eq with h | h <;> omega
    have hi1' : i1.val = (digits n.val).length := by
      rw [hi1, cast_u8, ofNat8_val, hlen]; omega
    step as ⟨ i2, hi2 ⟩
    step as ⟨ out1, hout1 ⟩
    have hbe : (core.num.Usize.to_be_bytes n).to_slice.val
        = beDigits (System.Platform.numBits / 8) n.val := by
      rw [← usize_to_be_bytes_val, Array.val_to_slice]
    have hw : (core.num.Usize.to_be_bytes n).to_slice.length = System.Platform.numBits / 8 := by
      show List.length _ = _
      rw [hbe, beDigits_length]
    simp only [lift, bind_ok]
    have hle : len.val ≤ (core.num.Usize.to_be_bytes n).to_slice.len.val := by
      rw [Slice.len_val, hw, hlen]; exact h8
    step as ⟨ i4, hi4 ⟩
    step as ⟨ s1, hs1, _ ⟩
    have hs1' : s1.val = digits n.val := by
      rw [hs1, hbe, hi4, hlen, Slice.len_val, hw, hd.drop_beDigits h8]
    step as ⟨ out', hout' ⟩
    · simp only [alloc.vec.Vec.length, Slice.length, hout1, hs1', List.length_append,
        List.length_cons, List.length_nil] at h ⊢
      omega
    rw [hout', hout1, hs1', List.append_assoc, List.singleton_append,
      show i2 = ofNat8 (kind.offset + 55 + (digits n.val).length) from eq_ofNat8 (by
        rw [hi2, hi, hi1', ho]; omega)]

/-- `write_list_header` appends EthLib's `lengthPrefix` of a list. -/
@[step]
theorem write_list_header.spec (n : Std.Usize) (out : alloc.vec.Vec Std.U8)
    (h : out.length + (hdr .list n.val).length ≤ Usize.max) :
    encode.write_list_header n out ⦃ out' => out'.val = out.val ++ hdr .list n.val ⦄ :=
  write_header.spec .list 192#u8 n out rfl h

/-- `check_list_end` accepts exactly the expected length. -/
@[step]
theorem check_list_end.spec (actual expected : Std.Usize) (h : actual = expected) :
    encode.check_list_end actual expected ⦃ _ => True ⦄ := by
  unfold encode.check_list_end
  simp [h]

/-- `check_list_end` panics on any other length. -/
theorem check_list_end_ne (actual expected : Std.Usize) (h : actual ≠ expected) :
    encode.check_list_end actual expected = fail .assertionFailure := by
  unfold encode.check_list_end
  simp [h, massert]

/-- The loop of `encode_to` writes the digits from position `i` on. -/
theorem encode_to_loop.spec (len k : Std.Usize) (bytes : Slice Std.U8) (i : Std.Usize)
    (hk : k.val = bytes.length) (hk8 : 8 * k.val ≤ System.Platform.numBits) (hi : i.val ≤ k.val)
    (hv : bytes.val.take i.val = (beDigits k.val len.val).take i.val) :
    header.Header.encode_to_loop len k bytes i ⦃ r => r.val = beDigits k.val len.val ⦄ := by
  rw [header.Header.encode_to_loop]
  by_cases h : i < k
  · have h' : i.val < k.val := by scalar_tac
    simp only [h, ↓reduceIte]
    step as ⟨ i1, hi1 ⟩
    step as ⟨ i2, hi2 ⟩
    have hb := System.Platform.numBits_eq
    step as ⟨ i3, hi3 ⟩
    step with Usize.ShiftRight_spec len i3 (by omega) as ⟨ i4, hi4, _ ⟩
    step as ⟨ i5, hi5 ⟩
    step as ⟨ s, hs ⟩
    step as ⟨ i6, hi6 ⟩
    have hd : i5 = (beDigits k.val len.val)[i.val]'(by simpa using h') := by
      rw [hi5, cast_u8, hi4, beDigits_getElem_shift h', hi3, hi2, hi1]
    apply encode_to_loop.spec len k s i6
    · rw [hs]; simpa using hk
    · exact hk8
    · omega
    · rw [hs, hi6, hd, Slice.set_val_eq]
      exact take_succ_set (show i.val < bytes.length by omega) (by simpa using h') hv
  · have h' : i.val = k.val := by scalar_tac
    simp only [h, ↓reduceIte, WP.spec_ok]
    rwa [h', List.take_of_length_le (Nat.le_of_eq hk.symm), List.take_of_length_le (by simp)] at hv
termination_by k.val - i.val
decreasing_by scalar_decr_tac

/-- `encode_to` writes EthLib's `lengthPrefix` at the start of the slice, leaves the rest as it is,
and returns the number of bytes written. -/
@[step]
theorem encode_to.spec (kind : PayloadKind) (h : header.Header) (out : Slice Std.U8)
    (hk : h.list = (match kind with | .list => true | .bytes => false))
    (hlen : (hdr kind h.payload_length.val).length ≤ out.length) :
    header.Header.encode_to h out ⦃ n out' =>
      n.val = (hdr kind h.payload_length.val).length ∧
      out'.val = hdr kind h.payload_length.val ++
        out.val.drop (hdr kind h.payload_length.val).length ⦄ := by
  obtain ⟨base, hbase, hbo⟩ : ∃ base : Std.U8,
      (if h.list = true then ok 192#u8 else ok 128#u8 : Result Std.U8) = ok base ∧
        base.val = kind.offset := by
    cases kind
    · exact ⟨128#u8, by simp [hk], rfl⟩
    · exact ⟨192#u8, by simp [hk], rfl⟩
  have hko : kind.offset ≤ 192 := by cases kind <;> decide
  unfold header.Header.encode_to
  rw [hbase]
  simp only [bind_ok]
  by_cases h56 : h.payload_length < 56#usize
  · have hn : h.payload_length.val < 56 := by scalar_tac
    simp only [h56, ↓reduceIte]
    simp only [hdr, hn, ↓reduceIte, List.length_singleton] at hlen ⊢
    step as ⟨ i, hi ⟩
    have hi' : i.val = h.payload_length.val := by rw [hi, cast_u8, ofNat8_val]; omega
    step as ⟨ i1, hi1 ⟩
    step as ⟨ out1, hout1 ⟩
    refine ⟨rfl, ?_⟩
    rw [hout1, Slice.set_val_eq]
    show out.val.set 0 i1 = _
    rw [set_zero_eq hlen,
      show i1 = ofNat8 (kind.offset + h.payload_length.val) from eq_ofNat8 (by omega)]
    rfl
  · have hn : ¬ h.payload_length.val < 56 := by scalar_tac
    simp only [h56, ↓reduceIte]
    simp only [hdr, hn, ↓reduceIte, List.length_cons] at hlen ⊢
    step as ⟨ len, hlen' ⟩
    step as ⟨ i, hi ⟩
    step as ⟨ i1, hi1 ⟩
    have h8 := digits_length_le (n := h.payload_length.val) (k := System.Platform.numBits / 8) (by
      have := usize_lt h.payload_length
      rcases System.Platform.numBits_eq with h | h <;> rw [h] at this ⊢ <;> omega)
    have hb := System.Platform.numBits_eq
    have hi1' : i1.val = (digits h.payload_length.val).length := by
      rw [hi1, cast_u8, ofNat8_val, hlen']; omega
    step as ⟨ i2, hi2 ⟩
    step as ⟨ out1, hout1 ⟩
    have hout1' : out1.val = ofNat8 (kind.offset + 55 + (digits h.payload_length.val).length) ::
        out.val.drop 1 := by
      rw [hout1, Slice.set_val_eq]
      show out.val.set 0 i2 = _
      rw [set_zero_eq (show 1 ≤ out.length by omega), 
        show i2 = ofNat8 (kind.offset + 55 + (digits h.payload_length.val).length) from
          eq_ofNat8 (by omega)]
    have hl1 : out1.length = out.length := by
      show List.length _ = List.length _
      rw [hout1', List.length_cons, List.length_drop]
      exact Nat.sub_add_cancel (show 1 ≤ out.length by omega)
    step as ⟨ i3, hi3 ⟩
    step as ⟨ bytes, back, hbytes, hblen, hback ⟩
    have h1 : (1#usize).val = 1 := rfl
    have hblen' : len.val = bytes.length := by
      show _ = List.length _
      rw [hbytes, slice_eq, List.length_drop, List.length_take]
      show _ = min i3.val out1.length - _
      omega
    step with encode_to_loop.spec h.payload_length len bytes 0#usize hblen' (by omega)
      (Nat.zero_le _) (by simp) as ⟨ bytes1, hbytes1 ⟩
    step as ⟨ i4, hi4 ⟩
    refine ⟨by omega, ?_⟩
    have hd := hasDigits_digits (n := h.payload_length.val) (by omega)
    rw [hback, Slice.setSlice!_val, hbytes1, hlen', ← hd.digits_eq, setSlice_eq _ _ _ (by
      show _ ≤ out1.length
      have : (1#usize).val = 1 := rfl
      omega), hout1']
    simp [Nat.add_comm]

end Librlp.Proofs
