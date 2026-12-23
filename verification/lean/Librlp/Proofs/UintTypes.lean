module
public import Librlp.Proofs.Uint
@[expose] public section

/-!
# The six integer types

The proof of `u64`, for each width. Only three things differ: `u8` needs no cast to a byte, EthLib
has no 128-bit integer, and the width of `usize` depends on the platform. The model of
`usize::decode` is the one of a 64-bit target, since `usize::BITS` is a constant of the compiled
code, so its theorem has that hypothesis.
-/

open Aeneas Aeneas.Std Result
open EthLib.Serialization.Rlp
open librlp
open Librlp.StdModel (byte u8 byteArray)

set_option maxRecDepth 2048

namespace Librlp.Proofs

/-- A byte is `ofNat8` of its value. -/
theorem u8_eq (b : Std.U8) : b = ofNat8 b.val := eq_ofNat8 (Nat.mod_eq_of_lt b.hBounds).symm

/-! u8 `u8` -/

theorem U8.leading_zeros_val (x : Std.U8) (h : x.val ≠ 0) :
    (core.num.U8.leading_zeros x).val = 8 - Nat.log 2 x.val - 1 := by
  show (BitVec.ofNat 32 (BitVec.leadingZeros x.bv)).toNat = _
  rw [leadingZeros_eq _ h, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by simp only [UScalarTy.U8_numBits_eq]; omega)

theorem U8.encoded_length.spec (x : Std.U8) :
    U8.Insts.LibrlpEncodeRlpEncode.encoded_length x ⦃ n => n.val = (uintEnc x.val).length ⦄ := by
  unfold U8.Insts.LibrlpEncodeRlpEncode.encoded_length
  by_cases h : x < 128#u8
  · have h' : x.val < 0x80 := by scalar_tac
    simp [h, uintEnc_length, h']
  · have h' : ¬ x.val < 0x80 := by scalar_tac
    simp only [h, ↓reduceIte, lift, bind_ok]
    have hz := U8.leading_zeros_val x (by omega)
    obtain ⟨h1, -, h3⟩ := digits_of_leading_zeros (w := 8) (by omega) x.hBounds (by decide) hz
    have hb : (core.num.U8.BITS).val = 8 := by simp
    step as ⟨ i1, hi1 ⟩
    · omega
    step as ⟨ i2, hi2 ⟩
    have hi2' : i2.val = (digits x.val).length := by rw [hi2, hi1]; exact h1
    step as ⟨ k, hk ⟩
    rw [hk, U32.cast_Usize_val_eq]
    exact uint_length_eq h' hi2'

theorem U8.encode_to_vec.spec (x : Std.U8) (out : alloc.vec.Vec Std.U8)
    (h : out.val.length + (uintEnc x.val).length ≤ Usize.max) :
    U8.Insts.LibrlpEncodeRlpEncode.encode_to_vec x out ⦃ out' =>
      out'.val = out.val ++ uintEnc x.val ⦄ := by
  rw [uintEnc_length] at h
  unfold U8.Insts.LibrlpEncodeRlpEncode.encode_to_vec
  by_cases h0 : x = 0#u8
  · have h0' : x.val = 0 := by scalar_tac
    simp only [h0', Nat.reduceLT, ↓reduceIte] at h
    simp only [h0, ↓reduceIte]
    step as ⟨ out', hout ⟩
    simp [hout, uintEnc]
  have h0' : ¬ x.val = 0 := by scalar_tac
  by_cases h80 : x < 128#u8
  · have h80' : x.val < 0x80 := by scalar_tac
    simp only [h80', ↓reduceIte] at h
    simp only [h0, h80, ↓reduceIte]
    step as ⟨ out', hout ⟩
    rw [hout, uintEnc, ite_eq_right h0', ite_eq_left h80', ← u8_eq]
  · have h80' : ¬ x.val < 0x80 := by scalar_tac
    simp only [h80', ↓reduceIte] at h
    simp only [h0, h80, ↓reduceIte, lift, bind_ok]
    have hz := U8.leading_zeros_val x h0'
    obtain ⟨-, h2, h3⟩ := digits_of_leading_zeros (w := 8) h0' x.hBounds (by decide) hz
    have hd := hasDigits_digits h0'
    have hbe : (core.num.U8.to_be_bytes x).val = beDigits 1 x.val := by
      unfold core.num.U8.to_be_bytes
      rw [Array.from_val]
      exact toBEBytes_eq 1 x.bv rfl
    have hbl : (core.num.U8.to_be_bytes x).to_slice.length = 1 := by
      rw [Array.length_to_slice]; rfl
    step as ⟨ i1, hi1 ⟩
    have hi1' : (UScalar.cast .Usize i1).val = 1 - (digits x.val).length := by
      rw [U32.cast_Usize_val_eq, hi1]; exact h2
    step as ⟨ s, hs, _ ⟩
    have hs' : s.val = digits x.val := by
      rw [hs, Array.val_to_slice, hbe, hi1', hd.drop_beDigits h3]
    have hsl : (UScalar.cast .U8 s.len).val = (digits x.val).length := by
      rw [cast_u8, ofNat8_val, Slice.len_val, Slice.length, hs']; omega
    step as ⟨ i4, hi4 ⟩
    step as ⟨ out1, hout1 ⟩
    have hout1l : out1.val.length = out.val.length + 1 := by rw [hout1, List.length_append]; rfl
    have hsl' : s.length = (digits x.val).length := congrArg List.length hs'
    step as ⟨ out', hout ⟩
    rw [hout, hout1, hs', uintEnc, ite_eq_right h0', ite_eq_right h80', List.append_assoc,
      show i4 = ofNat8 (0x80 + (digits x.val).length) from eq_ofNat8 (by
        rw [hi4, hsl]
        show 128 + _ = _ % 256
        omega)]
    rfl

/-- The loop of `encode_to_slice` writes the digits from position `i` on. -/
theorem U8.encode_to_slice_loop.spec (x : Std.U8) (k : Std.Usize) (bytes : Slice Std.U8)
    (i : Std.Usize) (hk : k.val = bytes.length) (hk8 : 8 * k.val ≤ 8) (hi : i.val ≤ k.val)
    (hv : bytes.val.take i.val = (beDigits k.val x.val).take i.val) :
    U8.Insts.LibrlpEncodeRlpEncode.encode_to_slice_loop x k bytes i ⦃ r =>
      r.val = beDigits k.val x.val ⦄ := by
  rw [U8.Insts.LibrlpEncodeRlpEncode.encode_to_slice_loop]
  by_cases h : i < k
  · have h' : i.val < k.val := by scalar_tac
    simp only [h, ↓reduceIte]
    step as ⟨ i1, hi1 ⟩
    step as ⟨ i2, hi2 ⟩
    step as ⟨ i3, hi3 ⟩
    step with U8.ShiftRight_spec x i3 (by omega) as ⟨ i4, hi4, _ ⟩
    step as ⟨ s, hs ⟩
    step as ⟨ i6, hi6 ⟩
    have hd : i4 = (beDigits k.val x.val)[i.val]'(by simpa using h') := by
      rw [u8_eq i4, hi4, beDigits_getElem_shift h', hi3, hi2, hi1]
    apply U8.encode_to_slice_loop.spec x k s i6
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

theorem U8.encode_to_slice.spec (x : Std.U8) (out : Slice Std.U8)
    (h : (uintEnc x.val).length ≤ out.val.length) :
    U8.Insts.LibrlpEncodeRlpEncode.encode_to_slice x out ⦃ n out' =>
      n.val = (uintEnc x.val).length ∧
        out'.val = uintEnc x.val ++ out.val.drop (uintEnc x.val).length ⦄ := by
  rw [uintEnc_length] at h ⊢
  unfold U8.Insts.LibrlpEncodeRlpEncode.encode_to_slice
  by_cases h0 : x = 0#u8
  · have h0' : x.val = 0 := by scalar_tac
    simp only [h0', Nat.reduceLT, ↓reduceIte] at h ⊢
    simp only [h0, ↓reduceIte]
    step as ⟨ out1, hout ⟩
    refine ⟨rfl, ?_⟩
    rw [hout, Slice.set_val_eq]
    exact set_zero_eq h _
  have h0' : ¬ x.val = 0 := by scalar_tac
  by_cases h80 : x < 128#u8
  · have h80' : x.val < 0x80 := by scalar_tac
    simp only [h80', ↓reduceIte] at h ⊢
    simp only [h0, h80, ↓reduceIte]
    step as ⟨ out1, hout ⟩
    refine ⟨rfl, ?_⟩
    rw [hout, Slice.set_val_eq, uintEnc, ite_eq_right h0', ite_eq_left h80', ← u8_eq]
    exact set_zero_eq h _
  · have h80' : ¬ x.val < 0x80 := by scalar_tac
    simp only [h80', ↓reduceIte] at h ⊢
    simp only [h0, h80, ↓reduceIte, lift, bind_ok]
    have hz := U8.leading_zeros_val x h0'
    obtain ⟨h1, -, h3⟩ := digits_of_leading_zeros (w := 8) h0' x.hBounds (by decide) hz
    have hd := hasDigits_digits h0'
    have hb : (core.num.U8.BITS).val = 8 := by simp
    step as ⟨ i1, hi1 ⟩
    · omega
    step as ⟨ i2, hi2 ⟩
    have hi2' : i2.val = (digits x.val).length := by rw [hi2, hi1]; exact h1
    have hlen : (UScalar.cast .Usize i2).val = (digits x.val).length := by
      rw [U32.cast_Usize_val_eq, hi2']
    generalize UScalar.cast .Usize i2 = len at *
    have hlen8 : (UScalar.cast .U8 len).val = (digits x.val).length := by
      rw [cast_u8, ofNat8_val, hlen]; omega
    step as ⟨ i4, hi4 ⟩
    step as ⟨ out1, hout1 ⟩
    have hout1' : out1.val = ofNat8 (0x80 + (digits x.val).length) :: out.val.drop 1 := by
      rw [hout1, Slice.set_val_eq]
      show out.val.set 0 i4 = _
      rw [set_zero_eq (by omega), show i4 = ofNat8 (0x80 + (digits x.val).length) from
        eq_ofNat8 (by
          rw [hi4, hlen8]
          show 128 + _ = _ % 256
          omega)]
    have hout1l : out1.length = out.val.length := by
      show List.length _ = _
      rw [hout1', List.length_cons, List.length_drop]
      omega
    step as ⟨ i5, hi5 ⟩
    step as ⟨ bytes, back, hbytes, _, hback ⟩
    have h1v : (1#usize).val = 1 := rfl
    have hbl : len.val = bytes.length := by
      show _ = List.length _
      rw [hbytes, slice_eq, List.length_drop, List.length_take]
      show _ = min i5.val out1.length - _
      omega
    step with U8.encode_to_slice_loop.spec x len bytes 0#usize hbl (by omega) (Nat.zero_le _)
      (by simp) as ⟨ bytes1, hbytes1 ⟩
    step as ⟨ i6, hi6 ⟩
    refine ⟨by omega, ?_⟩
    rw [hback, Slice.setSlice!_val, hbytes1, hlen, ← hd.digits_eq, setSlice_eq _ _ _ (by
      show _ ≤ out1.length
      omega), hout1', uintEnc, ite_eq_right h0', ite_eq_right h80']
    simp [Nat.add_comm]

/-- **`u8` encodes as EthLib's scalar.** -/
theorem U8.encodes : Encodes Spec.u8 U8.Insts.LibrlpEncodeRlpEncode := by
  have hx : ∀ (x : Std.U8) e, Enc (Spec.u8.toItem x) e → e = uintEnc x.val := fun x e h =>
    Enc.scalar_eq h (Nat.lt_of_lt_of_le x.hBounds (Nat.pow_le_pow_right (by omega) (by decide)))
  refine Encodes.of_provided ?_ ?_ ?_ ?_ ?_ (fun _ => rfl) (fun _ _ => rfl)
  · intro x e h _
    rw [hx x e h]
    exact U8.encoded_length.spec x
  · intro x e _ _
    simp [encode.RlpEncode.ENCODED_LEN.default]
  · intro x e b h hr
    rw [hx x e h] at hr ⊢
    show U8.Insts.LibrlpEncodeRlpEncode.encode x b ⦃ _ ⦄
    unfold U8.Insts.LibrlpEncodeRlpEncode.encode buf.RlpBuf.payload_mut
    simp only [bind_ok]
    unfold Room at hr
    step with U8.encode_to_vec.spec x b.data (by omega) as ⟨ v, hv ⟩
    exact appends_data b v _ hv
  · intro x e out h ho
    rw [hx x e h] at ho ⊢
    exact U8.encode_to_vec.spec x out ho
  · intro x e out h ho
    rw [hx x e h] at ho ⊢
    exact U8.encode_to_slice.spec x out ho

/-- **`u8` decodes as EthLib's scalar below 2^8.** -/
theorem U8.decodes : Decodes Spec.u8 U8.Insts.LibrlpDecodeRlpDecode := by
  intro buf
  show U8.Insts.LibrlpDecodeRlpDecode.decode buf ⦃ _ ⦄
  unfold U8.Insts.LibrlpDecodeRlpDecode.decode
  have hlist : ∀ xs v, Spec.u8.ofItem (.list xs) ≠ .ok v := by
    intro xs v h
    cases h
  -- The value that EthLib gives to a payload.
  have hof : ∀ (d : List Std.U8) (v : Std.U8), Spec.u8.ofItem (.bytes (byteArray d)) = .ok v ↔
      (Item.bytes (byteArray d)).toScalarBelow (8 * 1) = .ok v.val := by
    intro d v
    have hu : Spec.u8.ofItem (.bytes (byteArray d)) =
        (fun x : UInt8 => (⟨x.toBitVec⟩ : Std.U8)) <$>
          ((Item.bytes (byteArray d)).toScalarBelow 8 >>= fun n => .ok (UInt8.ofNat n)) := rfl
    rw [hu]
    cases ht : (Item.bytes (byteArray d)).toScalarBelow 8 with
    | error e => simp [Functor.map, Except.map, Bind.bind, Except.bind]
    | ok n =>
      have hn := (Item.eq_scalar_of_toScalarBelow ht).2
      simp only [Functor.map, Except.map, Bind.bind, Except.bind, Except.ok.injEq]
      have hv : (⟨(UInt8.ofNat n).toBitVec⟩ : Std.U8).val = n := by
        show (UInt8.ofNat n).toNat = n
        exact UInt8.toNat_ofNat_of_lt' hn
      constructor
      · intro h
        rw [← h, hv]
      · intro h
        exact UScalar.eq_of_val_eq (hv.trans h)
  step as ⟨ r, rest, hr ⟩
  cases r with
  | Err e =>
    reduce_try
    exact DecodePost.of_string_err hr hlist
  | Ok d =>
    reduce_try
    step with uint_from_payload.spec 1#usize d (by decide) as ⟨ r1, hr1 ⟩
    cases r1 with
    | Err e =>
      reduce_try
      refine DecodePost.of_string hr fun v => ?_
      rw [hof, toScalarBelow_iff]
      constructor
      · intro h; exact absurd ⟨h.1, h.2.1⟩ hr1
      · intro h; cases h
    | Ok n =>
      reduce_try
      simp only [lift, bind_ok, WP.spec_ok, WP.uncurry'_pair]
      refine DecodePost.of_string hr fun v => ?_
      rw [hof, toScalarBelow_iff]
      obtain ⟨h1, h2, h3⟩ := hr1
      have hn : n.val < 2 ^ 8 := by
        rw [h3, show 2 ^ 8 = 256 ^ 1 by decide]
        exact Nat.lt_of_lt_of_le (beValue_lt _) (Nat.pow_le_pow_right (by omega) h2)
      have hc : (UScalar.cast .U8 n).val = beValue 0 d.val := by
        rw [UScalar.cast_val_eq, ← h3]
        exact Nat.mod_eq_of_lt hn
      constructor
      · intro h
        congr 1
        exact UScalar.eq_of_val_eq (hc.trans h.2.2.symm)
      · intro h
        cases h
        exact ⟨h1, h2, hc⟩

/-! u16 `u16` -/

theorem U16.leading_zeros_val (x : Std.U16) (h : x.val ≠ 0) :
    (core.num.U16.leading_zeros x).val = 16 - Nat.log 2 x.val - 1 := by
  show (BitVec.ofNat 32 (BitVec.leadingZeros x.bv)).toNat = _
  rw [leadingZeros_eq _ h, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by simp only [UScalarTy.U16_numBits_eq]; omega)

theorem U16.encoded_length.spec (x : Std.U16) :
    U16.Insts.LibrlpEncodeRlpEncode.encoded_length x ⦃ n => n.val = (uintEnc x.val).length ⦄ := by
  unfold U16.Insts.LibrlpEncodeRlpEncode.encoded_length
  by_cases h : x < 128#u16
  · have h' : x.val < 0x80 := by scalar_tac
    simp [h, uintEnc_length, h']
  · have h' : ¬ x.val < 0x80 := by scalar_tac
    simp only [h, ↓reduceIte, lift, bind_ok]
    have hz := U16.leading_zeros_val x (by omega)
    obtain ⟨h1, -, h3⟩ := digits_of_leading_zeros (w := 16) (by omega) x.hBounds (by decide) hz
    have hb : (core.num.U16.BITS).val = 16 := by simp
    step as ⟨ i1, hi1 ⟩
    · omega
    step as ⟨ i2, hi2 ⟩
    have hi2' : i2.val = (digits x.val).length := by rw [hi2, hi1]; exact h1
    step as ⟨ k, hk ⟩
    rw [hk, U32.cast_Usize_val_eq]
    exact uint_length_eq h' hi2'

theorem U16.encode_to_vec.spec (x : Std.U16) (out : alloc.vec.Vec Std.U8)
    (h : out.val.length + (uintEnc x.val).length ≤ Usize.max) :
    U16.Insts.LibrlpEncodeRlpEncode.encode_to_vec x out ⦃ out' =>
      out'.val = out.val ++ uintEnc x.val ⦄ := by
  rw [uintEnc_length] at h
  unfold U16.Insts.LibrlpEncodeRlpEncode.encode_to_vec
  by_cases h0 : x = 0#u16
  · have h0' : x.val = 0 := by scalar_tac
    simp only [h0', Nat.reduceLT, ↓reduceIte] at h
    simp only [h0, ↓reduceIte]
    step as ⟨ out', hout ⟩
    simp [hout, uintEnc]
  have h0' : ¬ x.val = 0 := by scalar_tac
  by_cases h80 : x < 128#u16
  · have h80' : x.val < 0x80 := by scalar_tac
    simp only [h80', ↓reduceIte] at h
    simp only [h0, h80, ↓reduceIte, lift, bind_ok]
    step as ⟨ out', hout ⟩
    rw [hout, uintEnc, ite_eq_right h0', ite_eq_left h80', cast_u8]
  · have h80' : ¬ x.val < 0x80 := by scalar_tac
    simp only [h80', ↓reduceIte] at h
    simp only [h0, h80, ↓reduceIte, lift, bind_ok]
    have hz := U16.leading_zeros_val x h0'
    obtain ⟨-, h2, h3⟩ := digits_of_leading_zeros (w := 16) h0' x.hBounds (by decide) hz
    have hd := hasDigits_digits h0'
    have hbe : (core.num.U16.to_be_bytes x).val = beDigits 2 x.val := by
      unfold core.num.U16.to_be_bytes
      rw [Array.from_val]
      exact toBEBytes_eq 2 x.bv rfl
    have hbl : (core.num.U16.to_be_bytes x).to_slice.length = 2 := by
      rw [Array.length_to_slice]; rfl
    step as ⟨ i1, hi1 ⟩
    have hi1' : (UScalar.cast .Usize i1).val = 2 - (digits x.val).length := by
      rw [U32.cast_Usize_val_eq, hi1]; exact h2
    step as ⟨ s, hs, _ ⟩
    have hs' : s.val = digits x.val := by
      rw [hs, Array.val_to_slice, hbe, hi1', hd.drop_beDigits h3]
    have hsl : (UScalar.cast .U8 s.len).val = (digits x.val).length := by
      rw [cast_u8, ofNat8_val, Slice.len_val, Slice.length, hs']; omega
    step as ⟨ i4, hi4 ⟩
    step as ⟨ out1, hout1 ⟩
    have hout1l : out1.val.length = out.val.length + 1 := by rw [hout1, List.length_append]; rfl
    have hsl' : s.length = (digits x.val).length := congrArg List.length hs'
    step as ⟨ out', hout ⟩
    rw [hout, hout1, hs', uintEnc, ite_eq_right h0', ite_eq_right h80', List.append_assoc,
      show i4 = ofNat8 (0x80 + (digits x.val).length) from eq_ofNat8 (by
        rw [hi4, hsl]
        show 128 + _ = _ % 256
        omega)]
    rfl

/-- The loop of `encode_to_slice` writes the digits from position `i` on. -/
theorem U16.encode_to_slice_loop.spec (x : Std.U16) (k : Std.Usize) (bytes : Slice Std.U8)
    (i : Std.Usize) (hk : k.val = bytes.length) (hk8 : 8 * k.val ≤ 16) (hi : i.val ≤ k.val)
    (hv : bytes.val.take i.val = (beDigits k.val x.val).take i.val) :
    U16.Insts.LibrlpEncodeRlpEncode.encode_to_slice_loop x k bytes i ⦃ r =>
      r.val = beDigits k.val x.val ⦄ := by
  rw [U16.Insts.LibrlpEncodeRlpEncode.encode_to_slice_loop]
  by_cases h : i < k
  · have h' : i.val < k.val := by scalar_tac
    simp only [h, ↓reduceIte, lift, bind_ok]
    step as ⟨ i1, hi1 ⟩
    step as ⟨ i2, hi2 ⟩
    step as ⟨ i3, hi3 ⟩
    step with U16.ShiftRight_spec x i3 (by omega) as ⟨ i4, hi4, _ ⟩
    step as ⟨ s, hs ⟩
    step as ⟨ i6, hi6 ⟩
    have hd : UScalar.cast .U8 i4 = (beDigits k.val x.val)[i.val]'(by simpa using h') := by
      rw [cast_u8, hi4, beDigits_getElem_shift h', hi3, hi2, hi1]
    apply U16.encode_to_slice_loop.spec x k s i6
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

theorem U16.encode_to_slice.spec (x : Std.U16) (out : Slice Std.U8)
    (h : (uintEnc x.val).length ≤ out.val.length) :
    U16.Insts.LibrlpEncodeRlpEncode.encode_to_slice x out ⦃ n out' =>
      n.val = (uintEnc x.val).length ∧
        out'.val = uintEnc x.val ++ out.val.drop (uintEnc x.val).length ⦄ := by
  rw [uintEnc_length] at h ⊢
  unfold U16.Insts.LibrlpEncodeRlpEncode.encode_to_slice
  by_cases h0 : x = 0#u16
  · have h0' : x.val = 0 := by scalar_tac
    simp only [h0', Nat.reduceLT, ↓reduceIte] at h ⊢
    simp only [h0, ↓reduceIte]
    step as ⟨ out1, hout ⟩
    refine ⟨rfl, ?_⟩
    rw [hout, Slice.set_val_eq]
    exact set_zero_eq h _
  have h0' : ¬ x.val = 0 := by scalar_tac
  by_cases h80 : x < 128#u16
  · have h80' : x.val < 0x80 := by scalar_tac
    simp only [h80', ↓reduceIte] at h ⊢
    simp only [h0, h80, ↓reduceIte, lift, bind_ok]
    step as ⟨ out1, hout ⟩
    refine ⟨rfl, ?_⟩
    rw [hout, Slice.set_val_eq, uintEnc, ite_eq_right h0', ite_eq_left h80', cast_u8]
    exact set_zero_eq h _
  · have h80' : ¬ x.val < 0x80 := by scalar_tac
    simp only [h80', ↓reduceIte] at h ⊢
    simp only [h0, h80, ↓reduceIte, lift, bind_ok]
    have hz := U16.leading_zeros_val x h0'
    obtain ⟨h1, -, h3⟩ := digits_of_leading_zeros (w := 16) h0' x.hBounds (by decide) hz
    have hd := hasDigits_digits h0'
    have hb : (core.num.U16.BITS).val = 16 := by simp
    step as ⟨ i1, hi1 ⟩
    · omega
    step as ⟨ i2, hi2 ⟩
    have hi2' : i2.val = (digits x.val).length := by rw [hi2, hi1]; exact h1
    have hlen : (UScalar.cast .Usize i2).val = (digits x.val).length := by
      rw [U32.cast_Usize_val_eq, hi2']
    generalize UScalar.cast .Usize i2 = len at *
    have hlen8 : (UScalar.cast .U8 len).val = (digits x.val).length := by
      rw [cast_u8, ofNat8_val, hlen]; omega
    step as ⟨ i4, hi4 ⟩
    step as ⟨ out1, hout1 ⟩
    have hout1' : out1.val = ofNat8 (0x80 + (digits x.val).length) :: out.val.drop 1 := by
      rw [hout1, Slice.set_val_eq]
      show out.val.set 0 i4 = _
      rw [set_zero_eq (by omega), show i4 = ofNat8 (0x80 + (digits x.val).length) from
        eq_ofNat8 (by
          rw [hi4, hlen8]
          show 128 + _ = _ % 256
          omega)]
    have hout1l : out1.length = out.val.length := by
      show List.length _ = _
      rw [hout1', List.length_cons, List.length_drop]
      omega
    step as ⟨ i5, hi5 ⟩
    step as ⟨ bytes, back, hbytes, _, hback ⟩
    have h1v : (1#usize).val = 1 := rfl
    have hbl : len.val = bytes.length := by
      show _ = List.length _
      rw [hbytes, slice_eq, List.length_drop, List.length_take]
      show _ = min i5.val out1.length - _
      omega
    step with U16.encode_to_slice_loop.spec x len bytes 0#usize hbl (by omega) (Nat.zero_le _)
      (by simp) as ⟨ bytes1, hbytes1 ⟩
    step as ⟨ i6, hi6 ⟩
    refine ⟨by omega, ?_⟩
    rw [hback, Slice.setSlice!_val, hbytes1, hlen, ← hd.digits_eq, setSlice_eq _ _ _ (by
      show _ ≤ out1.length
      omega), hout1', uintEnc, ite_eq_right h0', ite_eq_right h80']
    simp [Nat.add_comm]

/-- **`u16` encodes as EthLib's scalar.** -/
theorem U16.encodes : Encodes Spec.u16 U16.Insts.LibrlpEncodeRlpEncode := by
  have hx : ∀ (x : Std.U16) e, Enc (Spec.u16.toItem x) e → e = uintEnc x.val := fun x e h =>
    Enc.scalar_eq h (Nat.lt_of_lt_of_le x.hBounds (Nat.pow_le_pow_right (by omega) (by decide)))
  refine Encodes.of_provided ?_ ?_ ?_ ?_ ?_ (fun _ => rfl) (fun _ _ => rfl)
  · intro x e h _
    rw [hx x e h]
    exact U16.encoded_length.spec x
  · intro x e _ _
    simp [encode.RlpEncode.ENCODED_LEN.default]
  · intro x e b h hr
    rw [hx x e h] at hr ⊢
    show U16.Insts.LibrlpEncodeRlpEncode.encode x b ⦃ _ ⦄
    unfold U16.Insts.LibrlpEncodeRlpEncode.encode buf.RlpBuf.payload_mut
    simp only [bind_ok]
    unfold Room at hr
    step with U16.encode_to_vec.spec x b.data (by omega) as ⟨ v, hv ⟩
    exact appends_data b v _ hv
  · intro x e out h ho
    rw [hx x e h] at ho ⊢
    exact U16.encode_to_vec.spec x out ho
  · intro x e out h ho
    rw [hx x e h] at ho ⊢
    exact U16.encode_to_slice.spec x out ho

/-- **`u16` decodes as EthLib's scalar below 2^16.** -/
theorem U16.decodes : Decodes Spec.u16 U16.Insts.LibrlpDecodeRlpDecode := by
  intro buf
  show U16.Insts.LibrlpDecodeRlpDecode.decode buf ⦃ _ ⦄
  unfold U16.Insts.LibrlpDecodeRlpDecode.decode
  have hlist : ∀ xs v, Spec.u16.ofItem (.list xs) ≠ .ok v := by
    intro xs v h
    cases h
  -- The value that EthLib gives to a payload.
  have hof : ∀ (d : List Std.U8) (v : Std.U16), Spec.u16.ofItem (.bytes (byteArray d)) = .ok v ↔
      (Item.bytes (byteArray d)).toScalarBelow (8 * 2) = .ok v.val := by
    intro d v
    have hu : Spec.u16.ofItem (.bytes (byteArray d)) =
        (fun x : UInt16 => (⟨x.toBitVec⟩ : Std.U16)) <$>
          ((Item.bytes (byteArray d)).toScalarBelow 16 >>= fun n => .ok (UInt16.ofNat n)) := rfl
    rw [hu]
    cases ht : (Item.bytes (byteArray d)).toScalarBelow 16 with
    | error e => simp [Functor.map, Except.map, Bind.bind, Except.bind]
    | ok n =>
      have hn := (Item.eq_scalar_of_toScalarBelow ht).2
      simp only [Functor.map, Except.map, Bind.bind, Except.bind, Except.ok.injEq]
      have hv : (⟨(UInt16.ofNat n).toBitVec⟩ : Std.U16).val = n := by
        show (UInt16.ofNat n).toNat = n
        exact UInt16.toNat_ofNat_of_lt' hn
      constructor
      · intro h
        rw [← h, hv]
      · intro h
        exact UScalar.eq_of_val_eq (hv.trans h)
  step as ⟨ r, rest, hr ⟩
  cases r with
  | Err e =>
    reduce_try
    exact DecodePost.of_string_err hr hlist
  | Ok d =>
    reduce_try
    step with uint_from_payload.spec 2#usize d (by decide) as ⟨ r1, hr1 ⟩
    cases r1 with
    | Err e =>
      reduce_try
      refine DecodePost.of_string hr fun v => ?_
      rw [hof, toScalarBelow_iff]
      constructor
      · intro h; exact absurd ⟨h.1, h.2.1⟩ hr1
      · intro h; cases h
    | Ok n =>
      reduce_try
      simp only [lift, bind_ok, WP.spec_ok, WP.uncurry'_pair]
      refine DecodePost.of_string hr fun v => ?_
      rw [hof, toScalarBelow_iff]
      obtain ⟨h1, h2, h3⟩ := hr1
      have hn : n.val < 2 ^ 16 := by
        rw [h3, show 2 ^ 16 = 256 ^ 2 by decide]
        exact Nat.lt_of_lt_of_le (beValue_lt _) (Nat.pow_le_pow_right (by omega) h2)
      have hc : (UScalar.cast .U16 n).val = beValue 0 d.val := by
        rw [UScalar.cast_val_eq, ← h3]
        exact Nat.mod_eq_of_lt hn
      constructor
      · intro h
        congr 1
        exact UScalar.eq_of_val_eq (hc.trans h.2.2.symm)
      · intro h
        cases h
        exact ⟨h1, h2, hc⟩

/-! u32 `u32` -/

theorem U32.leading_zeros_val (x : Std.U32) (h : x.val ≠ 0) :
    (core.num.U32.leading_zeros x).val = 32 - Nat.log 2 x.val - 1 := by
  show (BitVec.ofNat 32 (BitVec.leadingZeros x.bv)).toNat = _
  rw [leadingZeros_eq _ h, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by simp only [UScalarTy.U32_numBits_eq]; omega)

theorem U32.encoded_length.spec (x : Std.U32) :
    U32.Insts.LibrlpEncodeRlpEncode.encoded_length x ⦃ n => n.val = (uintEnc x.val).length ⦄ := by
  unfold U32.Insts.LibrlpEncodeRlpEncode.encoded_length
  by_cases h : x < 128#u32
  · have h' : x.val < 0x80 := by scalar_tac
    simp [h, uintEnc_length, h']
  · have h' : ¬ x.val < 0x80 := by scalar_tac
    simp only [h, ↓reduceIte, lift, bind_ok]
    have hz := U32.leading_zeros_val x (by omega)
    obtain ⟨h1, -, h3⟩ := digits_of_leading_zeros (w := 32) (by omega) x.hBounds (by decide) hz
    have hb : (core.num.U32.BITS).val = 32 := by simp
    step as ⟨ i1, hi1 ⟩
    · omega
    step as ⟨ i2, hi2 ⟩
    have hi2' : i2.val = (digits x.val).length := by rw [hi2, hi1]; exact h1
    step as ⟨ k, hk ⟩
    rw [hk, U32.cast_Usize_val_eq]
    exact uint_length_eq h' hi2'

theorem U32.encode_to_vec.spec (x : Std.U32) (out : alloc.vec.Vec Std.U8)
    (h : out.val.length + (uintEnc x.val).length ≤ Usize.max) :
    U32.Insts.LibrlpEncodeRlpEncode.encode_to_vec x out ⦃ out' =>
      out'.val = out.val ++ uintEnc x.val ⦄ := by
  rw [uintEnc_length] at h
  unfold U32.Insts.LibrlpEncodeRlpEncode.encode_to_vec
  by_cases h0 : x = 0#u32
  · have h0' : x.val = 0 := by scalar_tac
    simp only [h0', Nat.reduceLT, ↓reduceIte] at h
    simp only [h0, ↓reduceIte]
    step as ⟨ out', hout ⟩
    simp [hout, uintEnc]
  have h0' : ¬ x.val = 0 := by scalar_tac
  by_cases h80 : x < 128#u32
  · have h80' : x.val < 0x80 := by scalar_tac
    simp only [h80', ↓reduceIte] at h
    simp only [h0, h80, ↓reduceIte, lift, bind_ok]
    step as ⟨ out', hout ⟩
    rw [hout, uintEnc, ite_eq_right h0', ite_eq_left h80', cast_u8]
  · have h80' : ¬ x.val < 0x80 := by scalar_tac
    simp only [h80', ↓reduceIte] at h
    simp only [h0, h80, ↓reduceIte, lift, bind_ok]
    have hz := U32.leading_zeros_val x h0'
    obtain ⟨-, h2, h3⟩ := digits_of_leading_zeros (w := 32) h0' x.hBounds (by decide) hz
    have hd := hasDigits_digits h0'
    have hbe : (core.num.U32.to_be_bytes x).val = beDigits 4 x.val := by
      unfold core.num.U32.to_be_bytes
      rw [Array.from_val]
      exact toBEBytes_eq 4 x.bv rfl
    have hbl : (core.num.U32.to_be_bytes x).to_slice.length = 4 := by
      rw [Array.length_to_slice]; rfl
    step as ⟨ i1, hi1 ⟩
    have hi1' : (UScalar.cast .Usize i1).val = 4 - (digits x.val).length := by
      rw [U32.cast_Usize_val_eq, hi1]; exact h2
    step as ⟨ s, hs, _ ⟩
    have hs' : s.val = digits x.val := by
      rw [hs, Array.val_to_slice, hbe, hi1', hd.drop_beDigits h3]
    have hsl : (UScalar.cast .U8 s.len).val = (digits x.val).length := by
      rw [cast_u8, ofNat8_val, Slice.len_val, Slice.length, hs']; omega
    step as ⟨ i4, hi4 ⟩
    step as ⟨ out1, hout1 ⟩
    have hout1l : out1.val.length = out.val.length + 1 := by rw [hout1, List.length_append]; rfl
    have hsl' : s.length = (digits x.val).length := congrArg List.length hs'
    step as ⟨ out', hout ⟩
    rw [hout, hout1, hs', uintEnc, ite_eq_right h0', ite_eq_right h80', List.append_assoc,
      show i4 = ofNat8 (0x80 + (digits x.val).length) from eq_ofNat8 (by
        rw [hi4, hsl]
        show 128 + _ = _ % 256
        omega)]
    rfl

/-- The loop of `encode_to_slice` writes the digits from position `i` on. -/
theorem U32.encode_to_slice_loop.spec (x : Std.U32) (k : Std.Usize) (bytes : Slice Std.U8)
    (i : Std.Usize) (hk : k.val = bytes.length) (hk8 : 8 * k.val ≤ 32) (hi : i.val ≤ k.val)
    (hv : bytes.val.take i.val = (beDigits k.val x.val).take i.val) :
    U32.Insts.LibrlpEncodeRlpEncode.encode_to_slice_loop x k bytes i ⦃ r =>
      r.val = beDigits k.val x.val ⦄ := by
  rw [U32.Insts.LibrlpEncodeRlpEncode.encode_to_slice_loop]
  by_cases h : i < k
  · have h' : i.val < k.val := by scalar_tac
    simp only [h, ↓reduceIte, lift, bind_ok]
    step as ⟨ i1, hi1 ⟩
    step as ⟨ i2, hi2 ⟩
    step as ⟨ i3, hi3 ⟩
    step with U32.ShiftRight_spec x i3 (by omega) as ⟨ i4, hi4, _ ⟩
    step as ⟨ s, hs ⟩
    step as ⟨ i6, hi6 ⟩
    have hd : UScalar.cast .U8 i4 = (beDigits k.val x.val)[i.val]'(by simpa using h') := by
      rw [cast_u8, hi4, beDigits_getElem_shift h', hi3, hi2, hi1]
    apply U32.encode_to_slice_loop.spec x k s i6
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

theorem U32.encode_to_slice.spec (x : Std.U32) (out : Slice Std.U8)
    (h : (uintEnc x.val).length ≤ out.val.length) :
    U32.Insts.LibrlpEncodeRlpEncode.encode_to_slice x out ⦃ n out' =>
      n.val = (uintEnc x.val).length ∧
        out'.val = uintEnc x.val ++ out.val.drop (uintEnc x.val).length ⦄ := by
  rw [uintEnc_length] at h ⊢
  unfold U32.Insts.LibrlpEncodeRlpEncode.encode_to_slice
  by_cases h0 : x = 0#u32
  · have h0' : x.val = 0 := by scalar_tac
    simp only [h0', Nat.reduceLT, ↓reduceIte] at h ⊢
    simp only [h0, ↓reduceIte]
    step as ⟨ out1, hout ⟩
    refine ⟨rfl, ?_⟩
    rw [hout, Slice.set_val_eq]
    exact set_zero_eq h _
  have h0' : ¬ x.val = 0 := by scalar_tac
  by_cases h80 : x < 128#u32
  · have h80' : x.val < 0x80 := by scalar_tac
    simp only [h80', ↓reduceIte] at h ⊢
    simp only [h0, h80, ↓reduceIte, lift, bind_ok]
    step as ⟨ out1, hout ⟩
    refine ⟨rfl, ?_⟩
    rw [hout, Slice.set_val_eq, uintEnc, ite_eq_right h0', ite_eq_left h80', cast_u8]
    exact set_zero_eq h _
  · have h80' : ¬ x.val < 0x80 := by scalar_tac
    simp only [h80', ↓reduceIte] at h ⊢
    simp only [h0, h80, ↓reduceIte, lift, bind_ok]
    have hz := U32.leading_zeros_val x h0'
    obtain ⟨h1, -, h3⟩ := digits_of_leading_zeros (w := 32) h0' x.hBounds (by decide) hz
    have hd := hasDigits_digits h0'
    have hb : (core.num.U32.BITS).val = 32 := by simp
    step as ⟨ i1, hi1 ⟩
    · omega
    step as ⟨ i2, hi2 ⟩
    have hi2' : i2.val = (digits x.val).length := by rw [hi2, hi1]; exact h1
    have hlen : (UScalar.cast .Usize i2).val = (digits x.val).length := by
      rw [U32.cast_Usize_val_eq, hi2']
    generalize UScalar.cast .Usize i2 = len at *
    have hlen8 : (UScalar.cast .U8 len).val = (digits x.val).length := by
      rw [cast_u8, ofNat8_val, hlen]; omega
    step as ⟨ i4, hi4 ⟩
    step as ⟨ out1, hout1 ⟩
    have hout1' : out1.val = ofNat8 (0x80 + (digits x.val).length) :: out.val.drop 1 := by
      rw [hout1, Slice.set_val_eq]
      show out.val.set 0 i4 = _
      rw [set_zero_eq (by omega), show i4 = ofNat8 (0x80 + (digits x.val).length) from
        eq_ofNat8 (by
          rw [hi4, hlen8]
          show 128 + _ = _ % 256
          omega)]
    have hout1l : out1.length = out.val.length := by
      show List.length _ = _
      rw [hout1', List.length_cons, List.length_drop]
      omega
    step as ⟨ i5, hi5 ⟩
    step as ⟨ bytes, back, hbytes, _, hback ⟩
    have h1v : (1#usize).val = 1 := rfl
    have hbl : len.val = bytes.length := by
      show _ = List.length _
      rw [hbytes, slice_eq, List.length_drop, List.length_take]
      show _ = min i5.val out1.length - _
      omega
    step with U32.encode_to_slice_loop.spec x len bytes 0#usize hbl (by omega) (Nat.zero_le _)
      (by simp) as ⟨ bytes1, hbytes1 ⟩
    step as ⟨ i6, hi6 ⟩
    refine ⟨by omega, ?_⟩
    rw [hback, Slice.setSlice!_val, hbytes1, hlen, ← hd.digits_eq, setSlice_eq _ _ _ (by
      show _ ≤ out1.length
      omega), hout1', uintEnc, ite_eq_right h0', ite_eq_right h80']
    simp [Nat.add_comm]

/-- **`u32` encodes as EthLib's scalar.** -/
theorem U32.encodes : Encodes Spec.u32 U32.Insts.LibrlpEncodeRlpEncode := by
  have hx : ∀ (x : Std.U32) e, Enc (Spec.u32.toItem x) e → e = uintEnc x.val := fun x e h =>
    Enc.scalar_eq h (Nat.lt_of_lt_of_le x.hBounds (Nat.pow_le_pow_right (by omega) (by decide)))
  refine Encodes.of_provided ?_ ?_ ?_ ?_ ?_ (fun _ => rfl) (fun _ _ => rfl)
  · intro x e h _
    rw [hx x e h]
    exact U32.encoded_length.spec x
  · intro x e _ _
    simp [encode.RlpEncode.ENCODED_LEN.default]
  · intro x e b h hr
    rw [hx x e h] at hr ⊢
    show U32.Insts.LibrlpEncodeRlpEncode.encode x b ⦃ _ ⦄
    unfold U32.Insts.LibrlpEncodeRlpEncode.encode buf.RlpBuf.payload_mut
    simp only [bind_ok]
    unfold Room at hr
    step with U32.encode_to_vec.spec x b.data (by omega) as ⟨ v, hv ⟩
    exact appends_data b v _ hv
  · intro x e out h ho
    rw [hx x e h] at ho ⊢
    exact U32.encode_to_vec.spec x out ho
  · intro x e out h ho
    rw [hx x e h] at ho ⊢
    exact U32.encode_to_slice.spec x out ho

/-- **`u32` decodes as EthLib's scalar below 2^32.** -/
theorem U32.decodes : Decodes Spec.u32 U32.Insts.LibrlpDecodeRlpDecode := by
  intro buf
  show U32.Insts.LibrlpDecodeRlpDecode.decode buf ⦃ _ ⦄
  unfold U32.Insts.LibrlpDecodeRlpDecode.decode
  have hlist : ∀ xs v, Spec.u32.ofItem (.list xs) ≠ .ok v := by
    intro xs v h
    cases h
  -- The value that EthLib gives to a payload.
  have hof : ∀ (d : List Std.U8) (v : Std.U32), Spec.u32.ofItem (.bytes (byteArray d)) = .ok v ↔
      (Item.bytes (byteArray d)).toScalarBelow (8 * 4) = .ok v.val := by
    intro d v
    have hu : Spec.u32.ofItem (.bytes (byteArray d)) =
        (fun x : UInt32 => (⟨x.toBitVec⟩ : Std.U32)) <$>
          ((Item.bytes (byteArray d)).toScalarBelow 32 >>= fun n => .ok (UInt32.ofNat n)) := rfl
    rw [hu]
    cases ht : (Item.bytes (byteArray d)).toScalarBelow 32 with
    | error e => simp [Functor.map, Except.map, Bind.bind, Except.bind]
    | ok n =>
      have hn := (Item.eq_scalar_of_toScalarBelow ht).2
      simp only [Functor.map, Except.map, Bind.bind, Except.bind, Except.ok.injEq]
      have hv : (⟨(UInt32.ofNat n).toBitVec⟩ : Std.U32).val = n := by
        show (UInt32.ofNat n).toNat = n
        exact UInt32.toNat_ofNat_of_lt' hn
      constructor
      · intro h
        rw [← h, hv]
      · intro h
        exact UScalar.eq_of_val_eq (hv.trans h)
  step as ⟨ r, rest, hr ⟩
  cases r with
  | Err e =>
    reduce_try
    exact DecodePost.of_string_err hr hlist
  | Ok d =>
    reduce_try
    step with uint_from_payload.spec 4#usize d (by decide) as ⟨ r1, hr1 ⟩
    cases r1 with
    | Err e =>
      reduce_try
      refine DecodePost.of_string hr fun v => ?_
      rw [hof, toScalarBelow_iff]
      constructor
      · intro h; exact absurd ⟨h.1, h.2.1⟩ hr1
      · intro h; cases h
    | Ok n =>
      reduce_try
      simp only [lift, bind_ok, WP.spec_ok, WP.uncurry'_pair]
      refine DecodePost.of_string hr fun v => ?_
      rw [hof, toScalarBelow_iff]
      obtain ⟨h1, h2, h3⟩ := hr1
      have hn : n.val < 2 ^ 32 := by
        rw [h3, show 2 ^ 32 = 256 ^ 4 by decide]
        exact Nat.lt_of_lt_of_le (beValue_lt _) (Nat.pow_le_pow_right (by omega) h2)
      have hc : (UScalar.cast .U32 n).val = beValue 0 d.val := by
        rw [UScalar.cast_val_eq, ← h3]
        exact Nat.mod_eq_of_lt hn
      constructor
      · intro h
        congr 1
        exact UScalar.eq_of_val_eq (hc.trans h.2.2.symm)
      · intro h
        cases h
        exact ⟨h1, h2, hc⟩

/-! ## `u64` -/

theorem U64.leading_zeros_val (x : Std.U64) (h : x.val ≠ 0) :
    (core.num.U64.leading_zeros x).val = 64 - Nat.log 2 x.val - 1 := by
  show (BitVec.ofNat 32 (BitVec.leadingZeros x.bv)).toNat = _
  rw [leadingZeros_eq _ h, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by simp only [UScalarTy.U64_numBits_eq]; omega)

theorem U64.encoded_length.spec (x : Std.U64) :
    U64.Insts.LibrlpEncodeRlpEncode.encoded_length x ⦃ n => n.val = (uintEnc x.val).length ⦄ := by
  unfold U64.Insts.LibrlpEncodeRlpEncode.encoded_length
  by_cases h : x < 128#u64
  · have h' : x.val < 0x80 := by scalar_tac
    simp [h, uintEnc_length, h']
  · have h' : ¬ x.val < 0x80 := by scalar_tac
    simp only [h, ↓reduceIte, lift, bind_ok]
    have hz := U64.leading_zeros_val x (by omega)
    obtain ⟨h1, -, h3⟩ := digits_of_leading_zeros (w := 64) (by omega) x.hBounds (by decide) hz
    have hb : (core.num.U64.BITS).val = 64 := by simp
    step as ⟨ i1, hi1 ⟩
    · omega
    step as ⟨ i2, hi2 ⟩
    have hi2' : i2.val = (digits x.val).length := by rw [hi2, hi1]; exact h1
    step as ⟨ k, hk ⟩
    rw [hk, U32.cast_Usize_val_eq]
    exact uint_length_eq h' hi2'

theorem U64.encode_to_vec.spec (x : Std.U64) (out : alloc.vec.Vec Std.U8)
    (h : out.val.length + (uintEnc x.val).length ≤ Usize.max) :
    U64.Insts.LibrlpEncodeRlpEncode.encode_to_vec x out ⦃ out' =>
      out'.val = out.val ++ uintEnc x.val ⦄ := by
  rw [uintEnc_length] at h
  unfold U64.Insts.LibrlpEncodeRlpEncode.encode_to_vec
  by_cases h0 : x = 0#u64
  · have h0' : x.val = 0 := by scalar_tac
    simp only [h0', Nat.reduceLT, ↓reduceIte] at h
    simp only [h0, ↓reduceIte]
    step as ⟨ out', hout ⟩
    simp [hout, uintEnc]
  have h0' : ¬ x.val = 0 := by scalar_tac
  by_cases h80 : x < 128#u64
  · have h80' : x.val < 0x80 := by scalar_tac
    simp only [h80', ↓reduceIte] at h
    simp only [h0, h80, ↓reduceIte, lift, bind_ok]
    step as ⟨ out', hout ⟩
    rw [hout, uintEnc, ite_eq_right h0', ite_eq_left h80', cast_u8]
  · have h80' : ¬ x.val < 0x80 := by scalar_tac
    simp only [h80', ↓reduceIte] at h
    simp only [h0, h80, ↓reduceIte, lift, bind_ok]
    have hz := U64.leading_zeros_val x h0'
    obtain ⟨-, h2, h3⟩ := digits_of_leading_zeros (w := 64) h0' x.hBounds (by decide) hz
    have hd := hasDigits_digits h0'
    have hbe : (core.num.U64.to_be_bytes x).val = beDigits 8 x.val := by
      unfold core.num.U64.to_be_bytes
      rw [Array.from_val]
      exact toBEBytes_eq 8 x.bv rfl
    have hbl : (core.num.U64.to_be_bytes x).to_slice.length = 8 := by
      rw [Array.length_to_slice]; rfl
    step as ⟨ i1, hi1 ⟩
    have hi1' : (UScalar.cast .Usize i1).val = 8 - (digits x.val).length := by
      rw [U32.cast_Usize_val_eq, hi1]; exact h2
    step as ⟨ s, hs, _ ⟩
    have hs' : s.val = digits x.val := by
      rw [hs, Array.val_to_slice, hbe, hi1', hd.drop_beDigits h3]
    have hsl : (UScalar.cast .U8 s.len).val = (digits x.val).length := by
      rw [cast_u8, ofNat8_val, Slice.len_val, Slice.length, hs']; omega
    step as ⟨ i4, hi4 ⟩
    step as ⟨ out1, hout1 ⟩
    have hout1l : out1.val.length = out.val.length + 1 := by rw [hout1, List.length_append]; rfl
    have hsl' : s.length = (digits x.val).length := congrArg List.length hs'
    step as ⟨ out', hout ⟩
    rw [hout, hout1, hs', uintEnc, ite_eq_right h0', ite_eq_right h80', List.append_assoc,
      show i4 = ofNat8 (0x80 + (digits x.val).length) from eq_ofNat8 (by
        rw [hi4, hsl]
        show 128 + _ = _ % 256
        omega)]
    rfl

/-- The loop of `encode_to_slice` writes the digits from position `i` on. -/
theorem U64.encode_to_slice_loop.spec (x : Std.U64) (k : Std.Usize) (bytes : Slice Std.U8)
    (i : Std.Usize) (hk : k.val = bytes.length) (hk8 : 8 * k.val ≤ 64) (hi : i.val ≤ k.val)
    (hv : bytes.val.take i.val = (beDigits k.val x.val).take i.val) :
    U64.Insts.LibrlpEncodeRlpEncode.encode_to_slice_loop x k bytes i ⦃ r =>
      r.val = beDigits k.val x.val ⦄ := by
  rw [U64.Insts.LibrlpEncodeRlpEncode.encode_to_slice_loop]
  by_cases h : i < k
  · have h' : i.val < k.val := by scalar_tac
    simp only [h, ↓reduceIte, lift, bind_ok]
    step as ⟨ i1, hi1 ⟩
    step as ⟨ i2, hi2 ⟩
    step as ⟨ i3, hi3 ⟩
    step with U64.ShiftRight_spec x i3 (by omega) as ⟨ i4, hi4, _ ⟩
    step as ⟨ s, hs ⟩
    step as ⟨ i6, hi6 ⟩
    have hd : UScalar.cast .U8 i4 = (beDigits k.val x.val)[i.val]'(by simpa using h') := by
      rw [cast_u8, hi4, beDigits_getElem_shift h', hi3, hi2, hi1]
    apply U64.encode_to_slice_loop.spec x k s i6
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

theorem U64.encode_to_slice.spec (x : Std.U64) (out : Slice Std.U8)
    (h : (uintEnc x.val).length ≤ out.val.length) :
    U64.Insts.LibrlpEncodeRlpEncode.encode_to_slice x out ⦃ n out' =>
      n.val = (uintEnc x.val).length ∧
        out'.val = uintEnc x.val ++ out.val.drop (uintEnc x.val).length ⦄ := by
  rw [uintEnc_length] at h ⊢
  unfold U64.Insts.LibrlpEncodeRlpEncode.encode_to_slice
  by_cases h0 : x = 0#u64
  · have h0' : x.val = 0 := by scalar_tac
    simp only [h0', Nat.reduceLT, ↓reduceIte] at h ⊢
    simp only [h0, ↓reduceIte]
    step as ⟨ out1, hout ⟩
    refine ⟨rfl, ?_⟩
    rw [hout, Slice.set_val_eq]
    exact set_zero_eq h _
  have h0' : ¬ x.val = 0 := by scalar_tac
  by_cases h80 : x < 128#u64
  · have h80' : x.val < 0x80 := by scalar_tac
    simp only [h80', ↓reduceIte] at h ⊢
    simp only [h0, h80, ↓reduceIte, lift, bind_ok]
    step as ⟨ out1, hout ⟩
    refine ⟨rfl, ?_⟩
    rw [hout, Slice.set_val_eq, uintEnc, ite_eq_right h0', ite_eq_left h80', cast_u8]
    exact set_zero_eq h _
  · have h80' : ¬ x.val < 0x80 := by scalar_tac
    simp only [h80', ↓reduceIte] at h ⊢
    simp only [h0, h80, ↓reduceIte, lift, bind_ok]
    have hz := U64.leading_zeros_val x h0'
    obtain ⟨h1, -, h3⟩ := digits_of_leading_zeros (w := 64) h0' x.hBounds (by decide) hz
    have hd := hasDigits_digits h0'
    have hb : (core.num.U64.BITS).val = 64 := by simp
    step as ⟨ i1, hi1 ⟩
    · omega
    step as ⟨ i2, hi2 ⟩
    have hi2' : i2.val = (digits x.val).length := by rw [hi2, hi1]; exact h1
    have hlen : (UScalar.cast .Usize i2).val = (digits x.val).length := by
      rw [U32.cast_Usize_val_eq, hi2']
    generalize UScalar.cast .Usize i2 = len at *
    have hlen8 : (UScalar.cast .U8 len).val = (digits x.val).length := by
      rw [cast_u8, ofNat8_val, hlen]; omega
    step as ⟨ i4, hi4 ⟩
    step as ⟨ out1, hout1 ⟩
    have hout1' : out1.val = ofNat8 (0x80 + (digits x.val).length) :: out.val.drop 1 := by
      rw [hout1, Slice.set_val_eq]
      show out.val.set 0 i4 = _
      rw [set_zero_eq (by omega), show i4 = ofNat8 (0x80 + (digits x.val).length) from
        eq_ofNat8 (by
          rw [hi4, hlen8]
          show 128 + _ = _ % 256
          omega)]
    have hout1l : out1.length = out.val.length := by
      show List.length _ = _
      rw [hout1', List.length_cons, List.length_drop]
      omega
    step as ⟨ i5, hi5 ⟩
    step as ⟨ bytes, back, hbytes, _, hback ⟩
    have h1v : (1#usize).val = 1 := rfl
    have hbl : len.val = bytes.length := by
      show _ = List.length _
      rw [hbytes, slice_eq, List.length_drop, List.length_take]
      show _ = min i5.val out1.length - _
      omega
    step with U64.encode_to_slice_loop.spec x len bytes 0#usize hbl (by omega) (Nat.zero_le _)
      (by simp) as ⟨ bytes1, hbytes1 ⟩
    step as ⟨ i6, hi6 ⟩
    refine ⟨by omega, ?_⟩
    rw [hback, Slice.setSlice!_val, hbytes1, hlen, ← hd.digits_eq, setSlice_eq _ _ _ (by
      show _ ≤ out1.length
      omega), hout1', uintEnc, ite_eq_right h0', ite_eq_right h80']
    simp [Nat.add_comm]

/-- **`u64` encodes as EthLib's scalar.** -/
theorem U64.encodes : Encodes Spec.u64 U64.Insts.LibrlpEncodeRlpEncode := by
  have hx : ∀ (x : Std.U64) e, Enc (Spec.u64.toItem x) e → e = uintEnc x.val := fun x e h =>
    Enc.scalar_eq h (Nat.lt_of_lt_of_le x.hBounds (Nat.pow_le_pow_right (by omega) (by decide)))
  refine Encodes.of_provided ?_ ?_ ?_ ?_ ?_ (fun _ => rfl) (fun _ _ => rfl)
  · intro x e h _
    rw [hx x e h]
    exact U64.encoded_length.spec x
  · intro x e _ _
    simp [encode.RlpEncode.ENCODED_LEN.default]
  · intro x e b h hr
    rw [hx x e h] at hr ⊢
    show U64.Insts.LibrlpEncodeRlpEncode.encode x b ⦃ _ ⦄
    unfold U64.Insts.LibrlpEncodeRlpEncode.encode buf.RlpBuf.payload_mut
    simp only [bind_ok]
    unfold Room at hr
    step with U64.encode_to_vec.spec x b.data (by omega) as ⟨ v, hv ⟩
    exact appends_data b v _ hv
  · intro x e out h ho
    rw [hx x e h] at ho ⊢
    exact U64.encode_to_vec.spec x out ho
  · intro x e out h ho
    rw [hx x e h] at ho ⊢
    exact U64.encode_to_slice.spec x out ho

/-- **`u64` decodes as EthLib's scalar below 2^64.** -/
theorem U64.decodes : Decodes Spec.u64 U64.Insts.LibrlpDecodeRlpDecode := by
  intro buf
  show U64.Insts.LibrlpDecodeRlpDecode.decode buf ⦃ _ ⦄
  unfold U64.Insts.LibrlpDecodeRlpDecode.decode
  have hlist : ∀ xs v, Spec.u64.ofItem (.list xs) ≠ .ok v := by
    intro xs v h
    cases h
  -- The value that EthLib gives to a payload.
  have hof : ∀ (d : List Std.U8) (v : Std.U64), Spec.u64.ofItem (.bytes (byteArray d)) = .ok v ↔
      (Item.bytes (byteArray d)).toScalarBelow (8 * 8) = .ok v.val := by
    intro d v
    have hu : Spec.u64.ofItem (.bytes (byteArray d)) =
        (fun x : UInt64 => (⟨x.toBitVec⟩ : Std.U64)) <$>
          ((Item.bytes (byteArray d)).toScalarBelow 64 >>= fun n => .ok (UInt64.ofNat n)) := rfl
    rw [hu]
    cases ht : (Item.bytes (byteArray d)).toScalarBelow 64 with
    | error e => simp [Functor.map, Except.map, Bind.bind, Except.bind]
    | ok n =>
      have hn := (Item.eq_scalar_of_toScalarBelow ht).2
      simp only [Functor.map, Except.map, Bind.bind, Except.bind, Except.ok.injEq]
      have hv : (⟨(UInt64.ofNat n).toBitVec⟩ : Std.U64).val = n := by
        show (UInt64.ofNat n).toNat = n
        exact UInt64.toNat_ofNat_of_lt' hn
      constructor
      · intro h
        rw [← h, hv]
      · intro h
        exact UScalar.eq_of_val_eq (hv.trans h)
  step as ⟨ r, rest, hr ⟩
  cases r with
  | Err e =>
    reduce_try
    exact DecodePost.of_string_err hr hlist
  | Ok d =>
    reduce_try
    step with uint_from_payload.spec 8#usize d (by decide) as ⟨ r1, hr1 ⟩
    cases r1 with
    | Err e =>
      reduce_try
      refine DecodePost.of_string hr fun v => ?_
      rw [hof, toScalarBelow_iff]
      constructor
      · intro h; exact absurd ⟨h.1, h.2.1⟩ hr1
      · intro h; cases h
    | Ok n =>
      reduce_try
      simp only [lift, bind_ok, WP.spec_ok, WP.uncurry'_pair]
      refine DecodePost.of_string hr fun v => ?_
      rw [hof, toScalarBelow_iff]
      obtain ⟨h1, h2, h3⟩ := hr1
      have hn : n.val < 2 ^ 64 := by
        rw [h3, show 2 ^ 64 = 256 ^ 8 by decide]
        exact Nat.lt_of_lt_of_le (beValue_lt _) (Nat.pow_le_pow_right (by omega) h2)
      have hc : (UScalar.cast .U64 n).val = beValue 0 d.val := by
        rw [UScalar.cast_val_eq, ← h3]
        exact Nat.mod_eq_of_lt hn
      constructor
      · intro h
        congr 1
        exact UScalar.eq_of_val_eq (hc.trans h.2.2.symm)
      · intro h
        cases h
        exact ⟨h1, h2, hc⟩

/-! u128 `u128` -/

theorem U128.leading_zeros_val (x : Std.U128) (h : x.val ≠ 0) :
    (core.num.U128.leading_zeros x).val = 128 - Nat.log 2 x.val - 1 := by
  show (BitVec.ofNat 32 (BitVec.leadingZeros x.bv)).toNat = _
  rw [leadingZeros_eq _ h, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by simp only [UScalarTy.U128_numBits_eq]; omega)

theorem U128.encoded_length.spec (x : Std.U128) :
    U128.Insts.LibrlpEncodeRlpEncode.encoded_length x ⦃ n => n.val = (uintEnc x.val).length ⦄ := by
  unfold U128.Insts.LibrlpEncodeRlpEncode.encoded_length
  by_cases h : x < 128#u128
  · have h' : x.val < 0x80 := by scalar_tac
    simp [h, uintEnc_length, h']
  · have h' : ¬ x.val < 0x80 := by scalar_tac
    simp only [h, ↓reduceIte, lift, bind_ok]
    have hz := U128.leading_zeros_val x (by omega)
    obtain ⟨h1, -, h3⟩ := digits_of_leading_zeros (w := 128) (by omega) x.hBounds (by decide) hz
    have hb : (core.num.U128.BITS).val = 128 := by simp
    step as ⟨ i1, hi1 ⟩
    · omega
    step as ⟨ i2, hi2 ⟩
    have hi2' : i2.val = (digits x.val).length := by rw [hi2, hi1]; exact h1
    step as ⟨ k, hk ⟩
    rw [hk, U32.cast_Usize_val_eq]
    exact uint_length_eq h' hi2'

theorem U128.encode_to_vec.spec (x : Std.U128) (out : alloc.vec.Vec Std.U8)
    (h : out.val.length + (uintEnc x.val).length ≤ Usize.max) :
    U128.Insts.LibrlpEncodeRlpEncode.encode_to_vec x out ⦃ out' =>
      out'.val = out.val ++ uintEnc x.val ⦄ := by
  rw [uintEnc_length] at h
  unfold U128.Insts.LibrlpEncodeRlpEncode.encode_to_vec
  by_cases h0 : x = 0#u128
  · have h0' : x.val = 0 := by scalar_tac
    simp only [h0', Nat.reduceLT, ↓reduceIte] at h
    simp only [h0, ↓reduceIte]
    step as ⟨ out', hout ⟩
    simp [hout, uintEnc]
  have h0' : ¬ x.val = 0 := by scalar_tac
  by_cases h80 : x < 128#u128
  · have h80' : x.val < 0x80 := by scalar_tac
    simp only [h80', ↓reduceIte] at h
    simp only [h0, h80, ↓reduceIte, lift, bind_ok]
    step as ⟨ out', hout ⟩
    rw [hout, uintEnc, ite_eq_right h0', ite_eq_left h80', cast_u8]
  · have h80' : ¬ x.val < 0x80 := by scalar_tac
    simp only [h80', ↓reduceIte] at h
    simp only [h0, h80, ↓reduceIte, lift, bind_ok]
    have hz := U128.leading_zeros_val x h0'
    obtain ⟨-, h2, h3⟩ := digits_of_leading_zeros (w := 128) h0' x.hBounds (by decide) hz
    have hd := hasDigits_digits h0'
    have hbe : (core.num.U128.to_be_bytes x).val = beDigits 16 x.val := by
      unfold core.num.U128.to_be_bytes
      rw [Array.from_val]
      exact toBEBytes_eq 16 x.bv rfl
    have hbl : (core.num.U128.to_be_bytes x).to_slice.length = 16 := by
      rw [Array.length_to_slice]; rfl
    step as ⟨ i1, hi1 ⟩
    have hi1' : (UScalar.cast .Usize i1).val = 16 - (digits x.val).length := by
      rw [U32.cast_Usize_val_eq, hi1]; exact h2
    step as ⟨ s, hs, _ ⟩
    have hs' : s.val = digits x.val := by
      rw [hs, Array.val_to_slice, hbe, hi1', hd.drop_beDigits h3]
    have hsl : (UScalar.cast .U8 s.len).val = (digits x.val).length := by
      rw [cast_u8, ofNat8_val, Slice.len_val, Slice.length, hs']; omega
    step as ⟨ i4, hi4 ⟩
    step as ⟨ out1, hout1 ⟩
    have hout1l : out1.val.length = out.val.length + 1 := by rw [hout1, List.length_append]; rfl
    have hsl' : s.length = (digits x.val).length := congrArg List.length hs'
    step as ⟨ out', hout ⟩
    rw [hout, hout1, hs', uintEnc, ite_eq_right h0', ite_eq_right h80', List.append_assoc,
      show i4 = ofNat8 (0x80 + (digits x.val).length) from eq_ofNat8 (by
        rw [hi4, hsl]
        show 128 + _ = _ % 256
        omega)]
    rfl

/-- The loop of `encode_to_slice` writes the digits from position `i` on. -/
theorem U128.encode_to_slice_loop.spec (x : Std.U128) (k : Std.Usize) (bytes : Slice Std.U8)
    (i : Std.Usize) (hk : k.val = bytes.length) (hk8 : 8 * k.val ≤ 128) (hi : i.val ≤ k.val)
    (hv : bytes.val.take i.val = (beDigits k.val x.val).take i.val) :
    U128.Insts.LibrlpEncodeRlpEncode.encode_to_slice_loop x k bytes i ⦃ r =>
      r.val = beDigits k.val x.val ⦄ := by
  rw [U128.Insts.LibrlpEncodeRlpEncode.encode_to_slice_loop]
  by_cases h : i < k
  · have h' : i.val < k.val := by scalar_tac
    simp only [h, ↓reduceIte, lift, bind_ok]
    step as ⟨ i1, hi1 ⟩
    step as ⟨ i2, hi2 ⟩
    step as ⟨ i3, hi3 ⟩
    step with U128.ShiftRight_spec x i3 (by omega) as ⟨ i4, hi4, _ ⟩
    step as ⟨ s, hs ⟩
    step as ⟨ i6, hi6 ⟩
    have hd : UScalar.cast .U8 i4 = (beDigits k.val x.val)[i.val]'(by simpa using h') := by
      rw [cast_u8, hi4, beDigits_getElem_shift h', hi3, hi2, hi1]
    apply U128.encode_to_slice_loop.spec x k s i6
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

theorem U128.encode_to_slice.spec (x : Std.U128) (out : Slice Std.U8)
    (h : (uintEnc x.val).length ≤ out.val.length) :
    U128.Insts.LibrlpEncodeRlpEncode.encode_to_slice x out ⦃ n out' =>
      n.val = (uintEnc x.val).length ∧
        out'.val = uintEnc x.val ++ out.val.drop (uintEnc x.val).length ⦄ := by
  rw [uintEnc_length] at h ⊢
  unfold U128.Insts.LibrlpEncodeRlpEncode.encode_to_slice
  by_cases h0 : x = 0#u128
  · have h0' : x.val = 0 := by scalar_tac
    simp only [h0', Nat.reduceLT, ↓reduceIte] at h ⊢
    simp only [h0, ↓reduceIte]
    step as ⟨ out1, hout ⟩
    refine ⟨rfl, ?_⟩
    rw [hout, Slice.set_val_eq]
    exact set_zero_eq h _
  have h0' : ¬ x.val = 0 := by scalar_tac
  by_cases h80 : x < 128#u128
  · have h80' : x.val < 0x80 := by scalar_tac
    simp only [h80', ↓reduceIte] at h ⊢
    simp only [h0, h80, ↓reduceIte, lift, bind_ok]
    step as ⟨ out1, hout ⟩
    refine ⟨rfl, ?_⟩
    rw [hout, Slice.set_val_eq, uintEnc, ite_eq_right h0', ite_eq_left h80', cast_u8]
    exact set_zero_eq h _
  · have h80' : ¬ x.val < 0x80 := by scalar_tac
    simp only [h80', ↓reduceIte] at h ⊢
    simp only [h0, h80, ↓reduceIte, lift, bind_ok]
    have hz := U128.leading_zeros_val x h0'
    obtain ⟨h1, -, h3⟩ := digits_of_leading_zeros (w := 128) h0' x.hBounds (by decide) hz
    have hd := hasDigits_digits h0'
    have hb : (core.num.U128.BITS).val = 128 := by simp
    step as ⟨ i1, hi1 ⟩
    · omega
    step as ⟨ i2, hi2 ⟩
    have hi2' : i2.val = (digits x.val).length := by rw [hi2, hi1]; exact h1
    have hlen : (UScalar.cast .Usize i2).val = (digits x.val).length := by
      rw [U32.cast_Usize_val_eq, hi2']
    generalize UScalar.cast .Usize i2 = len at *
    have hlen8 : (UScalar.cast .U8 len).val = (digits x.val).length := by
      rw [cast_u8, ofNat8_val, hlen]; omega
    step as ⟨ i4, hi4 ⟩
    step as ⟨ out1, hout1 ⟩
    have hout1' : out1.val = ofNat8 (0x80 + (digits x.val).length) :: out.val.drop 1 := by
      rw [hout1, Slice.set_val_eq]
      show out.val.set 0 i4 = _
      rw [set_zero_eq (by omega), show i4 = ofNat8 (0x80 + (digits x.val).length) from
        eq_ofNat8 (by
          rw [hi4, hlen8]
          show 128 + _ = _ % 256
          omega)]
    have hout1l : out1.length = out.val.length := by
      show List.length _ = _
      rw [hout1', List.length_cons, List.length_drop]
      omega
    step as ⟨ i5, hi5 ⟩
    step as ⟨ bytes, back, hbytes, _, hback ⟩
    have h1v : (1#usize).val = 1 := rfl
    have hbl : len.val = bytes.length := by
      show _ = List.length _
      rw [hbytes, slice_eq, List.length_drop, List.length_take]
      show _ = min i5.val out1.length - _
      omega
    step with U128.encode_to_slice_loop.spec x len bytes 0#usize hbl (by omega) (Nat.zero_le _)
      (by simp) as ⟨ bytes1, hbytes1 ⟩
    step as ⟨ i6, hi6 ⟩
    refine ⟨by omega, ?_⟩
    rw [hback, Slice.setSlice!_val, hbytes1, hlen, ← hd.digits_eq, setSlice_eq _ _ _ (by
      show _ ≤ out1.length
      omega), hout1', uintEnc, ite_eq_right h0', ite_eq_right h80']
    simp [Nat.add_comm]

/-- **`u128` encodes as EthLib's scalar.** -/
theorem U128.encodes : Encodes Spec.u128 U128.Insts.LibrlpEncodeRlpEncode := by
  have hx : ∀ (x : Std.U128) e, Enc (Spec.u128.toItem x) e → e = uintEnc x.val := fun x e h =>
    Enc.scalar_eq h (Nat.lt_of_lt_of_le x.hBounds (Nat.pow_le_pow_right (by omega) (by decide)))
  refine Encodes.of_provided ?_ ?_ ?_ ?_ ?_ (fun _ => rfl) (fun _ _ => rfl)
  · intro x e h _
    rw [hx x e h]
    exact U128.encoded_length.spec x
  · intro x e _ _
    simp [encode.RlpEncode.ENCODED_LEN.default]
  · intro x e b h hr
    rw [hx x e h] at hr ⊢
    show U128.Insts.LibrlpEncodeRlpEncode.encode x b ⦃ _ ⦄
    unfold U128.Insts.LibrlpEncodeRlpEncode.encode buf.RlpBuf.payload_mut
    simp only [bind_ok]
    unfold Room at hr
    step with U128.encode_to_vec.spec x b.data (by omega) as ⟨ v, hv ⟩
    exact appends_data b v _ hv
  · intro x e out h ho
    rw [hx x e h] at ho ⊢
    exact U128.encode_to_vec.spec x out ho
  · intro x e out h ho
    rw [hx x e h] at ho ⊢
    exact U128.encode_to_slice.spec x out ho

/-- **`u128` decodes as EthLib's scalar below 2^128.** -/
theorem U128.decodes : Decodes Spec.u128 U128.Insts.LibrlpDecodeRlpDecode := by
  intro buf
  show U128.Insts.LibrlpDecodeRlpDecode.decode buf ⦃ _ ⦄
  unfold U128.Insts.LibrlpDecodeRlpDecode.decode
  have hlist : ∀ xs v, Spec.u128.ofItem (.list xs) ≠ .ok v := by
    intro xs v h
    cases h
  -- The value that EthLib gives to a payload.
  have hof : ∀ (d : List Std.U8) (v : Std.U128), Spec.u128.ofItem (.bytes (byteArray d)) = .ok v ↔
      (Item.bytes (byteArray d)).toScalarBelow (8 * 16) = .ok v.val := by
    intro d v
    have hu : Spec.u128.ofItem (.bytes (byteArray d)) =
        ((Item.bytes (byteArray d)).toScalarBelow 128 >>= fun n =>
          .ok (⟨BitVec.ofNat _ n⟩ : Std.U128)) := rfl
    rw [hu]
    cases ht : (Item.bytes (byteArray d)).toScalarBelow 128 with
    | error e => simp [Bind.bind, Except.bind]
    | ok n =>
      have hn := (Item.eq_scalar_of_toScalarBelow ht).2
      simp only [Bind.bind, Except.bind, Except.ok.injEq]
      have hv : (⟨BitVec.ofNat _ n⟩ : Std.U128).val = n := by
        show (BitVec.ofNat _ n).toNat = n
        rw [BitVec.toNat_ofNat]
        exact Nat.mod_eq_of_lt hn
      constructor
      · intro h
        rw [← h, hv]
      · intro h
        exact UScalar.eq_of_val_eq (hv.trans h)
  step as ⟨ r, rest, hr ⟩
  cases r with
  | Err e =>
    reduce_try
    exact DecodePost.of_string_err hr hlist
  | Ok d =>
    reduce_try
    step with uint_from_payload.spec 16#usize d (by decide) as ⟨ r1, hr1 ⟩
    cases r1 with
    | Err e =>
      refine DecodePost.of_string hr fun v => ?_
      rw [hof, toScalarBelow_iff]
      constructor
      · intro h; exact absurd ⟨h.1, h.2.1⟩ hr1
      · intro h; cases h
    | Ok n =>
      refine DecodePost.of_string hr fun v => ?_
      rw [hof, toScalarBelow_iff]
      obtain ⟨h1, h2, h3⟩ := hr1
      constructor
      · intro h
        congr 1
        exact UScalar.eq_of_val_eq (h3.trans h.2.2.symm)
      · intro h
        cases h
        exact ⟨h1, h2, h3⟩

/-! usize `usize` -/

theorem numBits_cases : System.Platform.numBits % 8 = 0 ∧ 32 ≤ System.Platform.numBits ∧
    System.Platform.numBits ≤ 64 := by
  rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide

theorem Usize.encoded_length.spec (x : Std.Usize) :
    Usize.Insts.LibrlpEncodeRlpEncode.encoded_length x ⦃ n => n.val = (uintEnc x.val).length ⦄ := by
  unfold Usize.Insts.LibrlpEncodeRlpEncode.encoded_length
  by_cases h : x < 128#usize
  · have h' : x.val < 0x80 := by scalar_tac
    simp [h, uintEnc_length, h']
  · have h' : ¬ x.val < 0x80 := by scalar_tac
    simp only [h, ↓reduceIte, lift, bind_ok]
    have hz := usize_leading_zeros x (by omega)
    obtain ⟨h1, -, h3⟩ :=
      digits_of_leading_zeros (w := System.Platform.numBits) (by omega) x.hBounds numBits_cases.1 hz
    have hb : (core.num.Usize.BITS).val = System.Platform.numBits := by simp
    have hw := numBits_cases
    step as ⟨ i1, hi1 ⟩
    · omega
    step as ⟨ i2, hi2 ⟩
    have hi2' : i2.val = (digits x.val).length := by rw [hi2, hi1]; exact h1
    step as ⟨ k, hk ⟩
    rw [hk, U32.cast_Usize_val_eq]
    exact uint_length_eq h' hi2'

theorem Usize.encode_to_vec.spec (x : Std.Usize) (out : alloc.vec.Vec Std.U8)
    (h : out.val.length + (uintEnc x.val).length ≤ Usize.max) :
    Usize.Insts.LibrlpEncodeRlpEncode.encode_to_vec x out ⦃ out' =>
      out'.val = out.val ++ uintEnc x.val ⦄ := by
  rw [uintEnc_length] at h
  unfold Usize.Insts.LibrlpEncodeRlpEncode.encode_to_vec
  by_cases h0 : x = 0#usize
  · have h0' : x.val = 0 := by scalar_tac
    simp only [h0', Nat.reduceLT, ↓reduceIte] at h
    simp only [h0, ↓reduceIte]
    step as ⟨ out', hout ⟩
    simp [hout, uintEnc]
  have h0' : ¬ x.val = 0 := by scalar_tac
  by_cases h80 : x < 128#usize
  · have h80' : x.val < 0x80 := by scalar_tac
    simp only [h80', ↓reduceIte] at h
    simp only [h0, h80, ↓reduceIte, lift, bind_ok]
    step as ⟨ out', hout ⟩
    rw [hout, uintEnc, ite_eq_right h0', ite_eq_left h80', cast_u8]
  · have h80' : ¬ x.val < 0x80 := by scalar_tac
    simp only [h80', ↓reduceIte] at h
    simp only [h0, h80, ↓reduceIte, lift, bind_ok]
    have hz := usize_leading_zeros x h0'
    obtain ⟨-, h2, h3⟩ :=
      digits_of_leading_zeros (w := System.Platform.numBits) h0' x.hBounds numBits_cases.1 hz
    have hd := hasDigits_digits h0'
    have hw := numBits_cases
    have hbe := usize_to_be_bytes_val x
    have hbl : (core.num.Usize.to_be_bytes x).to_slice.length = System.Platform.numBits / 8 := by
      rw [Array.length_to_slice, StdModel.usizeBytes_val]
    step as ⟨ i1, hi1 ⟩
    have hi1' : (UScalar.cast .Usize i1).val = System.Platform.numBits / 8 -
      (digits x.val).length := by
      rw [U32.cast_Usize_val_eq, hi1]; exact h2
    step as ⟨ s, hs, _ ⟩
    have hs' : s.val = digits x.val := by
      rw [hs, Array.val_to_slice, hbe, hi1', hd.drop_beDigits h3]
    have hsl : (UScalar.cast .U8 s.len).val = (digits x.val).length := by
      rw [cast_u8, ofNat8_val, Slice.len_val, Slice.length, hs']; omega
    step as ⟨ i4, hi4 ⟩
    step as ⟨ out1, hout1 ⟩
    have hout1l : out1.val.length = out.val.length + 1 := by rw [hout1, List.length_append]; rfl
    have hsl' : s.length = (digits x.val).length := congrArg List.length hs'
    step as ⟨ out', hout ⟩
    rw [hout, hout1, hs', uintEnc, ite_eq_right h0', ite_eq_right h80', List.append_assoc,
      show i4 = ofNat8 (0x80 + (digits x.val).length) from eq_ofNat8 (by
        rw [hi4, hsl]
        show 128 + _ = _ % 256
        omega)]
    rfl

/-- The loop of `encode_to_slice` writes the digits from position `i` on. -/
theorem Usize.encode_to_slice_loop.spec (x : Std.Usize) (k : Std.Usize) (bytes : Slice Std.U8)
    (i : Std.Usize) (hk : k.val = bytes.length) (hk8 : 8 * k.val ≤ System.Platform.numBits)
      (hi : i.val ≤ k.val)
    (hv : bytes.val.take i.val = (beDigits k.val x.val).take i.val) :
    Usize.Insts.LibrlpEncodeRlpEncode.encode_to_slice_loop x k bytes i ⦃ r =>
      r.val = beDigits k.val x.val ⦄ := by
  rw [Usize.Insts.LibrlpEncodeRlpEncode.encode_to_slice_loop]
  by_cases h : i < k
  · have h' : i.val < k.val := by scalar_tac
    simp only [h, ↓reduceIte, lift, bind_ok]
    have hw := numBits_cases
    step as ⟨ i1, hi1 ⟩
    step as ⟨ i2, hi2 ⟩
    step as ⟨ i3, hi3 ⟩
    step with Usize.ShiftRight_spec x i3 (by omega) as ⟨ i4, hi4, _ ⟩
    step as ⟨ s, hs ⟩
    step as ⟨ i6, hi6 ⟩
    have hd : UScalar.cast .U8 i4 = (beDigits k.val x.val)[i.val]'(by simpa using h') := by
      rw [cast_u8, hi4, beDigits_getElem_shift h', hi3, hi2, hi1]
    apply Usize.encode_to_slice_loop.spec x k s i6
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

theorem Usize.encode_to_slice.spec (x : Std.Usize) (out : Slice Std.U8)
    (h : (uintEnc x.val).length ≤ out.val.length) :
    Usize.Insts.LibrlpEncodeRlpEncode.encode_to_slice x out ⦃ n out' =>
      n.val = (uintEnc x.val).length ∧
        out'.val = uintEnc x.val ++ out.val.drop (uintEnc x.val).length ⦄ := by
  rw [uintEnc_length] at h ⊢
  unfold Usize.Insts.LibrlpEncodeRlpEncode.encode_to_slice
  by_cases h0 : x = 0#usize
  · have h0' : x.val = 0 := by scalar_tac
    simp only [h0', Nat.reduceLT, ↓reduceIte] at h ⊢
    simp only [h0, ↓reduceIte]
    step as ⟨ out1, hout ⟩
    refine ⟨rfl, ?_⟩
    rw [hout, Slice.set_val_eq]
    exact set_zero_eq h _
  have h0' : ¬ x.val = 0 := by scalar_tac
  by_cases h80 : x < 128#usize
  · have h80' : x.val < 0x80 := by scalar_tac
    simp only [h80', ↓reduceIte] at h ⊢
    simp only [h0, h80, ↓reduceIte, lift, bind_ok]
    step as ⟨ out1, hout ⟩
    refine ⟨rfl, ?_⟩
    rw [hout, Slice.set_val_eq, uintEnc, ite_eq_right h0', ite_eq_left h80', cast_u8]
    exact set_zero_eq h _
  · have h80' : ¬ x.val < 0x80 := by scalar_tac
    simp only [h80', ↓reduceIte] at h ⊢
    simp only [h0, h80, ↓reduceIte, lift, bind_ok]
    have hz := usize_leading_zeros x h0'
    obtain ⟨h1, -, h3⟩ :=
      digits_of_leading_zeros (w := System.Platform.numBits) h0' x.hBounds numBits_cases.1 hz
    have hd := hasDigits_digits h0'
    have hb : (core.num.Usize.BITS).val = System.Platform.numBits := by simp
    have hw := numBits_cases
    step as ⟨ i1, hi1 ⟩
    · omega
    step as ⟨ i2, hi2 ⟩
    have hi2' : i2.val = (digits x.val).length := by rw [hi2, hi1]; exact h1
    have hlen : (UScalar.cast .Usize i2).val = (digits x.val).length := by
      rw [U32.cast_Usize_val_eq, hi2']
    generalize UScalar.cast .Usize i2 = len at *
    have hlen8 : (UScalar.cast .U8 len).val = (digits x.val).length := by
      rw [cast_u8, ofNat8_val, hlen]; omega
    step as ⟨ i4, hi4 ⟩
    step as ⟨ out1, hout1 ⟩
    have hout1' : out1.val = ofNat8 (0x80 + (digits x.val).length) :: out.val.drop 1 := by
      rw [hout1, Slice.set_val_eq]
      show out.val.set 0 i4 = _
      rw [set_zero_eq (by omega), show i4 = ofNat8 (0x80 + (digits x.val).length) from
        eq_ofNat8 (by
          rw [hi4, hlen8]
          show 128 + _ = _ % 256
          omega)]
    have hout1l : out1.length = out.val.length := by
      show List.length _ = _
      rw [hout1', List.length_cons, List.length_drop]
      omega
    step as ⟨ i5, hi5 ⟩
    step as ⟨ bytes, back, hbytes, _, hback ⟩
    have h1v : (1#usize).val = 1 := rfl
    have hbl : len.val = bytes.length := by
      show _ = List.length _
      rw [hbytes, slice_eq, List.length_drop, List.length_take]
      show _ = min i5.val out1.length - _
      omega
    step with Usize.encode_to_slice_loop.spec x len bytes 0#usize hbl (by omega) (Nat.zero_le _)
      (by simp) as ⟨ bytes1, hbytes1 ⟩
    step as ⟨ i6, hi6 ⟩
    refine ⟨by omega, ?_⟩
    rw [hback, Slice.setSlice!_val, hbytes1, hlen, ← hd.digits_eq, setSlice_eq _ _ _ (by
      show _ ≤ out1.length
      omega), hout1', uintEnc, ite_eq_right h0', ite_eq_right h80']
    simp [Nat.add_comm]

/-- **`usize` encodes as EthLib's scalar.** -/
theorem Usize.encodes : Encodes Spec.usize Usize.Insts.LibrlpEncodeRlpEncode := by
  have hx : ∀ (x : Std.Usize) e, Enc (Spec.usize.toItem x) e → e = uintEnc x.val := fun x e h =>
    Enc.scalar_eq h (Nat.lt_of_lt_of_le x.hBounds (Nat.pow_le_pow_right (by omega)
      (Nat.le_trans numBits_cases.2.2 (by decide))))
  refine Encodes.of_provided ?_ ?_ ?_ ?_ ?_ (fun _ => rfl) (fun _ _ => rfl)
  · intro x e h _
    rw [hx x e h]
    exact Usize.encoded_length.spec x
  · intro x e _ _
    simp [encode.RlpEncode.ENCODED_LEN.default]
  · intro x e b h hr
    rw [hx x e h] at hr ⊢
    show Usize.Insts.LibrlpEncodeRlpEncode.encode x b ⦃ _ ⦄
    unfold Usize.Insts.LibrlpEncodeRlpEncode.encode buf.RlpBuf.payload_mut
    simp only [bind_ok]
    unfold Room at hr
    step with Usize.encode_to_vec.spec x b.data (by omega) as ⟨ v, hv ⟩
    exact appends_data b v _ hv
  · intro x e out h ho
    rw [hx x e h] at ho ⊢
    exact Usize.encode_to_vec.spec x out ho
  · intro x e out h ho
    rw [hx x e h] at ho ⊢
    exact Usize.encode_to_slice.spec x out ho

/-- **`usize` decodes as EthLib's scalar below 2^64**, on a 64-bit platform. -/
theorem Usize.decodes (h64 : System.Platform.numBits = 64) :
    Decodes Spec.usize Usize.Insts.LibrlpDecodeRlpDecode := by
  intro buf
  show Usize.Insts.LibrlpDecodeRlpDecode.decode buf ⦃ _ ⦄
  unfold Usize.Insts.LibrlpDecodeRlpDecode.decode
  have hlist : ∀ xs v, Spec.usize.ofItem (.list xs) ≠ .ok v := by
    intro xs v h
    cases h
  -- The value that EthLib gives to a payload.
  have hof : ∀ (d : List Std.U8) (v : Std.Usize), Spec.usize.ofItem (.bytes (byteArray d)) = .ok v ↔
      (Item.bytes (byteArray d)).toScalarBelow (8 * 8) = .ok v.val := by
    intro d v
    have hu : Spec.usize.ofItem (.bytes (byteArray d)) =
        ((Item.bytes (byteArray d)).toScalarBelow System.Platform.numBits >>= fun n =>
          .ok (⟨BitVec.ofNat _ n⟩ : Std.Usize)) := rfl
    rw [hu, show 8 * 8 = System.Platform.numBits by rw [h64]]
    cases ht : (Item.bytes (byteArray d)).toScalarBelow System.Platform.numBits with
    | error e => simp [Bind.bind, Except.bind]
    | ok n =>
      have hn := (Item.eq_scalar_of_toScalarBelow ht).2
      simp only [Bind.bind, Except.bind, Except.ok.injEq]
      have hv : (⟨BitVec.ofNat _ n⟩ : Std.Usize).val = n := by
        show (BitVec.ofNat _ n).toNat = n
        rw [BitVec.toNat_ofNat]
        exact Nat.mod_eq_of_lt hn
      constructor
      · intro h
        rw [← h, hv]
      · intro h
        exact UScalar.eq_of_val_eq (hv.trans h)
  step as ⟨ r, rest, hr ⟩
  cases r with
  | Err e =>
    reduce_try
    exact DecodePost.of_string_err hr hlist
  | Ok d =>
    reduce_try
    step with uint_from_payload.spec 8#usize d (by decide) as ⟨ r1, hr1 ⟩
    cases r1 with
    | Err e =>
      reduce_try
      refine DecodePost.of_string hr fun v => ?_
      rw [hof, toScalarBelow_iff]
      constructor
      · intro h; exact absurd ⟨h.1, h.2.1⟩ hr1
      · intro h; cases h
    | Ok n =>
      reduce_try
      simp only [lift, bind_ok, WP.spec_ok, WP.uncurry'_pair]
      refine DecodePost.of_string hr fun v => ?_
      rw [hof, toScalarBelow_iff]
      obtain ⟨h1, h2, h3⟩ := hr1
      have hn : n.val < 2 ^ 64 := by
        rw [h3, show 2 ^ 64 = 256 ^ 8 by decide]
        exact Nat.lt_of_lt_of_le (beValue_lt _) (Nat.pow_le_pow_right (by omega) h2)
      have hc : (UScalar.cast .Usize n).val = beValue 0 d.val := by
        rw [UScalar.cast_val_eq, ← h3, UScalarTy.Usize_numBits_eq, h64]
        exact Nat.mod_eq_of_lt hn
      constructor
      · intro h
        congr 1
        exact UScalar.eq_of_val_eq (hc.trans h.2.2.symm)
      · intro h
        cases h
        exact ⟨h1, h2, hc⟩

end Librlp.Proofs
