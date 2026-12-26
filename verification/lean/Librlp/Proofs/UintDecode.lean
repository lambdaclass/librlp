module
public import Librlp.Proofs.Defs
@[expose] public section

/-!
# Decoding integers

`decode_uint_from_payload::<MAX>` reads a payload of at most `MAX` bytes as a number in base 256,
and rejects a leading zero. From 4 bytes on, and for up to 8, it does not read one byte at a time:
it joins the first four and the last four, which overlap. `uint_from_payload.spec` says that both
ways give the same number, and `toScalarBelow_iff` that it is the scalar that EthLib reads.
-/

open Aeneas Aeneas.Std Result
open EthLib.Serialization.Rlp
open librlp
open Librlp.StdModel (byte u8 byteArray)

set_option maxRecDepth 2048

namespace Librlp.Proofs

/-! ## Numbers -/

theorem beValue_acc (acc : Nat) (l : List Std.U8) :
    beValue acc l = acc * 256 ^ l.length + beValue 0 l := by
  induction l generalizing acc with
  | nil => simp [beValue]
  | cons b l ih =>
    have h1 : beValue acc (b :: l) = beValue (256 * acc + b.val) l := rfl
    have h2 : beValue 0 (b :: l) = beValue (256 * 0 + b.val) l := rfl
    rw [h1, h2, ih, ih (256 * 0 + b.val), List.length_cons, Nat.pow_succ]
    ring

theorem beValue_append_eq (l m : List Std.U8) :
    beValue 0 (l ++ m) = beValue 0 l * 256 ^ m.length + beValue 0 m := by
  rw [beValue_append, beValue_acc]

/-- `u32::from_be_bytes` reads the number in base 256. -/
theorem toNat_fromLEBytes (l : List Byte) :
    (BitVec.fromLEBytes l).toNat = l.foldr (fun b acc => b.toNat + 256 * acc) 0 := by
  induction l with
  | nil => simp [BitVec.fromLEBytes]
  | cons b l ih =>
    have hb := b.isLt
    have hl := (BitVec.fromLEBytes l).isLt
    rw [ih] at hl
    rw [BitVec.fromLEBytes, List.foldr_cons]
    simp only [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, ih,
      List.length_cons]
    generalize List.foldr (fun b acc => BitVec.toNat b + 256 * acc) 0 l = a at *
    have hP : 2 ^ (8 * (l.length + 1)) = 2 ^ (8 * l.length) * 256 := by
      rw [Nat.mul_add, Nat.pow_add]
    have hc : 1 ≤ 2 ^ (8 * l.length) := Nat.one_le_two_pow
    rw [hP]
    have h1 : BitVec.toNat b % (2 ^ (8 * l.length) * 256) = BitVec.toNat b :=
      Nat.mod_eq_of_lt (by omega)
    have h2 : a % (2 ^ (8 * l.length) * 256) = a := Nat.mod_eq_of_lt (by omega)
    have h3 : (a <<< 8) % (2 ^ (8 * l.length) * 256) = a <<< 8 :=
      Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega)
    rw [h1, h2, h3, Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt hb, Nat.shiftLeft_eq]
    omega

theorem u32_from_be_bytes_val (a : Array Std.U8 4#usize) :
    (core.num.U32.from_be_bytes a).val = beValue 0 a.val := by
  have h : 8 * (a.val.map U8.bv).length = 32 := by
    rw [List.length_map, a.property]; rfl
  show (BitVec.cast h (BitVec.fromBEBytes (a.val.map U8.bv))).toNat = _
  rw [BitVec.toNat_cast, BitVec.fromBEBytes, BitVec.toNat_cast, toNat_fromLEBytes,
    List.foldr_reverse, List.foldl_map]
  unfold beValue
  congr 1
  funext acc b
  show b.val + 256 * acc = _
  omega

/-- The first four digits, shifted, and the last four overlap without a conflict. -/
theorem first_or_last (v j : Nat) (hj : j ≤ 4) :
    ((v / 256 ^ j) <<< (8 * j)) ||| (v % 256 ^ 4) = v := by
  have h1 : (256 : Nat) ^ j = 2 ^ (8 * j) := by rw [Nat.pow_mul]
  have h2 : (256 : Nat) ^ 4 = 2 ^ 32 := by decide
  rw [h1, h2, ← Nat.shiftRight_eq_div_pow]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Nat.testBit_mod_two_pow]
  by_cases hi : 8 * j ≤ i
  · have : 8 * j + (i - 8 * j) = i := by omega
    simp only [ge_iff_le, hi, decide_true, Bool.true_and, this]
    cases v.testBit i <;> simp
  · have : i < 32 := by omega
    simp [hi, this]

/-! ## `decode_uint_from_payload` -/

theorem u128_size : U128.size = 2 ^ 128 := by
  rw [← UScalar.size_UScalarTyU128, UScalar.size]
  rfl

theorem uint_loop0.spec (s : Slice Std.U8) (r : Std.U128) (i : Std.Usize)
    (hs : s.val.length ≤ 16) (hi : i.val ≤ s.val.length)
    (hr : r.val = beValue 0 (s.val.take i.val)) :
    decode.decode_uint_from_payload_loop0 s r i ⦃ v => v.val = beValue 0 s.val ⦄ := by
  rw [decode.decode_uint_from_payload_loop0]
  by_cases h : i < s.len
  · have h' : i.val < s.val.length := by scalar_tac
    simp only [h, ↓reduceIte]
    step as ⟨ i2, hi2, _ ⟩
    step as ⟨ i3, hi3 ⟩
    step as ⟨ i4, hi4 ⟩
    step as ⟨ r1, hr1 ⟩
    step as ⟨ i5, hi5 ⟩
    have hlt : 256 * r.val + i3.val < 2 ^ 128 := by
      rw [hr, hi3, ← beValue_take_succ _ _ h', show 2 ^ 128 = 256 ^ 16 by decide]
      refine Nat.lt_of_lt_of_le (beValue_lt _) (Nat.pow_le_pow_right (by omega) ?_)
      rw [List.length_take]
      omega
    apply uint_loop0.spec s r1 i5 hs (by scalar_tac)
    rw [hi5, beValue_take_succ _ _ h', ← hr, hr1, UScalar.val_or, hi2, hi4, U8.cast_U128_val_eq,
      ← hi3, u128_size]
    exact shift_or i3.hBounds hlt
  · have h' : i.val = s.val.length := by scalar_tac
    simp only [h, ↓reduceIte, WP.spec_ok]
    rw [hr, h', List.take_length]
termination_by s.val.length - i.val
decreasing_by scalar_decr_tac

theorem uint_loop1.spec (s : Slice Std.U8) (r : Std.U128) (i : Std.Usize)
    (hs : s.val.length ≤ 16) (hi : i.val ≤ s.val.length)
    (hr : r.val = beValue 0 (s.val.take i.val)) :
    decode.decode_uint_from_payload_loop1 s r i ⦃ v => v.val = beValue 0 s.val ⦄ := by
  rw [decode.decode_uint_from_payload_loop1]
  by_cases h : i < s.len
  · have h' : i.val < s.val.length := by scalar_tac
    simp only [h, ↓reduceIte]
    step as ⟨ i2, hi2, _ ⟩
    step as ⟨ i3, hi3 ⟩
    step as ⟨ i4, hi4 ⟩
    step as ⟨ r1, hr1 ⟩
    step as ⟨ i5, hi5 ⟩
    have hlt : 256 * r.val + i3.val < 2 ^ 128 := by
      rw [hr, hi3, ← beValue_take_succ _ _ h', show 2 ^ 128 = 256 ^ 16 by decide]
      refine Nat.lt_of_lt_of_le (beValue_lt _) (Nat.pow_le_pow_right (by omega) ?_)
      rw [List.length_take]
      omega
    apply uint_loop1.spec s r1 i5 hs (by scalar_tac)
    rw [hi5, beValue_take_succ _ _ h', ← hr, hr1, UScalar.val_or, hi2, hi4, U8.cast_U128_val_eq,
      ← hi3, u128_size]
    exact shift_or i3.hBounds hlt
  · have h' : i.val = s.val.length := by scalar_tac
    simp only [h, ↓reduceIte, WP.spec_ok]
    rw [hr, h', List.take_length]
termination_by s.val.length - i.val
decreasing_by scalar_decr_tac

/-- What `decode_uint_from_payload` gives for the payload `d`. -/
def UintPost (max : Nat) (d : List Std.U8) (r : core.result.Result Std.U128 error.RlpError) : Prop
    :=
  match r with
  | .Ok v => (∀ b ∈ d.head?, b.val ≠ 0) ∧ d.length ≤ max ∧ v.val = beValue 0 d
  | .Err _ => ¬ ((∀ b ∈ d.head?, b.val ≠ 0) ∧ d.length ≤ max)

theorem uint_from_payload.spec (max : Std.Usize) (d : Slice Std.U8) (hm : max.val ≤ 16) :
    decode.decode_uint_from_payload max d ⦃ r => UintPost max.val d.val r ⦄ := by
  unfold decode.decode_uint_from_payload
  step as ⟨ b, hb ⟩
  rcases hs : d.val with _ | ⟨c, tl⟩
  · have : b = true := by rw [hb]; simp [Slice.length, hs]
    simp [this, UintPost, beValue]
  · have : ¬ b = true := by rw [hb]; simp [Slice.length, hs]
    simp only [this, Bool.false_eq_true, ↓reduceIte]
    step as ⟨ i, hi ⟩
    have hic : i = c := by simp [hi, hs]
    subst hic
    by_cases h0 : i = 0#u8
    · simp [h0, UintPost]
    have h0' : ¬ i.val = 0 := by scalar_tac
    have hl : d.len.val = (i :: tl).length := by rw [Slice.len_val, Slice.length, hs]
    simp only [h0, ↓reduceIte]
    by_cases hbig : d.len > max
    · have : ¬ (i :: tl).length ≤ max.val := by scalar_tac
      simp only [hbig, ↓reduceIte, WP.spec_ok, UintPost, this, and_false, not_false_eq_true]
    have hle : (i :: tl).length ≤ max.val := by scalar_tac
    have hhead : ∀ b ∈ (i :: tl).head?, b.val ≠ 0 := by simpa using h0'
    -- Either way of reading gives the number.
    have hok : ∀ v : Std.U128, v.val = beValue 0 d.val →
        UintPost max.val (i :: tl) (.Ok v) := fun v hv => ⟨hhead, hle, by rw [hv, hs]⟩
    simp only [hbig, ↓reduceIte]
    by_cases h8 : max ≤ 8#usize
    · simp only [h8, ↓reduceIte]
      by_cases h4 : d.len ≥ 4#usize
      · simp only [h4, ↓reduceIte]
        have hd4 : 4 ≤ d.val.length := by rw [hs]; scalar_tac
        have hd8 : d.val.length ≤ 8 := by rw [hs]; scalar_tac
        have hdl : d.len.val = d.val.length := Slice.len_val d
        have h4v : (4#usize).val = 4 := rfl
        step as ⟨ s, back, hsv, hback ⟩
        step as ⟨ s1, hs1, _ ⟩
        step as ⟨ s2, hs2 ⟩
        step as ⟨ s3, back1, hs3v, hback1 ⟩
        step as ⟨ i4, hi4 ⟩
        step as ⟨ s4, hs4, _ ⟩
        step as ⟨ s5, hs5 ⟩
        rw [hs2, hs5, hback, hback1]
        simp only [lift, bind_ok]
        step as ⟨ i8, hi8 ⟩
        step as ⟨ i9, hi9 ⟩
        step as ⟨ high, hhigh, _ ⟩
        obtain ⟨j, hj⟩ : ∃ j, d.val.length = 4 + j := ⟨d.val.length - 4, by omega⟩
        -- The first four digits and the last four, from the number that all of them write.
        have hfirst : beValue 0 (d.val.take 4) = beValue 0 d.val / 256 ^ j := by
          conv_rhs => rw [← List.take_append_drop 4 d.val, beValue_append_eq]
          have h1 : (d.val.drop 4).length = j := by rw [List.length_drop]; omega
          have h2 := beValue_lt (d.val.drop 4)
          rw [h1] at h2 ⊢
          rw [Nat.mul_comm, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt h2, Nat.add_zero]
        have hlast : beValue 0 (d.val.drop j) = beValue 0 d.val % 256 ^ 4 := by
          conv_rhs => rw [← List.take_append_drop j d.val, beValue_append_eq]
          have h1 : (d.val.drop j).length = 4 := by rw [List.length_drop]; omega
          have h2 := beValue_lt (d.val.drop j)
          rw [h1] at h2 ⊢
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt h2]
        have hlt : beValue 0 d.val < 2 ^ 64 := by
          rw [show 2 ^ 64 = 256 ^ 8 by decide]
          exact Nat.lt_of_lt_of_le (beValue_lt _) (Nat.pow_le_pow_right (by omega) hd8)
        have hs1' : s1.val = d.val.take 4 := by rw [hs1, slice_eq, List.drop_zero]
        have ha1 : ((Array.repeat 4#usize 0#u8).from_slice s1).val = d.val.take 4 := by
          rw [Array.from_slice_val _ _ (by
            show List.length _ = 4
            rw [hs1', List.length_take]; omega), hs1']
        have hs4' : s4.val = d.val.drop j := by rw [hs4, show i4.val = j by omega]
        have ha4 : ((Array.repeat 4#usize 0#u8).from_slice s4).val = d.val.drop j := by
          rw [Array.from_slice_val _ _ (by
            show List.length _ = 4
            rw [hs4', List.length_drop]; omega), hs4']
        apply hok
        rw [U64.cast_U128_val_eq, UScalar.val_or, hhigh, U32.cast_U64_val_eq, U32.cast_U64_val_eq,
          u32_from_be_bytes_val, u32_from_be_bytes_val, ha1, ha4, hfirst, hlast, hi9,
          show i8.val = j by omega]
        have hsize : U64.size = 2 ^ 64 := by
          rw [← UScalar.size_UScalarTyU64, UScalar.size]; rfl
        have hno : (beValue 0 d.val / 256 ^ j) <<< (8 * j) < 2 ^ 64 := by
          rw [Nat.shiftLeft_eq, Nat.pow_mul]
          exact Nat.lt_of_le_of_lt (Nat.div_mul_le_self _ _) hlt
        rw [hsize, Nat.mod_eq_of_lt hno]
        exact first_or_last _ j (by omega)
      · simp only [h4, ↓reduceIte]
        step with uint_loop0.spec d 0#u128 0#usize (by rw [hs]; omega) (Nat.zero_le _)
          (by simp [beValue]) as ⟨ v, hv ⟩
        exact hok v hv
    · simp only [h8, ↓reduceIte]
      step with uint_loop1.spec d 0#u128 0#usize (by rw [hs]; omega) (Nat.zero_le _)
        (by simp [beValue]) as ⟨ v, hv ⟩
      exact hok v hv

/-! ## The scalar that EthLib reads -/

/-- An item that holds a scalar of at most `k` bytes. -/
theorem toScalarBelow_iff (k : Nat) (d : List Std.U8) (n : Nat) :
    (Item.bytes (byteArray d)).toScalarBelow (8 * k) = .ok n ↔
      (∀ b ∈ d.head?, b.val ≠ 0) ∧ d.length ≤ k ∧ n = beValue 0 d := by
  have h256 : (2 : Nat) ^ (8 * k) = 256 ^ k := by rw [Nat.pow_mul]
  have hhead : (byteArray d).data.toList.head? = some 0 ↔ ¬ ∀ b ∈ d.head?, b.val ≠ 0 := by
    cases d with
    | nil => simp
    | cons b tl =>
      simp only [byteArray_toList, List.map_cons, List.head?_cons, Option.some.injEq,
        Option.mem_def, forall_eq', ne_eq, not_not]
      rw [← UInt8.toNat_inj]
      rfl
  have hk8 : (8 * k).ceilDiv 8 = k := by
    unfold Nat.ceilDiv
    omega
  unfold Item.toScalarBelow
  by_cases hc : (8 * k).ceilDiv 8 < (byteArray d).size ∧ (byteArray d)[0]? ≠ some 0
  · -- A byte string longer than `k` bytes fails on its length.
    have hne : ¬ d.length ≤ k := by
      have := hc.1
      rw [hk8, byteArray_size] at this
      omega
    simp only [eq_true hc, ↓reduceIte, hne, false_and, and_false, iff_false]
    intro h1
    cases h1
  simp only [hc, ↓reduceIte]
  by_cases h : ∀ b ∈ d.head?, b.val ≠ 0
  · have hn : ¬ (byteArray d).data.toList.head? = some 0 := fun h0 => hhead.mp h0 h
    have hs : (Item.bytes (byteArray d)).toScalar = .ok (beValue 0 d) := by
      simp only [Item.toScalar, hn, ↓reduceIte]
      rw [byteArray_toList, ofBE_map_byte]
    rw [hs]
    simp only [Bind.bind, Except.bind, h256]
    have hlt : beValue 0 d < 256 ^ k ↔ d.length ≤ k := by
      constructor
      · intro hv
        cases d with
        | nil => simp
        | cons b tl =>
          have h1 := le_beValue (l := tl) (h b (by simp))
          have := (Nat.pow_lt_pow_iff_right (a := 256) (by omega)).mp (Nat.lt_of_le_of_lt h1 hv)
          simpa using this
      · intro hv
        exact Nat.lt_of_lt_of_le (beValue_lt d) (Nat.pow_le_pow_right (by omega) hv)
    simp only [hlt]
    by_cases hk : d.length ≤ k
    · simp only [hk, ↓reduceIte, Except.ok.injEq]
      constructor
      · intro h1
        exact ⟨h, trivial, h1.symm⟩
      · intro h1
        exact h1.2.2.symm
    · simp [hk]
  · have hs : (Item.bytes (byteArray d)).toScalar = .error .leadingZeroInScalar := by
      simp only [Item.toScalar, hhead.mpr h, ↓reduceIte]
    rw [hs]
    simp only [Bind.bind, Except.bind]
    constructor
    · intro h1
      cases h1
    · intro h1
      exact absurd h1.1 h

end Librlp.Proofs
