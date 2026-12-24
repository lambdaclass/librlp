module
public import Librlp.Proofs.Trailing
public import Librlp.Proofs.Enums
public import Librlp.Proofs.Lists
@[expose] public section

/-!
# Round trips and canonicality

From `Encodes` and `Decodes`, and EthLib's theorems that its encoding is injective and its decoding
accepts only canonical input:

* `roundtrip`: decoding the encoding of a value gives the value.
* `canonical`: whatever `decode_exact` accepts is exactly what `to_rlp` writes for the value it
  gives. So no two inputs decode to the same value.

Both are then stated for each type. `Fits c x n` says that `x` has an encoding of at most `n` bytes,
and there is one lemma for each type, so that the statements only ask that byte strings and lists
are not longer than 1 GiB.
-/

open Aeneas Aeneas.Std Result
open EthLib.Serialization.Rlp
open librlp
open Librlp.StdModel (byte u8 byteArray)

set_option maxRecDepth 2048

namespace Librlp.Proofs

variable {T A B : Type}

/-- The value `x` has an encoding, of at most `n` bytes. -/
def Fits (c : Codec T) (x : T) (n : Nat) : Prop := ∃ e, Enc (c.toItem x) e ∧ e.length ≤ n

/-- Decoding the encoding of a value gives the value. -/
def RoundTrips (e : encode.RlpEncode T) (d : decode.RlpDecode T) (x : T) : Prop :=
  ∃ v, e.to_rlp x = ok v ∧ decode.decode_exact d (alloc.vec.Vec.deref v) = ok (.Ok x)

/-- Whatever decodes to a value is the encoding of the value. -/
def IsCanonical (e : encode.RlpEncode T) (d : decode.RlpDecode T) : Prop :=
  ∀ b x, decode.decode_exact d b = ok (.Ok x) → ∃ v, e.to_rlp x = ok v ∧ v.val = b.val

/-! ## For any type -/

/-- **`to_rlp` is EthLib's typed encoder.** -/
theorem to_rlp_ethlib {c : Codec T} {e : encode.RlpEncode T} (he : Encodes c e) {x : T} {n : Nat}
    (hx : Fits c x n) (hn : n ≤ Usize.max) :
    ∃ v, e.to_rlp x = ok v ∧ @Codec.encode T c x = .ok (byteArray v.val) := by
  obtain ⟨b, hb, hl⟩ := hx
  obtain ⟨v, hv, rfl⟩ := eq_ok_of_spec (he.to_rlp x b hb (by omega))
  exact ⟨v, hv, hb⟩

theorem roundtrip {c : Codec T} {e : encode.RlpEncode T} {d : decode.RlpDecode T}
    (he : Encodes c e) (hd : Decodes c d) {x : T} {n : Nat} (hx : Fits c x n) (hn : n ≤ maxPayload)
    (hof : c.ofItem (c.toItem x) = .ok x) : RoundTrips e d x := by
  have hmax := maxPayload_le_usize
  obtain ⟨b, hb, hl⟩ := hx
  obtain ⟨v, hv, rfl⟩ := eq_ok_of_spec (he.to_rlp x b hb (by omega))
  refine ⟨v, hv, ?_⟩
  obtain ⟨r, hr, hp⟩ := eq_ok_of_spec (hd.decode_exact (alloc.vec.Vec.deref v))
  rw [deref_val] at hp
  have h1 := (codec_decode_iff c v.val x).mpr ⟨_, hb, hof⟩
  cases r with
  | Ok y =>
    have h2 : @Codec.decode T c (byteArray v.val) = .ok y := hp
    rw [h1] at h2
    cases h2
    exact hr
  | Err err =>
    obtain ⟨y, hy, h2⟩ := hp x h1
    have := hy.payloadSize_le
    omega

theorem canonical {c : Codec T} {e : encode.RlpEncode T} {d : decode.RlpDecode T}
    (he : Encodes c e) (hd : Decodes c d) (hc : Canonical c) : IsCanonical e d := by
  intro b x hx
  obtain ⟨r, hr, hp⟩ := eq_ok_of_spec (hd.decode_exact b)
  rw [hx] at hr
  cases Result.ok_injective hr
  obtain ⟨y, hy, hv⟩ := (codec_decode_iff c b.val x).mp hp
  rw [← hc y x hv] at hy
  obtain ⟨v, hv, h1⟩ := eq_ok_of_spec (he.to_rlp x b.val hy b.property)
  exact ⟨v, hv, h1⟩

/-- **Two inputs that decode to the same value are the same input.** -/
theorem decode_injective {e : encode.RlpEncode T} {d : decode.RlpDecode T} (h : IsCanonical e d)
    {a b : Slice Std.U8} {x : T} (ha : decode.decode_exact d a = ok (.Ok x))
    (hb : decode.decode_exact d b = ok (.Ok x)) : a.val = b.val := by
  obtain ⟨v, hv, h1⟩ := h a x ha
  obtain ⟨w, hw, h2⟩ := h b x hb
  rw [hv] at hw
  cases Result.ok_injective hw
  exact h1.symm.trans h2

/-! ## Sizes -/

theorem Fits.mono {c : Codec T} {x : T} {m n : Nat} (h : Fits c x m) (hn : m ≤ n) : Fits c x n := by
  obtain ⟨e, he, hl⟩ := h
  exact ⟨e, he, by omega⟩

theorem fits_scalar {c : Codec T} {x : T} (n k : Nat) (hc : c.toItem x = .scalar n)
    (hn : n < 256 ^ k) (hk : k ≤ 16) : Fits c x (1 + k) := by
  refine ⟨uintEnc n, ?_, ?_⟩
  · rw [hc]
    refine enc_scalar (Nat.lt_of_lt_of_le hn ?_)
    rw [show 2 ^ 128 = 256 ^ 16 by decide]
    exact Nat.pow_le_pow_right (by omega) hk
  · have := digits_length_le hn
    rw [uintEnc_length]
    split <;> omega

theorem fits_bytes {c : Codec T} {x : T} (d : List Std.U8) (hc : c.toItem x = .bytes (byteArray d))
    (hd : d.length < 2 ^ 64) : Fits c x (d.length + 9) := by
  refine ⟨strEnc d, by rw [hc]; exact enc_bytes hd, ?_⟩
  have := hdr_length_le .bytes hd
  unfold strEnc
  split
  · omega
  · rw [List.length_append]; omega

theorem U8.fits (x : Std.U8) : Fits Spec.u8 x 2 := fits_scalar x.val 1 rfl x.hBounds (by omega)
theorem U16.fits (x : Std.U16) : Fits Spec.u16 x 3 := fits_scalar x.val 2 rfl x.hBounds (by omega)
theorem U32.fits (x : Std.U32) : Fits Spec.u32 x 5 := fits_scalar x.val 4 rfl x.hBounds (by omega)
theorem U64.fits (x : Std.U64) : Fits Spec.u64 x 9 := fits_scalar x.val 8 rfl x.hBounds (by omega)
theorem U128.fits (x : Std.U128) : Fits Spec.u128 x 17 :=
  fits_scalar x.val 16 rfl x.hBounds (by omega)
theorem Usize.fits (x : Std.Usize) : Fits Spec.usize x 9 :=
  fits_scalar x.val 8 rfl (Nat.lt_of_lt_of_le x.hBounds
    (by rw [show 256 ^ 8 = 2 ^ 64 by decide]
        exact Nat.pow_le_pow_right (by omega) numBits_cases.2.2)) (by omega)

theorem Bool.fits (x : Bool) : Fits Spec.bool x 10 :=
  (fits_bytes (if x then [1#u8] else []) (by cases x <;> rfl) (by cases x <;> decide)).mono
    (by cases x <;> decide)

theorem Unit.fits (x : Unit) : Fits Spec.unit x 9 := fits_bytes [] rfl (by decide)

theorem VecU8.fits (x : alloc.vec.Vec Std.U8) : Fits Spec.vecU8 x (x.val.length + 9) :=
  fits_bytes x.val rfl (Nat.lt_of_le_of_lt x.property usize_max_lt)

theorem ArrayU8N.fits {N : Std.Usize} (x : Std.Array Std.U8 N) :
    Fits (Spec.array N) x (N.val + 9) := by
  have hx : x.val.length = N.val := x.property
  have := fits_bytes (c := Spec.array N) (x := x) x.val rfl
    (Nat.lt_of_le_of_lt (by rw [hx]; scalar_tac) usize_max_lt)
  rwa [hx] at this

theorem String.fits (s : String) (h : s.toByteArray.size ≤ maxPayload) :
    Fits Spec.string s (s.toByteArray.size + 9) := by
  have hl : (strBytes s).length = s.toByteArray.size := by
    rw [strBytes, List.length_map]; exact Array.length_toList
  have := fits_bytes (c := Spec.string) (x := s) (strBytes s) (by
    show Item.bytes s.toByteArray = _
    rw [strBytes, ← eq_byteArray]) (by have := maxPayload_lt; omega)
  rwa [hl] at this

/-- The items of a list, one after another. -/
theorem fits_list {xs : List Item} {p : List Std.U8} {n : Nat} (hp : EncAll xs p)
    (hn : p.length ≤ n) (h64 : n < 2 ^ 64) :
    ∃ e, Enc (.list xs) e ∧ e.length ≤ n + 9 := by
  refine ⟨_, enc_list hp (by omega), ?_⟩
  have := hdr_length_le .list (n := p.length) (by omega)
  rw [List.length_append]
  omega

theorem Option.fits {c : Codec T} {x : T} {n : Nat} (h : Fits c x n) :
    Fits (Spec.option c) (some x) n := h

theorem Option.fits_none {c : Codec T} : Fits (Spec.option c) none 1 :=
  ⟨[128#u8], enc_empty, by decide⟩

theorem Pair.fits {a : Codec A} {b : Codec B} {x : A × B} {m n : Nat} (ha : Fits a x.1 m)
    (hb : Fits b x.2 n) (h : m + n < 2 ^ 64) : Fits (Spec.pair a b) x (m + n + 9) := by
  obtain ⟨e1, h1, l1⟩ := ha
  obtain ⟨e2, h2, l2⟩ := hb
  exact fits_list (encAll_cons h1 (encAll_cons h2 encAll_nil))
    (by simp only [List.length_append, List.length_nil]; omega) h

/-! ## Canonical structures -/

/-- What the first of some items holds, if they are read as fields of a structure. -/
theorem canonical_field {c : Codec A} (h : Canonical c) {n : Nat} {items : List Item}
    {f : A × List Item → Except RlpError T} {y : T} (hy : (Spec.field c n items >>= f) = .ok y) :
    ∃ x rest, items = c.toItem x :: rest ∧ f (x, rest) = .ok y := by
  obtain ⟨i, rest, x, rfl, hx, hf⟩ := (field_bind_iff c).mp hy
  exact ⟨x, rest, by rw [h i x hx], hf⟩

variable {C D E : Type}

theorem pair_canonical {a : Codec A} {b : Codec B}
    (ha : Canonical a) (hb : Canonical b) :
    Canonical (Spec.pair a b) := by
  intro item x h
  obtain ⟨items, rfl, hlen, h0⟩ := Item.fields_bind_eq_ok.mp h
  obtain ⟨x1, r1, rfl, h1⟩ := canonical_field ha h0
  obtain ⟨x2, r2, rfl, h2⟩ := canonical_field hb h1
  simp only [List.length_cons] at hlen
  obtain rfl := List.length_eq_zero_iff.mp (show r2.length = 0 by omega)
  cases h2
  rfl

theorem triple_canonical {a : Codec A} {b : Codec B} {c : Codec C}
    (ha : Canonical a) (hb : Canonical b) (hc : Canonical c) :
    Canonical (Spec.triple a b c) := by
  intro item x h
  obtain ⟨items, rfl, hlen, h0⟩ := Item.fields_bind_eq_ok.mp h
  obtain ⟨x1, r1, rfl, h1⟩ := canonical_field ha h0
  obtain ⟨x2, r2, rfl, h2⟩ := canonical_field hb h1
  obtain ⟨x3, r3, rfl, h3⟩ := canonical_field hc h2
  simp only [List.length_cons] at hlen
  obtain rfl := List.length_eq_zero_iff.mp (show r3.length = 0 by omega)
  cases h3
  rfl

theorem tuple4_canonical {a : Codec A} {b : Codec B} {c : Codec C} {d : Codec D}
    (ha : Canonical a) (hb : Canonical b) (hc : Canonical c) (hd : Canonical d) :
    Canonical (Spec.tuple4 a b c d) := by
  intro item x h
  obtain ⟨items, rfl, hlen, h0⟩ := Item.fields_bind_eq_ok.mp h
  obtain ⟨x1, r1, rfl, h1⟩ := canonical_field ha h0
  obtain ⟨x2, r2, rfl, h2⟩ := canonical_field hb h1
  obtain ⟨x3, r3, rfl, h3⟩ := canonical_field hc h2
  obtain ⟨x4, r4, rfl, h4⟩ := canonical_field hd h3
  simp only [List.length_cons] at hlen
  obtain rfl := List.length_eq_zero_iff.mp (show r4.length = 0 by omega)
  cases h4
  rfl

theorem tuple5_canonical {a : Codec A} {b : Codec B} {c : Codec C} {d : Codec D} {f : Codec E}
    (ha : Canonical a) (hb : Canonical b) (hc : Canonical c) (hd : Canonical d) (hf : Canonical f) :
    Canonical (Spec.tuple5 a b c d f) := by
  intro item x h
  obtain ⟨items, rfl, hlen, h0⟩ := Item.fields_bind_eq_ok.mp h
  obtain ⟨x1, r1, rfl, h1⟩ := canonical_field ha h0
  obtain ⟨x2, r2, rfl, h2⟩ := canonical_field hb h1
  obtain ⟨x3, r3, rfl, h3⟩ := canonical_field hc h2
  obtain ⟨x4, r4, rfl, h4⟩ := canonical_field hd h3
  obtain ⟨x5, r5, rfl, h5⟩ := canonical_field hf h4
  simp only [List.length_cons] at hlen
  obtain rfl := List.length_eq_zero_iff.mp (show r5.length = 0 by omega)
  cases h5
  rfl

theorem list_canonical {c : Codec T} (h : Canonical c) : Canonical (Spec.list c) := by
  intro item x hx
  cases item with
  | bytes d => cases hx
  | list items =>
    have hh : Hold c items x.val := ((list_reads c).2 items x).mp hx
    show Item.list (x.val.map c.toItem) = .list items
    congr 1
    clear hx
    generalize x.val = ys at hh
    induction hh with
    | nil => rfl
    | cons h1 _ ih => rw [List.map_cons, h _ _ h1, ih]

/-! ## `Option`, tuples and lists -/

/-- **`Option<T>` round-trips if no value of `T` is written as the empty byte string.** -/
theorem Option.roundtrip {c : Codec T} {e : encode.RlpEncode T} {d : decode.RlpDecode T}
    (he : Encodes c e) (hd : Decodes c d) (hl : Lawful c) (hne : ∀ x, c.toItem x ≠ .bytes .empty)
    (x : Option T) {n : Nat} (hx : Fits (Spec.option c) x n) (hn : n ≤ maxPayload) :
    RoundTrips (core.option.Option.Insts.LibrlpEncodeRlpEncode e)
      (core.option.Option.Insts.LibrlpDecodeRlpDecode d) x :=
  Librlp.Proofs.roundtrip (Option.encodes he) (Option.decodes hd) hx hn
    ((option_lawful hl hne _ x).mpr rfl)

/-- **`Option<T>` is canonical**, whatever `T` is. -/
theorem Option.canonical {c : Codec T} {e : encode.RlpEncode T} {d : decode.RlpDecode T}
    (he : Encodes c e) (hd : Decodes c d) (hc : Canonical c) :
    IsCanonical (core.option.Option.Insts.LibrlpEncodeRlpEncode e)
      (core.option.Option.Insts.LibrlpDecodeRlpDecode d) :=
  Librlp.Proofs.canonical (Option.encodes he) (Option.decodes hd) (option_canonical hc)

/-- **`Some(0)` does not round-trip**: it is written as `None` is, and decodes as `None`. So the
condition of `Option.roundtrip` is needed. -/
theorem Option.some_zero :
    ∃ v, (core.option.Option.Insts.LibrlpEncodeRlpEncode U64.Insts.LibrlpEncodeRlpEncode).to_rlp
        (some 0#u64) = ok v ∧ v.val = [128#u8] ∧
      decode.decode_exact
        (core.option.Option.Insts.LibrlpDecodeRlpDecode U64.Insts.LibrlpDecodeRlpDecode)
        (alloc.vec.Vec.deref v) = ok (.Ok none) := by
  have hz : Enc ((Spec.option Spec.u64).toItem (some 0#u64)) [128#u8] := enc_empty
  obtain ⟨v, hv, hve⟩ := eq_ok_of_spec ((Option.encodes U64.encodes).to_rlp (some 0#u64) _ hz
    (Nat.le_trans (by decide : 1 ≤ maxPayload) maxPayload_le_usize))
  refine ⟨v, hv, hve, ?_⟩
  obtain ⟨r, hr, hp⟩ := eq_ok_of_spec
    ((Option.decodes U64.decodes).decode_exact (alloc.vec.Vec.deref v))
  rw [deref_val, hve] at hp
  have h1 := (codec_decode_iff (Spec.option Spec.u64) [128#u8] none).mpr ⟨_, enc_empty, rfl⟩
  cases r with
  | Ok y =>
    have h2 : @Codec.decode _ (Spec.option Spec.u64) (byteArray [128#u8]) = .ok y := hp
    rw [h1] at h2
    cases h2
    exact hr
  | Err err =>
    obtain ⟨y, hy, h2⟩ := hp none h1
    have h3 := hy.payloadSize_le
    have h4 : 1 ≤ maxPayload := by decide
    rw [List.length_singleton] at h3
    omega

/-- **`(A, B)` round-trips** if its fields do. -/
theorem Pair.roundtrip {a : Codec A} {b : Codec B}
    {ea : encode.RlpEncode A} {eb : encode.RlpEncode B}
    {da : decode.RlpDecode A} {db : decode.RlpDecode B}
    (ha : Encodes a ea) (hb : Encodes b eb)
    (ga : Decodes a da) (gb : Decodes b db)
    (la : Lawful a) (lb : Lawful b)
    (x : A × B) {n : Nat} (hx : Fits (Spec.pair a b) x n) (hn : n ≤ maxPayload) :
    RoundTrips (Pair.Insts.LibrlpEncodeRlpEncode ea eb) (Pair.Insts.LibrlpDecodeRlpDecode da db) x
      :=
  Librlp.Proofs.roundtrip (Pair.encodes ha hb) (Pair.decodes ga gb) hx hn
    ((pair_lawful la lb _ x).mpr rfl)

/-- **`(A, B)` is canonical** if its fields are. -/
theorem Pair.canonical {a : Codec A} {b : Codec B}
    {ea : encode.RlpEncode A} {eb : encode.RlpEncode B}
    {da : decode.RlpDecode A} {db : decode.RlpDecode B}
    (ha : Encodes a ea) (hb : Encodes b eb)
    (ga : Decodes a da) (gb : Decodes b db)
    (la : Canonical a) (lb : Canonical b) :
    IsCanonical (Pair.Insts.LibrlpEncodeRlpEncode ea eb) (Pair.Insts.LibrlpDecodeRlpDecode da db) :=
  Librlp.Proofs.canonical (Pair.encodes ha hb) (Pair.decodes ga gb) (pair_canonical la lb)

/-- **`(A, B, C)` round-trips** if its fields do. -/
theorem TupleABC.roundtrip {a : Codec A} {b : Codec B} {c : Codec C}
    {ea : encode.RlpEncode A} {eb : encode.RlpEncode B} {ec : encode.RlpEncode C}
    {da : decode.RlpDecode A} {db : decode.RlpDecode B} {dc : decode.RlpDecode C}
    (ha : Encodes a ea) (hb : Encodes b eb) (hc : Encodes c ec)
    (ga : Decodes a da) (gb : Decodes b db) (gc : Decodes c dc)
    (la : Lawful a) (lb : Lawful b) (lc : Lawful c)
    (x : A × B × C) {n : Nat} (hx : Fits (Spec.triple a b c) x n) (hn : n ≤ maxPayload) :
    RoundTrips (TupleABC.Insts.LibrlpEncodeRlpEncode ea eb ec)
      (TupleABC.Insts.LibrlpDecodeRlpDecode da db dc) x :=
  Librlp.Proofs.roundtrip (TupleABC.encodes ha hb hc) (TupleABC.decodes ga gb gc) hx hn
    ((triple_lawful la lb lc _ x).mpr rfl)

/-- **`(A, B, C)` is canonical** if its fields are. -/
theorem TupleABC.canonical {a : Codec A} {b : Codec B} {c : Codec C}
    {ea : encode.RlpEncode A} {eb : encode.RlpEncode B} {ec : encode.RlpEncode C}
    {da : decode.RlpDecode A} {db : decode.RlpDecode B} {dc : decode.RlpDecode C}
    (ha : Encodes a ea) (hb : Encodes b eb) (hc : Encodes c ec)
    (ga : Decodes a da) (gb : Decodes b db) (gc : Decodes c dc)
    (la : Canonical a) (lb : Canonical b) (lc : Canonical c) :
    IsCanonical (TupleABC.Insts.LibrlpEncodeRlpEncode ea eb ec)
      (TupleABC.Insts.LibrlpDecodeRlpDecode da db dc) :=
  Librlp.Proofs.canonical (TupleABC.encodes ha hb hc) (TupleABC.decodes ga gb gc)
    (triple_canonical la lb lc)

/-- **`(A, B, C, D)` round-trips** if its fields do. -/
theorem TupleABCD.roundtrip {a : Codec A} {b : Codec B} {c : Codec C} {d : Codec D}
    {ea : encode.RlpEncode A} {eb : encode.RlpEncode B} {ec : encode.RlpEncode C} {ed :
      encode.RlpEncode D}
    {da : decode.RlpDecode A} {db : decode.RlpDecode B} {dc : decode.RlpDecode C} {dd :
      decode.RlpDecode D}
    (ha : Encodes a ea) (hb : Encodes b eb) (hc : Encodes c ec) (hd : Encodes d ed)
    (ga : Decodes a da) (gb : Decodes b db) (gc : Decodes c dc) (gd : Decodes d dd)
    (la : Lawful a) (lb : Lawful b) (lc : Lawful c) (ld : Lawful d)
    (x : A × B × C × D) {n : Nat} (hx : Fits (Spec.tuple4 a b c d) x n) (hn : n ≤ maxPayload) :
    RoundTrips (TupleABCD.Insts.LibrlpEncodeRlpEncode ea eb ec ed)
      (TupleABCD.Insts.LibrlpDecodeRlpDecode da db dc dd) x :=
  Librlp.Proofs.roundtrip (TupleABCD.encodes ha hb hc hd) (TupleABCD.decodes ga gb gc gd) hx hn
    ((tuple4_lawful la lb lc ld _ x).mpr rfl)

/-- **`(A, B, C, D)` is canonical** if its fields are. -/
theorem TupleABCD.canonical {a : Codec A} {b : Codec B} {c : Codec C} {d : Codec D}
    {ea : encode.RlpEncode A} {eb : encode.RlpEncode B} {ec : encode.RlpEncode C} {ed :
      encode.RlpEncode D}
    {da : decode.RlpDecode A} {db : decode.RlpDecode B} {dc : decode.RlpDecode C} {dd :
      decode.RlpDecode D}
    (ha : Encodes a ea) (hb : Encodes b eb) (hc : Encodes c ec) (hd : Encodes d ed)
    (ga : Decodes a da) (gb : Decodes b db) (gc : Decodes c dc) (gd : Decodes d dd)
    (la : Canonical a) (lb : Canonical b) (lc : Canonical c) (ld : Canonical d) :
    IsCanonical (TupleABCD.Insts.LibrlpEncodeRlpEncode ea eb ec ed)
      (TupleABCD.Insts.LibrlpDecodeRlpDecode da db dc dd) :=
  Librlp.Proofs.canonical (TupleABCD.encodes ha hb hc hd) (TupleABCD.decodes ga gb gc gd)
    (tuple4_canonical la lb lc ld)

/-- **`(A, B, C, D, E)` round-trips** if its fields do. -/
theorem TupleABCDE.roundtrip {a : Codec A} {b : Codec B} {c : Codec C} {d : Codec D} {f : Codec E}
    {ea : encode.RlpEncode A} {eb : encode.RlpEncode B} {ec : encode.RlpEncode C} {ed :
      encode.RlpEncode D} {ef : encode.RlpEncode E}
    {da : decode.RlpDecode A} {db : decode.RlpDecode B} {dc : decode.RlpDecode C} {dd :
      decode.RlpDecode D} {df : decode.RlpDecode E}
    (ha : Encodes a ea) (hb : Encodes b eb) (hc : Encodes c ec) (hd : Encodes d ed)
      (hf : Encodes f ef)
    (ga : Decodes a da) (gb : Decodes b db) (gc : Decodes c dc) (gd : Decodes d dd)
      (gf : Decodes f df)
    (la : Lawful a) (lb : Lawful b) (lc : Lawful c) (ld : Lawful d) (lf : Lawful f)
    (x : A × B × C × D × E) {n : Nat} (hx : Fits (Spec.tuple5 a b c d f) x n)
      (hn : n ≤ maxPayload) :
    RoundTrips (TupleABCDE.Insts.LibrlpEncodeRlpEncode ea eb ec ed ef)
      (TupleABCDE.Insts.LibrlpDecodeRlpDecode da db dc dd df) x :=
  Librlp.Proofs.roundtrip (TupleABCDE.encodes ha hb hc hd hf)
    (TupleABCDE.decodes ga gb gc gd gf) hx hn
    ((tuple5_lawful la lb lc ld lf _ x).mpr rfl)

/-- **`(A, B, C, D, E)` is canonical** if its fields are. -/
theorem TupleABCDE.canonical {a : Codec A} {b : Codec B} {c : Codec C} {d : Codec D} {f : Codec E}
    {ea : encode.RlpEncode A} {eb : encode.RlpEncode B} {ec : encode.RlpEncode C} {ed :
      encode.RlpEncode D} {ef : encode.RlpEncode E}
    {da : decode.RlpDecode A} {db : decode.RlpDecode B} {dc : decode.RlpDecode C} {dd :
      decode.RlpDecode D} {df : decode.RlpDecode E}
    (ha : Encodes a ea) (hb : Encodes b eb) (hc : Encodes c ec) (hd : Encodes d ed)
      (hf : Encodes f ef)
    (ga : Decodes a da) (gb : Decodes b db) (gc : Decodes c dc) (gd : Decodes d dd)
      (gf : Decodes f df)
    (la : Canonical a) (lb : Canonical b) (lc : Canonical c) (ld : Canonical d) (lf : Canonical f) :
    IsCanonical (TupleABCDE.Insts.LibrlpEncodeRlpEncode ea eb ec ed ef)
      (TupleABCDE.Insts.LibrlpDecodeRlpDecode da db dc dd df) :=
  Librlp.Proofs.canonical (TupleABCDE.encodes ha hb hc hd hf) (TupleABCDE.decodes ga gb gc gd gf)
    (tuple5_canonical la lb lc ld lf)

/-- **`decode_list` reads back what `encode_list_to_rlp` writes.** -/
theorem list_roundtrip {c : Codec T} {e : encode.RlpEncode T} {d : decode.RlpDecode T}
    (he : Encodes c e) (hd : Decodes c d) (hl : Lawful c) (x : alloc.vec.Vec T) {n : Nat}
    (hx : Fits (Spec.list c) x n) (hn : n ≤ maxPayload) :
    ∃ v, encode.encode_list_to_rlp e (alloc.vec.Vec.deref x) = ok v ∧
      decode.decode_exact { decode := decode.decode_list d } (alloc.vec.Vec.deref v) =
        ok (.Ok x) := by
  have hmax := maxPayload_le_usize
  obtain ⟨b, hb, hbl⟩ := hx
  have hb' : Enc (.list (itemsOf c (alloc.vec.Vec.deref x).val)) b := by rw [deref_val]; exact hb
  obtain ⟨v, hv, rfl⟩ := eq_ok_of_spec
    (encode_list_to_rlp.spec he (alloc.vec.Vec.deref x) b hb' (by omega))
  refine ⟨v, hv, ?_⟩
  obtain ⟨r, hr, hp⟩ := eq_ok_of_spec
    ((decode_list.decodes hd).decode_exact (alloc.vec.Vec.deref v))
  rw [deref_val] at hp
  have h1 := (codec_decode_iff (Spec.list c) v.val x).mpr ⟨_, hb, (list_lawful hl _ x).mpr rfl⟩
  cases r with
  | Ok y =>
    have h2 : @Codec.decode _ (Spec.list c) (byteArray v.val) = .ok y := hp
    rw [h1] at h2
    cases h2
    exact hr
  | Err err =>
    obtain ⟨y, hy, h2⟩ := hp x h1
    have := hy.payloadSize_le
    omega

/-- **Whatever `decode_list` accepts, `encode_list_to_rlp` writes.** -/
theorem list_canonicality {c : Codec T} {e : encode.RlpEncode T} {d : decode.RlpDecode T}
    (he : Encodes c e) (hd : Decodes c d) (hc : Canonical c) (b : Slice Std.U8)
    (x : alloc.vec.Vec T)
    (hx : decode.decode_exact { decode := decode.decode_list d } b = ok (.Ok x)) :
    ∃ v, encode.encode_list_to_rlp e (alloc.vec.Vec.deref x) = ok v ∧ v.val = b.val := by
  obtain ⟨r, hr, hp⟩ := eq_ok_of_spec ((decode_list.decodes hd).decode_exact b)
  rw [hx] at hr
  cases Result.ok_injective hr
  obtain ⟨y, hy, hv⟩ := (codec_decode_iff (Spec.list c) b.val x).mp hp
  rw [← list_canonical hc y x hv] at hy
  have hy' : Enc (.list (itemsOf c (alloc.vec.Vec.deref x).val)) b.val := by
    rw [deref_val]; exact hy
  exact eq_ok_of_spec (encode_list_to_rlp.spec he (alloc.vec.Vec.deref x) b.val hy' b.property)

/-! ## Each type -/

theorem small_le {n : Nat} (h : n ≤ 1024) : n ≤ maxPayload := by unfold maxPayload; omega

/-- **`u8` round-trips.** -/
theorem U8.roundtrip (x : Std.U8) :
    RoundTrips U8.Insts.LibrlpEncodeRlpEncode U8.Insts.LibrlpDecodeRlpDecode x :=
  Librlp.Proofs.roundtrip U8.encodes U8.decodes (U8.fits x) (small_le (by omega))
    ((u8_lawful _ x).mpr rfl)

/-- **`u8` is canonical.** -/
theorem U8.canonical :
    IsCanonical U8.Insts.LibrlpEncodeRlpEncode U8.Insts.LibrlpDecodeRlpDecode :=
  Librlp.Proofs.canonical U8.encodes U8.decodes u8_lawful.canonical

/-- **`u16` round-trips.** -/
theorem U16.roundtrip (x : Std.U16) :
    RoundTrips U16.Insts.LibrlpEncodeRlpEncode U16.Insts.LibrlpDecodeRlpDecode x :=
  Librlp.Proofs.roundtrip U16.encodes U16.decodes (U16.fits x) (small_le (by omega))
    ((u16_lawful _ x).mpr rfl)

/-- **`u16` is canonical.** -/
theorem U16.canonical :
    IsCanonical U16.Insts.LibrlpEncodeRlpEncode U16.Insts.LibrlpDecodeRlpDecode :=
  Librlp.Proofs.canonical U16.encodes U16.decodes u16_lawful.canonical

/-- **`u32` round-trips.** -/
theorem U32.roundtrip (x : Std.U32) :
    RoundTrips U32.Insts.LibrlpEncodeRlpEncode U32.Insts.LibrlpDecodeRlpDecode x :=
  Librlp.Proofs.roundtrip U32.encodes U32.decodes (U32.fits x) (small_le (by omega))
    ((u32_lawful _ x).mpr rfl)

/-- **`u32` is canonical.** -/
theorem U32.canonical :
    IsCanonical U32.Insts.LibrlpEncodeRlpEncode U32.Insts.LibrlpDecodeRlpDecode :=
  Librlp.Proofs.canonical U32.encodes U32.decodes u32_lawful.canonical

/-- **`u64` round-trips.** -/
theorem U64.roundtrip (x : Std.U64) :
    RoundTrips U64.Insts.LibrlpEncodeRlpEncode U64.Insts.LibrlpDecodeRlpDecode x :=
  Librlp.Proofs.roundtrip U64.encodes U64.decodes (U64.fits x) (small_le (by omega))
    ((u64_lawful _ x).mpr rfl)

/-- **`u64` is canonical.** -/
theorem U64.canonical :
    IsCanonical U64.Insts.LibrlpEncodeRlpEncode U64.Insts.LibrlpDecodeRlpDecode :=
  Librlp.Proofs.canonical U64.encodes U64.decodes u64_lawful.canonical

/-- **`u128` round-trips.** -/
theorem U128.roundtrip (x : Std.U128) :
    RoundTrips U128.Insts.LibrlpEncodeRlpEncode U128.Insts.LibrlpDecodeRlpDecode x :=
  Librlp.Proofs.roundtrip U128.encodes U128.decodes (U128.fits x) (small_le (by omega))
    ((u128_lawful _ x).mpr rfl)

/-- **`u128` is canonical.** -/
theorem U128.canonical :
    IsCanonical U128.Insts.LibrlpEncodeRlpEncode U128.Insts.LibrlpDecodeRlpDecode :=
  Librlp.Proofs.canonical U128.encodes U128.decodes u128_lawful.canonical

/-- **`usize` round-trips** on a 64-bit platform. -/
theorem Usize.roundtrip (h64 : System.Platform.numBits = 64) (x : Std.Usize) :
    RoundTrips Usize.Insts.LibrlpEncodeRlpEncode Usize.Insts.LibrlpDecodeRlpDecode x :=
  Librlp.Proofs.roundtrip Usize.encodes (Usize.decodes h64) (Usize.fits x) (small_le (by omega))
    ((usize_lawful _ x).mpr rfl)

/-- **`usize` is canonical** on a 64-bit platform. -/
theorem Usize.canonical (h64 : System.Platform.numBits = 64) :
    IsCanonical Usize.Insts.LibrlpEncodeRlpEncode Usize.Insts.LibrlpDecodeRlpDecode :=
  Librlp.Proofs.canonical Usize.encodes (Usize.decodes h64) usize_lawful.canonical

/-- **`bool` round-trips.** -/
theorem Bool.roundtrip (x : Bool) :
    RoundTrips Bool.Insts.LibrlpEncodeRlpEncode Bool.Insts.LibrlpDecodeRlpDecode x :=
  Librlp.Proofs.roundtrip Bool.encodes Bool.decodes (Bool.fits x) (small_le (by omega))
    ((bool_lawful _ x).mpr rfl)

/-- **`bool` is canonical.** -/
theorem Bool.canonical :
    IsCanonical Bool.Insts.LibrlpEncodeRlpEncode Bool.Insts.LibrlpDecodeRlpDecode :=
  Librlp.Proofs.canonical Bool.encodes Bool.decodes bool_lawful.canonical

/-- **`()` round-trips.** -/
theorem Unit.roundtrip (x : Unit) :
    RoundTrips Tuple.Insts.LibrlpEncodeRlpEncode Tuple.Insts.LibrlpDecodeRlpDecode x :=
  Librlp.Proofs.roundtrip Unit.encodes Unit.decodes (Unit.fits x) (small_le (by omega))
    ((unit_lawful _ x).mpr rfl)

/-- **`()` is canonical.** -/
theorem Unit.canonical :
    IsCanonical Tuple.Insts.LibrlpEncodeRlpEncode Tuple.Insts.LibrlpDecodeRlpDecode :=
  Librlp.Proofs.canonical Unit.encodes Unit.decodes unit_lawful.canonical

/-- **`[u8; N]` round-trips**, for every `N` up to 1 GiB. -/
theorem ArrayU8N.roundtrip {N : Std.Usize} (x : Std.Array Std.U8 N) (h : N.val + 9 ≤ maxPayload) :
    RoundTrips (ArrayU8N.Insts.LibrlpEncodeRlpEncode N) (ArrayU8N.Insts.LibrlpDecodeRlpDecode N) x
      :=
  Librlp.Proofs.roundtrip (ArrayU8N.encodes N) (ArrayU8N.decodes N) (ArrayU8N.fits x) h
    ((array_lawful N _ x).mpr rfl)

/-- **`[u8; N]` is canonical**, for every `N`. -/
theorem ArrayU8N.canonical (N : Std.Usize) :
    IsCanonical (ArrayU8N.Insts.LibrlpEncodeRlpEncode N)
      (ArrayU8N.Insts.LibrlpDecodeRlpDecode N) :=
  Librlp.Proofs.canonical (ArrayU8N.encodes N) (ArrayU8N.decodes N) (array_lawful N).canonical

/-- **`Vec<u8>` round-trips**, up to 1 GiB. -/
theorem VecU8.roundtrip (x : alloc.vec.Vec Std.U8) (h : x.val.length + 9 ≤ maxPayload) :
    RoundTrips alloc.vec.VecU8.Insts.LibrlpEncodeRlpEncode
      alloc.vec.VecU8.Insts.LibrlpDecodeRlpDecode x :=
  Librlp.Proofs.roundtrip VecU8.encodes VecU8.decodes (VecU8.fits x) h ((vecU8_lawful _ x).mpr rfl)

/-- **`Vec<u8>` is canonical.** -/
theorem VecU8.canonical : IsCanonical alloc.vec.VecU8.Insts.LibrlpEncodeRlpEncode
    alloc.vec.VecU8.Insts.LibrlpDecodeRlpDecode :=
  Librlp.Proofs.canonical VecU8.encodes VecU8.decodes vecU8_lawful.canonical

/-- **`String` round-trips**, up to 1 GiB. -/
theorem String.roundtrip (s : String) (h : s.toByteArray.size + 9 ≤ maxPayload) :
    RoundTrips alloc.string.String.Insts.LibrlpEncodeRlpEncode
      alloc.string.String.Insts.LibrlpDecodeRlpDecode s :=
  Librlp.Proofs.roundtrip String.encodes String.decodes (String.fits s (by omega)) h
    ((string_lawful _ s).mpr rfl)

/-- **`String` is canonical.** -/
theorem String.canonical : IsCanonical alloc.string.String.Insts.LibrlpEncodeRlpEncode
    alloc.string.String.Insts.LibrlpDecodeRlpDecode :=
  Librlp.Proofs.canonical String.encodes String.decodes string_lawful.canonical

/-! ## The derived types -/

theorem SimpleStruct.fits (x : verif_example.SimpleStruct) : Fits Spec.simpleStruct x 100 := by
  obtain ⟨e1, h1, l1⟩ := ArrayU8N.fits x.hash1
  obtain ⟨e2, h2, l2⟩ := ArrayU8N.fits x.hash2
  obtain ⟨e3, h3, l3⟩ := U64.fits x.value
  have h32 : (32#usize).val = 32 := rfl
  exact fits_list (n := 91) (encAll_cons h1 (encAll_cons h2 (encAll_cons h3 encAll_nil)))
    (by simp only [List.length_append, List.length_nil]; omega) (by omega)

/-- **`SimpleStruct` round-trips.** -/
theorem SimpleStruct.roundtrip (x : verif_example.SimpleStruct) :
    RoundTrips verif_example.SimpleStruct.Insts.LibrlpEncodeRlpEncode
      verif_example.SimpleStruct.Insts.LibrlpDecodeRlpDecode x :=
  Librlp.Proofs.roundtrip SimpleStruct.encodes SimpleStruct.decodes (SimpleStruct.fits x)
    (small_le (by omega)) ((simpleStruct_lawful _ x).mpr rfl)

/-- **`SimpleStruct` is canonical.** -/
theorem SimpleStruct.canonical :
    IsCanonical verif_example.SimpleStruct.Insts.LibrlpEncodeRlpEncode
      verif_example.SimpleStruct.Insts.LibrlpDecodeRlpDecode :=
  Librlp.Proofs.canonical SimpleStruct.encodes SimpleStruct.decodes simpleStruct_lawful.canonical

theorem TxLike.fits (x : verif_example.TxLike) (h : x.data.val.length ≤ maxPayload) :
    Fits Spec.txLike x (x.data.val.length + 200) := by
  obtain ⟨e1, h1, l1⟩ := U64.fits x.nonce
  obtain ⟨e2, h2, l2⟩ := U64.fits x.gas_limit
  obtain ⟨e3, h3, l3⟩ := ArrayU8N.fits x.to
  obtain ⟨e4, h4, l4⟩ := U128.fits x.value
  obtain ⟨e5, h5, l5⟩ := VecU8.fits x.data
  obtain ⟨e6, h6, l6⟩ := Bool.fits x.y_parity
  obtain ⟨e7, h7, l7⟩ := ArrayU8N.fits x.r
  obtain ⟨e8, h8, l8⟩ := ArrayU8N.fits x.s
  have h32 : (32#usize).val = 32 := rfl
  have h20 : (20#usize).val = 20 := rfl
  have hmax : maxPayload = 2 ^ 30 := rfl
  exact fits_list (n := x.data.val.length + 191)
    (encAll_cons h1 (encAll_cons h2 (encAll_cons h3 (encAll_cons h4
      (encAll_cons h5 (encAll_cons h6 (encAll_cons h7 (encAll_cons h8 encAll_nil))))))))
    (by simp only [List.length_append, List.length_nil]; omega) (by omega)

/-- **`TxLike` round-trips**, with data up to 1 GiB. -/
theorem TxLike.roundtrip (x : verif_example.TxLike) (h : x.data.val.length + 200 ≤ maxPayload) :
    RoundTrips verif_example.TxLike.Insts.LibrlpEncodeRlpEncode
      verif_example.TxLike.Insts.LibrlpDecodeRlpDecode x :=
  Librlp.Proofs.roundtrip TxLike.encodes TxLike.decodes (TxLike.fits x (by omega)) h
    ((txLike_lawful _ x).mpr rfl)

/-- **`TxLike` is canonical.** -/
theorem TxLike.canonical :
    IsCanonical verif_example.TxLike.Insts.LibrlpEncodeRlpEncode
      verif_example.TxLike.Insts.LibrlpDecodeRlpDecode :=
  Librlp.Proofs.canonical TxLike.encodes TxLike.decodes txLike_lawful.canonical

/-- **`Wrapper` round-trips.** -/
theorem Wrapper.roundtrip (x : verif_example.Wrapper) :
    RoundTrips verif_example.Wrapper.Insts.LibrlpEncodeRlpEncode
      verif_example.Wrapper.Insts.LibrlpDecodeRlpDecode x :=
  Librlp.Proofs.roundtrip Wrapper.encodes Wrapper.decodes (U64.fits x) (small_le (by omega))
    ((wrapper_lawful _ x).mpr rfl)

/-- **`Wrapper` is canonical.** -/
theorem Wrapper.canonical :
    IsCanonical verif_example.Wrapper.Insts.LibrlpEncodeRlpEncode
      verif_example.Wrapper.Insts.LibrlpDecodeRlpDecode :=
  Librlp.Proofs.canonical Wrapper.encodes Wrapper.decodes wrapper_lawful.canonical

/-- The number of bytes of data in a `TaggedEnum`. -/
def dataLength : verif_example.TaggedEnum → Nat
  | .Call _ data => data.val.length
  | _ => 0

theorem TaggedEnum.fits (x : verif_example.TaggedEnum) (h : dataLength x ≤ maxPayload) :
    Fits Spec.taggedEnum x (dataLength x + 100) := by
  have h20 : (20#usize).val = 20 := rfl
  have hmax : maxPayload = 2 ^ 30 := rfl
  cases x with
  | Empty =>
    obtain ⟨e1, h1, l1⟩ := U64.fits 0#u64
    exact fits_list (n := 91) (encAll_cons h1 encAll_nil)
      (by simp only [List.length_append, List.length_nil]; omega) (by omega)
  | Transfer a b =>
    obtain ⟨e1, h1, l1⟩ := U64.fits 1#u64
    obtain ⟨e2, h2, l2⟩ := U64.fits a
    obtain ⟨e3, h3, l3⟩ := ArrayU8N.fits b
    exact fits_list (n := 91) (encAll_cons h1 (encAll_cons h2 (encAll_cons h3 encAll_nil)))
      (by simp only [List.length_append, List.length_nil]; omega) (by omega)
  | Call a b =>
    have hb : b.val.length ≤ maxPayload := h
    obtain ⟨e1, h1, l1⟩ := U64.fits 2#u64
    obtain ⟨e2, h2, l2⟩ := U64.fits a
    obtain ⟨e3, h3, l3⟩ := VecU8.fits b
    exact fits_list (n := b.val.length + 91)
      (encAll_cons h1 (encAll_cons h2 (encAll_cons h3 encAll_nil)))
      (by simp only [List.length_append, List.length_nil]; omega) (by omega)

/-- **`TaggedEnum` round-trips**, with data up to 1 GiB. -/
theorem TaggedEnum.roundtrip (x : verif_example.TaggedEnum) (h : dataLength x + 100 ≤ maxPayload) :
    RoundTrips verif_example.TaggedEnum.Insts.LibrlpEncodeRlpEncode
      verif_example.TaggedEnum.Insts.LibrlpDecodeRlpDecode x :=
  Librlp.Proofs.roundtrip TaggedEnum.encodes TaggedEnum.decodes (TaggedEnum.fits x (by omega)) h
    ((taggedEnum_lawful _ x).mpr rfl)

/-- **`TaggedEnum` is canonical.** -/
theorem TaggedEnum.canonical :
    IsCanonical verif_example.TaggedEnum.Insts.LibrlpEncodeRlpEncode
      verif_example.TaggedEnum.Insts.LibrlpDecodeRlpDecode :=
  Librlp.Proofs.canonical TaggedEnum.encodes TaggedEnum.decodes taggedEnum_lawful.canonical

/-- A trailing struct reads back from its item, unless `Some(0)` comes before a present field. -/
theorem optionalTrailing_reads_back (x : verif_example.OptionalTrailing)
    (h : x.base_fee = some 0#u64 → x.withdrawals_root = none) :
    Spec.optionalTrailing.ofItem (Spec.optionalTrailing.toItem x) = .ok x := by
  obtain ⟨n, fee, root⟩ := x
  have hn := ofItem_of_eq u64_lawful (x := n) rfl
  cases fee with
  | none =>
    cases root with
    | none => exact (optionalTrailing_reads.2 _ _).mpr ⟨_, _, n, rfl, hn, rfl⟩
    | some r =>
      exact (optionalTrailing_reads.2 _ _).mpr
        ⟨_, _, n, rfl, hn, none, r, rfl, ofItem_of_eq hash_lawful rfl, rfl⟩
  | some f =>
    have hf := ofItem_of_eq u64_lawful (x := f) rfl
    cases root with
    | none => exact (optionalTrailing_reads.2 _ _).mpr ⟨_, _, n, rfl, hn, f, hf, rfl⟩
    | some r =>
      have h0 : Spec.u64.toItem f ≠ .bytes .empty := by
        intro h0
        have : f = 0#u64 := u64_lawful.inj (h0.trans rfl)
        cases h (congrArg some this)
      refine (optionalTrailing_reads.2 _ _).mpr
        ⟨_, _, n, rfl, hn, some f, r, ?_, ofItem_of_eq hash_lawful rfl, rfl⟩
      have h1 : (Spec.option Spec.u64).ofItem (Spec.u64.toItem f) =
          Option.some <$> Spec.u64.ofItem (Spec.u64.toItem f) := ite_eq_right h0
      exact h1.trans (by rw [hf]; rfl)

theorem OptionalTrailing.fits (x : verif_example.OptionalTrailing) :
    Fits Spec.optionalTrailing x 100 := by
  have h32 : (32#usize).val = 32 := rfl
  obtain ⟨n, fee, root⟩ := x
  obtain ⟨e1, h1, l1⟩ := U64.fits n
  cases fee with
  | none =>
    cases root with
    | none =>
      exact fits_list (n := 91) (encAll_cons h1 encAll_nil)
        (by simp only [List.length_append, List.length_nil]; omega) (by omega)
    | some r =>
      obtain ⟨e3, h3, l3⟩ := ArrayU8N.fits r
      exact fits_list (n := 91) (encAll_cons h1 (encAll_cons enc_empty (encAll_cons h3 encAll_nil)))
        (by simp only [List.length_append, List.length_nil, List.length_singleton]; omega)
          (by omega)
  | some f =>
    obtain ⟨e2, h2, l2⟩ := U64.fits f
    cases root with
    | none =>
      exact fits_list (n := 91) (encAll_cons h1 (encAll_cons h2 encAll_nil))
        (by simp only [List.length_append, List.length_nil]; omega) (by omega)
    | some r =>
      obtain ⟨e3, h3, l3⟩ := ArrayU8N.fits r
      exact fits_list (n := 91) (encAll_cons h1 (encAll_cons h2 (encAll_cons h3 encAll_nil)))
        (by simp only [List.length_append, List.length_nil]; omega) (by omega)

/-- **`OptionalTrailing` round-trips, unless `Some(0)` comes before a present field.** That value
has the encoding of `None` (`optionalTrailing_not_lawful`). -/
theorem OptionalTrailing.roundtrip (x : verif_example.OptionalTrailing)
    (h : x.base_fee = some 0#u64 → x.withdrawals_root = none) :
    RoundTrips verif_example.OptionalTrailing.Insts.LibrlpEncodeRlpEncode
      verif_example.OptionalTrailing.Insts.LibrlpDecodeRlpDecode x :=
  Librlp.Proofs.roundtrip OptionalTrailing.encodes OptionalTrailing.decodes
    (OptionalTrailing.fits x) (small_le (by omega)) (optionalTrailing_reads_back x h)

/-- **`OptionalTrailing` is canonical**, with no exception. -/
theorem OptionalTrailing.canonical :
    IsCanonical verif_example.OptionalTrailing.Insts.LibrlpEncodeRlpEncode
      verif_example.OptionalTrailing.Insts.LibrlpDecodeRlpDecode :=
  Librlp.Proofs.canonical OptionalTrailing.encodes OptionalTrailing.decodes
    optionalTrailing_canonical

end Librlp.Proofs
