module
public import Librlp.Proofs.Enc
@[expose] public section

/-!
# The codecs are lawful

`Lawful c` says that `ofItem` and `toItem` undo each other: an item holds a value exactly when it is
the item of that value. It is EthLib's `LawfulCodec`. `Canonical c` is one half of it: an item that
holds a value is the item of that value.

Every codec of `Librlp/Spec.lean` is lawful, except two that are only canonical: `option`, if the
type inside writes a value as the empty byte string, and `optionalTrailing`. In both, `Some` of such
a value has the item of `None`, so it reads back as `None`. This is in the encoding of librlp
(`optionalTrailing_not_lawful`), not in the proof.
-/

open Aeneas Aeneas.Std
open EthLib.Serialization.Rlp
open librlp
open Librlp.StdModel (byte u8 byteArray)

set_option maxRecDepth 2048

namespace Librlp.Proofs

variable {A B C D E T : Type}

/-- An item holds a value exactly when it is the item of that value. -/
def Lawful (c : Codec T) : Prop := ∀ item x, c.ofItem item = .ok x ↔ c.toItem x = item

/-- An item that holds a value is the item of that value. -/
def Canonical (c : Codec T) : Prop := ∀ item x, c.ofItem item = .ok x → c.toItem x = item

theorem Lawful.canonical {c : Codec T} (h : Lawful c) : Canonical c := fun i x => (h i x).mp

/-- `Lawful` is EthLib's class. -/
theorem lawful_iff (c : Codec T) : Lawful c ↔ @LawfulCodec T c := by
  constructor
  · intro h
    exact @LawfulCodec.mk T c (fun x => (h _ x).mpr rfl) (fun {i x} => (h i x).mp)
  · intro h i x
    exact @Codec.ofItem_eq_ok_iff T c h i x

/-- Two values with the same item are equal. -/
theorem Lawful.inj {c : Codec T} (h : Lawful c) {x y : T} (hxy : c.toItem x = c.toItem y) :
    x = y := by
  have h1 := (h _ x).mpr hxy
  rw [(h _ y).mpr rfl] at h1
  exact (Except.ok.inj h1).symm

/-- A codec through a type that corresponds one to one. -/
theorem via_lawful {β : Type} {c : Codec β} (hc : @LawfulCodec β c) {f : T → β} {g : β → T}
    (hgf : ∀ x, g (f x) = x) (hfg : ∀ y, f (g y) = y) : Lawful (Spec.via c f g) := by
  intro item x
  show g <$> c.ofItem item = .ok x ↔ c.toItem (f x) = item
  have h := @Codec.ofItem_eq_ok_iff β c hc item
  constructor
  · intro hx
    cases hy : c.ofItem item with
    | error e => rw [hy] at hx; cases hx
    | ok y =>
      rw [hy] at hx
      have : g y = x := Except.ok.inj hx
      rw [← this, hfg]
      exact h.mp hy
  · intro hx
    rw [h.mpr hx]
    exact congrArg Except.ok (hgf x)

/-! ## Integers, `bool` and `()` -/

theorem u8_lawful : Lawful Spec.u8 :=
  via_lawful (inferInstanceAs (LawfulCodec UInt8)) (fun _ => rfl) (fun _ => rfl)

theorem u16_lawful : Lawful Spec.u16 :=
  via_lawful (inferInstanceAs (LawfulCodec UInt16)) (fun _ => rfl) (fun _ => rfl)

theorem u32_lawful : Lawful Spec.u32 :=
  via_lawful (inferInstanceAs (LawfulCodec UInt32)) (fun _ => rfl) (fun _ => rfl)

theorem u64_lawful : Lawful Spec.u64 :=
  via_lawful (inferInstanceAs (LawfulCodec UInt64)) (fun _ => rfl) (fun _ => rfl)

/-- The scalars of a Rust integer type. -/
theorem scalar_lawful {ty : UScalarTy} (item : Item) (x : UScalar ty) :
    (item.toScalarBelow ty.numBits >>= fun n =>
      (Except.ok (⟨BitVec.ofNat _ n⟩ : UScalar ty) : Except RlpError (UScalar ty))) = .ok x ↔
      Item.scalar x.val = item := by
  constructor
  · intro h
    cases ht : item.toScalarBelow ty.numBits with
    | error e => rw [ht] at h; cases h
    | ok n =>
      rw [ht] at h
      obtain ⟨rfl, hn⟩ := Item.eq_scalar_of_toScalarBelow ht
      have hx : (⟨BitVec.ofNat _ n⟩ : UScalar ty) = x := Except.ok.inj h
      rw [← hx]
      congr 1
      show (BitVec.ofNat _ n).toNat = n
      rw [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt hn
  · rintro rfl
    rw [Item.toScalarBelow_scalar x.hBounds]
    refine congrArg Except.ok ?_
    apply UScalar.eq_of_val_eq
    show (BitVec.ofNat _ x.val).toNat = x.val
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt x.hBounds

theorem u128_lawful : Lawful Spec.u128 := fun item x => scalar_lawful (ty := .U128) item x

theorem usize_lawful : Lawful Spec.usize := fun item x => scalar_lawful (ty := .Usize) item x

theorem bool_lawful : Lawful Spec.bool := (lawful_iff _).mpr (inferInstanceAs (LawfulCodec Bool))

theorem unit_lawful : Lawful Spec.unit :=
  via_lawful (inferInstanceAs (LawfulCodec (Vector UInt8 0))) (fun _ => rfl)
    (fun v => by apply Vector.ext; intro i hi; omega)

/-! ## Byte strings -/

theorem array_lawful (N : Std.Usize) : Lawful (Spec.array N) := by
  refine via_lawful (inferInstanceAs (LawfulCodec (Vector UInt8 N.val))) (fun a => ?_) (fun v => ?_)
  · apply (Array.eq_iff _ _).mpr
    rw [Array.from_val]
    exact map_u8_byte a.val
  · apply Vector.toList_inj.mp
    show ((Array.from (v.toList.map StdModel.u8) _ : Std.Array Std.U8 N).val.map byte) = _
    rw [Array.from_val]
    exact map_byte_u8 v.toList

/-- A byte string holds the slice of its bytes. -/
theorem slice_ofItem (d : Slice Std.U8) : Spec.slice.ofItem (.bytes (byteArray d.val)) = .ok d := by
  have h : ((byteArray d.val).data.toList.map StdModel.u8).length ≤ Usize.max := by
    rw [byteArray_toList, map_u8_byte]; exact d.property
  show (if h : ((byteArray d.val).data.toList.map StdModel.u8).length ≤ Usize.max
    then (Except.ok (Slice.from _ h) : Except RlpError (Slice Std.U8)) else _) = _
  rw [dite_eq_left h]
  congr 1
  apply Slice.ext
  rw [Slice.from_val, byteArray_toList, map_u8_byte]

theorem slice_lawful : Lawful Spec.slice := by
  intro item x
  cases item with
  | list xs => constructor <;> intro h <;> cases h
  | bytes data =>
    constructor
    · intro h
      have h' : (if h : (data.data.toList.map StdModel.u8).length ≤ Usize.max
        then (Except.ok (Slice.from _ h) : Except RlpError (Slice Std.U8))
        else .error (.payloadTooLong data.size)) = .ok x := h
      split at h'
      · cases h'
        show Item.bytes (byteArray (Slice.val (Slice.from _ _))) = _
        rw [Slice.from_val, ← eq_byteArray]
      · cases h'
    · intro h
      rw [← h]
      exact slice_ofItem x

theorem vecU8_lawful : Lawful Spec.vecU8 := by
  intro item x
  show (fun s => (⟨s⟩ : alloc.vec.Vec Std.U8)) <$> Spec.slice.ofItem item = .ok x ↔ _
  constructor
  · intro h
    cases hs : Spec.slice.ofItem item with
    | error e => rw [hs] at h; cases h
    | ok s =>
      rw [hs] at h
      have : (⟨s⟩ : alloc.vec.Vec Std.U8) = x := Except.ok.inj h
      rw [← this]
      exact (slice_lawful item s).mp hs
  · intro h
    rw [(slice_lawful item x.slice).mpr h]
    rfl

theorem str_lawful : Lawful Spec.str := slice_lawful

theorem fromUTF8_iff (b : ByteArray) (s : String) :
    String.fromUTF8? b = some s ↔ s.toByteArray = b := by
  unfold String.fromUTF8?
  constructor
  · intro h
    split at h
    · cases h; rfl
    · cases h
  · rintro rfl
    rw [dite_eq_left s.isValidUTF8]
    rfl

theorem string_lawful : Lawful Spec.string := by
  intro item x
  cases item with
  | list xs => constructor <;> intro h <;> cases h
  | bytes data =>
    show (match String.fromUTF8? data with
      | some s => Except.ok s
      | none => .error (RlpError.wrongLength 0 data.size)) = .ok x ↔ Item.bytes x.toByteArray =
        .bytes data
    rw [Item.bytes.injEq, ← fromUTF8_iff]
    cases String.fromUTF8? data <;> simp

/-! ## `Option` -/

/-- `Option<T>` reads back only the items that it writes. -/
theorem option_canonical {c : Codec T} (h : Canonical c) : Canonical (Spec.option c) := by
  intro item x hx
  have hx' : (if item = .bytes .empty then .ok none else some <$> c.ofItem item :
    Except RlpError (Option T)) = .ok x := hx
  split at hx'
  · rename_i h0
    cases hx'
    exact h0.symm
  · cases hy : c.ofItem item with
    | error e => rw [hy] at hx'; cases hx'
    | ok y =>
      rw [hy] at hx'
      cases hx'
      exact h item y hy

/-- `Option<T>` is lawful if no value of `T` is written as the empty byte string. -/
theorem option_lawful {c : Codec T} (h : Lawful c) (hne : ∀ x, c.toItem x ≠ .bytes .empty) :
    Lawful (Spec.option c) := by
  intro item x
  refine ⟨option_canonical h.canonical item x, ?_⟩
  intro hx
  show (if item = .bytes .empty then .ok none else some <$> c.ofItem item :
    Except RlpError (Option T)) = .ok x
  cases x with
  | none => exact ite_eq_left (show item = .bytes .empty from hx.symm)
  | some y =>
    have hy : c.toItem y = item := hx
    rw [ite_eq_right (hy ▸ hne y), (h item y).mpr hy]
    rfl

/-- `Spec.option` is EthLib's codec of `Option α`, wherever EthLib has one. -/
theorem option_eq_ethlib {α : Type} [c : Codec α] [NeverEmpty α] :
    Spec.option c = (inferInstance : Codec (Option α)) := by
  unfold Spec.option
  congr 1

/-! ## Structures -/

theorem field_eq_ok {c : Codec A} (h : Lawful c) {n : Nat} {items rest : List Item} {x : A} :
    Spec.field c n items = .ok (x, rest) ↔ items = c.toItem x :: rest := by
  have hc := (lawful_iff c).mp h
  constructor
  · intro hx
    exact @Item.eq_of_readField A c hc n items rest x hx
  · rintro rfl
    exact @Item.readField_cons A c hc n x rest

/-- One field more: the first item is that of a value, and the rest is what `f` reads. -/
theorem field_bind_eq_ok {c : Codec A} (h : Lawful c) {n : Nat} {items : List Item}
    {f : A × List Item → Except RlpError T} {y : T} :
    (Spec.field c n items >>= f) = .ok y ↔
      ∃ x rest, items = c.toItem x :: rest ∧ f (x, rest) = .ok y := by
  cases hr : Spec.field c n items with
  | error e =>
    simp only [Bind.bind, Except.bind]
    constructor
    · intro h; cases h
    · rintro ⟨x, rest, hx, -⟩
      rw [(field_eq_ok h).mpr hx] at hr
      cases hr
  | ok r =>
    obtain ⟨x, rest⟩ := r
    simp only [Bind.bind, Except.bind]
    have hx := (field_eq_ok h).mp hr
    constructor
    · intro hy
      exact ⟨x, rest, hx, hy⟩
    · rintro ⟨x', rest', hx', hy⟩
      rw [hx'] at hr
      rw [(field_eq_ok h).mpr rfl] at hr
      cases hr
      exact hy

theorem pair_lawful {a : Codec A} {b : Codec B}
    (ha : Lawful a) (hb : Lawful b) :
    Lawful (Spec.pair a b) := by
  intro item x
  refine Iff.trans Item.fields_bind_eq_ok ?_
  constructor
  · rintro ⟨items, rfl, hlen, h⟩
    simp only [field_bind_eq_ok ha, field_bind_eq_ok hb] at h
    obtain ⟨x1, r1, rfl, x2, r2, rfl, h⟩ := h
    simp only [List.length_cons] at hlen
    obtain rfl := List.length_eq_zero_iff.mp (show r2.length = 0 by omega)
    cases h
    rfl
  · rintro rfl
    refine ⟨_, rfl, rfl, ?_⟩
    simp only [field_bind_eq_ok ha, field_bind_eq_ok hb]
    exact ⟨_, _, rfl, _, _, rfl, rfl⟩

theorem triple_lawful {a : Codec A} {b : Codec B} {c : Codec C}
    (ha : Lawful a) (hb : Lawful b) (hc : Lawful c) :
    Lawful (Spec.triple a b c) := by
  intro item x
  refine Iff.trans Item.fields_bind_eq_ok ?_
  constructor
  · rintro ⟨items, rfl, hlen, h⟩
    simp only [field_bind_eq_ok ha, field_bind_eq_ok hb, field_bind_eq_ok hc] at h
    obtain ⟨x1, r1, rfl, x2, r2, rfl, x3, r3, rfl, h⟩ := h
    simp only [List.length_cons] at hlen
    obtain rfl := List.length_eq_zero_iff.mp (show r3.length = 0 by omega)
    cases h
    rfl
  · rintro rfl
    refine ⟨_, rfl, rfl, ?_⟩
    simp only [field_bind_eq_ok ha, field_bind_eq_ok hb, field_bind_eq_ok hc]
    exact ⟨_, _, rfl, _, _, rfl, _, _, rfl, rfl⟩

theorem tuple4_lawful {a : Codec A} {b : Codec B} {c : Codec C} {d : Codec D}
    (ha : Lawful a) (hb : Lawful b) (hc : Lawful c) (hd : Lawful d) :
    Lawful (Spec.tuple4 a b c d) := by
  intro item x
  refine Iff.trans Item.fields_bind_eq_ok ?_
  constructor
  · rintro ⟨items, rfl, hlen, h⟩
    simp only [field_bind_eq_ok ha, field_bind_eq_ok hb, field_bind_eq_ok hc,
      field_bind_eq_ok hd] at h
    obtain ⟨x1, r1, rfl, x2, r2, rfl, x3, r3, rfl, x4, r4, rfl, h⟩ := h
    simp only [List.length_cons] at hlen
    obtain rfl := List.length_eq_zero_iff.mp (show r4.length = 0 by omega)
    cases h
    rfl
  · rintro rfl
    refine ⟨_, rfl, rfl, ?_⟩
    simp only [field_bind_eq_ok ha, field_bind_eq_ok hb, field_bind_eq_ok hc, field_bind_eq_ok hd]
    exact ⟨_, _, rfl, _, _, rfl, _, _, rfl, _, _, rfl, rfl⟩

theorem tuple5_lawful {a : Codec A} {b : Codec B} {c : Codec C} {d : Codec D} {e : Codec E}
    (ha : Lawful a) (hb : Lawful b) (hc : Lawful c) (hd : Lawful d) (he : Lawful e) :
    Lawful (Spec.tuple5 a b c d e) := by
  intro item x
  refine Iff.trans Item.fields_bind_eq_ok ?_
  constructor
  · rintro ⟨items, rfl, hlen, h⟩
    simp only [field_bind_eq_ok ha, field_bind_eq_ok hb, field_bind_eq_ok hc, field_bind_eq_ok hd,
      field_bind_eq_ok he] at h
    obtain ⟨x1, r1, rfl, x2, r2, rfl, x3, r3, rfl, x4, r4, rfl, x5, r5, rfl, h⟩ := h
    simp only [List.length_cons] at hlen
    obtain rfl := List.length_eq_zero_iff.mp (show r5.length = 0 by omega)
    cases h
    rfl
  · rintro rfl
    refine ⟨_, rfl, rfl, ?_⟩
    simp only [field_bind_eq_ok ha, field_bind_eq_ok hb, field_bind_eq_ok hc, field_bind_eq_ok hd,
      field_bind_eq_ok he]
    exact ⟨_, _, rfl, _, _, rfl, _, _, rfl, _, _, rfl, _, _, rfl, rfl⟩

theorem list_lawful {c : Codec T} (h : Lawful c) : Lawful (Spec.list c) := by
  have hc := (lawful_iff c).mp h
  intro item x
  cases item with
  | bytes d => constructor <;> intro h <;> cases h
  | list items =>
    show (items.mapM c.ofItem >>= fun xs => if h : xs.length ≤ Usize.max
      then Except.ok (alloc.vec.Vec.from xs h)
      else .error (RlpError.payloadTooLong xs.length)) = .ok x ↔
        Item.list (x.val.map c.toItem) = .list items
    rw [Item.list.injEq]
    constructor
    · intro hx
      cases hm : items.mapM c.ofItem with
      | error e => rw [hm] at hx; cases hx
      | ok xs =>
        rw [hm] at hx
        simp only [Bind.bind, Except.bind] at hx
        split at hx
        · cases hx
          rw [alloc.vec.Vec.from_val]
          exact @map_toItem_of_mapM_ofItem T c hc items xs hm
        · cases hx
    · rintro rfl
      rw [@mapM_ofItem_map_toItem T c hc x.val]
      simp only [Bind.bind, Except.bind]
      rw [dite_eq_left x.property, alloc.vec.Vec.val_from]

/-! ## The derived types -/

theorem hash_lawful : Lawful Spec.hash := array_lawful 32#usize

theorem address_lawful : Lawful Spec.address := array_lawful 20#usize

theorem simpleStruct_lawful :
    Lawful Spec.simpleStruct := by
  intro item x
  refine Iff.trans Item.fields_bind_eq_ok ?_
  constructor
  · rintro ⟨items, rfl, hlen, h⟩
    simp only [field_bind_eq_ok hash_lawful, field_bind_eq_ok u64_lawful] at h
    obtain ⟨x1, r1, rfl, x2, r2, rfl, x3, r3, rfl, h⟩ := h
    simp only [List.length_cons] at hlen
    obtain rfl := List.length_eq_zero_iff.mp (show r3.length = 0 by omega)
    cases h
    rfl
  · rintro rfl
    refine ⟨_, rfl, rfl, ?_⟩
    simp only [field_bind_eq_ok hash_lawful, field_bind_eq_ok u64_lawful]
    exact ⟨_, _, rfl, _, _, rfl, _, _, rfl, rfl⟩

theorem txLike_lawful :
    Lawful Spec.txLike := by
  intro item x
  refine Iff.trans Item.fields_bind_eq_ok ?_
  constructor
  · rintro ⟨items, rfl, hlen, h⟩
    simp only [field_bind_eq_ok u64_lawful, field_bind_eq_ok address_lawful,
      field_bind_eq_ok u128_lawful, field_bind_eq_ok vecU8_lawful, field_bind_eq_ok bool_lawful,
        field_bind_eq_ok hash_lawful] at h
    obtain ⟨x1, r1, rfl, x2, r2, rfl, x3, r3, rfl, x4, r4, rfl, x5, r5, rfl, x6, r6, rfl, x7, r7,
      rfl, x8, r8, rfl, h⟩ := h
    simp only [List.length_cons] at hlen
    obtain rfl := List.length_eq_zero_iff.mp (show r8.length = 0 by omega)
    cases h
    rfl
  · rintro rfl
    refine ⟨_, rfl, rfl, ?_⟩
    simp only [field_bind_eq_ok u64_lawful, field_bind_eq_ok address_lawful,
      field_bind_eq_ok u128_lawful, field_bind_eq_ok vecU8_lawful, field_bind_eq_ok bool_lawful,
        field_bind_eq_ok hash_lawful]
    exact ⟨_, _, rfl, _, _, rfl, _, _, rfl, _, _, rfl, _, _, rfl, _, _, rfl, _, _, rfl, _, _, rfl,
      rfl⟩

theorem wrapper_lawful : Lawful Spec.wrapper := u64_lawful

/-- Reading back an item that is known to be the one of a value. -/
theorem ofItem_of_eq {c : Codec T} (h : Lawful c) {i : Item} {x : T} (hi : c.toItem x = i) :
    c.ofItem i = .ok x := (h i x).mpr hi

/-- The value of an item, whose decoding is the first step of something that succeeds. -/
theorem of_ofItem_bind {c : Codec A} (h : Lawful c) {i : Item} {f : A → Except RlpError T} {y : T}
    (hy : (c.ofItem i >>= f) = .ok y) : ∃ x, c.toItem x = i ∧ f x = .ok y := by
  cases hx : c.ofItem i with
  | error e => rw [hx] at hy; cases hy
  | ok x =>
    rw [hx] at hy
    exact ⟨x, (h i x).mp hx, hy⟩

theorem taggedEnum_lawful : Lawful Spec.taggedEnum := by
  intro item x
  constructor
  · intro h
    match item with
    | .bytes d => cases h
    | .list [] => cases h
    | .list (tag :: fields) =>
      obtain ⟨t, rfl, h1⟩ := of_ofItem_bind (f := fun t : Std.U64 => Spec.variant t.val fields)
        u64_lawful h
      clear h
      unfold Spec.variant at h1
      split at h1
      · rename_i ht
        obtain rfl : t = 0#u64 := UScalar.eq_of_val_eq ht
        cases h1
        rfl
      · rename_i i1 i2 ht
        obtain rfl : t = 1#u64 := UScalar.eq_of_val_eq ht
        obtain ⟨a, rfl, h2⟩ := of_ofItem_bind u64_lawful h1
        obtain ⟨b, rfl, h3⟩ := of_ofItem_bind address_lawful h2
        cases h3
        rfl
      · rename_i i1 i2 ht
        obtain rfl : t = 2#u64 := UScalar.eq_of_val_eq ht
        obtain ⟨a, rfl, h2⟩ := of_ofItem_bind u64_lawful h1
        obtain ⟨b, rfl, h3⟩ := of_ofItem_bind vecU8_lawful h2
        cases h3
        rfl
      · cases h1
  · rintro rfl
    have hv : ∀ (t : Std.U64) fields, Spec.taggedEnum.ofItem (.list (Spec.u64.toItem t :: fields)) =
        Spec.variant t.val fields := by
      intro t fields
      show (Spec.u64.ofItem (Spec.u64.toItem t) >>= fun t : Std.U64 =>
        Spec.variant t.val fields) = _
      rw [ofItem_of_eq u64_lawful rfl]
      rfl
    cases x with
    | Empty => exact hv 0#u64 []
    | Transfer a b =>
      refine (hv 1#u64 _).trans ?_
      show (Spec.u64.ofItem (Spec.u64.toItem a) >>= fun a =>
        Spec.address.ofItem (Spec.address.toItem b) >>= fun b =>
          .ok (verif_example.TaggedEnum.Transfer a b)) = _
      rw [ofItem_of_eq u64_lawful rfl, ofItem_of_eq address_lawful rfl]
      rfl
    | Call a b =>
      refine (hv 2#u64 _).trans ?_
      show (Spec.u64.ofItem (Spec.u64.toItem a) >>= fun a =>
        Spec.vecU8.ofItem (Spec.vecU8.toItem b) >>= fun b =>
          .ok (verif_example.TaggedEnum.Call a b)) = _
      rw [ofItem_of_eq u64_lawful rfl, ofItem_of_eq vecU8_lawful rfl]
      rfl

theorem optionalTrailing_canonical : Canonical Spec.optionalTrailing := by
  intro item x h
  match item with
  | .bytes d => cases h
  | .list [] => cases h
  | .list [n] =>
    obtain ⟨a, rfl, h1⟩ := of_ofItem_bind u64_lawful h
    cases h1
    rfl
  | .list [n, fee] =>
    obtain ⟨a, rfl, h1⟩ := of_ofItem_bind u64_lawful h
    obtain ⟨b, rfl, h2⟩ := of_ofItem_bind u64_lawful h1
    cases h2
    rfl
  | .list [n, fee, root] =>
    obtain ⟨a, rfl, h1⟩ := of_ofItem_bind u64_lawful h
    cases hf : (Spec.option Spec.u64).ofItem fee with
    | error e => rw [hf] at h1; cases h1
    | ok b =>
      rw [hf] at h1
      have hfee := option_canonical u64_lawful.canonical _ _ hf
      obtain ⟨c, rfl, h2⟩ := of_ofItem_bind hash_lawful h1
      cases h2
      rw [← hfee]
      cases b <;> rfl
  | .list (_ :: _ :: _ :: _ :: _) => cases h

/-- `Some(0)` before a present field has the item of `None`: two values with one encoding. -/
theorem optionalTrailing_not_lawful : ¬ Lawful Spec.optionalTrailing := by
  intro h
  let x (fee : Option Std.U64) : verif_example.OptionalTrailing :=
    { number := 0#u64, base_fee := fee, withdrawals_root := some (Array.repeat 32#usize 0#u8) }
  have := h.inj (x := x none) (y := x (some 0#u64)) rfl
  have h1 := congrArg verif_example.OptionalTrailing.base_fee this
  cases h1

end Librlp.Proofs
