module
public import Librlp.Proofs.ByteTypes
@[expose] public section

/-!
# `Cow`, `Box` and `Arc` of byte strings and text

Each of them encodes and decodes as the type it points to. In Aeneas a `Box<T>` and an `Arc<T>`
are a `T`, so `Box<[u8]>` and `Arc<[u8]>` are slices and `Box<str>` is a `str`. A `Cow` is
borrowed or owned, and decodes to an owned value.
-/

open Aeneas Aeneas.Std Result
open EthLib.Serialization.Rlp
open librlp
open Librlp.StdModel (byte u8 byteArray)

namespace Librlp.Proofs

/-! ## Transport -/

/-- A type written through `f` to one that encodes as `c`, where `f` succeeds when the encoding fits
and keeps the item. -/
theorem Encodes.of_as_ref {T U : Type} {c : Codec T} {c' : Codec U} {inst : encode.RlpEncode T}
    {inst' : encode.RlpEncode U} (h : Encodes c inst) (f : U → Result T)
    (hf : ∀ x e, Enc (c'.toItem x) e → e.length ≤ Usize.max →
      ∃ y, f x = ok y ∧ c.toItem y = c'.toItem x)
    (h0 : ∀ e : List Std.U8, inst'.ENCODED_LEN ⦃ o => ∀ n, o = some n → n.val = e.length ⦄)
    (h1 : ∀ x, inst'.encoded_length x = Std.bind (f x) inst.encoded_length)
    (h3 : ∀ x b, inst'.encode x b = Std.bind (f x) fun y => inst.encode y b)
    (h4 : ∀ x out, inst'.encode_to_vec x out = Std.bind (f x) fun y => inst.encode_to_vec y out)
    (h5 : ∀ x out, inst'.encode_to_slice x out =
      Std.bind (f x) fun y => inst.encode_to_slice y out)
    (h6 : ∀ x, inst'.to_rlp x = encode.RlpEncode.to_rlp.default inst' x)
    (h7 : ∀ x out, inst'.encode_into x out = encode.RlpEncode.encode_into.default inst' x out) :
    Encodes c' inst' := by
  refine Encodes.of_provided ?_ ?_ ?_ ?_ ?_ h6 h7
  · intro x e hx he
    obtain ⟨y, hy, hc⟩ := hf x e hx he
    rw [h1, hy, bind_ok]
    exact h.encoded_length y e (by rw [hc]; exact hx) he
  · exact fun _ e _ _ => h0 e
  · intro x e b hx hr
    obtain ⟨y, hy, hc⟩ := hf x e hx (by unfold Room at hr; omega)
    rw [h3, hy, bind_ok]
    exact h.encode y e b (by rw [hc]; exact hx) hr
  · intro x e out hx ho
    obtain ⟨y, hy, hc⟩ := hf x e hx (by omega)
    rw [h4, hy, bind_ok]
    exact h.encode_to_vec y e out (by rw [hc]; exact hx) ho
  · intro x e out hx ho
    obtain ⟨y, hy, hc⟩ := hf x e hx (by have := out.property; omega)
    rw [h5, hy, bind_ok]
    exact h.encode_to_slice y e out (by rw [hc]; exact hx) ho

/-- What a decoder gives, mapped by `g`, when the codec maps its values by `g` too. -/
theorem DecodePost.map {T U : Type} {c : Codec T} {c' : Codec U} (g : T → U)
    (hc : ∀ x, c'.ofItem x = g <$> c.ofItem x) {l rest : List Std.U8}
    {r : core.result.Result T error.RlpError} (h : DecodePost c l r rest) :
    DecodePost c' l (match r with | .Ok v => .Ok (g v) | .Err e => .Err e) rest := by
  cases r with
  | Ok v =>
    obtain ⟨x, e, he, hl, hp, hx⟩ := h
    exact ⟨x, e, he, hl, hp, by rw [hc, hx]; rfl⟩
  | Err err =>
    intro x e t v he hl hp hv
    rw [hc] at hv
    cases hx : c.ofItem x with
    | ok w => exact h x e t w he hl hp hx
    | error _ => rw [hx] at hv; cases hv

/-! ## `Box<[u8]>` and `Arc<[u8]>` -/

/-- **`Box<[u8]>` encodes as an EthLib byte string.** -/
theorem BoxSliceU8.encodes : Encodes Spec.slice BoxSliceU8.Insts.LibrlpEncodeRlpEncode := by
  exact Encodes.of_as_ref SliceU8.encodes (Box.Insts.CoreConvertAsRef.as_ref alloc.alloc.Global)
    (fun x _ _ _ => ⟨x, rfl, rfl⟩) (fun _ => by simp [encode.RlpEncode.ENCODED_LEN.default]) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)

/-- **`Box<[u8]>` decodes as an EthLib byte string.** -/
theorem BoxSliceU8.decodes : Decodes Spec.slice BoxSliceU8.Insts.LibrlpDecodeRlpDecode := by
  have hc : ∀ x, Spec.slice.ofItem x = alloc.vec.Vec.deref <$> Spec.vecU8.ofItem x := by
    intro x
    show _ = alloc.vec.Vec.deref <$>
      ((fun s => (⟨s⟩ : alloc.vec.Vec Std.U8)) <$> Spec.slice.ofItem x)
    cases Spec.slice.ofItem x with
    | error _ => rfl
    | ok s =>
      show Except.ok s = Except.ok (alloc.vec.Vec.deref ⟨s⟩)
      congr 1
      apply Slice.ext
      rw [deref_val]
      rfl
  intro buf
  show BoxSliceU8.Insts.LibrlpDecodeRlpDecode.decode buf ⦃ _ ⦄
  unfold BoxSliceU8.Insts.LibrlpDecodeRlpDecode.decode
  step with VecU8.decodes buf as ⟨ r, rest, hr ⟩
  have hm := DecodePost.map alloc.vec.Vec.deref hc hr
  cases r with
  | Ok v =>
    reduce_try
    simp only [alloc.vec.Vec.into_boxed_slice, bind_ok, WP.spec_ok, WP.uncurry'_pair]
    exact hm
  | Err e =>
    reduce_try
    exact hm

/-- **`Arc<[u8]>` encodes as an EthLib byte string.** -/
theorem ArcSliceU8.encodes :
    Encodes Spec.slice alloc.rcs.arc.ArcSliceU8.Insts.LibrlpEncodeRlpEncode := by
  exact Encodes.of_as_ref SliceU8.encodes
    (alloc.rcs.arc.Arc.Insts.CoreConvertAsRef.as_ref alloc.alloc.Global)
    (fun x _ _ _ => ⟨x, rfl, rfl⟩) (fun _ => by simp [encode.RlpEncode.ENCODED_LEN.default]) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)

/-! ## `Box<str>` -/

/-- **`Box<str>` encodes as its bytes.** -/
theorem BoxStr.encodes : Encodes Spec.boxStr BoxStr.Insts.LibrlpEncodeRlpEncode := by
  exact Encodes.of_as_ref Str.encodes (Box.Insts.CoreConvertAsRef.as_ref alloc.alloc.Global)
    (fun x _ _ _ => ⟨x, rfl, rfl⟩) (fun _ => by simp [encode.RlpEncode.ENCODED_LEN.default]) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)

/-- **`Box<str>` decodes from a byte string that is UTF-8**, to those bytes. -/
theorem BoxStr.decodes : Decodes Spec.boxStr BoxStr.Insts.LibrlpDecodeRlpDecode := by
  intro buf
  show BoxStr.Insts.LibrlpDecodeRlpDecode.decode buf ⦃ _ ⦄
  unfold BoxStr.Insts.LibrlpDecodeRlpDecode.decode
  step with String.decodes buf as ⟨ r, rest, hr ⟩
  cases r with
  | Ok s =>
    reduce_try
    obtain ⟨x, e, he, hl, hp, hx⟩ := hr
    have hb : s.toByteArray = byteArray (strBytes s) := by rw [strBytes, ← eq_byteArray]
    have hxs : x = .bytes (byteArray (strBytes s)) := by
      rw [← hb]
      exact ((string_lawful x s).mp hx).symm
    -- The payload has at most 1 GiB, so the bytes of the string fit in a slice.
    have hlen : (strBytes s).length ≤ Usize.max := by
      rw [hxs, payloadSize_bytes] at hp
      exact le_trans hp maxPayload_le_usize
    obtain ⟨y, hy, hyv⟩ : ∃ y : Str, alloc.string.String.into_boxed_str s = ok y ∧
        y.val = strBytes s := ⟨_, string_as_bytes_eq hlen, Slice.from_val _ _⟩
    rw [hy, bind_ok]
    simp only [WP.spec_ok, WP.uncurry'_pair]
    refine ⟨x, e, he, hl, hp, ?_⟩
    show (Spec.string.ofItem x >>= fun t => Spec.slice.ofItem (.bytes t.toByteArray)) = _
    rw [hx]
    show Spec.slice.ofItem (.bytes s.toByteArray) = _
    have := slice_ofItem y
    rwa [hyv, ← hb] at this
  | Err err =>
    reduce_try
    intro x e t v he hl hp hv
    cases hx : Spec.string.ofItem x with
    | ok w => exact hr x e t w he hl hp hx
    | error _ =>
      have : Spec.boxStr.ofItem x =
          (Spec.string.ofItem x >>= fun t => Spec.slice.ofItem (.bytes t.toByteArray)) := rfl
      rw [this, hx] at hv
      cases hv

/-! ## `Cow<[u8]>` and `Cow<str>` -/

/-- **`Cow<[u8]>` encodes as the bytes it holds**, borrowed or owned. -/
theorem CowBytes.encodes :
    Encodes Spec.cowBytes alloc.borrow.CowASliceU8VecU8.Insts.LibrlpEncodeRlpEncode := by
  refine Encodes.of_as_ref SliceU8.encodes
    (alloc.borrow.Cow.Insts.CoreConvertAsRef.as_ref
      (Slice.Insts.AllocBorrowToOwnedVec core.clone.CloneU8))
    (fun x _ _ _ => ?_) (fun _ => by simp [encode.RlpEncode.ENCODED_LEN.default]) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
  cases x with
  | Borrowed s => exact ⟨s, rfl, rfl⟩
  | Owned v =>
    refine ⟨alloc.vec.Vec.deref v, rfl, ?_⟩
    show Item.bytes (byteArray (alloc.vec.Vec.deref v).val) = Item.bytes (byteArray v.val)
    rw [deref_val]

/-- **`Cow<[u8]>` decodes as an EthLib byte string**, to an owned vector. -/
theorem CowBytes.decodes :
    Decodes Spec.cowBytes alloc.borrow.CowASliceU8VecU8.Insts.LibrlpDecodeRlpDecode := by
  intro buf
  show alloc.borrow.CowASliceU8VecU8.Insts.LibrlpDecodeRlpDecode.decode buf ⦃ _ ⦄
  unfold alloc.borrow.CowASliceU8VecU8.Insts.LibrlpDecodeRlpDecode.decode
  step with VecU8.decodes buf as ⟨ r, rest, hr ⟩
  have hm := DecodePost.map (c' := Spec.cowBytes) alloc.borrow.Cow.Owned (fun _ => rfl) hr
  cases r with
  | Ok v =>
    reduce_try
    exact hm
  | Err e =>
    reduce_try
    exact hm

/-- **`Cow<str>` encodes as the bytes of the text**, borrowed or owned. -/
theorem CowStr.encodes :
    Encodes Spec.cowStr alloc.borrow.CowAStrString.Insts.LibrlpEncodeRlpEncode := by
  refine Encodes.of_as_ref Str.encodes
    (alloc.borrow.Cow.Insts.CoreConvertAsRef.as_ref Str.Insts.AllocBorrowToOwnedString)
    (fun x e hx _ => ?_) (fun _ => by simp [encode.RlpEncode.ENCODED_LEN.default]) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
  cases x with
  | Borrowed s => exact ⟨s, rfl, rfl⟩
  | Owned s =>
    have hb : s.toByteArray = byteArray (strBytes s) := by rw [strBytes, ← eq_byteArray]
    have hx' : Enc (.bytes (byteArray (strBytes s))) e := by
      rw [← hb]
      exact hx
    -- The encoding is at least as long as the bytes, so they fit in a slice.
    have hle := length_le_strEnc (strBytes s)
    rw [← hx'.bytes_inv.2] at hle
    refine ⟨Slice.from (strBytes s) (by omega), string_as_bytes_eq (by omega), ?_⟩
    show Item.bytes (byteArray (Slice.from (strBytes s) _).val) = Item.bytes s.toByteArray
    rw [Slice.from_val, hb]

/-- **`Cow<str>` decodes from a byte string that is UTF-8**, to an owned `String`. -/
theorem CowStr.decodes :
    Decodes Spec.cowStr alloc.borrow.CowAStrString.Insts.LibrlpDecodeRlpDecode := by
  intro buf
  show alloc.borrow.CowAStrString.Insts.LibrlpDecodeRlpDecode.decode buf ⦃ _ ⦄
  unfold alloc.borrow.CowAStrString.Insts.LibrlpDecodeRlpDecode.decode
  step with String.decodes buf as ⟨ r, rest, hr ⟩
  have hm := DecodePost.map (c' := Spec.cowStr) alloc.borrow.Cow.Owned (fun _ => rfl) hr
  cases r with
  | Ok v =>
    reduce_try
    exact hm
  | Err e =>
    reduce_try
    exact hm

end Librlp.Proofs
