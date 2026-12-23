module
public import Librlp.Proofs.Structs
@[expose] public section

/-!
# Derived enums and wrappers

`TaggedEnum` is written as a list of the number of the variant and its fields, through an `RlpBuf`:
the derive generates only `encode` and `encoded_length`, and the trait provides the rest. `Wrapper`
is written as its only field.
-/

open Aeneas Aeneas.Std Result
open EthLib.Serialization.Rlp
open librlp
open Librlp.StdModel (byte u8 byteArray)

set_option maxRecDepth 2048

namespace Librlp.Proofs

/-! ## `Wrapper` -/

/-- **The derived `RlpEncode` of a wrapper is the one of its field.** -/
theorem Wrapper.encodes : Encodes Spec.wrapper verif_example.Wrapper.Insts.LibrlpEncodeRlpEncode :=
  Encodes.of_provided U64.encodes.encoded_length
    (fun _ _ _ _ => by simp [encode.RlpEncode.ENCODED_LEN.default])
    U64.encodes.encode U64.encodes.encode_to_vec U64.encodes.encode_to_slice
    (fun _ => rfl) (fun _ _ => rfl)

/-- **The derived `RlpDecode` of a wrapper is the one of its field.** -/
theorem Wrapper.decodes : Decodes Spec.wrapper verif_example.Wrapper.Insts.LibrlpDecodeRlpDecode :=
    by
  intro buf
  show verif_example.Wrapper.Insts.LibrlpDecodeRlpDecode.decode buf ⦃ _ ⦄
  unfold verif_example.Wrapper.Insts.LibrlpDecodeRlpDecode.decode
  step with U64.decodes buf as ⟨ r, rest, hr ⟩
  cases r with
  | Err e => reduce_try; exact hr
  | Ok v => reduce_try; exact hr

/-! ## `TaggedEnum` -/

theorem TaggedEnum.encoded_length.spec (x : verif_example.TaggedEnum) (e : List Std.U8)
    (he : Enc (Spec.taggedEnum.toItem x) e) (ho : e.length ≤ Usize.max) :
    verif_example.TaggedEnum.Insts.LibrlpEncodeRlpEncode.encoded_length x ⦃ n =>
      n.val = e.length ⦄ := by
  unfold verif_example.TaggedEnum.Insts.LibrlpEncodeRlpEncode.encoded_length
  cases x with
  | Empty =>
    obtain ⟨p, hp, -, rfl⟩ := he.list_inv
    obtain ⟨e1, q1, h1, hq1, rfl⟩ := hp.cons_inv
    obtain rfl := encAll_nil_iff.mp hq1
    generalize hP : e1 ++ [] = p at *
    have hl : p.length = e1.length := by
      rw [← hP]; simp only [List.length_append, List.length_nil, Nat.add_zero]
    rw [list_length] at ho ⊢
    dsimp only
    step with U64.encodes.encoded_length 0#u64 e1 h1 (by omega) as ⟨ l1, hl1 ⟩
    have hln : l1.val = p.length := by omega
    step with list_header_len.spec .list l1 as ⟨ i, hi ⟩
    rw [hln] at hi
    step as ⟨ r, hr ⟩
    omega
  | Transfer amount recipient =>
    obtain ⟨p, hp, -, rfl⟩ := he.list_inv
    obtain ⟨e1, q1, h1, hq1, rfl⟩ := hp.cons_inv
    obtain ⟨e2, q2, h2, hq2, rfl⟩ := hq1.cons_inv
    obtain ⟨e3, q3, h3, hq3, rfl⟩ := hq2.cons_inv
    obtain rfl := encAll_nil_iff.mp hq3
    generalize hP : e1 ++ (e2 ++ (e3 ++ [])) = p at *
    have hl : p.length = e1.length + e2.length + e3.length := by
      rw [← hP]; simp only [List.length_append, List.length_nil]; omega
    rw [list_length] at ho ⊢
    dsimp only
    step with U64.encodes.encoded_length 1#u64 e1 h1 (by omega) as ⟨ l1, hl1 ⟩
    step with U64.encodes.encoded_length amount e2 h2 (by omega) as ⟨ i2, hi2 ⟩
    step as ⟨ l2, hl2 ⟩
    step with (ArrayU8N.encodes 20#usize).encoded_length recipient e3 h3 (by omega) as ⟨ i3, hi3 ⟩
    step as ⟨ l3, hl3 ⟩
    have hln : l3.val = p.length := by omega
    step with list_header_len.spec .list l3 as ⟨ i, hi ⟩
    rw [hln] at hi
    step as ⟨ r, hr ⟩
    omega
  | Call gas data =>
    obtain ⟨p, hp, -, rfl⟩ := he.list_inv
    obtain ⟨e1, q1, h1, hq1, rfl⟩ := hp.cons_inv
    obtain ⟨e2, q2, h2, hq2, rfl⟩ := hq1.cons_inv
    obtain ⟨e3, q3, h3, hq3, rfl⟩ := hq2.cons_inv
    obtain rfl := encAll_nil_iff.mp hq3
    generalize hP : e1 ++ (e2 ++ (e3 ++ [])) = p at *
    have hl : p.length = e1.length + e2.length + e3.length := by
      rw [← hP]; simp only [List.length_append, List.length_nil]; omega
    rw [list_length] at ho ⊢
    dsimp only
    step with U64.encodes.encoded_length 2#u64 e1 h1 (by omega) as ⟨ l1, hl1 ⟩
    step with U64.encodes.encoded_length gas e2 h2 (by omega) as ⟨ i2, hi2 ⟩
    step as ⟨ l2, hl2 ⟩
    step with VecU8.encodes.encoded_length data e3 h3 (by omega) as ⟨ i3, hi3 ⟩
    step as ⟨ l3, hl3 ⟩
    have hln : l3.val = p.length := by omega
    step with list_header_len.spec .list l3 as ⟨ i, hi ⟩
    rw [hln] at hi
    step as ⟨ r, hr ⟩
    omega

theorem TaggedEnum.encode.spec (x : verif_example.TaggedEnum) (e : List Std.U8) (b0 : buf.RlpBuf)
    (he : Enc (Spec.taggedEnum.toItem x) e) (hr : Room b0 e.length) :
    verif_example.TaggedEnum.Insts.LibrlpEncodeRlpEncode.encode x b0 ⦃ b' =>
      Appends b0 b' e ⦄ := by
  unfold verif_example.TaggedEnum.Insts.LibrlpEncodeRlpEncode.encode
  cases x with
  | Empty =>
    obtain ⟨p, hp, -, rfl⟩ := he.list_inv
    obtain ⟨e1, q1, h1, hq1, rfl⟩ := hp.cons_inv
    obtain rfl := encAll_nil_iff.mp hq1
    generalize hP : e1 ++ [] = p at *
    have hl : p.length = e1.length := by
      rw [← hP]; simp only [List.length_append, List.length_nil, Nat.add_zero]
    have hh := hdr_length_pos .list p.length
    rw [list_length] at hr
    have hmax : b0.data.val.length + b0.lists.val.length +
      ((hdr .list p.length).length + p.length) ≤ Usize.max := hr
    dsimp only
    step with begin_list.spec b0 (hr.mono (by omega)) as ⟨ b1, hopen, hroom ⟩
    have r1 : Room b1 p.length := hroom _ (hr.mono (by omega))
    have a0 := Appends.refl b1
    step with U64.encodes.encode 0#u64 e1 b1 h1 (r1.mono (by omega))
      as ⟨ b2, w1 ⟩
    have a1 := a0.trans w1
    have hw : [] ++ e1 = p := by
      rw [← hP]; simp only [List.append_nil, List.nil_append]
    rw [hw] at a1
    exact end_list.spec b0 b1 b2 p hopen a1 (by omega)
  | Transfer amount recipient =>
    obtain ⟨p, hp, -, rfl⟩ := he.list_inv
    obtain ⟨e1, q1, h1, hq1, rfl⟩ := hp.cons_inv
    obtain ⟨e2, q2, h2, hq2, rfl⟩ := hq1.cons_inv
    obtain ⟨e3, q3, h3, hq3, rfl⟩ := hq2.cons_inv
    obtain rfl := encAll_nil_iff.mp hq3
    generalize hP : e1 ++ (e2 ++ (e3 ++ [])) = p at *
    have hl : p.length = e1.length + e2.length + e3.length := by
      rw [← hP]; simp only [List.length_append, List.length_nil]; omega
    have hh := hdr_length_pos .list p.length
    rw [list_length] at hr
    have hmax : b0.data.val.length + b0.lists.val.length +
      ((hdr .list p.length).length + p.length) ≤ Usize.max := hr
    dsimp only
    step with begin_list.spec b0 (hr.mono (by omega)) as ⟨ b1, hopen, hroom ⟩
    have r1 : Room b1 p.length := hroom _ (hr.mono (by omega))
    have a0 := Appends.refl b1
    step with U64.encodes.encode 1#u64 e1 b1 h1 (r1.mono (by omega))
      as ⟨ b2, w1 ⟩
    have r2 : Room b2 (e2.length + e3.length) :=
      w1.room (r1.mono (by omega))
    have a1 := a0.trans w1
    step with U64.encodes.encode amount e2 b2 h2 (r2.mono (by omega))
      as ⟨ b3, w2 ⟩
    have r3 : Room b3 (e3.length) :=
      w2.room (r2.mono (by omega))
    have a2 := a1.trans w2
    step with (ArrayU8N.encodes 20#usize).encode recipient e3 b3 h3 (r3.mono (by omega))
      as ⟨ b4, w3 ⟩
    have a3 := a2.trans w3
    have hw : [] ++ e1 ++ e2 ++ e3 = p := by
      rw [← hP]; simp only [List.append_assoc, List.append_nil, List.nil_append]
    rw [hw] at a3
    exact end_list.spec b0 b1 b4 p hopen a3 (by omega)
  | Call gas data =>
    obtain ⟨p, hp, -, rfl⟩ := he.list_inv
    obtain ⟨e1, q1, h1, hq1, rfl⟩ := hp.cons_inv
    obtain ⟨e2, q2, h2, hq2, rfl⟩ := hq1.cons_inv
    obtain ⟨e3, q3, h3, hq3, rfl⟩ := hq2.cons_inv
    obtain rfl := encAll_nil_iff.mp hq3
    generalize hP : e1 ++ (e2 ++ (e3 ++ [])) = p at *
    have hl : p.length = e1.length + e2.length + e3.length := by
      rw [← hP]; simp only [List.length_append, List.length_nil]; omega
    have hh := hdr_length_pos .list p.length
    rw [list_length] at hr
    have hmax : b0.data.val.length + b0.lists.val.length +
      ((hdr .list p.length).length + p.length) ≤ Usize.max := hr
    dsimp only
    step with begin_list.spec b0 (hr.mono (by omega)) as ⟨ b1, hopen, hroom ⟩
    have r1 : Room b1 p.length := hroom _ (hr.mono (by omega))
    have a0 := Appends.refl b1
    step with U64.encodes.encode 2#u64 e1 b1 h1 (r1.mono (by omega))
      as ⟨ b2, w1 ⟩
    have r2 : Room b2 (e2.length + e3.length) :=
      w1.room (r1.mono (by omega))
    have a1 := a0.trans w1
    step with U64.encodes.encode gas e2 b2 h2 (r2.mono (by omega))
      as ⟨ b3, w2 ⟩
    have r3 : Room b3 (e3.length) :=
      w2.room (r2.mono (by omega))
    have a2 := a1.trans w2
    step with VecU8.encodes.encode data e3 b3 h3 (r3.mono (by omega))
      as ⟨ b4, w3 ⟩
    have a3 := a2.trans w3
    have hw : [] ++ e1 ++ e2 ++ e3 = p := by
      rw [← hP]; simp only [List.append_assoc, List.append_nil, List.nil_append]
    rw [hw] at a3
    exact end_list.spec b0 b1 b4 p hopen a3 (by omega)

/-- **The derived `RlpEncode` of an enum** writes the EthLib list of the number of the variant and
its fields. -/
theorem TaggedEnum.encodes : Encodes Spec.taggedEnum
    verif_example.TaggedEnum.Insts.LibrlpEncodeRlpEncode := by
  have hvec : ∀ x e (out : alloc.vec.Vec Std.U8), Enc (Spec.taggedEnum.toItem x) e →
      out.val.length + e.length ≤ Usize.max →
      verif_example.TaggedEnum.Insts.LibrlpEncodeRlpEncode.encode_to_vec x out ⦃ out' =>
        out'.val = out.val ++ e ⦄ := by
    intro x e out he ho
    show encode.RlpEncode.encode_to_vec.default verif_example.TaggedEnum.Insts.LibrlpEncodeRlpEncode
      x out ⦃ _ ⦄
    exact encode_to_vec_default.spec _ x e out ho fun b hb => TaggedEnum.encode.spec x e b he hb
  refine Encodes.of_provided TaggedEnum.encoded_length.spec
    (fun _ _ _ _ => by simp [encode.RlpEncode.ENCODED_LEN.default]) TaggedEnum.encode.spec hvec ?_
    (fun _ => rfl) (fun _ _ => rfl)
  intro x e out he ho
  have hmax : out.val.length ≤ Usize.max := out.property
  show encode.RlpEncode.encode_to_slice.default verif_example.TaggedEnum.Insts.LibrlpEncodeRlpEncode
    x out ⦃ _ ⦄
  refine encode_to_slice_default.spec _ x e out ho ?_
  show encode.RlpEncode.to_rlp.default verif_example.TaggedEnum.Insts.LibrlpEncodeRlpEncode x ⦃ _ ⦄
  refine to_rlp_default.spec _ x e (TaggedEnum.encoded_length.spec x e he (by omega)) ?_
  simpa using hvec x e (alloc.vec.Vec.new Std.U8) he (by simp; omega)

/-- The items after the number of the variant are its fields. -/
theorem taggedEnum_reads :
    ReadsList Spec.taggedEnum (Field Spec.u64 fun tag xs v => Spec.variant tag.val xs = .ok v) := by
  refine ⟨fun d v h => (by cases h), fun xs v => ?_⟩
  cases xs with
  | nil => exact ⟨fun h => (by cases h), fun ⟨_, _, _, h, _⟩ => (by cases h)⟩
  | cons tag fields =>
    show (Spec.u64.ofItem tag >>= fun t : Std.U64 => Spec.variant t.val fields) = .ok v ↔ _
    cases ht : Spec.u64.ofItem tag with
    | error e =>
      constructor
      · intro h; cases h
      · rintro ⟨_, _, a, h, ha, -⟩; cases h; rw [ht] at ha; cases ha
    | ok t =>
      constructor
      · intro h; exact ⟨tag, fields, t, rfl, ht, h⟩
      · rintro ⟨_, _, a, h, ha, hv⟩; cases h; rw [ht] at ha; cases ha; exact hv

theorem ListPost.congr {T : Type} {K K' : List Item → T → Prop} {p : List Std.U8}
    {r : core.result.Result T error.RlpError} (h : ∀ xs v, K xs v ↔ K' xs v)
    (hr : ListPost K p r) : ListPost K' p r := by
  cases r with
  | Ok v => obtain ⟨xs, hxs, hv⟩ := hr; exact ⟨xs, hxs, (h xs v).mp hv⟩
  | Err e => exact fun xs v hxs hv => hr xs v hxs ((h xs v).mpr hv)

/-- Two fields of a variant are read from exactly two items. -/
theorem variant2_iff {A B T : Type} {a : Codec A} {b : Codec B} {mk : A → B → T}
    {f : List Item → Except RlpError T}
    (h2 : ∀ i j, f [i, j] = (a.ofItem i >>= fun x => b.ofItem j >>= fun y => .ok (mk x y)))
    (hn : ∀ xs v, xs.length ≠ 2 → f xs ≠ .ok v) (xs : List Item) (v : T) :
    Field a (fun x => Field b fun y => End (mk x y)) xs v ↔ f xs = .ok v := by
  constructor
  · rintro ⟨i, _, x, rfl, hx, j, _, y, rfl, hy, rfl, rfl⟩
    rw [h2, hx]
    show (b.ofItem j >>= fun y => .ok (mk x y)) = _
    rw [hy]
    rfl
  · intro h
    match xs with
    | [i, j] =>
      rw [h2] at h
      cases hx : a.ofItem i with
      | error e => rw [hx] at h; cases h
      | ok x =>
        rw [hx] at h
        have h' : (b.ofItem j >>= fun y => .ok (mk x y)) = .ok v := h
        cases hy : b.ofItem j with
        | error e => rw [hy] at h'; cases h'
        | ok y =>
          rw [hy] at h'
          cases h'
          exact ⟨i, _, x, rfl, hx, j, _, y, rfl, hy, rfl, rfl⟩
    | [] => exact absurd h (hn _ v (by simp))
    | [_] => exact absurd h (hn _ v (by simp))
    | _ :: _ :: _ :: _ => exact absurd h (hn _ v (by simp))

/-- **The derived `RlpDecode` of an enum** reads the EthLib list of the number of a variant and
exactly its fields. Any other number is an error. -/
theorem TaggedEnum.decodes :
    Decodes Spec.taggedEnum verif_example.TaggedEnum.Insts.LibrlpDecodeRlpDecode := by
  have hread := taggedEnum_reads
  intro buf
  show verif_example.TaggedEnum.Insts.LibrlpDecodeRlpDecode.decode buf ⦃ _ ⦄
  unfold verif_example.TaggedEnum.Insts.LibrlpDecodeRlpDecode.decode
  step as ⟨ r, rest, hr ⟩
  cases r with
  | Err e => reduce_try; exact DecodePost.of_list_err hread hr
  | Ok p0 =>
  reduce_try
  have hp0 := hr.2
  step with U64.decodes p0 as ⟨ r1, p1, h1 ⟩
  cases r1 with
  | Err e => reduce_try; exact DecodePost.of_list hread hr (.field_err hp0 h1)
  | Ok tag =>
  reduce_try
  have hp1 := Nat.le_trans h1.rest_le hp0
  -- What is left to prove: the fields of the variant.
  have hfin : ∀ {r}, ListPost (fun xs v => Spec.variant tag.val xs = .ok v) p1.val r →
      DecodePost Spec.taggedEnum buf.val r rest.val :=
    fun h => DecodePost.of_list hread hr (.field_ok h1 h)
  split
  · -- `Empty`
    have hk : ∀ xs v, End verif_example.TaggedEnum.Empty xs v ↔
        Spec.variant (0#u64 : Std.U64).val xs = .ok v := by
      intro xs v
      match xs with
      | [] => exact ⟨fun h => congrArg Except.ok h.2.symm, fun h => ⟨rfl, (Except.ok.inj h).symm⟩⟩
      | _ :: _ => exact ⟨fun h => (by cases h.1), fun h => (by cases h)⟩
    step with check_list_consumed.spec p1 _ as ⟨ s, hs ⟩
    rcases hs with ⟨hs, rfl⟩ | ⟨hs, _, rfl, _⟩
    · reduce_try; exact hfin (ListPost.congr hk (.end_ok hs))
    · reduce_try; exact hfin (ListPost.congr hk (.end_err hs))
  · -- `Transfer`
    have hk := variant2_iff (a := Spec.u64) (b := Spec.address)
      (mk := verif_example.TaggedEnum.Transfer) (f := Spec.variant (1#u64 : Std.U64).val)
      (fun _ _ => rfl) (fun xs v hn h => by
        match xs with
        | [] => cases h
        | [_] => cases h
        | [_, _] => exact hn rfl
        | _ :: _ :: _ :: _ => cases h)
    step with U64.decodes p1 as ⟨ r2, p2, h2 ⟩
    cases r2 with
    | Err e => reduce_try; exact hfin (ListPost.congr hk (.field_err hp1 h2))
    | Ok x2 =>
    reduce_try
    have hp2 := Nat.le_trans h2.rest_le hp1
    step with (ArrayU8N.decodes 20#usize) p2 as ⟨ r3, p3, h3 ⟩
    cases r3 with
    | Err e => reduce_try; exact hfin (ListPost.congr hk (.field_ok h2 (.field_err hp2 h3)))
    | Ok x3 =>
    reduce_try
    step with check_list_consumed.spec p3 _ as ⟨ s, hs ⟩
    rcases hs with ⟨hs, rfl⟩ | ⟨hs, _, rfl, _⟩
    · reduce_try; exact hfin (ListPost.congr hk (.field_ok h2 (.field_ok h3 (.end_ok hs))))
    · reduce_try; exact hfin (ListPost.congr hk (.field_ok h2 (.field_ok h3 (.end_err hs))))
  · -- `Call`
    have hk := variant2_iff (a := Spec.u64) (b := Spec.vecU8)
      (mk := verif_example.TaggedEnum.Call) (f := Spec.variant (2#u64 : Std.U64).val)
      (fun _ _ => rfl) (fun xs v hn h => by
        match xs with
        | [] => cases h
        | [_] => cases h
        | [_, _] => exact hn rfl
        | _ :: _ :: _ :: _ => cases h)
    step with U64.decodes p1 as ⟨ r2, p2, h2 ⟩
    cases r2 with
    | Err e => reduce_try; exact hfin (ListPost.congr hk (.field_err hp1 h2))
    | Ok x2 =>
    reduce_try
    have hp2 := Nat.le_trans h2.rest_le hp1
    step with VecU8.decodes p2 as ⟨ r3, p3, h3 ⟩
    cases r3 with
    | Err e => reduce_try; exact hfin (ListPost.congr hk (.field_ok h2 (.field_err hp2 h3)))
    | Ok x3 =>
    reduce_try
    step with check_list_consumed.spec p3 _ as ⟨ s, hs ⟩
    rcases hs with ⟨hs, rfl⟩ | ⟨hs, _, rfl, _⟩
    · reduce_try; exact hfin (ListPost.congr hk (.field_ok h2 (.field_ok h3 (.end_ok hs))))
    · reduce_try; exact hfin (ListPost.congr hk (.field_ok h2 (.field_ok h3 (.end_err hs))))
  · -- Any other number
    rename_i n0 n1 n2
    have hbad : ∀ xs v, Spec.variant tag.val xs ≠ .ok v := by
      intro xs v h
      unfold Spec.variant at h
      split at h
      · rename_i ht; exact n0 (UScalar.eq_of_val_eq ht)
      · rename_i ht; exact n1 (UScalar.eq_of_val_eq ht)
      · rename_i ht; exact n2 (UScalar.eq_of_val_eq ht)
      · cases h
    obtain ⟨a, ha⟩ := new_display_ok U64.Insts.CoreFmtDisplay tag
    simp only [ha, bind_ok]
    obtain ⟨a1, ha1⟩ := arguments_new_ok (Array.make 25#usize _ _) (Array.make 1#usize [a] _)
    rw [ha1]
    simp only [bind_ok]
    obtain ⟨s, hs⟩ := format_ok a1
    simp only [hs, core.hint.must_use, bind_ok, WP.spec_ok, WP.uncurry'_pair]
    exact hfin (fun xs v _ h => hbad xs v h)

end Librlp.Proofs
