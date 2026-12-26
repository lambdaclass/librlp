module
public import Librlp.Proofs.Lawful
public import Librlp.Proofs.Model
@[expose] public section

/-!
# `Option` and tuples

Both are proved for any types inside, from what is known about those (`Encodes`, `Decodes`). The
four tuples are one Rust macro, so their proofs are the same text with more fields.
-/

open Aeneas Aeneas.Std Result
open EthLib.Serialization.Rlp
open librlp
open Librlp.StdModel (byte u8 byteArray)

set_option maxRecDepth 2048

namespace Librlp.Proofs

variable {T A B C D E : Type}

/-! ## `Option` -/

theorem enc_empty : Enc (.bytes .empty) [128#u8] := enc_bytes (d := []) (by decide)

/-- **`Option<T>` encodes `None` as the empty byte string, and `Some(x)` as `x`.** -/
theorem Option.encodes {c : Codec T} {inst : encode.RlpEncode T} (h : Encodes c inst) :
    Encodes (Spec.option c) (core.option.Option.Insts.LibrlpEncodeRlpEncode inst) := by
  have h0 : ∀ e, Enc ((Spec.option c).toItem none) e → e = [128#u8] := fun e he => he.inj enc_empty
  refine Encodes.of_provided ?_ ?_ ?_ ?_ ?_ (fun _ => rfl) (fun _ _ => rfl)
  · intro x e he hl
    show core.option.Option.Insts.LibrlpEncodeRlpEncode.encoded_length inst x ⦃ _ ⦄
    unfold core.option.Option.Insts.LibrlpEncodeRlpEncode.encoded_length
    cases x with
    | none => rw [h0 e he]; simp
    | some x => exact h.encoded_length x e he hl
  · intro x e _ _
    simp [encode.RlpEncode.ENCODED_LEN.default]
  · intro x e b he hr
    show core.option.Option.Insts.LibrlpEncodeRlpEncode.encode inst x b ⦃ _ ⦄
    unfold core.option.Option.Insts.LibrlpEncodeRlpEncode.encode
    cases x with
    | none => rw [h0 e he] at hr ⊢; exact put_u8.spec b _ hr
    | some x => exact h.encode x e b he hr
  · intro x e out he ho
    show core.option.Option.Insts.LibrlpEncodeRlpEncode.encode_to_vec inst x out ⦃ _ ⦄
    unfold core.option.Option.Insts.LibrlpEncodeRlpEncode.encode_to_vec
    cases x with
    | none =>
      rw [h0 e he] at ho ⊢
      simp only [List.length_singleton] at ho
      exact alloc.vec.Vec.push_spec out _ (by omega)
    | some x => exact h.encode_to_vec x e out he ho
  · intro x e out he ho
    show core.option.Option.Insts.LibrlpEncodeRlpEncode.encode_to_slice inst x out ⦃ _ ⦄
    unfold core.option.Option.Insts.LibrlpEncodeRlpEncode.encode_to_slice
    cases x with
    | none =>
      rw [h0 e he] at ho ⊢
      simp only [List.length_singleton] at ho ⊢
      step as ⟨ out', hout ⟩
      refine ⟨rfl, ?_⟩
      rw [hout, Slice.set_val_eq]
      exact set_zero_eq ho _
    | some x => exact h.encode_to_slice x e out he ho

/-- What the decoder of `T` gives is right for `Some`, if the input does not start with `0x80`. -/
theorem DecodePost.some {c : Codec T} {l rest : List Std.U8}
    {r : core.result.Result T error.RlpError} (h : DecodePost c l r rest)
    (h80 : ∀ b ∈ l.head?, b ≠ 128#u8) :
    DecodePost (Spec.option c) l (match r with | .Ok v => .Ok (some v) | .Err e => .Err e) rest :=
      by
  -- The item at the front is not the empty byte string.
  have hne : ∀ x e t, Enc x e → l = e ++ t → x ≠ .bytes .empty := by
    rintro x e t hx rfl rfl
    rw [hx.inj enc_empty] at h80
    exact h80 _ rfl rfl
  have hof : ∀ x, x ≠ Item.bytes .empty →
      (Spec.option c).ofItem x = Option.some <$> c.ofItem x := fun x hx => ite_eq_right hx
  cases r with
  | Ok v =>
    obtain ⟨x, e, hx, hl, hle, hv⟩ := h
    refine ⟨x, e, hx, hl, hle, ?_⟩
    rw [hof x (hne x e _ hx hl), hv]
    rfl
  | Err e =>
    intro x f t v hx hl hle hv
    rw [hof x (hne x f t hx hl)] at hv
    cases hy : c.ofItem x with
    | error e => rw [hy] at hv; cases hv
    | ok y => exact h x f t y hx hl hle hy

/-- **`Option<T>` decodes as `Spec.option`**: `0x80` is `None`, whatever `T` is. -/
theorem Option.decodes {c : Codec T} {inst : decode.RlpDecode T} (h : Decodes c inst) :
    Decodes (Spec.option c) (core.option.Option.Insts.LibrlpDecodeRlpDecode inst) := by
  intro buf
  show core.option.Option.Insts.LibrlpDecodeRlpDecode.decode inst buf ⦃ _ ⦄
  unfold core.option.Option.Insts.LibrlpDecodeRlpDecode.decode
  step as ⟨ b, hb ⟩
  -- The branch that decodes a `T`.
  have hsome : (∀ b ∈ buf.val.head?, b ≠ 128#u8) →
      (do
        let (r, buf1) ← inst.decode buf
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val =>
          ok (core.result.Result.Ok (some val), buf1)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            (Option T) (core.convert.FromSame error.RlpError) residual
          ok (r1, buf1))
        ⦃ r rest => DecodePost (Spec.option c) buf.val r rest.val ⦄ := by
    intro h80
    step with h buf as ⟨ r, rest, hr ⟩
    cases r with
    | Ok v => reduce_try; exact hr.some h80
    | Err e => reduce_try; exact hr.some h80
  rcases hs : buf.val with _ | ⟨c', tl⟩
  · have : b = true := by rw [hb]; simp [Slice.length, hs]
    rw [ite_eq_left this, ← hs]
    exact hsome (by simp [hs])
  · have : ¬ b = true := by rw [hb]; simp [Slice.length, hs]
    rw [ite_eq_right this]
    step as ⟨ i, hi ⟩
    have hic : i = c' := by simp [hi, hs]
    subst hic
    by_cases h80 : i = 128#u8
    · simp only [h80, ↓reduceIte]
      step as ⟨ rest, hrest, _ ⟩
      refine ⟨.bytes .empty, [128#u8], enc_empty, ?_, ?_, rfl⟩
      · rw [hrest, hs]; rfl
      · show (byteArray []).size ≤ _
        simp
    · rw [ite_eq_right h80, ← hs]
      exact hsome (by rw [hs]; simpa using h80)

/-! ## Writing the fields of a list -/

/-- The slice `cur`, of which `pos` bytes are written: they are `w`, and the rest is still that of
`out`. -/
def Written (out w : List Std.U8) (cur : Slice Std.U8) (pos : Std.Usize) : Prop :=
  cur.val = w ++ out.drop w.length ∧ pos.val = w.length ∧ w.length ≤ out.length

theorem Written.length {out w : List Std.U8} {cur : Slice Std.U8} {pos : Std.Usize}
    (h : Written out w cur pos) : cur.val.length = out.length := by
  obtain ⟨h1, -, h3⟩ := h
  rw [h1, List.length_append, List.length_drop]
  omega

/-- There is room for the next field. -/
theorem Written.room {out w : List Std.U8} {cur s : Slice Std.U8} {pos : Std.Usize} {n : Nat}
    (h : Written out w cur pos) (hs : s.val = cur.val.drop pos.val)
    (hn : w.length + n ≤ out.length) : n ≤ s.val.length := by
  rw [hs, List.length_drop, h.length, h.2.1]
  omega

/-- The next field `e` was written into the rest `s` of the slice. -/
theorem Written.field {out w e : List Std.U8} {cur cur' s s1 : Slice Std.U8}
    {pos n pos' : Std.Usize} (h : Written out w cur pos) (hs : s.val = cur.val.drop pos.val)
    (hn : n.val = e.length) (hs1 : s1.val = e ++ s.val.drop e.length)
    (hcur : cur'.val = cur.val.setSlice! pos.val s1.val) (hpos : pos'.val = pos.val + n.val)
    (hl : w.length + e.length ≤ out.length) : Written out (w ++ e) cur' pos' := by
  have hc := h.length
  obtain ⟨h1, h2, h3⟩ := h
  have hd : cur.val.drop pos.val = out.drop w.length := by rw [h1, h2, List.drop_left' rfl]
  have hsl : s1.val.length = out.length - w.length := by
    rw [hs1, hs, hd, List.length_append, List.length_drop, List.length_drop]; omega
  refine ⟨?_, by rw [hpos, h2, hn, List.length_append], by rw [List.length_append]; omega⟩
  rw [hcur, setSlice_eq _ _ _ (by omega), List.drop_of_length_le (by omega), List.append_nil, hs1,
    hs, hd, h1, h2, List.take_left' rfl, List.drop_drop, List.length_append, List.append_assoc]

/-- The payload of a list and its header, as the sum of the parts. -/
theorem list_length (p : List Std.U8) :
    (hdr .list p.length ++ p).length = (hdr .list p.length).length + p.length := by
  rw [List.length_append]

/-! ## `(A, B)` -/

section
variable {a : Codec A} {b : Codec B}
  {ea : encode.RlpEncode A} {eb : encode.RlpEncode B}

theorem Pair.encoded_length.spec (ha : Encodes a ea) (hb : Encodes b eb) (x : A × B)
    (e : List Std.U8)
    (he : Enc ((Spec.pair a b).toItem x) e) (ho : e.length ≤ Usize.max) :
    Pair.Insts.LibrlpEncodeRlpEncode.encoded_length ea eb x ⦃ n =>
      n.val = e.length ⦄ := by
  obtain ⟨x1, x2⟩ := x
  obtain ⟨p, hp, -, rfl⟩ := he.list_inv
  obtain ⟨e1, q1, h1, hq1, rfl⟩ := hp.cons_inv
  obtain ⟨e2, q2, h2, hq2, rfl⟩ := hq1.cons_inv
  obtain rfl := encAll_nil_iff.mp hq2
  generalize hP : e1 ++ (e2 ++ []) = p at *
  have hl : p.length = e1.length + e2.length := by
    rw [← hP]; simp only [List.length_append, List.length_nil]; omega
  rw [list_length] at ho ⊢
  unfold Pair.Insts.LibrlpEncodeRlpEncode.encoded_length
  step with ha.encoded_length x1 e1 h1 (by omega) as ⟨ i1, hi1 ⟩
  step as ⟨ l1, hl1 ⟩
  step with hb.encoded_length x2 e2 h2 (by omega) as ⟨ i2, hi2 ⟩
  step as ⟨ l2, hl2 ⟩
  have hz : (0#usize).val = 0 := rfl
  have hln : l2.val = p.length := by omega
  step with list_header_len.spec .list l2 as ⟨ i, hi ⟩
  rw [hln] at hi
  step as ⟨ r, hr ⟩
  omega

theorem Pair.encode_to_slice.spec (ha : Encodes a ea) (hb : Encodes b eb) (x : A × B)
    (e : List Std.U8)
    (out : Slice Std.U8) (he : Enc ((Spec.pair a b).toItem x) e) (ho : e.length ≤ out.val.length) :
    Pair.Insts.LibrlpEncodeRlpEncode.encode_to_slice ea eb x out ⦃ n out' =>
      n.val = e.length ∧ out'.val = e ++ out.val.drop e.length ⦄ := by
  obtain ⟨x1, x2⟩ := x
  obtain ⟨p, hp, -, rfl⟩ := he.list_inv
  obtain ⟨e1, q1, h1, hq1, rfl⟩ := hp.cons_inv
  obtain ⟨e2, q2, h2, hq2, rfl⟩ := hq1.cons_inv
  obtain rfl := encAll_nil_iff.mp hq2
  generalize hP : e1 ++ (e2 ++ []) = p at *
  have hl : p.length = e1.length + e2.length := by
    rw [← hP]; simp only [List.length_append, List.length_nil]; omega
  have hmax := out.property
  rw [list_length] at ho
  unfold Pair.Insts.LibrlpEncodeRlpEncode.encode_to_slice
  dsimp only
  step with ha.encoded_length x1 e1 h1 (by omega) as ⟨ i1, hi1 ⟩
  step as ⟨ l1, hl1 ⟩
  step with hb.encoded_length x2 e2 h2 (by omega) as ⟨ i2, hi2 ⟩
  step as ⟨ l2, hl2 ⟩
  have hz : (0#usize).val = 0 := rfl
  have hln : l2.val = p.length := by omega
  step with encode_to.spec .list { list := true, payload_length := l2 } out rfl (by
    show (hdr .list l2.val).length ≤ out.val.length
    rw [hln]; omega) as ⟨ pos, cur, hpos, hcur ⟩
  simp only [hln] at hpos hcur
  have w0 : Written out.val (hdr .list p.length) cur pos := ⟨hcur, hpos, by omega⟩
  step as ⟨ fin, hfin ⟩
  have c1 := w0.length
  have m1 := w0.2.1
  step as ⟨ s1, back1, hs1, _, hback1 ⟩
  step with ha.encode_to_slice x1 e1 s1 h1 (w0.room hs1 (by omega))
    as ⟨ n1, t1, hn1, ht1 ⟩
  step as ⟨ pos1, hpos1 ⟩
  have w1 := w0.field hs1 hn1 ht1 (hback1 t1) hpos1 (by omega)
  have c2 := w1.length
  have m2 := w1.2.1
  simp only [List.length_append] at m2
  step as ⟨ s2, back2, hs2, _, hback2 ⟩
  step with hb.encode_to_slice x2 e2 s2 h2 (w1.room hs2 (by simp only [List.length_append]; omega))
    as ⟨ n2, t2, hn2, ht2 ⟩
  step as ⟨ pos2, hpos2 ⟩
  have w2 := w1.field hs2 hn2 ht2 (hback2 t2) hpos2 (by simp only [List.length_append]; omega)
  have hw : hdr .list p.length ++ e1 ++ e2 = hdr .list p.length ++ p := by
    rw [← hP]; simp only [List.append_assoc, List.append_nil]
  rw [hw] at w2
  obtain ⟨hw1, hw2, -⟩ := w2
  step with check_list_end.spec pos2 fin (UScalar.eq_of_val_eq (by
    rw [hw2, hfin, hpos, hln, list_length]))
  exact ⟨hw2, hw1⟩

theorem Pair.encode_to_vec.spec (ha : Encodes a ea) (hb : Encodes b eb) (x : A × B)
    (e : List Std.U8)
    (out : alloc.vec.Vec Std.U8) (he : Enc ((Spec.pair a b).toItem x) e)
    (ho : out.val.length + e.length ≤ Usize.max) :
    Pair.Insts.LibrlpEncodeRlpEncode.encode_to_vec ea eb x out ⦃ out' =>
      out'.val = out.val ++ e ⦄ := by
  have hslice := Pair.encode_to_slice.spec ha hb x e
  obtain ⟨x1, x2⟩ := x
  obtain ⟨p, hp, -, rfl⟩ := he.list_inv
  obtain ⟨e1, q1, h1, hq1, rfl⟩ := hp.cons_inv
  obtain ⟨e2, q2, h2, hq2, rfl⟩ := hq1.cons_inv
  obtain rfl := encAll_nil_iff.mp hq2
  generalize hP : e1 ++ (e2 ++ []) = p at *
  have hl : p.length = e1.length + e2.length := by
    rw [← hP]; simp only [List.length_append, List.length_nil]; omega
  have hel := list_length p
  rw [hel] at ho
  unfold Pair.Insts.LibrlpEncodeRlpEncode.encode_to_vec
  dsimp only
  step with ha.encoded_length x1 e1 h1 (by omega) as ⟨ i1, hi1 ⟩
  step as ⟨ l1, hl1 ⟩
  step with hb.encoded_length x2 e2 h2 (by omega) as ⟨ i2, hi2 ⟩
  step as ⟨ l2, hl2 ⟩
  have hz : (0#usize).val = 0 := rfl
  have hln : l2.val = p.length := by omega
  step with list_header_len.spec .list l2 as ⟨ i, hi ⟩
  rw [hln] at hi
  step as ⟨ len, hlen ⟩
  rw [Pair.encode_short_list_pre]
  step with encode_short_list.spec (Pair.Insts.LibrlpEncodeRlpEncode ea eb) (x1,
    x2) (hdr .list p.length ++ p) len out (by omega) (by omega) (fun out => hslice out he)
    as ⟨ done, out1, hdone ⟩
  rcases hdone with ⟨-, rfl, h1⟩ | ⟨-, rfl, rfl⟩
  · simp only [↓reduceIte, WP.spec_ok]
    exact h1
  simp only [Bool.false_eq_true, ↓reduceIte]
  step with write_list_header.spec l2 out1 (by
    show out1.val.length + _ ≤ _
    rw [hln]; omega) as ⟨ v0, hv0 ⟩
  rw [hln] at hv0
  have n0 := congrArg List.length hv0
  rw [List.length_append] at n0
  have hv0l : (alloc.vec.Vec.len v0).val = v0.val.length := alloc.vec.Vec.len_val v0
  step as ⟨ fin, hfin ⟩
  step with ha.encode_to_vec x1 e1 v0 h1 (by omega) as ⟨ v1, hv1 ⟩
  have n1 := congrArg List.length hv1
  rw [List.length_append] at n1
  step with hb.encode_to_vec x2 e2 v1 h2 (by omega) as ⟨ v2, hv2 ⟩
  have n2 := congrArg List.length hv2
  rw [List.length_append] at n2
  have hvl : (alloc.vec.Vec.len v2).val = v2.val.length := alloc.vec.Vec.len_val v2
  step with check_list_end.spec (alloc.vec.Vec.len v2) fin (UScalar.eq_of_val_eq (by omega))
  rw [hv2, hv1, hv0, ← hP]
  simp only [List.append_assoc, List.append_nil]

theorem Pair.encode.spec (ha : Encodes a ea) (hb : Encodes b eb) (x : A × B) (e : List Std.U8)
    (b0 : buf.RlpBuf)
    (he : Enc ((Spec.pair a b).toItem x) e) (hr : Room b0 e.length) :
    Pair.Insts.LibrlpEncodeRlpEncode.encode ea eb x b0 ⦃ b' => Appends b0 b' e ⦄ := by
  obtain ⟨x1, x2⟩ := x
  obtain ⟨p, hp, -, rfl⟩ := he.list_inv
  obtain ⟨e1, q1, h1, hq1, rfl⟩ := hp.cons_inv
  obtain ⟨e2, q2, h2, hq2, rfl⟩ := hq1.cons_inv
  obtain rfl := encAll_nil_iff.mp hq2
  generalize hP : e1 ++ (e2 ++ []) = p at *
  have hl : p.length = e1.length + e2.length := by
    rw [← hP]; simp only [List.length_append, List.length_nil]; omega
  have hh := hdr_length_pos .list p.length
  rw [list_length] at hr
  have hmax : b0.data.val.length + b0.lists.val.length +
    ((hdr .list p.length).length + p.length) ≤ Usize.max := hr
  unfold Pair.Insts.LibrlpEncodeRlpEncode.encode
  step with begin_list.spec b0 (hr.mono (by omega)) as ⟨ b1, hopen, hroom ⟩
  have r1 : Room b1 p.length := hroom _ (hr.mono (by omega))
  have a0 := Appends.refl b1
  step with ha.encode x1 e1 b1 h1 (r1.mono (by omega)) as ⟨ b2, w1 ⟩
  have r2 : Room b2 (e2.length) := w1.room (r1.mono (by omega))
  have a1 := a0.trans w1
  step with hb.encode x2 e2 b2 h2 (r2.mono (by omega)) as ⟨ b3, w2 ⟩
  have a2 := a1.trans w2
  have hw : [] ++ e1 ++ e2 = p := by
    rw [← hP]; simp only [List.append_nil, List.nil_append]
  rw [hw] at a2
  exact end_list.spec b0 b1 b3 p hopen a2 (by omega)

/-- **`(A, B)` encodes as an EthLib list of 2 items.** -/
theorem Pair.encodes (ha : Encodes a ea) (hb : Encodes b eb) :
    Encodes (Spec.pair a b) (Pair.Insts.LibrlpEncodeRlpEncode ea eb) :=
  Encodes.of_provided (Pair.encoded_length.spec ha hb)
    (fun _ _ _ _ => by simp [encode.RlpEncode.ENCODED_LEN.default])
    (Pair.encode.spec ha hb) (Pair.encode_to_vec.spec ha hb)
    (Pair.encode_to_slice.spec ha hb) (fun _ => rfl) (fun _ _ => rfl)
end

/-- `(A, B)` is read from exactly 2 items, each of which holds its field. -/
theorem pair_reads (a : Codec A) (b : Codec B) :
    ReadsList (Spec.pair a b) (Field a fun x1 => Field b fun x2 => End (x1, x2)) := by
  refine ⟨fun d v h => (by cases h), fun xs v => ?_⟩
  refine Iff.trans Item.fields_bind_eq_ok ?_
  constructor
  · rintro ⟨items, hxs, hlen, h⟩
    cases hxs
    simp only [field_bind_iff] at h
    obtain ⟨i1, r1, x1, rfl, hi1, i2, r2, x2, rfl, hi2, h⟩ := h
    simp only [List.length_cons] at hlen
    obtain rfl := List.length_eq_zero_iff.mp (show r2.length = 0 by omega)
    cases h
    exact ⟨i1, _, x1, rfl, hi1, i2, _, x2, rfl, hi2, rfl, rfl⟩
  · rintro ⟨i1, _, x1, rfl, hi1, i2, _, x2, rfl, hi2, rfl, rfl⟩
    refine ⟨_, rfl, rfl, ?_⟩
    simp only [field_bind_iff]
    exact ⟨i1, _, x1, rfl, hi1, i2, _, x2, rfl, hi2, rfl⟩

/-- **`(A, B)` decodes as an EthLib list of exactly 2 items.** -/
theorem Pair.decodes {a : Codec A} {b : Codec B}
    {da : decode.RlpDecode A} {db : decode.RlpDecode B}
    (ha : Decodes a da) (hb : Decodes b db) :
    Decodes (Spec.pair a b) (Pair.Insts.LibrlpDecodeRlpDecode da db) := by
  have hread := pair_reads a b
  intro buf
  show Pair.Insts.LibrlpDecodeRlpDecode.decode da db buf ⦃ _ ⦄
  unfold Pair.Insts.LibrlpDecodeRlpDecode.decode
  step as ⟨ r, rest, hr ⟩
  cases r with
  | Err e => reduce_try; exact DecodePost.of_list_err hread hr
  | Ok p0 =>
  reduce_try
  have hp0 := hr.2
  step with ha p0 as ⟨ r1, p1, h1 ⟩
  cases r1 with
  | Err e => reduce_try; exact DecodePost.of_list hread hr (.field_err hp0 h1)
  | Ok x1 =>
  reduce_try
  have hp1 := Nat.le_trans h1.rest_le hp0
  step with hb p1 as ⟨ r2, p2, h2 ⟩
  cases r2 with
  | Err e => reduce_try; exact DecodePost.of_list hread hr (.field_ok h1 (.field_err hp1 h2))
  | Ok x2 =>
  reduce_try
  step with check_list_consumed.spec p2 _ as ⟨ s, hs ⟩
  rcases hs with ⟨hs, rfl⟩ | ⟨hs, _, rfl, _⟩
  · reduce_try; exact DecodePost.of_list hread hr (.field_ok h1 (.field_ok h2 (.end_ok hs)))
  · reduce_try; exact DecodePost.of_list hread hr (.field_ok h1 (.field_ok h2 (.end_err hs)))

/-! ## `(A, B, C)` -/

section
variable {a : Codec A} {b : Codec B} {c : Codec C}
  {ea : encode.RlpEncode A} {eb : encode.RlpEncode B} {ec : encode.RlpEncode C}

theorem TupleABC.encoded_length.spec (ha : Encodes a ea) (hb : Encodes b eb) (hc : Encodes c ec)
    (x : A × B × C) (e : List Std.U8)
    (he : Enc ((Spec.triple a b c).toItem x) e) (ho : e.length ≤ Usize.max) :
    TupleABC.Insts.LibrlpEncodeRlpEncode.encoded_length ea eb ec x ⦃ n =>
      n.val = e.length ⦄ := by
  obtain ⟨x1, x2, x3⟩ := x
  obtain ⟨p, hp, -, rfl⟩ := he.list_inv
  obtain ⟨e1, q1, h1, hq1, rfl⟩ := hp.cons_inv
  obtain ⟨e2, q2, h2, hq2, rfl⟩ := hq1.cons_inv
  obtain ⟨e3, q3, h3, hq3, rfl⟩ := hq2.cons_inv
  obtain rfl := encAll_nil_iff.mp hq3
  generalize hP : e1 ++ (e2 ++ (e3 ++ [])) = p at *
  have hl : p.length = e1.length + e2.length + e3.length := by
    rw [← hP]; simp only [List.length_append, List.length_nil]; omega
  rw [list_length] at ho ⊢
  unfold TupleABC.Insts.LibrlpEncodeRlpEncode.encoded_length
  step with ha.encoded_length x1 e1 h1 (by omega) as ⟨ i1, hi1 ⟩
  step as ⟨ l1, hl1 ⟩
  step with hb.encoded_length x2 e2 h2 (by omega) as ⟨ i2, hi2 ⟩
  step as ⟨ l2, hl2 ⟩
  step with hc.encoded_length x3 e3 h3 (by omega) as ⟨ i3, hi3 ⟩
  step as ⟨ l3, hl3 ⟩
  have hz : (0#usize).val = 0 := rfl
  have hln : l3.val = p.length := by omega
  step with list_header_len.spec .list l3 as ⟨ i, hi ⟩
  rw [hln] at hi
  step as ⟨ r, hr ⟩
  omega

theorem TupleABC.encode_to_slice.spec (ha : Encodes a ea) (hb : Encodes b eb) (hc : Encodes c ec)
    (x : A × B × C) (e : List Std.U8)
    (out : Slice Std.U8) (he : Enc ((Spec.triple a b c).toItem x) e)
      (ho : e.length ≤ out.val.length) :
    TupleABC.Insts.LibrlpEncodeRlpEncode.encode_to_slice ea eb ec x out ⦃ n out' =>
      n.val = e.length ∧ out'.val = e ++ out.val.drop e.length ⦄ := by
  obtain ⟨x1, x2, x3⟩ := x
  obtain ⟨p, hp, -, rfl⟩ := he.list_inv
  obtain ⟨e1, q1, h1, hq1, rfl⟩ := hp.cons_inv
  obtain ⟨e2, q2, h2, hq2, rfl⟩ := hq1.cons_inv
  obtain ⟨e3, q3, h3, hq3, rfl⟩ := hq2.cons_inv
  obtain rfl := encAll_nil_iff.mp hq3
  generalize hP : e1 ++ (e2 ++ (e3 ++ [])) = p at *
  have hl : p.length = e1.length + e2.length + e3.length := by
    rw [← hP]; simp only [List.length_append, List.length_nil]; omega
  have hmax := out.property
  rw [list_length] at ho
  unfold TupleABC.Insts.LibrlpEncodeRlpEncode.encode_to_slice
  dsimp only
  step with ha.encoded_length x1 e1 h1 (by omega) as ⟨ i1, hi1 ⟩
  step as ⟨ l1, hl1 ⟩
  step with hb.encoded_length x2 e2 h2 (by omega) as ⟨ i2, hi2 ⟩
  step as ⟨ l2, hl2 ⟩
  step with hc.encoded_length x3 e3 h3 (by omega) as ⟨ i3, hi3 ⟩
  step as ⟨ l3, hl3 ⟩
  have hz : (0#usize).val = 0 := rfl
  have hln : l3.val = p.length := by omega
  step with encode_to.spec .list { list := true, payload_length := l3 } out rfl (by
    show (hdr .list l3.val).length ≤ out.val.length
    rw [hln]; omega) as ⟨ pos, cur, hpos, hcur ⟩
  simp only [hln] at hpos hcur
  have w0 : Written out.val (hdr .list p.length) cur pos := ⟨hcur, hpos, by omega⟩
  step as ⟨ fin, hfin ⟩
  have c1 := w0.length
  have m1 := w0.2.1
  step as ⟨ s1, back1, hs1, _, hback1 ⟩
  step with ha.encode_to_slice x1 e1 s1 h1 (w0.room hs1 (by omega))
    as ⟨ n1, t1, hn1, ht1 ⟩
  step as ⟨ pos1, hpos1 ⟩
  have w1 := w0.field hs1 hn1 ht1 (hback1 t1) hpos1 (by omega)
  have c2 := w1.length
  have m2 := w1.2.1
  simp only [List.length_append] at m2
  step as ⟨ s2, back2, hs2, _, hback2 ⟩
  step with hb.encode_to_slice x2 e2 s2 h2 (w1.room hs2 (by simp only [List.length_append]; omega))
    as ⟨ n2, t2, hn2, ht2 ⟩
  step as ⟨ pos2, hpos2 ⟩
  have w2 := w1.field hs2 hn2 ht2 (hback2 t2) hpos2 (by simp only [List.length_append]; omega)
  have c3 := w2.length
  have m3 := w2.2.1
  simp only [List.length_append] at m3
  step as ⟨ s3, back3, hs3, _, hback3 ⟩
  step with hc.encode_to_slice x3 e3 s3 h3 (w2.room hs3 (by simp only [List.length_append]; omega))
    as ⟨ n3, t3, hn3, ht3 ⟩
  step as ⟨ pos3, hpos3 ⟩
  have w3 := w2.field hs3 hn3 ht3 (hback3 t3) hpos3 (by simp only [List.length_append]; omega)
  have hw : hdr .list p.length ++ e1 ++ e2 ++ e3 = hdr .list p.length ++ p := by
    rw [← hP]; simp only [List.append_assoc, List.append_nil]
  rw [hw] at w3
  obtain ⟨hw1, hw2, -⟩ := w3
  step with check_list_end.spec pos3 fin (UScalar.eq_of_val_eq (by
    rw [hw2, hfin, hpos, hln, list_length]))
  exact ⟨hw2, hw1⟩

theorem TupleABC.encode_to_vec.spec (ha : Encodes a ea) (hb : Encodes b eb) (hc : Encodes c ec)
    (x : A × B × C) (e : List Std.U8)
    (out : alloc.vec.Vec Std.U8) (he : Enc ((Spec.triple a b c).toItem x) e)
    (ho : out.val.length + e.length ≤ Usize.max) :
    TupleABC.Insts.LibrlpEncodeRlpEncode.encode_to_vec ea eb ec x out ⦃ out' =>
      out'.val = out.val ++ e ⦄ := by
  have hslice := TupleABC.encode_to_slice.spec ha hb hc x e
  obtain ⟨x1, x2, x3⟩ := x
  obtain ⟨p, hp, -, rfl⟩ := he.list_inv
  obtain ⟨e1, q1, h1, hq1, rfl⟩ := hp.cons_inv
  obtain ⟨e2, q2, h2, hq2, rfl⟩ := hq1.cons_inv
  obtain ⟨e3, q3, h3, hq3, rfl⟩ := hq2.cons_inv
  obtain rfl := encAll_nil_iff.mp hq3
  generalize hP : e1 ++ (e2 ++ (e3 ++ [])) = p at *
  have hl : p.length = e1.length + e2.length + e3.length := by
    rw [← hP]; simp only [List.length_append, List.length_nil]; omega
  have hel := list_length p
  rw [hel] at ho
  unfold TupleABC.Insts.LibrlpEncodeRlpEncode.encode_to_vec
  dsimp only
  step with ha.encoded_length x1 e1 h1 (by omega) as ⟨ i1, hi1 ⟩
  step as ⟨ l1, hl1 ⟩
  step with hb.encoded_length x2 e2 h2 (by omega) as ⟨ i2, hi2 ⟩
  step as ⟨ l2, hl2 ⟩
  step with hc.encoded_length x3 e3 h3 (by omega) as ⟨ i3, hi3 ⟩
  step as ⟨ l3, hl3 ⟩
  have hz : (0#usize).val = 0 := rfl
  have hln : l3.val = p.length := by omega
  step with list_header_len.spec .list l3 as ⟨ i, hi ⟩
  rw [hln] at hi
  step as ⟨ len, hlen ⟩
  rw [TupleABC.encode_short_list_pre]
  step with encode_short_list.spec (TupleABC.Insts.LibrlpEncodeRlpEncode ea eb ec) (x1, x2,
    x3) (hdr .list p.length ++ p) len out (by omega) (by omega) (fun out => hslice out he)
    as ⟨ done, out1, hdone ⟩
  rcases hdone with ⟨-, rfl, h1⟩ | ⟨-, rfl, rfl⟩
  · simp only [↓reduceIte, WP.spec_ok]
    exact h1
  simp only [Bool.false_eq_true, ↓reduceIte]
  step with write_list_header.spec l3 out1 (by
    show out1.val.length + _ ≤ _
    rw [hln]; omega) as ⟨ v0, hv0 ⟩
  rw [hln] at hv0
  have n0 := congrArg List.length hv0
  rw [List.length_append] at n0
  have hv0l : (alloc.vec.Vec.len v0).val = v0.val.length := alloc.vec.Vec.len_val v0
  step as ⟨ fin, hfin ⟩
  step with ha.encode_to_vec x1 e1 v0 h1 (by omega) as ⟨ v1, hv1 ⟩
  have n1 := congrArg List.length hv1
  rw [List.length_append] at n1
  step with hb.encode_to_vec x2 e2 v1 h2 (by omega) as ⟨ v2, hv2 ⟩
  have n2 := congrArg List.length hv2
  rw [List.length_append] at n2
  step with hc.encode_to_vec x3 e3 v2 h3 (by omega) as ⟨ v3, hv3 ⟩
  have n3 := congrArg List.length hv3
  rw [List.length_append] at n3
  have hvl : (alloc.vec.Vec.len v3).val = v3.val.length := alloc.vec.Vec.len_val v3
  step with check_list_end.spec (alloc.vec.Vec.len v3) fin (UScalar.eq_of_val_eq (by omega))
  rw [hv3, hv2, hv1, hv0, ← hP]
  simp only [List.append_assoc, List.append_nil]

theorem TupleABC.encode.spec (ha : Encodes a ea) (hb : Encodes b eb) (hc : Encodes c ec)
    (x : A × B × C) (e : List Std.U8) (b0 : buf.RlpBuf)
    (he : Enc ((Spec.triple a b c).toItem x) e) (hr : Room b0 e.length) :
    TupleABC.Insts.LibrlpEncodeRlpEncode.encode ea eb ec x b0 ⦃ b' => Appends b0 b' e ⦄ := by
  obtain ⟨x1, x2, x3⟩ := x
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
  unfold TupleABC.Insts.LibrlpEncodeRlpEncode.encode
  step with begin_list.spec b0 (hr.mono (by omega)) as ⟨ b1, hopen, hroom ⟩
  have r1 : Room b1 p.length := hroom _ (hr.mono (by omega))
  have a0 := Appends.refl b1
  step with ha.encode x1 e1 b1 h1 (r1.mono (by omega)) as ⟨ b2, w1 ⟩
  have r2 : Room b2 (e2.length + e3.length) := w1.room (r1.mono (by omega))
  have a1 := a0.trans w1
  step with hb.encode x2 e2 b2 h2 (r2.mono (by omega)) as ⟨ b3, w2 ⟩
  have r3 : Room b3 (e3.length) := w2.room (r2.mono (by omega))
  have a2 := a1.trans w2
  step with hc.encode x3 e3 b3 h3 (r3.mono (by omega)) as ⟨ b4, w3 ⟩
  have a3 := a2.trans w3
  have hw : [] ++ e1 ++ e2 ++ e3 = p := by
    rw [← hP]; simp only [List.append_assoc, List.append_nil, List.nil_append]
  rw [hw] at a3
  exact end_list.spec b0 b1 b4 p hopen a3 (by omega)

/-- **`(A, B, C)` encodes as an EthLib list of 3 items.** -/
theorem TupleABC.encodes (ha : Encodes a ea) (hb : Encodes b eb) (hc : Encodes c ec) :
    Encodes (Spec.triple a b c) (TupleABC.Insts.LibrlpEncodeRlpEncode ea eb ec) :=
  Encodes.of_provided (TupleABC.encoded_length.spec ha hb hc)
    (fun _ _ _ _ => by simp [encode.RlpEncode.ENCODED_LEN.default])
    (TupleABC.encode.spec ha hb hc) (TupleABC.encode_to_vec.spec ha hb hc)
    (TupleABC.encode_to_slice.spec ha hb hc) (fun _ => rfl) (fun _ _ => rfl)
end

/-- `(A, B, C)` is read from exactly 3 items, each of which holds its field. -/
theorem triple_reads (a : Codec A) (b : Codec B) (c : Codec C) :
    ReadsList (Spec.triple a b c) (Field a fun x1 => Field b fun x2 => Field c fun x3 => End (x1,
      x2, x3)) := by
  refine ⟨fun d v h => (by cases h), fun xs v => ?_⟩
  refine Iff.trans Item.fields_bind_eq_ok ?_
  constructor
  · rintro ⟨items, hxs, hlen, h⟩
    cases hxs
    simp only [field_bind_iff] at h
    obtain ⟨i1, r1, x1, rfl, hi1, i2, r2, x2, rfl, hi2, i3, r3, x3, rfl, hi3, h⟩ := h
    simp only [List.length_cons] at hlen
    obtain rfl := List.length_eq_zero_iff.mp (show r3.length = 0 by omega)
    cases h
    exact ⟨i1, _, x1, rfl, hi1, i2, _, x2, rfl, hi2, i3, _, x3, rfl, hi3, rfl, rfl⟩
  · rintro ⟨i1, _, x1, rfl, hi1, i2, _, x2, rfl, hi2, i3, _, x3, rfl, hi3, rfl, rfl⟩
    refine ⟨_, rfl, rfl, ?_⟩
    simp only [field_bind_iff]
    exact ⟨i1, _, x1, rfl, hi1, i2, _, x2, rfl, hi2, i3, _, x3, rfl, hi3, rfl⟩

/-- **`(A, B, C)` decodes as an EthLib list of exactly 3 items.** -/
theorem TupleABC.decodes {a : Codec A} {b : Codec B} {c : Codec C}
    {da : decode.RlpDecode A} {db : decode.RlpDecode B} {dc : decode.RlpDecode C}
    (ha : Decodes a da) (hb : Decodes b db) (hc : Decodes c dc) :
    Decodes (Spec.triple a b c) (TupleABC.Insts.LibrlpDecodeRlpDecode da db dc) := by
  have hread := triple_reads a b c
  intro buf
  show TupleABC.Insts.LibrlpDecodeRlpDecode.decode da db dc buf ⦃ _ ⦄
  unfold TupleABC.Insts.LibrlpDecodeRlpDecode.decode
  step as ⟨ r, rest, hr ⟩
  cases r with
  | Err e => reduce_try; exact DecodePost.of_list_err hread hr
  | Ok p0 =>
  reduce_try
  have hp0 := hr.2
  step with ha p0 as ⟨ r1, p1, h1 ⟩
  cases r1 with
  | Err e => reduce_try; exact DecodePost.of_list hread hr (.field_err hp0 h1)
  | Ok x1 =>
  reduce_try
  have hp1 := Nat.le_trans h1.rest_le hp0
  step with hb p1 as ⟨ r2, p2, h2 ⟩
  cases r2 with
  | Err e => reduce_try; exact DecodePost.of_list hread hr (.field_ok h1 (.field_err hp1 h2))
  | Ok x2 =>
  reduce_try
  have hp2 := Nat.le_trans h2.rest_le hp1
  step with hc p2 as ⟨ r3, p3, h3 ⟩
  cases r3 with
  | Err e =>
    reduce_try
    exact DecodePost.of_list hread hr (.field_ok h1 (.field_ok h2 (.field_err hp2 h3)))
  | Ok x3 =>
  reduce_try
  step with check_list_consumed.spec p3 _ as ⟨ s, hs ⟩
  rcases hs with ⟨hs, rfl⟩ | ⟨hs, _, rfl, _⟩
  · reduce_try
    exact DecodePost.of_list hread hr (.field_ok h1 (.field_ok h2 (.field_ok h3 (.end_ok hs))))
  · reduce_try
    exact DecodePost.of_list hread hr (.field_ok h1 (.field_ok h2 (.field_ok h3 (.end_err hs))))

/-! ## `(A, B, C, D)` -/

section
variable {a : Codec A} {b : Codec B} {c : Codec C} {d : Codec D}
  {ea : encode.RlpEncode A} {eb : encode.RlpEncode B} {ec : encode.RlpEncode C} {ed :
    encode.RlpEncode D}

theorem TupleABCD.encoded_length.spec (ha : Encodes a ea) (hb : Encodes b eb) (hc : Encodes c ec)
    (hd : Encodes d ed) (x : A × B × C × D) (e : List Std.U8)
    (he : Enc ((Spec.tuple4 a b c d).toItem x) e) (ho : e.length ≤ Usize.max) :
    TupleABCD.Insts.LibrlpEncodeRlpEncode.encoded_length ea eb ec ed x ⦃ n =>
      n.val = e.length ⦄ := by
  obtain ⟨x1, x2, x3, x4⟩ := x
  obtain ⟨p, hp, -, rfl⟩ := he.list_inv
  obtain ⟨e1, q1, h1, hq1, rfl⟩ := hp.cons_inv
  obtain ⟨e2, q2, h2, hq2, rfl⟩ := hq1.cons_inv
  obtain ⟨e3, q3, h3, hq3, rfl⟩ := hq2.cons_inv
  obtain ⟨e4, q4, h4, hq4, rfl⟩ := hq3.cons_inv
  obtain rfl := encAll_nil_iff.mp hq4
  generalize hP : e1 ++ (e2 ++ (e3 ++ (e4 ++ []))) = p at *
  have hl : p.length = e1.length + e2.length + e3.length + e4.length := by
    rw [← hP]; simp only [List.length_append, List.length_nil]; omega
  rw [list_length] at ho ⊢
  unfold TupleABCD.Insts.LibrlpEncodeRlpEncode.encoded_length
  step with ha.encoded_length x1 e1 h1 (by omega) as ⟨ i1, hi1 ⟩
  step as ⟨ l1, hl1 ⟩
  step with hb.encoded_length x2 e2 h2 (by omega) as ⟨ i2, hi2 ⟩
  step as ⟨ l2, hl2 ⟩
  step with hc.encoded_length x3 e3 h3 (by omega) as ⟨ i3, hi3 ⟩
  step as ⟨ l3, hl3 ⟩
  step with hd.encoded_length x4 e4 h4 (by omega) as ⟨ i4, hi4 ⟩
  step as ⟨ l4, hl4 ⟩
  have hz : (0#usize).val = 0 := rfl
  have hln : l4.val = p.length := by omega
  step with list_header_len.spec .list l4 as ⟨ i, hi ⟩
  rw [hln] at hi
  step as ⟨ r, hr ⟩
  omega

theorem TupleABCD.encode_to_slice.spec (ha : Encodes a ea) (hb : Encodes b eb) (hc : Encodes c ec)
    (hd : Encodes d ed) (x : A × B × C × D) (e : List Std.U8)
    (out : Slice Std.U8) (he : Enc ((Spec.tuple4 a b c d).toItem x) e)
      (ho : e.length ≤ out.val.length) :
    TupleABCD.Insts.LibrlpEncodeRlpEncode.encode_to_slice ea eb ec ed x out ⦃ n out' =>
      n.val = e.length ∧ out'.val = e ++ out.val.drop e.length ⦄ := by
  obtain ⟨x1, x2, x3, x4⟩ := x
  obtain ⟨p, hp, -, rfl⟩ := he.list_inv
  obtain ⟨e1, q1, h1, hq1, rfl⟩ := hp.cons_inv
  obtain ⟨e2, q2, h2, hq2, rfl⟩ := hq1.cons_inv
  obtain ⟨e3, q3, h3, hq3, rfl⟩ := hq2.cons_inv
  obtain ⟨e4, q4, h4, hq4, rfl⟩ := hq3.cons_inv
  obtain rfl := encAll_nil_iff.mp hq4
  generalize hP : e1 ++ (e2 ++ (e3 ++ (e4 ++ []))) = p at *
  have hl : p.length = e1.length + e2.length + e3.length + e4.length := by
    rw [← hP]; simp only [List.length_append, List.length_nil]; omega
  have hmax := out.property
  rw [list_length] at ho
  unfold TupleABCD.Insts.LibrlpEncodeRlpEncode.encode_to_slice
  dsimp only
  step with ha.encoded_length x1 e1 h1 (by omega) as ⟨ i1, hi1 ⟩
  step as ⟨ l1, hl1 ⟩
  step with hb.encoded_length x2 e2 h2 (by omega) as ⟨ i2, hi2 ⟩
  step as ⟨ l2, hl2 ⟩
  step with hc.encoded_length x3 e3 h3 (by omega) as ⟨ i3, hi3 ⟩
  step as ⟨ l3, hl3 ⟩
  step with hd.encoded_length x4 e4 h4 (by omega) as ⟨ i4, hi4 ⟩
  step as ⟨ l4, hl4 ⟩
  have hz : (0#usize).val = 0 := rfl
  have hln : l4.val = p.length := by omega
  step with encode_to.spec .list { list := true, payload_length := l4 } out rfl (by
    show (hdr .list l4.val).length ≤ out.val.length
    rw [hln]; omega) as ⟨ pos, cur, hpos, hcur ⟩
  simp only [hln] at hpos hcur
  have w0 : Written out.val (hdr .list p.length) cur pos := ⟨hcur, hpos, by omega⟩
  step as ⟨ fin, hfin ⟩
  have c1 := w0.length
  have m1 := w0.2.1
  step as ⟨ s1, back1, hs1, _, hback1 ⟩
  step with ha.encode_to_slice x1 e1 s1 h1 (w0.room hs1 (by omega))
    as ⟨ n1, t1, hn1, ht1 ⟩
  step as ⟨ pos1, hpos1 ⟩
  have w1 := w0.field hs1 hn1 ht1 (hback1 t1) hpos1 (by omega)
  have c2 := w1.length
  have m2 := w1.2.1
  simp only [List.length_append] at m2
  step as ⟨ s2, back2, hs2, _, hback2 ⟩
  step with hb.encode_to_slice x2 e2 s2 h2 (w1.room hs2 (by simp only [List.length_append]; omega))
    as ⟨ n2, t2, hn2, ht2 ⟩
  step as ⟨ pos2, hpos2 ⟩
  have w2 := w1.field hs2 hn2 ht2 (hback2 t2) hpos2 (by simp only [List.length_append]; omega)
  have c3 := w2.length
  have m3 := w2.2.1
  simp only [List.length_append] at m3
  step as ⟨ s3, back3, hs3, _, hback3 ⟩
  step with hc.encode_to_slice x3 e3 s3 h3 (w2.room hs3 (by simp only [List.length_append]; omega))
    as ⟨ n3, t3, hn3, ht3 ⟩
  step as ⟨ pos3, hpos3 ⟩
  have w3 := w2.field hs3 hn3 ht3 (hback3 t3) hpos3 (by simp only [List.length_append]; omega)
  have c4 := w3.length
  have m4 := w3.2.1
  simp only [List.length_append] at m4
  step as ⟨ s4, back4, hs4, _, hback4 ⟩
  step with hd.encode_to_slice x4 e4 s4 h4 (w3.room hs4 (by simp only [List.length_append]; omega))
    as ⟨ n4, t4, hn4, ht4 ⟩
  step as ⟨ pos4, hpos4 ⟩
  have w4 := w3.field hs4 hn4 ht4 (hback4 t4) hpos4 (by simp only [List.length_append]; omega)
  have hw : hdr .list p.length ++ e1 ++ e2 ++ e3 ++ e4 = hdr .list p.length ++ p := by
    rw [← hP]; simp only [List.append_assoc, List.append_nil]
  rw [hw] at w4
  obtain ⟨hw1, hw2, -⟩ := w4
  step with check_list_end.spec pos4 fin (UScalar.eq_of_val_eq (by
    rw [hw2, hfin, hpos, hln, list_length]))
  exact ⟨hw2, hw1⟩

theorem TupleABCD.encode_to_vec.spec (ha : Encodes a ea) (hb : Encodes b eb) (hc : Encodes c ec)
    (hd : Encodes d ed) (x : A × B × C × D) (e : List Std.U8)
    (out : alloc.vec.Vec Std.U8) (he : Enc ((Spec.tuple4 a b c d).toItem x) e)
    (ho : out.val.length + e.length ≤ Usize.max) :
    TupleABCD.Insts.LibrlpEncodeRlpEncode.encode_to_vec ea eb ec ed x out ⦃ out' =>
      out'.val = out.val ++ e ⦄ := by
  have hslice := TupleABCD.encode_to_slice.spec ha hb hc hd x e
  obtain ⟨x1, x2, x3, x4⟩ := x
  obtain ⟨p, hp, -, rfl⟩ := he.list_inv
  obtain ⟨e1, q1, h1, hq1, rfl⟩ := hp.cons_inv
  obtain ⟨e2, q2, h2, hq2, rfl⟩ := hq1.cons_inv
  obtain ⟨e3, q3, h3, hq3, rfl⟩ := hq2.cons_inv
  obtain ⟨e4, q4, h4, hq4, rfl⟩ := hq3.cons_inv
  obtain rfl := encAll_nil_iff.mp hq4
  generalize hP : e1 ++ (e2 ++ (e3 ++ (e4 ++ []))) = p at *
  have hl : p.length = e1.length + e2.length + e3.length + e4.length := by
    rw [← hP]; simp only [List.length_append, List.length_nil]; omega
  have hel := list_length p
  rw [hel] at ho
  unfold TupleABCD.Insts.LibrlpEncodeRlpEncode.encode_to_vec
  dsimp only
  step with ha.encoded_length x1 e1 h1 (by omega) as ⟨ i1, hi1 ⟩
  step as ⟨ l1, hl1 ⟩
  step with hb.encoded_length x2 e2 h2 (by omega) as ⟨ i2, hi2 ⟩
  step as ⟨ l2, hl2 ⟩
  step with hc.encoded_length x3 e3 h3 (by omega) as ⟨ i3, hi3 ⟩
  step as ⟨ l3, hl3 ⟩
  step with hd.encoded_length x4 e4 h4 (by omega) as ⟨ i4, hi4 ⟩
  step as ⟨ l4, hl4 ⟩
  have hz : (0#usize).val = 0 := rfl
  have hln : l4.val = p.length := by omega
  step with list_header_len.spec .list l4 as ⟨ i, hi ⟩
  rw [hln] at hi
  step as ⟨ len, hlen ⟩
  rw [TupleABCD.encode_short_list_pre]
  step with encode_short_list.spec (TupleABCD.Insts.LibrlpEncodeRlpEncode ea eb ec ed) (x1, x2, x3,
    x4) (hdr .list p.length ++ p) len out (by omega) (by omega) (fun out => hslice out he)
    as ⟨ done, out1, hdone ⟩
  rcases hdone with ⟨-, rfl, h1⟩ | ⟨-, rfl, rfl⟩
  · simp only [↓reduceIte, WP.spec_ok]
    exact h1
  simp only [Bool.false_eq_true, ↓reduceIte]
  step with write_list_header.spec l4 out1 (by
    show out1.val.length + _ ≤ _
    rw [hln]; omega) as ⟨ v0, hv0 ⟩
  rw [hln] at hv0
  have n0 := congrArg List.length hv0
  rw [List.length_append] at n0
  have hv0l : (alloc.vec.Vec.len v0).val = v0.val.length := alloc.vec.Vec.len_val v0
  step as ⟨ fin, hfin ⟩
  step with ha.encode_to_vec x1 e1 v0 h1 (by omega) as ⟨ v1, hv1 ⟩
  have n1 := congrArg List.length hv1
  rw [List.length_append] at n1
  step with hb.encode_to_vec x2 e2 v1 h2 (by omega) as ⟨ v2, hv2 ⟩
  have n2 := congrArg List.length hv2
  rw [List.length_append] at n2
  step with hc.encode_to_vec x3 e3 v2 h3 (by omega) as ⟨ v3, hv3 ⟩
  have n3 := congrArg List.length hv3
  rw [List.length_append] at n3
  step with hd.encode_to_vec x4 e4 v3 h4 (by omega) as ⟨ v4, hv4 ⟩
  have n4 := congrArg List.length hv4
  rw [List.length_append] at n4
  have hvl : (alloc.vec.Vec.len v4).val = v4.val.length := alloc.vec.Vec.len_val v4
  step with check_list_end.spec (alloc.vec.Vec.len v4) fin (UScalar.eq_of_val_eq (by omega))
  rw [hv4, hv3, hv2, hv1, hv0, ← hP]
  simp only [List.append_assoc, List.append_nil]

theorem TupleABCD.encode.spec (ha : Encodes a ea) (hb : Encodes b eb) (hc : Encodes c ec)
    (hd : Encodes d ed) (x : A × B × C × D) (e : List Std.U8) (b0 : buf.RlpBuf)
    (he : Enc ((Spec.tuple4 a b c d).toItem x) e) (hr : Room b0 e.length) :
    TupleABCD.Insts.LibrlpEncodeRlpEncode.encode ea eb ec ed x b0 ⦃ b' => Appends b0 b' e ⦄ := by
  obtain ⟨x1, x2, x3, x4⟩ := x
  obtain ⟨p, hp, -, rfl⟩ := he.list_inv
  obtain ⟨e1, q1, h1, hq1, rfl⟩ := hp.cons_inv
  obtain ⟨e2, q2, h2, hq2, rfl⟩ := hq1.cons_inv
  obtain ⟨e3, q3, h3, hq3, rfl⟩ := hq2.cons_inv
  obtain ⟨e4, q4, h4, hq4, rfl⟩ := hq3.cons_inv
  obtain rfl := encAll_nil_iff.mp hq4
  generalize hP : e1 ++ (e2 ++ (e3 ++ (e4 ++ []))) = p at *
  have hl : p.length = e1.length + e2.length + e3.length + e4.length := by
    rw [← hP]; simp only [List.length_append, List.length_nil]; omega
  have hh := hdr_length_pos .list p.length
  rw [list_length] at hr
  have hmax : b0.data.val.length + b0.lists.val.length +
    ((hdr .list p.length).length + p.length) ≤ Usize.max := hr
  unfold TupleABCD.Insts.LibrlpEncodeRlpEncode.encode
  step with begin_list.spec b0 (hr.mono (by omega)) as ⟨ b1, hopen, hroom ⟩
  have r1 : Room b1 p.length := hroom _ (hr.mono (by omega))
  have a0 := Appends.refl b1
  step with ha.encode x1 e1 b1 h1 (r1.mono (by omega)) as ⟨ b2, w1 ⟩
  have r2 : Room b2 (e2.length + e3.length + e4.length) := w1.room (r1.mono (by omega))
  have a1 := a0.trans w1
  step with hb.encode x2 e2 b2 h2 (r2.mono (by omega)) as ⟨ b3, w2 ⟩
  have r3 : Room b3 (e3.length + e4.length) := w2.room (r2.mono (by omega))
  have a2 := a1.trans w2
  step with hc.encode x3 e3 b3 h3 (r3.mono (by omega)) as ⟨ b4, w3 ⟩
  have r4 : Room b4 (e4.length) := w3.room (r3.mono (by omega))
  have a3 := a2.trans w3
  step with hd.encode x4 e4 b4 h4 (r4.mono (by omega)) as ⟨ b5, w4 ⟩
  have a4 := a3.trans w4
  have hw : [] ++ e1 ++ e2 ++ e3 ++ e4 = p := by
    rw [← hP]; simp only [List.append_assoc, List.append_nil, List.nil_append]
  rw [hw] at a4
  exact end_list.spec b0 b1 b5 p hopen a4 (by omega)

/-- **`(A, B, C, D)` encodes as an EthLib list of 4 items.** -/
theorem TupleABCD.encodes (ha : Encodes a ea) (hb : Encodes b eb) (hc : Encodes c ec)
    (hd : Encodes d ed) :
    Encodes (Spec.tuple4 a b c d) (TupleABCD.Insts.LibrlpEncodeRlpEncode ea eb ec ed) :=
  Encodes.of_provided (TupleABCD.encoded_length.spec ha hb hc hd)
    (fun _ _ _ _ => by simp [encode.RlpEncode.ENCODED_LEN.default])
    (TupleABCD.encode.spec ha hb hc hd) (TupleABCD.encode_to_vec.spec ha hb hc hd)
    (TupleABCD.encode_to_slice.spec ha hb hc hd) (fun _ => rfl) (fun _ _ => rfl)
end

/-- `(A, B, C, D)` is read from exactly 4 items, each of which holds its field. -/
theorem tuple4_reads (a : Codec A) (b : Codec B) (c : Codec C) (d : Codec D) :
    ReadsList (Spec.tuple4 a b c d) (Field a fun x1 => Field b fun x2 => Field c fun x3 =>
      Field d fun x4 => End (x1, x2, x3, x4)) := by
  refine ⟨fun d v h => (by cases h), fun xs v => ?_⟩
  refine Iff.trans Item.fields_bind_eq_ok ?_
  constructor
  · rintro ⟨items, hxs, hlen, h⟩
    cases hxs
    simp only [field_bind_iff] at h
    obtain ⟨i1, r1, x1, rfl, hi1, i2, r2, x2, rfl, hi2, i3, r3, x3, rfl, hi3, i4, r4, x4, rfl, hi4,
      h⟩ := h
    simp only [List.length_cons] at hlen
    obtain rfl := List.length_eq_zero_iff.mp (show r4.length = 0 by omega)
    cases h
    exact ⟨i1, _, x1, rfl, hi1, i2, _, x2, rfl, hi2, i3, _, x3, rfl, hi3, i4, _, x4, rfl, hi4, rfl,
      rfl⟩
  · rintro ⟨i1, _, x1, rfl, hi1, i2, _, x2, rfl, hi2, i3, _, x3, rfl, hi3, i4, _, x4, rfl, hi4,
      rfl, rfl⟩
    refine ⟨_, rfl, rfl, ?_⟩
    simp only [field_bind_iff]
    exact ⟨i1, _, x1, rfl, hi1, i2, _, x2, rfl, hi2, i3, _, x3, rfl, hi3, i4, _, x4, rfl, hi4, rfl⟩

/-- **`(A, B, C, D)` decodes as an EthLib list of exactly 4 items.** -/
theorem TupleABCD.decodes {a : Codec A} {b : Codec B} {c : Codec C} {d : Codec D}
    {da : decode.RlpDecode A} {db : decode.RlpDecode B} {dc : decode.RlpDecode C} {dd :
      decode.RlpDecode D}
    (ha : Decodes a da) (hb : Decodes b db) (hc : Decodes c dc) (hd : Decodes d dd) :
    Decodes (Spec.tuple4 a b c d) (TupleABCD.Insts.LibrlpDecodeRlpDecode da db dc dd) := by
  have hread := tuple4_reads a b c d
  intro buf
  show TupleABCD.Insts.LibrlpDecodeRlpDecode.decode da db dc dd buf ⦃ _ ⦄
  unfold TupleABCD.Insts.LibrlpDecodeRlpDecode.decode
  step as ⟨ r, rest, hr ⟩
  cases r with
  | Err e => reduce_try; exact DecodePost.of_list_err hread hr
  | Ok p0 =>
  reduce_try
  have hp0 := hr.2
  step with ha p0 as ⟨ r1, p1, h1 ⟩
  cases r1 with
  | Err e => reduce_try; exact DecodePost.of_list hread hr (.field_err hp0 h1)
  | Ok x1 =>
  reduce_try
  have hp1 := Nat.le_trans h1.rest_le hp0
  step with hb p1 as ⟨ r2, p2, h2 ⟩
  cases r2 with
  | Err e => reduce_try; exact DecodePost.of_list hread hr (.field_ok h1 (.field_err hp1 h2))
  | Ok x2 =>
  reduce_try
  have hp2 := Nat.le_trans h2.rest_le hp1
  step with hc p2 as ⟨ r3, p3, h3 ⟩
  cases r3 with
  | Err e =>
    reduce_try
    exact DecodePost.of_list hread hr (.field_ok h1 (.field_ok h2 (.field_err hp2 h3)))
  | Ok x3 =>
  reduce_try
  have hp3 := Nat.le_trans h3.rest_le hp2
  step with hd p3 as ⟨ r4, p4, h4 ⟩
  cases r4 with
  | Err e =>
    reduce_try
    exact DecodePost.of_list hread hr (.field_ok h1 (.field_ok h2 (.field_ok h3
      (.field_err hp3 h4))))
  | Ok x4 =>
  reduce_try
  step with check_list_consumed.spec p4 _ as ⟨ s, hs ⟩
  rcases hs with ⟨hs, rfl⟩ | ⟨hs, _, rfl, _⟩
  · reduce_try
    exact DecodePost.of_list hread hr (.field_ok h1 (.field_ok h2 (.field_ok h3 (.field_ok h4
      (.end_ok hs)))))
  · reduce_try
    exact DecodePost.of_list hread hr (.field_ok h1 (.field_ok h2 (.field_ok h3 (.field_ok h4
      (.end_err hs)))))

/-! ## `(A, B, C, D, E)` -/

section
variable {a : Codec A} {b : Codec B} {c : Codec C} {d : Codec D} {f : Codec E}
  {ea : encode.RlpEncode A} {eb : encode.RlpEncode B} {ec : encode.RlpEncode C} {ed :
    encode.RlpEncode D} {ef : encode.RlpEncode E}

theorem TupleABCDE.encoded_length.spec (ha : Encodes a ea) (hb : Encodes b eb) (hc : Encodes c ec)
    (hd : Encodes d ed) (hf : Encodes f ef) (x : A × B × C × D × E) (e : List Std.U8)
    (he : Enc ((Spec.tuple5 a b c d f).toItem x) e) (ho : e.length ≤ Usize.max) :
    TupleABCDE.Insts.LibrlpEncodeRlpEncode.encoded_length ea eb ec ed ef x ⦃ n =>
      n.val = e.length ⦄ := by
  obtain ⟨x1, x2, x3, x4, x5⟩ := x
  obtain ⟨p, hp, -, rfl⟩ := he.list_inv
  obtain ⟨e1, q1, h1, hq1, rfl⟩ := hp.cons_inv
  obtain ⟨e2, q2, h2, hq2, rfl⟩ := hq1.cons_inv
  obtain ⟨e3, q3, h3, hq3, rfl⟩ := hq2.cons_inv
  obtain ⟨e4, q4, h4, hq4, rfl⟩ := hq3.cons_inv
  obtain ⟨e5, q5, h5, hq5, rfl⟩ := hq4.cons_inv
  obtain rfl := encAll_nil_iff.mp hq5
  generalize hP : e1 ++ (e2 ++ (e3 ++ (e4 ++ (e5 ++ [])))) = p at *
  have hl : p.length = e1.length + e2.length + e3.length + e4.length + e5.length := by
    rw [← hP]; simp only [List.length_append, List.length_nil]; omega
  rw [list_length] at ho ⊢
  unfold TupleABCDE.Insts.LibrlpEncodeRlpEncode.encoded_length
  step with ha.encoded_length x1 e1 h1 (by omega) as ⟨ i1, hi1 ⟩
  step as ⟨ l1, hl1 ⟩
  step with hb.encoded_length x2 e2 h2 (by omega) as ⟨ i2, hi2 ⟩
  step as ⟨ l2, hl2 ⟩
  step with hc.encoded_length x3 e3 h3 (by omega) as ⟨ i3, hi3 ⟩
  step as ⟨ l3, hl3 ⟩
  step with hd.encoded_length x4 e4 h4 (by omega) as ⟨ i4, hi4 ⟩
  step as ⟨ l4, hl4 ⟩
  step with hf.encoded_length x5 e5 h5 (by omega) as ⟨ i5, hi5 ⟩
  step as ⟨ l5, hl5 ⟩
  have hz : (0#usize).val = 0 := rfl
  have hln : l5.val = p.length := by omega
  step with list_header_len.spec .list l5 as ⟨ i, hi ⟩
  rw [hln] at hi
  step as ⟨ r, hr ⟩
  omega

theorem TupleABCDE.encode_to_slice.spec (ha : Encodes a ea) (hb : Encodes b eb) (hc : Encodes c ec)
    (hd : Encodes d ed) (hf : Encodes f ef) (x : A × B × C × D × E) (e : List Std.U8)
    (out : Slice Std.U8) (he : Enc ((Spec.tuple5 a b c d f).toItem x) e)
      (ho : e.length ≤ out.val.length) :
    TupleABCDE.Insts.LibrlpEncodeRlpEncode.encode_to_slice ea eb ec ed ef x out ⦃ n out' =>
      n.val = e.length ∧ out'.val = e ++ out.val.drop e.length ⦄ := by
  obtain ⟨x1, x2, x3, x4, x5⟩ := x
  obtain ⟨p, hp, -, rfl⟩ := he.list_inv
  obtain ⟨e1, q1, h1, hq1, rfl⟩ := hp.cons_inv
  obtain ⟨e2, q2, h2, hq2, rfl⟩ := hq1.cons_inv
  obtain ⟨e3, q3, h3, hq3, rfl⟩ := hq2.cons_inv
  obtain ⟨e4, q4, h4, hq4, rfl⟩ := hq3.cons_inv
  obtain ⟨e5, q5, h5, hq5, rfl⟩ := hq4.cons_inv
  obtain rfl := encAll_nil_iff.mp hq5
  generalize hP : e1 ++ (e2 ++ (e3 ++ (e4 ++ (e5 ++ [])))) = p at *
  have hl : p.length = e1.length + e2.length + e3.length + e4.length + e5.length := by
    rw [← hP]; simp only [List.length_append, List.length_nil]; omega
  have hmax := out.property
  rw [list_length] at ho
  unfold TupleABCDE.Insts.LibrlpEncodeRlpEncode.encode_to_slice
  dsimp only
  step with ha.encoded_length x1 e1 h1 (by omega) as ⟨ i1, hi1 ⟩
  step as ⟨ l1, hl1 ⟩
  step with hb.encoded_length x2 e2 h2 (by omega) as ⟨ i2, hi2 ⟩
  step as ⟨ l2, hl2 ⟩
  step with hc.encoded_length x3 e3 h3 (by omega) as ⟨ i3, hi3 ⟩
  step as ⟨ l3, hl3 ⟩
  step with hd.encoded_length x4 e4 h4 (by omega) as ⟨ i4, hi4 ⟩
  step as ⟨ l4, hl4 ⟩
  step with hf.encoded_length x5 e5 h5 (by omega) as ⟨ i5, hi5 ⟩
  step as ⟨ l5, hl5 ⟩
  have hz : (0#usize).val = 0 := rfl
  have hln : l5.val = p.length := by omega
  step with encode_to.spec .list { list := true, payload_length := l5 } out rfl (by
    show (hdr .list l5.val).length ≤ out.val.length
    rw [hln]; omega) as ⟨ pos, cur, hpos, hcur ⟩
  simp only [hln] at hpos hcur
  have w0 : Written out.val (hdr .list p.length) cur pos := ⟨hcur, hpos, by omega⟩
  step as ⟨ fin, hfin ⟩
  have c1 := w0.length
  have m1 := w0.2.1
  step as ⟨ s1, back1, hs1, _, hback1 ⟩
  step with ha.encode_to_slice x1 e1 s1 h1 (w0.room hs1 (by omega))
    as ⟨ n1, t1, hn1, ht1 ⟩
  step as ⟨ pos1, hpos1 ⟩
  have w1 := w0.field hs1 hn1 ht1 (hback1 t1) hpos1 (by omega)
  have c2 := w1.length
  have m2 := w1.2.1
  simp only [List.length_append] at m2
  step as ⟨ s2, back2, hs2, _, hback2 ⟩
  step with hb.encode_to_slice x2 e2 s2 h2 (w1.room hs2 (by simp only [List.length_append]; omega))
    as ⟨ n2, t2, hn2, ht2 ⟩
  step as ⟨ pos2, hpos2 ⟩
  have w2 := w1.field hs2 hn2 ht2 (hback2 t2) hpos2 (by simp only [List.length_append]; omega)
  have c3 := w2.length
  have m3 := w2.2.1
  simp only [List.length_append] at m3
  step as ⟨ s3, back3, hs3, _, hback3 ⟩
  step with hc.encode_to_slice x3 e3 s3 h3 (w2.room hs3 (by simp only [List.length_append]; omega))
    as ⟨ n3, t3, hn3, ht3 ⟩
  step as ⟨ pos3, hpos3 ⟩
  have w3 := w2.field hs3 hn3 ht3 (hback3 t3) hpos3 (by simp only [List.length_append]; omega)
  have c4 := w3.length
  have m4 := w3.2.1
  simp only [List.length_append] at m4
  step as ⟨ s4, back4, hs4, _, hback4 ⟩
  step with hd.encode_to_slice x4 e4 s4 h4 (w3.room hs4 (by simp only [List.length_append]; omega))
    as ⟨ n4, t4, hn4, ht4 ⟩
  step as ⟨ pos4, hpos4 ⟩
  have w4 := w3.field hs4 hn4 ht4 (hback4 t4) hpos4 (by simp only [List.length_append]; omega)
  have c5 := w4.length
  have m5 := w4.2.1
  simp only [List.length_append] at m5
  step as ⟨ s5, back5, hs5, _, hback5 ⟩
  step with hf.encode_to_slice x5 e5 s5 h5 (w4.room hs5 (by simp only [List.length_append]; omega))
    as ⟨ n5, t5, hn5, ht5 ⟩
  step as ⟨ pos5, hpos5 ⟩
  have w5 := w4.field hs5 hn5 ht5 (hback5 t5) hpos5 (by simp only [List.length_append]; omega)
  have hw : hdr .list p.length ++ e1 ++ e2 ++ e3 ++ e4 ++ e5 = hdr .list p.length ++ p := by
    rw [← hP]; simp only [List.append_assoc, List.append_nil]
  rw [hw] at w5
  obtain ⟨hw1, hw2, -⟩ := w5
  step with check_list_end.spec pos5 fin (UScalar.eq_of_val_eq (by
    rw [hw2, hfin, hpos, hln, list_length]))
  exact ⟨hw2, hw1⟩

theorem TupleABCDE.encode_to_vec.spec (ha : Encodes a ea) (hb : Encodes b eb) (hc : Encodes c ec)
    (hd : Encodes d ed) (hf : Encodes f ef) (x : A × B × C × D × E) (e : List Std.U8)
    (out : alloc.vec.Vec Std.U8) (he : Enc ((Spec.tuple5 a b c d f).toItem x) e)
    (ho : out.val.length + e.length ≤ Usize.max) :
    TupleABCDE.Insts.LibrlpEncodeRlpEncode.encode_to_vec ea eb ec ed ef x out ⦃ out' =>
      out'.val = out.val ++ e ⦄ := by
  have hslice := TupleABCDE.encode_to_slice.spec ha hb hc hd hf x e
  obtain ⟨x1, x2, x3, x4, x5⟩ := x
  obtain ⟨p, hp, -, rfl⟩ := he.list_inv
  obtain ⟨e1, q1, h1, hq1, rfl⟩ := hp.cons_inv
  obtain ⟨e2, q2, h2, hq2, rfl⟩ := hq1.cons_inv
  obtain ⟨e3, q3, h3, hq3, rfl⟩ := hq2.cons_inv
  obtain ⟨e4, q4, h4, hq4, rfl⟩ := hq3.cons_inv
  obtain ⟨e5, q5, h5, hq5, rfl⟩ := hq4.cons_inv
  obtain rfl := encAll_nil_iff.mp hq5
  generalize hP : e1 ++ (e2 ++ (e3 ++ (e4 ++ (e5 ++ [])))) = p at *
  have hl : p.length = e1.length + e2.length + e3.length + e4.length + e5.length := by
    rw [← hP]; simp only [List.length_append, List.length_nil]; omega
  have hel := list_length p
  rw [hel] at ho
  unfold TupleABCDE.Insts.LibrlpEncodeRlpEncode.encode_to_vec
  dsimp only
  step with ha.encoded_length x1 e1 h1 (by omega) as ⟨ i1, hi1 ⟩
  step as ⟨ l1, hl1 ⟩
  step with hb.encoded_length x2 e2 h2 (by omega) as ⟨ i2, hi2 ⟩
  step as ⟨ l2, hl2 ⟩
  step with hc.encoded_length x3 e3 h3 (by omega) as ⟨ i3, hi3 ⟩
  step as ⟨ l3, hl3 ⟩
  step with hd.encoded_length x4 e4 h4 (by omega) as ⟨ i4, hi4 ⟩
  step as ⟨ l4, hl4 ⟩
  step with hf.encoded_length x5 e5 h5 (by omega) as ⟨ i5, hi5 ⟩
  step as ⟨ l5, hl5 ⟩
  have hz : (0#usize).val = 0 := rfl
  have hln : l5.val = p.length := by omega
  step with list_header_len.spec .list l5 as ⟨ i, hi ⟩
  rw [hln] at hi
  step as ⟨ len, hlen ⟩
  rw [TupleABCDE.encode_short_list_pre]
  step with encode_short_list.spec (TupleABCDE.Insts.LibrlpEncodeRlpEncode ea eb ec ed ef) (x1, x2,
    x3, x4, x5) (hdr .list p.length ++ p) len out (by omega) (by omega) (fun out => hslice out he)
    as ⟨ done, out1, hdone ⟩
  rcases hdone with ⟨-, rfl, h1⟩ | ⟨-, rfl, rfl⟩
  · simp only [↓reduceIte, WP.spec_ok]
    exact h1
  simp only [Bool.false_eq_true, ↓reduceIte]
  step with write_list_header.spec l5 out1 (by
    show out1.val.length + _ ≤ _
    rw [hln]; omega) as ⟨ v0, hv0 ⟩
  rw [hln] at hv0
  have n0 := congrArg List.length hv0
  rw [List.length_append] at n0
  have hv0l : (alloc.vec.Vec.len v0).val = v0.val.length := alloc.vec.Vec.len_val v0
  step as ⟨ fin, hfin ⟩
  step with ha.encode_to_vec x1 e1 v0 h1 (by omega) as ⟨ v1, hv1 ⟩
  have n1 := congrArg List.length hv1
  rw [List.length_append] at n1
  step with hb.encode_to_vec x2 e2 v1 h2 (by omega) as ⟨ v2, hv2 ⟩
  have n2 := congrArg List.length hv2
  rw [List.length_append] at n2
  step with hc.encode_to_vec x3 e3 v2 h3 (by omega) as ⟨ v3, hv3 ⟩
  have n3 := congrArg List.length hv3
  rw [List.length_append] at n3
  step with hd.encode_to_vec x4 e4 v3 h4 (by omega) as ⟨ v4, hv4 ⟩
  have n4 := congrArg List.length hv4
  rw [List.length_append] at n4
  step with hf.encode_to_vec x5 e5 v4 h5 (by omega) as ⟨ v5, hv5 ⟩
  have n5 := congrArg List.length hv5
  rw [List.length_append] at n5
  have hvl : (alloc.vec.Vec.len v5).val = v5.val.length := alloc.vec.Vec.len_val v5
  step with check_list_end.spec (alloc.vec.Vec.len v5) fin (UScalar.eq_of_val_eq (by omega))
  rw [hv5, hv4, hv3, hv2, hv1, hv0, ← hP]
  simp only [List.append_assoc, List.append_nil]

theorem TupleABCDE.encode.spec (ha : Encodes a ea) (hb : Encodes b eb) (hc : Encodes c ec)
    (hd : Encodes d ed) (hf : Encodes f ef) (x : A × B × C × D × E) (e : List Std.U8)
      (b0 : buf.RlpBuf)
    (he : Enc ((Spec.tuple5 a b c d f).toItem x) e) (hr : Room b0 e.length) :
    TupleABCDE.Insts.LibrlpEncodeRlpEncode.encode ea eb ec ed ef x b0 ⦃ b' => Appends b0 b' e ⦄ :=
      by
  obtain ⟨x1, x2, x3, x4, x5⟩ := x
  obtain ⟨p, hp, -, rfl⟩ := he.list_inv
  obtain ⟨e1, q1, h1, hq1, rfl⟩ := hp.cons_inv
  obtain ⟨e2, q2, h2, hq2, rfl⟩ := hq1.cons_inv
  obtain ⟨e3, q3, h3, hq3, rfl⟩ := hq2.cons_inv
  obtain ⟨e4, q4, h4, hq4, rfl⟩ := hq3.cons_inv
  obtain ⟨e5, q5, h5, hq5, rfl⟩ := hq4.cons_inv
  obtain rfl := encAll_nil_iff.mp hq5
  generalize hP : e1 ++ (e2 ++ (e3 ++ (e4 ++ (e5 ++ [])))) = p at *
  have hl : p.length = e1.length + e2.length + e3.length + e4.length + e5.length := by
    rw [← hP]; simp only [List.length_append, List.length_nil]; omega
  have hh := hdr_length_pos .list p.length
  rw [list_length] at hr
  have hmax : b0.data.val.length + b0.lists.val.length +
    ((hdr .list p.length).length + p.length) ≤ Usize.max := hr
  unfold TupleABCDE.Insts.LibrlpEncodeRlpEncode.encode
  step with begin_list.spec b0 (hr.mono (by omega)) as ⟨ b1, hopen, hroom ⟩
  have r1 : Room b1 p.length := hroom _ (hr.mono (by omega))
  have a0 := Appends.refl b1
  step with ha.encode x1 e1 b1 h1 (r1.mono (by omega)) as ⟨ b2, w1 ⟩
  have r2 : Room b2 (e2.length + e3.length + e4.length + e5.length) := w1.room (r1.mono (by omega))
  have a1 := a0.trans w1
  step with hb.encode x2 e2 b2 h2 (r2.mono (by omega)) as ⟨ b3, w2 ⟩
  have r3 : Room b3 (e3.length + e4.length + e5.length) := w2.room (r2.mono (by omega))
  have a2 := a1.trans w2
  step with hc.encode x3 e3 b3 h3 (r3.mono (by omega)) as ⟨ b4, w3 ⟩
  have r4 : Room b4 (e4.length + e5.length) := w3.room (r3.mono (by omega))
  have a3 := a2.trans w3
  step with hd.encode x4 e4 b4 h4 (r4.mono (by omega)) as ⟨ b5, w4 ⟩
  have r5 : Room b5 (e5.length) := w4.room (r4.mono (by omega))
  have a4 := a3.trans w4
  step with hf.encode x5 e5 b5 h5 (r5.mono (by omega)) as ⟨ b6, w5 ⟩
  have a5 := a4.trans w5
  have hw : [] ++ e1 ++ e2 ++ e3 ++ e4 ++ e5 = p := by
    rw [← hP]; simp only [List.append_assoc, List.append_nil, List.nil_append]
  rw [hw] at a5
  exact end_list.spec b0 b1 b6 p hopen a5 (by omega)

/-- **`(A, B, C, D, E)` encodes as an EthLib list of 5 items.** -/
theorem TupleABCDE.encodes (ha : Encodes a ea) (hb : Encodes b eb) (hc : Encodes c ec)
    (hd : Encodes d ed) (hf : Encodes f ef) :
    Encodes (Spec.tuple5 a b c d f) (TupleABCDE.Insts.LibrlpEncodeRlpEncode ea eb ec ed ef) :=
  Encodes.of_provided (TupleABCDE.encoded_length.spec ha hb hc hd hf)
    (fun _ _ _ _ => by simp [encode.RlpEncode.ENCODED_LEN.default])
    (TupleABCDE.encode.spec ha hb hc hd hf) (TupleABCDE.encode_to_vec.spec ha hb hc hd hf)
    (TupleABCDE.encode_to_slice.spec ha hb hc hd hf) (fun _ => rfl) (fun _ _ => rfl)
end

/-- `(A, B, C, D, E)` is read from exactly 5 items, each of which holds its field. -/
theorem tuple5_reads (a : Codec A) (b : Codec B) (c : Codec C) (d : Codec D) (f : Codec E) :
    ReadsList (Spec.tuple5 a b c d f) (Field a fun x1 => Field b fun x2 => Field c fun x3 =>
      Field d fun x4 => Field f fun x5 => End (x1, x2, x3, x4, x5)) := by
  refine ⟨fun d v h => (by cases h), fun xs v => ?_⟩
  refine Iff.trans Item.fields_bind_eq_ok ?_
  constructor
  · rintro ⟨items, hxs, hlen, h⟩
    cases hxs
    simp only [field_bind_iff] at h
    obtain ⟨i1, r1, x1, rfl, hi1, i2, r2, x2, rfl, hi2, i3, r3, x3, rfl, hi3, i4, r4, x4, rfl, hi4,
      i5, r5, x5, rfl, hi5, h⟩ := h
    simp only [List.length_cons] at hlen
    obtain rfl := List.length_eq_zero_iff.mp (show r5.length = 0 by omega)
    cases h
    exact ⟨i1, _, x1, rfl, hi1, i2, _, x2, rfl, hi2, i3, _, x3, rfl, hi3, i4, _, x4, rfl, hi4, i5,
      _, x5, rfl, hi5, rfl, rfl⟩
  · rintro ⟨i1, _, x1, rfl, hi1, i2, _, x2, rfl, hi2, i3, _, x3, rfl, hi3, i4, _, x4, rfl, hi4, i5,
      _, x5, rfl, hi5, rfl, rfl⟩
    refine ⟨_, rfl, rfl, ?_⟩
    simp only [field_bind_iff]
    exact ⟨i1, _, x1, rfl, hi1, i2, _, x2, rfl, hi2, i3, _, x3, rfl, hi3, i4, _, x4, rfl, hi4, i5,
      _, x5, rfl, hi5, rfl⟩

/-- **`(A, B, C, D, E)` decodes as an EthLib list of exactly 5 items.** -/
theorem TupleABCDE.decodes {a : Codec A} {b : Codec B} {c : Codec C} {d : Codec D} {f : Codec E}
    {da : decode.RlpDecode A} {db : decode.RlpDecode B} {dc : decode.RlpDecode C} {dd :
      decode.RlpDecode D} {df : decode.RlpDecode E}
    (ha : Decodes a da) (hb : Decodes b db) (hc : Decodes c dc) (hd : Decodes d dd)
      (hf : Decodes f df) :
    Decodes (Spec.tuple5 a b c d f) (TupleABCDE.Insts.LibrlpDecodeRlpDecode da db dc dd df) := by
  have hread := tuple5_reads a b c d f
  intro buf
  show TupleABCDE.Insts.LibrlpDecodeRlpDecode.decode da db dc dd df buf ⦃ _ ⦄
  unfold TupleABCDE.Insts.LibrlpDecodeRlpDecode.decode
  step as ⟨ r, rest, hr ⟩
  cases r with
  | Err e => reduce_try; exact DecodePost.of_list_err hread hr
  | Ok p0 =>
  reduce_try
  have hp0 := hr.2
  step with ha p0 as ⟨ r1, p1, h1 ⟩
  cases r1 with
  | Err e => reduce_try; exact DecodePost.of_list hread hr (.field_err hp0 h1)
  | Ok x1 =>
  reduce_try
  have hp1 := Nat.le_trans h1.rest_le hp0
  step with hb p1 as ⟨ r2, p2, h2 ⟩
  cases r2 with
  | Err e => reduce_try; exact DecodePost.of_list hread hr (.field_ok h1 (.field_err hp1 h2))
  | Ok x2 =>
  reduce_try
  have hp2 := Nat.le_trans h2.rest_le hp1
  step with hc p2 as ⟨ r3, p3, h3 ⟩
  cases r3 with
  | Err e =>
    reduce_try
    exact DecodePost.of_list hread hr (.field_ok h1 (.field_ok h2 (.field_err hp2 h3)))
  | Ok x3 =>
  reduce_try
  have hp3 := Nat.le_trans h3.rest_le hp2
  step with hd p3 as ⟨ r4, p4, h4 ⟩
  cases r4 with
  | Err e =>
    reduce_try
    exact DecodePost.of_list hread hr (.field_ok h1 (.field_ok h2 (.field_ok h3
      (.field_err hp3 h4))))
  | Ok x4 =>
  reduce_try
  have hp4 := Nat.le_trans h4.rest_le hp3
  step with hf p4 as ⟨ r5, p5, h5 ⟩
  cases r5 with
  | Err e =>
    reduce_try
    exact DecodePost.of_list hread hr (.field_ok h1 (.field_ok h2 (.field_ok h3 (.field_ok h4
      (.field_err hp4 h5)))))
  | Ok x5 =>
  reduce_try
  step with check_list_consumed.spec p5 _ as ⟨ s, hs ⟩
  rcases hs with ⟨hs, rfl⟩ | ⟨hs, _, rfl, _⟩
  · reduce_try
    exact DecodePost.of_list hread hr (.field_ok h1 (.field_ok h2 (.field_ok h3 (.field_ok h4
      (.field_ok h5 (.end_ok hs))))))
  · reduce_try
    exact DecodePost.of_list hread hr (.field_ok h1 (.field_ok h2 (.field_ok h3 (.field_ok h4
      (.field_ok h5 (.end_err hs))))))

end Librlp.Proofs
