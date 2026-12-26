module
public import Librlp.Proofs.Tuples
public import Librlp.Proofs.ByteTypes
public import Librlp.Proofs.UintTypes
@[expose] public section

/-!
# Derived structs

`SimpleStruct` and `TxLike` of `verif_example`, with the code that `#[derive(RlpEncode, RlpDecode)]`
generates. It is the code of a tuple, except that the fields of a constant length are added up
first, from their `ENCODED_LEN`.
-/

open Aeneas Aeneas.Std Result
open EthLib.Serialization.Rlp
open librlp
open Librlp.StdModel (byte u8 byteArray)

set_option maxRecDepth 2048

namespace Librlp.Proofs

/-! ## Fields of a constant length -/

/-- `ENCODED_LEN` of `[u8; N]` for a short `N`. -/
theorem array_const (N : Std.Usize) (h1 : N.val ≠ 1) (h : N.val ≤ 55) :
    ∃ n, ArrayU8N.Insts.LibrlpEncodeRlpEncode.ENCODED_LEN N = ok (some n) ∧ n.val = 1 + N.val := by
  have hs : ArrayU8N.Insts.LibrlpEncodeRlpEncode.ENCODED_LEN N ⦃ o =>
      ∃ n, o = some n ∧ n.val = 1 + N.val ⦄ := by
    unfold ArrayU8N.Insts.LibrlpEncodeRlpEncode.ENCODED_LEN
    have a1 : ¬ N = 1#usize := by scalar_tac
    have a2 : N ≤ 55#usize := by scalar_tac
    simp only [a1, a2, ↓reduceIte]
    step as ⟨ n, hn ⟩
    exact ⟨n, rfl, hn⟩
  obtain ⟨o, ho, n, rfl, hn⟩ := eq_ok_of_spec hs
  exact ⟨n, ho, hn⟩

theorem hash_const : ∃ n, ArrayU8N.Insts.LibrlpEncodeRlpEncode.ENCODED_LEN 32#usize = ok (some n) ∧
    n.val = 33 := array_const 32#usize (by decide) (by decide)

theorem address_const : ∃ n, ArrayU8N.Insts.LibrlpEncodeRlpEncode.ENCODED_LEN 20#usize =
    ok (some n) ∧ n.val = 21 := array_const 20#usize (by decide) (by decide)

theorem array_length {N : Std.Usize} (h1 : N.val ≠ 1) (h : N.val ≤ 55) {x : Std.Array Std.U8 N}
    {e : List Std.U8} (he : Enc ((Spec.array N).toItem x) e) : e.length = 1 + N.val := by
  have hx : x.val.length = N.val := x.property
  have hl : isLow x.val = false := by
    by_contra hc
    exact h1 (hx ▸ (isLow_iff.mp (by simpa using hc)).1)
  have h2 : e = strEnc x.val := Enc.bytes_inv (d := x.val) he |>.2
  rw [h2, strEnc_of_not_low hl, List.length_append, hx, hdr_length, ite_eq_left (by omega)]

theorem hash_length {x : Std.Array Std.U8 32#usize} {e : List Std.U8}
    (he : Enc (Spec.hash.toItem x) e) : e.length = 33 :=
  array_length (N := 32#usize) (by decide) (by decide) he

theorem address_length {x : Std.Array Std.U8 20#usize} {e : List Std.U8}
    (he : Enc (Spec.address.toItem x) e) : e.length = 21 :=
  array_length (N := 20#usize) (by decide) (by decide) he

theorem bool_length {x : Bool} {e : List Std.U8} (he : Enc (Spec.bool.toItem x) e) :
    e.length = 1 := by
  have h : Enc (Spec.bool.toItem x) (strEnc (if x then [1#u8] else [])) := by
    cases x
    · exact enc_bytes (d := []) (by decide)
    · exact enc_bytes (d := [1#u8]) (by decide)
  rw [he.inj h]
  cases x <;> rfl

/-! ## `SimpleStruct` -/

theorem SimpleStruct.encoded_length.spec (x : verif_example.SimpleStruct) (e : List Std.U8)
    (he : Enc (Spec.simpleStruct.toItem x) e) (ho : e.length ≤ Usize.max) :
    verif_example.SimpleStruct.Insts.LibrlpEncodeRlpEncode.encoded_length x ⦃ n =>
      n.val = e.length ⦄ := by
  obtain ⟨p, hp, -, rfl⟩ := he.list_inv
  obtain ⟨e1, q1, h1, hq1, rfl⟩ := hp.cons_inv
  obtain ⟨e2, q2, h2, hq2, rfl⟩ := hq1.cons_inv
  obtain ⟨e3, q3, h3, hq3, rfl⟩ := hq2.cons_inv
  obtain rfl := encAll_nil_iff.mp hq3
  have z1 := hash_length h1
  have z2 := hash_length h2
  generalize hP : e1 ++ (e2 ++ (e3 ++ [])) = p at *
  have hl : p.length = e1.length + e2.length + e3.length := by
    rw [← hP]; simp only [List.length_append, List.length_nil]; omega
  obtain ⟨n32, h32, h32'⟩ := hash_const
  rw [list_length] at ho ⊢
  unfold verif_example.SimpleStruct.Insts.LibrlpEncodeRlpEncode.encoded_length
  simp only [h32, bind_ok, encode.RlpEncode.ENCODED_LEN.default, core.option.Option.is_none,
    Option.isNone_some, Option.isNone_none, Bool.false_eq_true, ↓reduceIte]
  have hz : (0#usize).val = 0 := rfl
  step as ⟨ c1, hc1 ⟩
  step as ⟨ c2, hc2 ⟩
  step as ⟨ c3, hc3 ⟩
  step with U64.encodes.encoded_length x.value e3 h3 (by omega) as ⟨ i3, hi3 ⟩
  step as ⟨ l3, hl3 ⟩
  have hln : l3.val = p.length := by omega
  step with list_header_len.spec .list l3 as ⟨ i, hi ⟩
  rw [hln] at hi
  step as ⟨ r, hr ⟩
  omega

theorem SimpleStruct.encode_to_slice.spec (x : verif_example.SimpleStruct) (e : List Std.U8)
    (out : Slice Std.U8) (he : Enc (Spec.simpleStruct.toItem x) e)
      (ho : e.length ≤ out.val.length) :
    verif_example.SimpleStruct.Insts.LibrlpEncodeRlpEncode.encode_to_slice x out ⦃ n out' =>
      n.val = e.length ∧ out'.val = e ++ out.val.drop e.length ⦄ := by
  obtain ⟨p, hp, -, rfl⟩ := he.list_inv
  obtain ⟨e1, q1, h1, hq1, rfl⟩ := hp.cons_inv
  obtain ⟨e2, q2, h2, hq2, rfl⟩ := hq1.cons_inv
  obtain ⟨e3, q3, h3, hq3, rfl⟩ := hq2.cons_inv
  obtain rfl := encAll_nil_iff.mp hq3
  have z1 := hash_length h1
  have z2 := hash_length h2
  generalize hP : e1 ++ (e2 ++ (e3 ++ [])) = p at *
  have hl : p.length = e1.length + e2.length + e3.length := by
    rw [← hP]; simp only [List.length_append, List.length_nil]; omega
  obtain ⟨n32, h32, h32'⟩ := hash_const
  have hmax := out.property
  rw [list_length] at ho
  unfold verif_example.SimpleStruct.Insts.LibrlpEncodeRlpEncode.encode_to_slice
  simp only [h32, bind_ok, encode.RlpEncode.ENCODED_LEN.default, core.option.Option.is_none,
    Option.isNone_some, Option.isNone_none, Bool.false_eq_true, ↓reduceIte]
  have hz : (0#usize).val = 0 := rfl
  step as ⟨ c1, hc1 ⟩
  step as ⟨ c2, hc2 ⟩
  step as ⟨ c3, hc3 ⟩
  step with U64.encodes.encoded_length x.value e3 h3 (by omega) as ⟨ i3, hi3 ⟩
  step as ⟨ l3, hl3 ⟩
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
  step with (ArrayU8N.encodes 32#usize).encode_to_slice x.hash1 e1 s1 h1
    (w0.room hs1 (by omega)) as ⟨ n1, t1, hn1, ht1 ⟩
  step as ⟨ pos1, hpos1 ⟩
  have w1 := w0.field hs1 hn1 ht1 (hback1 t1) hpos1
    (by omega)
  have c2 := w1.length
  have m2 := w1.2.1
  simp only [List.length_append] at m2
  step as ⟨ s2, back2, hs2, _, hback2 ⟩
  step with (ArrayU8N.encodes 32#usize).encode_to_slice x.hash2 e2 s2 h2
    (w1.room hs2 (by simp only [List.length_append]; omega)) as ⟨ n2, t2, hn2, ht2 ⟩
  step as ⟨ pos2, hpos2 ⟩
  have w2 := w1.field hs2 hn2 ht2 (hback2 t2) hpos2
    (by simp only [List.length_append]; omega)
  have c3 := w2.length
  have m3 := w2.2.1
  simp only [List.length_append] at m3
  step as ⟨ s3, back3, hs3, _, hback3 ⟩
  step with U64.encodes.encode_to_slice x.value e3 s3 h3
    (w2.room hs3 (by simp only [List.length_append]; omega)) as ⟨ n3, t3, hn3, ht3 ⟩
  step as ⟨ pos3, hpos3 ⟩
  have w3 := w2.field hs3 hn3 ht3 (hback3 t3) hpos3
    (by simp only [List.length_append]; omega)
  have hw : hdr .list p.length ++ e1 ++ e2 ++ e3 =
      hdr .list p.length ++ p := by
    rw [← hP]; simp only [List.append_assoc, List.append_nil]
  rw [hw] at w3
  obtain ⟨hw1, hw2, -⟩ := w3
  step with check_list_end.spec pos3 fin (UScalar.eq_of_val_eq (by
    rw [hw2, hfin, hpos, hln, list_length]))
  exact ⟨hw2, hw1⟩

theorem SimpleStruct.encode_to_vec.spec (x : verif_example.SimpleStruct) (e : List Std.U8)
    (out : alloc.vec.Vec Std.U8) (he : Enc (Spec.simpleStruct.toItem x) e)
    (ho : out.val.length + e.length ≤ Usize.max) :
    verif_example.SimpleStruct.Insts.LibrlpEncodeRlpEncode.encode_to_vec x out ⦃ out' =>
      out'.val = out.val ++ e ⦄ := by
  have hslice := SimpleStruct.encode_to_slice.spec x e
  obtain ⟨p, hp, -, rfl⟩ := he.list_inv
  obtain ⟨e1, q1, h1, hq1, rfl⟩ := hp.cons_inv
  obtain ⟨e2, q2, h2, hq2, rfl⟩ := hq1.cons_inv
  obtain ⟨e3, q3, h3, hq3, rfl⟩ := hq2.cons_inv
  obtain rfl := encAll_nil_iff.mp hq3
  have z1 := hash_length h1
  have z2 := hash_length h2
  generalize hP : e1 ++ (e2 ++ (e3 ++ [])) = p at *
  have hl : p.length = e1.length + e2.length + e3.length := by
    rw [← hP]; simp only [List.length_append, List.length_nil]; omega
  obtain ⟨n32, h32, h32'⟩ := hash_const
  have hel := list_length p
  rw [hel] at ho
  unfold verif_example.SimpleStruct.Insts.LibrlpEncodeRlpEncode.encode_to_vec
  simp only [h32, bind_ok, encode.RlpEncode.ENCODED_LEN.default, core.option.Option.is_none,
    Option.isNone_some, Option.isNone_none, Bool.false_eq_true, ↓reduceIte]
  have hz : (0#usize).val = 0 := rfl
  step as ⟨ c1, hc1 ⟩
  step as ⟨ c2, hc2 ⟩
  step as ⟨ c3, hc3 ⟩
  step with U64.encodes.encoded_length x.value e3 h3 (by omega) as ⟨ i3, hi3 ⟩
  step as ⟨ l3, hl3 ⟩
  have hln : l3.val = p.length := by omega
  step with list_header_len.spec .list l3 as ⟨ i, hi ⟩
  rw [hln] at hi
  step as ⟨ len, hlen ⟩
  rw [SimpleStruct.encode_short_list_pre]
  step with encode_short_list.spec verif_example.SimpleStruct.Insts.LibrlpEncodeRlpEncode x
    (hdr .list p.length ++ p) len out (by omega) (by omega) (fun out => hslice out he)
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
  step with (ArrayU8N.encodes 32#usize).encode_to_vec x.hash1 e1 v0 h1 (by omega)
    as ⟨ v1, hv1 ⟩
  have n1 := congrArg List.length hv1
  rw [List.length_append] at n1
  step with (ArrayU8N.encodes 32#usize).encode_to_vec x.hash2 e2 v1 h2 (by omega)
    as ⟨ v2, hv2 ⟩
  have n2 := congrArg List.length hv2
  rw [List.length_append] at n2
  step with U64.encodes.encode_to_vec x.value e3 v2 h3 (by omega)
    as ⟨ v3, hv3 ⟩
  have n3 := congrArg List.length hv3
  rw [List.length_append] at n3
  have hvl : (alloc.vec.Vec.len v3).val = v3.val.length := alloc.vec.Vec.len_val v3
  step with check_list_end.spec (alloc.vec.Vec.len v3) fin (UScalar.eq_of_val_eq (by omega))
  rw [hv3, hv2, hv1, hv0, ← hP]
  simp only [List.append_assoc, List.append_nil]

theorem SimpleStruct.encode.spec (x : verif_example.SimpleStruct) (e : List Std.U8)
    (b0 : buf.RlpBuf)
    (he : Enc (Spec.simpleStruct.toItem x) e) (hr : Room b0 e.length) :
    verif_example.SimpleStruct.Insts.LibrlpEncodeRlpEncode.encode x b0 ⦃ b' => Appends b0 b' e ⦄ :=
      by
  obtain ⟨p, hp, -, rfl⟩ := he.list_inv
  obtain ⟨e1, q1, h1, hq1, rfl⟩ := hp.cons_inv
  obtain ⟨e2, q2, h2, hq2, rfl⟩ := hq1.cons_inv
  obtain ⟨e3, q3, h3, hq3, rfl⟩ := hq2.cons_inv
  obtain rfl := encAll_nil_iff.mp hq3
  have z1 := hash_length h1
  have z2 := hash_length h2
  generalize hP : e1 ++ (e2 ++ (e3 ++ [])) = p at *
  have hl : p.length = e1.length + e2.length + e3.length := by
    rw [← hP]; simp only [List.length_append, List.length_nil]; omega
  have hh := hdr_length_pos .list p.length
  rw [list_length] at hr
  have hmax : b0.data.val.length + b0.lists.val.length +
    ((hdr .list p.length).length + p.length) ≤ Usize.max := hr
  unfold verif_example.SimpleStruct.Insts.LibrlpEncodeRlpEncode.encode
  step with begin_list.spec b0 (hr.mono (by omega)) as ⟨ b1, hopen, hroom ⟩
  have r1 : Room b1 p.length := hroom _ (hr.mono (by omega))
  have a0 := Appends.refl b1
  step with (ArrayU8N.encodes 32#usize).encode x.hash1 e1 b1 h1 (r1.mono (by omega))
    as ⟨ b2, w1 ⟩
  have r2 : Room b2 (e2.length + e3.length) :=
    w1.room (r1.mono (by omega))
  have a1 := a0.trans w1
  step with (ArrayU8N.encodes 32#usize).encode x.hash2 e2 b2 h2 (r2.mono (by omega))
    as ⟨ b3, w2 ⟩
  have r3 : Room b3 (e3.length) :=
    w2.room (r2.mono (by omega))
  have a2 := a1.trans w2
  step with U64.encodes.encode x.value e3 b3 h3 (r3.mono (by omega))
    as ⟨ b4, w3 ⟩
  have a3 := a2.trans w3
  have hw : [] ++ e1 ++ e2 ++ e3 = p := by
    rw [← hP]; simp only [List.append_assoc, List.append_nil, List.nil_append]
  rw [hw] at a3
  exact end_list.spec b0 b1 b4 p hopen a3 (by omega)

/-- **The derived `RlpEncode` of `SimpleStruct` writes the EthLib list of its fields.** -/
theorem SimpleStruct.encodes : Encodes Spec.simpleStruct
    verif_example.SimpleStruct.Insts.LibrlpEncodeRlpEncode :=
  Encodes.of_provided SimpleStruct.encoded_length.spec
    (fun _ _ _ _ => by simp [verif_example.SimpleStruct.Insts.LibrlpEncodeRlpEncode.ENCODED_LEN])
    SimpleStruct.encode.spec SimpleStruct.encode_to_vec.spec SimpleStruct.encode_to_slice.spec
    (fun _ => rfl) (fun _ _ => rfl)

/-- `SimpleStruct` is read from exactly 3 items, each of which holds its field. -/
theorem simpleStruct_reads :
    ReadsList (Spec.simpleStruct) (Field Spec.hash fun x1 => Field Spec.hash fun x2 =>
      Field Spec.u64 fun x3 => End ({ hash1 := x1, hash2 := x2, value :=
        x3 } : verif_example.SimpleStruct)) := by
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

/-- **The derived `RlpDecode` of `SimpleStruct` reads the EthLib list of its fields**, exactly. -/
theorem SimpleStruct.decodes : Decodes Spec.simpleStruct
    verif_example.SimpleStruct.Insts.LibrlpDecodeRlpDecode := by
  have hread := simpleStruct_reads
  intro buf
  show verif_example.SimpleStruct.Insts.LibrlpDecodeRlpDecode.decode buf ⦃ _ ⦄
  unfold verif_example.SimpleStruct.Insts.LibrlpDecodeRlpDecode.decode
  step as ⟨ r, rest, hr ⟩
  cases r with
  | Err e => reduce_try; exact DecodePost.of_list_err hread hr
  | Ok p0 =>
  reduce_try
  have hp0 := hr.2
  step with (ArrayU8N.decodes 32#usize) p0 as ⟨ r1, p1, h1 ⟩
  cases r1 with
  | Err e => reduce_try; exact DecodePost.of_list hread hr (.field_err hp0 h1)
  | Ok x1 =>
  reduce_try
  have hp1 := Nat.le_trans h1.rest_le hp0
  step with (ArrayU8N.decodes 32#usize) p1 as ⟨ r2, p2, h2 ⟩
  cases r2 with
  | Err e => reduce_try; exact DecodePost.of_list hread hr (.field_ok h1 (.field_err hp1 h2))
  | Ok x2 =>
  reduce_try
  have hp2 := Nat.le_trans h2.rest_le hp1
  step with U64.decodes p2 as ⟨ r3, p3, h3 ⟩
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

/-! ## `TxLike` -/

theorem TxLike.encoded_length.spec (x : verif_example.TxLike) (e : List Std.U8)
    (he : Enc (Spec.txLike.toItem x) e) (ho : e.length ≤ Usize.max) :
    verif_example.TxLike.Insts.LibrlpEncodeRlpEncode.encoded_length x ⦃ n =>
      n.val = e.length ⦄ := by
  obtain ⟨p, hp, -, rfl⟩ := he.list_inv
  obtain ⟨e1, q1, h1, hq1, rfl⟩ := hp.cons_inv
  obtain ⟨e2, q2, h2, hq2, rfl⟩ := hq1.cons_inv
  obtain ⟨e3, q3, h3, hq3, rfl⟩ := hq2.cons_inv
  obtain ⟨e4, q4, h4, hq4, rfl⟩ := hq3.cons_inv
  obtain ⟨e5, q5, h5, hq5, rfl⟩ := hq4.cons_inv
  obtain ⟨e6, q6, h6, hq6, rfl⟩ := hq5.cons_inv
  obtain ⟨e7, q7, h7, hq7, rfl⟩ := hq6.cons_inv
  obtain ⟨e8, q8, h8, hq8, rfl⟩ := hq7.cons_inv
  obtain rfl := encAll_nil_iff.mp hq8
  have z3 := address_length h3
  have z6 := bool_length h6
  have z7 := hash_length h7
  have z8 := hash_length h8
  generalize hP : e1 ++ (e2 ++ (e3 ++ (e4 ++ (e5 ++ (e6 ++ (e7 ++ (e8 ++ []))))))) = p at *
  have hl : p.length = e1.length + e2.length + e3.length + e4.length + e5.length + e6.length
      + e7.length + e8.length := by
    rw [← hP]; simp only [List.length_append, List.length_nil]; omega
  obtain ⟨n20, h20, h20'⟩ := address_const
  obtain ⟨n32, h32, h32'⟩ := hash_const
  rw [list_length] at ho ⊢
  unfold verif_example.TxLike.Insts.LibrlpEncodeRlpEncode.encoded_length
  simp only [h20, h32, bind_ok, encode.RlpEncode.ENCODED_LEN.default, core.option.Option.is_none,
    Option.isNone_some, Option.isNone_none, Bool.false_eq_true, ↓reduceIte,
      Bool.Insts.LibrlpEncodeRlpEncode.ENCODED_LEN]
  have hz : (0#usize).val = 0 := rfl
  have h1v : (1#usize).val = 1 := rfl
  step as ⟨ c1, hc1 ⟩
  step as ⟨ c2, hc2 ⟩
  step as ⟨ c3, hc3 ⟩
  step as ⟨ c4, hc4 ⟩
  step as ⟨ c5, hc5 ⟩
  step as ⟨ c6, hc6 ⟩
  step as ⟨ c7, hc7 ⟩
  step as ⟨ c8, hc8 ⟩
  step with U64.encodes.encoded_length x.nonce e1 h1 (by omega) as ⟨ i1, hi1 ⟩
  step as ⟨ l1, hl1 ⟩
  step with U64.encodes.encoded_length x.gas_limit e2 h2 (by omega) as ⟨ i2, hi2 ⟩
  step as ⟨ l2, hl2 ⟩
  step with U128.encodes.encoded_length x.value e4 h4 (by omega) as ⟨ i4, hi4 ⟩
  step as ⟨ l4, hl4 ⟩
  step with VecU8.encodes.encoded_length x.data e5 h5 (by omega) as ⟨ i5, hi5 ⟩
  step as ⟨ l5, hl5 ⟩
  have hln : l5.val = p.length := by omega
  step with list_header_len.spec .list l5 as ⟨ i, hi ⟩
  rw [hln] at hi
  step as ⟨ r, hr ⟩
  omega

theorem TxLike.encode_to_slice.spec (x : verif_example.TxLike) (e : List Std.U8)
    (out : Slice Std.U8) (he : Enc (Spec.txLike.toItem x) e) (ho : e.length ≤ out.val.length) :
    verif_example.TxLike.Insts.LibrlpEncodeRlpEncode.encode_to_slice x out ⦃ n out' =>
      n.val = e.length ∧ out'.val = e ++ out.val.drop e.length ⦄ := by
  obtain ⟨p, hp, -, rfl⟩ := he.list_inv
  obtain ⟨e1, q1, h1, hq1, rfl⟩ := hp.cons_inv
  obtain ⟨e2, q2, h2, hq2, rfl⟩ := hq1.cons_inv
  obtain ⟨e3, q3, h3, hq3, rfl⟩ := hq2.cons_inv
  obtain ⟨e4, q4, h4, hq4, rfl⟩ := hq3.cons_inv
  obtain ⟨e5, q5, h5, hq5, rfl⟩ := hq4.cons_inv
  obtain ⟨e6, q6, h6, hq6, rfl⟩ := hq5.cons_inv
  obtain ⟨e7, q7, h7, hq7, rfl⟩ := hq6.cons_inv
  obtain ⟨e8, q8, h8, hq8, rfl⟩ := hq7.cons_inv
  obtain rfl := encAll_nil_iff.mp hq8
  have z3 := address_length h3
  have z6 := bool_length h6
  have z7 := hash_length h7
  have z8 := hash_length h8
  generalize hP : e1 ++ (e2 ++ (e3 ++ (e4 ++ (e5 ++ (e6 ++ (e7 ++ (e8 ++ []))))))) = p at *
  have hl : p.length = e1.length + e2.length + e3.length + e4.length + e5.length + e6.length
      + e7.length + e8.length := by
    rw [← hP]; simp only [List.length_append, List.length_nil]; omega
  obtain ⟨n20, h20, h20'⟩ := address_const
  obtain ⟨n32, h32, h32'⟩ := hash_const
  have hmax := out.property
  rw [list_length] at ho
  unfold verif_example.TxLike.Insts.LibrlpEncodeRlpEncode.encode_to_slice
  simp only [h20, h32, bind_ok, encode.RlpEncode.ENCODED_LEN.default, core.option.Option.is_none,
    Option.isNone_some, Option.isNone_none, Bool.false_eq_true, ↓reduceIte,
      Bool.Insts.LibrlpEncodeRlpEncode.ENCODED_LEN]
  have hz : (0#usize).val = 0 := rfl
  have h1v : (1#usize).val = 1 := rfl
  step as ⟨ c1, hc1 ⟩
  step as ⟨ c2, hc2 ⟩
  step as ⟨ c3, hc3 ⟩
  step as ⟨ c4, hc4 ⟩
  step as ⟨ c5, hc5 ⟩
  step as ⟨ c6, hc6 ⟩
  step as ⟨ c7, hc7 ⟩
  step as ⟨ c8, hc8 ⟩
  step with U64.encodes.encoded_length x.nonce e1 h1 (by omega) as ⟨ i1, hi1 ⟩
  step as ⟨ l1, hl1 ⟩
  step with U64.encodes.encoded_length x.gas_limit e2 h2 (by omega) as ⟨ i2, hi2 ⟩
  step as ⟨ l2, hl2 ⟩
  step with U128.encodes.encoded_length x.value e4 h4 (by omega) as ⟨ i4, hi4 ⟩
  step as ⟨ l4, hl4 ⟩
  step with VecU8.encodes.encoded_length x.data e5 h5 (by omega) as ⟨ i5, hi5 ⟩
  step as ⟨ l5, hl5 ⟩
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
  step with U64.encodes.encode_to_slice x.nonce e1 s1 h1
    (w0.room hs1 (by omega)) as ⟨ n1, t1, hn1, ht1 ⟩
  step as ⟨ pos1, hpos1 ⟩
  have w1 := w0.field hs1 hn1 ht1 (hback1 t1) hpos1
    (by omega)
  have c2 := w1.length
  have m2 := w1.2.1
  simp only [List.length_append] at m2
  step as ⟨ s2, back2, hs2, _, hback2 ⟩
  step with U64.encodes.encode_to_slice x.gas_limit e2 s2 h2
    (w1.room hs2 (by simp only [List.length_append]; omega)) as ⟨ n2, t2, hn2, ht2 ⟩
  step as ⟨ pos2, hpos2 ⟩
  have w2 := w1.field hs2 hn2 ht2 (hback2 t2) hpos2
    (by simp only [List.length_append]; omega)
  have c3 := w2.length
  have m3 := w2.2.1
  simp only [List.length_append] at m3
  step as ⟨ s3, back3, hs3, _, hback3 ⟩
  step with (ArrayU8N.encodes 20#usize).encode_to_slice x.to e3 s3 h3
    (w2.room hs3 (by simp only [List.length_append]; omega)) as ⟨ n3, t3, hn3, ht3 ⟩
  step as ⟨ pos3, hpos3 ⟩
  have w3 := w2.field hs3 hn3 ht3 (hback3 t3) hpos3
    (by simp only [List.length_append]; omega)
  have c4 := w3.length
  have m4 := w3.2.1
  simp only [List.length_append] at m4
  step as ⟨ s4, back4, hs4, _, hback4 ⟩
  step with U128.encodes.encode_to_slice x.value e4 s4 h4
    (w3.room hs4 (by simp only [List.length_append]; omega)) as ⟨ n4, t4, hn4, ht4 ⟩
  step as ⟨ pos4, hpos4 ⟩
  have w4 := w3.field hs4 hn4 ht4 (hback4 t4) hpos4
    (by simp only [List.length_append]; omega)
  have c5 := w4.length
  have m5 := w4.2.1
  simp only [List.length_append] at m5
  step as ⟨ s5, back5, hs5, _, hback5 ⟩
  step with VecU8.encodes.encode_to_slice x.data e5 s5 h5
    (w4.room hs5 (by simp only [List.length_append]; omega)) as ⟨ n5, t5, hn5, ht5 ⟩
  step as ⟨ pos5, hpos5 ⟩
  have w5 := w4.field hs5 hn5 ht5 (hback5 t5) hpos5
    (by simp only [List.length_append]; omega)
  have c6 := w5.length
  have m6 := w5.2.1
  simp only [List.length_append] at m6
  step as ⟨ s6, back6, hs6, _, hback6 ⟩
  step with Bool.encodes.encode_to_slice x.y_parity e6 s6 h6
    (w5.room hs6 (by simp only [List.length_append]; omega)) as ⟨ n6, t6, hn6, ht6 ⟩
  step as ⟨ pos6, hpos6 ⟩
  have w6 := w5.field hs6 hn6 ht6 (hback6 t6) hpos6
    (by simp only [List.length_append]; omega)
  have c7 := w6.length
  have m7 := w6.2.1
  simp only [List.length_append] at m7
  step as ⟨ s7, back7, hs7, _, hback7 ⟩
  step with (ArrayU8N.encodes 32#usize).encode_to_slice x.r e7 s7 h7
    (w6.room hs7 (by simp only [List.length_append]; omega)) as ⟨ n7, t7, hn7, ht7 ⟩
  step as ⟨ pos7, hpos7 ⟩
  have w7 := w6.field hs7 hn7 ht7 (hback7 t7) hpos7
    (by simp only [List.length_append]; omega)
  have c8 := w7.length
  have m8 := w7.2.1
  simp only [List.length_append] at m8
  step as ⟨ s8, back8, hs8, _, hback8 ⟩
  step with (ArrayU8N.encodes 32#usize).encode_to_slice x.s e8 s8 h8
    (w7.room hs8 (by simp only [List.length_append]; omega)) as ⟨ n8, t8, hn8, ht8 ⟩
  step as ⟨ pos8, hpos8 ⟩
  have w8 := w7.field hs8 hn8 ht8 (hback8 t8) hpos8
    (by simp only [List.length_append]; omega)
  have hw : hdr .list p.length ++ e1 ++ e2 ++ e3 ++ e4 ++ e5 ++ e6 ++ e7 ++ e8 =
      hdr .list p.length ++ p := by
    rw [← hP]; simp only [List.append_assoc, List.append_nil]
  rw [hw] at w8
  obtain ⟨hw1, hw2, -⟩ := w8
  step with check_list_end.spec pos8 fin (UScalar.eq_of_val_eq (by
    rw [hw2, hfin, hpos, hln, list_length]))
  exact ⟨hw2, hw1⟩

theorem TxLike.encode_to_vec.spec (x : verif_example.TxLike) (e : List Std.U8)
    (out : alloc.vec.Vec Std.U8) (he : Enc (Spec.txLike.toItem x) e)
    (ho : out.val.length + e.length ≤ Usize.max) :
    verif_example.TxLike.Insts.LibrlpEncodeRlpEncode.encode_to_vec x out ⦃ out' =>
      out'.val = out.val ++ e ⦄ := by
  have hslice := TxLike.encode_to_slice.spec x e
  obtain ⟨p, hp, -, rfl⟩ := he.list_inv
  obtain ⟨e1, q1, h1, hq1, rfl⟩ := hp.cons_inv
  obtain ⟨e2, q2, h2, hq2, rfl⟩ := hq1.cons_inv
  obtain ⟨e3, q3, h3, hq3, rfl⟩ := hq2.cons_inv
  obtain ⟨e4, q4, h4, hq4, rfl⟩ := hq3.cons_inv
  obtain ⟨e5, q5, h5, hq5, rfl⟩ := hq4.cons_inv
  obtain ⟨e6, q6, h6, hq6, rfl⟩ := hq5.cons_inv
  obtain ⟨e7, q7, h7, hq7, rfl⟩ := hq6.cons_inv
  obtain ⟨e8, q8, h8, hq8, rfl⟩ := hq7.cons_inv
  obtain rfl := encAll_nil_iff.mp hq8
  have z3 := address_length h3
  have z6 := bool_length h6
  have z7 := hash_length h7
  have z8 := hash_length h8
  generalize hP : e1 ++ (e2 ++ (e3 ++ (e4 ++ (e5 ++ (e6 ++ (e7 ++ (e8 ++ []))))))) = p at *
  have hl : p.length = e1.length + e2.length + e3.length + e4.length + e5.length + e6.length
      + e7.length + e8.length := by
    rw [← hP]; simp only [List.length_append, List.length_nil]; omega
  obtain ⟨n20, h20, h20'⟩ := address_const
  obtain ⟨n32, h32, h32'⟩ := hash_const
  have hel := list_length p
  rw [hel] at ho
  unfold verif_example.TxLike.Insts.LibrlpEncodeRlpEncode.encode_to_vec
  simp only [h20, h32, bind_ok, encode.RlpEncode.ENCODED_LEN.default, core.option.Option.is_none,
    Option.isNone_some, Option.isNone_none, Bool.false_eq_true, ↓reduceIte,
      Bool.Insts.LibrlpEncodeRlpEncode.ENCODED_LEN]
  have hz : (0#usize).val = 0 := rfl
  have h1v : (1#usize).val = 1 := rfl
  step as ⟨ c1, hc1 ⟩
  step as ⟨ c2, hc2 ⟩
  step as ⟨ c3, hc3 ⟩
  step as ⟨ c4, hc4 ⟩
  step as ⟨ c5, hc5 ⟩
  step as ⟨ c6, hc6 ⟩
  step as ⟨ c7, hc7 ⟩
  step as ⟨ c8, hc8 ⟩
  step with U64.encodes.encoded_length x.nonce e1 h1 (by omega) as ⟨ i1, hi1 ⟩
  step as ⟨ l1, hl1 ⟩
  step with U64.encodes.encoded_length x.gas_limit e2 h2 (by omega) as ⟨ i2, hi2 ⟩
  step as ⟨ l2, hl2 ⟩
  step with U128.encodes.encoded_length x.value e4 h4 (by omega) as ⟨ i4, hi4 ⟩
  step as ⟨ l4, hl4 ⟩
  step with VecU8.encodes.encoded_length x.data e5 h5 (by omega) as ⟨ i5, hi5 ⟩
  step as ⟨ l5, hl5 ⟩
  have hln : l5.val = p.length := by omega
  step with list_header_len.spec .list l5 as ⟨ i, hi ⟩
  rw [hln] at hi
  step as ⟨ len, hlen ⟩
  rw [TxLike.encode_short_list_pre]
  step with encode_short_list.spec verif_example.TxLike.Insts.LibrlpEncodeRlpEncode x
    (hdr .list p.length ++ p) len out (by omega) (by omega) (fun out => hslice out he)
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
  step with U64.encodes.encode_to_vec x.nonce e1 v0 h1 (by omega)
    as ⟨ v1, hv1 ⟩
  have n1 := congrArg List.length hv1
  rw [List.length_append] at n1
  step with U64.encodes.encode_to_vec x.gas_limit e2 v1 h2 (by omega)
    as ⟨ v2, hv2 ⟩
  have n2 := congrArg List.length hv2
  rw [List.length_append] at n2
  step with (ArrayU8N.encodes 20#usize).encode_to_vec x.to e3 v2 h3 (by omega)
    as ⟨ v3, hv3 ⟩
  have n3 := congrArg List.length hv3
  rw [List.length_append] at n3
  step with U128.encodes.encode_to_vec x.value e4 v3 h4 (by omega)
    as ⟨ v4, hv4 ⟩
  have n4 := congrArg List.length hv4
  rw [List.length_append] at n4
  step with VecU8.encodes.encode_to_vec x.data e5 v4 h5 (by omega)
    as ⟨ v5, hv5 ⟩
  have n5 := congrArg List.length hv5
  rw [List.length_append] at n5
  step with Bool.encodes.encode_to_vec x.y_parity e6 v5 h6 (by omega)
    as ⟨ v6, hv6 ⟩
  have n6 := congrArg List.length hv6
  rw [List.length_append] at n6
  step with (ArrayU8N.encodes 32#usize).encode_to_vec x.r e7 v6 h7 (by omega)
    as ⟨ v7, hv7 ⟩
  have n7 := congrArg List.length hv7
  rw [List.length_append] at n7
  step with (ArrayU8N.encodes 32#usize).encode_to_vec x.s e8 v7 h8 (by omega)
    as ⟨ v8, hv8 ⟩
  have n8 := congrArg List.length hv8
  rw [List.length_append] at n8
  have hvl : (alloc.vec.Vec.len v8).val = v8.val.length := alloc.vec.Vec.len_val v8
  step with check_list_end.spec (alloc.vec.Vec.len v8) fin (UScalar.eq_of_val_eq (by omega))
  rw [hv8, hv7, hv6, hv5, hv4, hv3, hv2, hv1, hv0, ← hP]
  simp only [List.append_assoc, List.append_nil]

theorem TxLike.encode.spec (x : verif_example.TxLike) (e : List Std.U8) (b0 : buf.RlpBuf)
    (he : Enc (Spec.txLike.toItem x) e) (hr : Room b0 e.length) :
    verif_example.TxLike.Insts.LibrlpEncodeRlpEncode.encode x b0 ⦃ b' => Appends b0 b' e ⦄ := by
  obtain ⟨p, hp, -, rfl⟩ := he.list_inv
  obtain ⟨e1, q1, h1, hq1, rfl⟩ := hp.cons_inv
  obtain ⟨e2, q2, h2, hq2, rfl⟩ := hq1.cons_inv
  obtain ⟨e3, q3, h3, hq3, rfl⟩ := hq2.cons_inv
  obtain ⟨e4, q4, h4, hq4, rfl⟩ := hq3.cons_inv
  obtain ⟨e5, q5, h5, hq5, rfl⟩ := hq4.cons_inv
  obtain ⟨e6, q6, h6, hq6, rfl⟩ := hq5.cons_inv
  obtain ⟨e7, q7, h7, hq7, rfl⟩ := hq6.cons_inv
  obtain ⟨e8, q8, h8, hq8, rfl⟩ := hq7.cons_inv
  obtain rfl := encAll_nil_iff.mp hq8
  have z3 := address_length h3
  have z6 := bool_length h6
  have z7 := hash_length h7
  have z8 := hash_length h8
  generalize hP : e1 ++ (e2 ++ (e3 ++ (e4 ++ (e5 ++ (e6 ++ (e7 ++ (e8 ++ []))))))) = p at *
  have hl : p.length = e1.length + e2.length + e3.length + e4.length + e5.length + e6.length
      + e7.length + e8.length := by
    rw [← hP]; simp only [List.length_append, List.length_nil]; omega
  have hh := hdr_length_pos .list p.length
  rw [list_length] at hr
  have hmax : b0.data.val.length + b0.lists.val.length +
    ((hdr .list p.length).length + p.length) ≤ Usize.max := hr
  unfold verif_example.TxLike.Insts.LibrlpEncodeRlpEncode.encode
  step with begin_list.spec b0 (hr.mono (by omega)) as ⟨ b1, hopen, hroom ⟩
  have r1 : Room b1 p.length := hroom _ (hr.mono (by omega))
  have a0 := Appends.refl b1
  step with U64.encodes.encode x.nonce e1 b1 h1 (r1.mono (by omega))
    as ⟨ b2, w1 ⟩
  have r2 : Room b2 (e2.length + e3.length + e4.length + e5.length + e6.length + e7.length +
    e8.length) :=
    w1.room (r1.mono (by omega))
  have a1 := a0.trans w1
  step with U64.encodes.encode x.gas_limit e2 b2 h2 (r2.mono (by omega))
    as ⟨ b3, w2 ⟩
  have r3 : Room b3 (e3.length + e4.length + e5.length + e6.length + e7.length + e8.length) :=
    w2.room (r2.mono (by omega))
  have a2 := a1.trans w2
  step with (ArrayU8N.encodes 20#usize).encode x.to e3 b3 h3 (r3.mono (by omega))
    as ⟨ b4, w3 ⟩
  have r4 : Room b4 (e4.length + e5.length + e6.length + e7.length + e8.length) :=
    w3.room (r3.mono (by omega))
  have a3 := a2.trans w3
  step with U128.encodes.encode x.value e4 b4 h4 (r4.mono (by omega))
    as ⟨ b5, w4 ⟩
  have r5 : Room b5 (e5.length + e6.length + e7.length + e8.length) :=
    w4.room (r4.mono (by omega))
  have a4 := a3.trans w4
  step with VecU8.encodes.encode x.data e5 b5 h5 (r5.mono (by omega))
    as ⟨ b6, w5 ⟩
  have r6 : Room b6 (e6.length + e7.length + e8.length) :=
    w5.room (r5.mono (by omega))
  have a5 := a4.trans w5
  step with Bool.encodes.encode x.y_parity e6 b6 h6 (r6.mono (by omega))
    as ⟨ b7, w6 ⟩
  have r7 : Room b7 (e7.length + e8.length) :=
    w6.room (r6.mono (by omega))
  have a6 := a5.trans w6
  step with (ArrayU8N.encodes 32#usize).encode x.r e7 b7 h7 (r7.mono (by omega))
    as ⟨ b8, w7 ⟩
  have r8 : Room b8 (e8.length) :=
    w7.room (r7.mono (by omega))
  have a7 := a6.trans w7
  step with (ArrayU8N.encodes 32#usize).encode x.s e8 b8 h8 (r8.mono (by omega))
    as ⟨ b9, w8 ⟩
  have a8 := a7.trans w8
  have hw : [] ++ e1 ++ e2 ++ e3 ++ e4 ++ e5 ++ e6 ++ e7 ++ e8 = p := by
    rw [← hP]; simp only [List.append_assoc, List.append_nil, List.nil_append]
  rw [hw] at a8
  exact end_list.spec b0 b1 b9 p hopen a8 (by omega)

/-- **The derived `RlpEncode` of `TxLike` writes the EthLib list of its fields.** -/
theorem TxLike.encodes : Encodes Spec.txLike verif_example.TxLike.Insts.LibrlpEncodeRlpEncode :=
  Encodes.of_provided TxLike.encoded_length.spec
    (fun _ _ _ _ => by simp [verif_example.TxLike.Insts.LibrlpEncodeRlpEncode.ENCODED_LEN])
    TxLike.encode.spec TxLike.encode_to_vec.spec TxLike.encode_to_slice.spec
    (fun _ => rfl) (fun _ _ => rfl)

/-- `TxLike` is read from exactly 8 items, each of which holds its field. -/
theorem txLike_reads :
    ReadsList (Spec.txLike) (Field Spec.u64 fun x1 => Field Spec.u64 fun x2 =>
      Field Spec.address fun x3 => Field Spec.u128 fun x4 => Field Spec.vecU8 fun x5 =>
        Field Spec.bool fun x6 => Field Spec.hash fun x7 => Field Spec.hash fun x8 =>
          End ({ nonce := x1, gas_limit := x2, «to» := x3, value := x4, data := x5,
                 y_parity := x6, r := x7, s := x8 } : verif_example.TxLike)) := by
  refine ⟨fun d v h => (by cases h), fun xs v => ?_⟩
  refine Iff.trans Item.fields_bind_eq_ok ?_
  constructor
  · rintro ⟨items, hxs, hlen, h⟩
    cases hxs
    simp only [field_bind_iff] at h
    obtain ⟨i1, r1, x1, rfl, hi1, i2, r2, x2, rfl, hi2, i3, r3, x3, rfl, hi3, i4, r4, x4, rfl, hi4,
      i5, r5, x5, rfl, hi5, i6, r6, x6, rfl, hi6, i7, r7, x7, rfl, hi7, i8, r8, x8, rfl, hi8, h⟩ :=
        h
    simp only [List.length_cons] at hlen
    obtain rfl := List.length_eq_zero_iff.mp (show r8.length = 0 by omega)
    cases h
    exact ⟨i1, _, x1, rfl, hi1, i2, _, x2, rfl, hi2, i3, _, x3, rfl, hi3, i4, _, x4, rfl, hi4, i5,
      _, x5, rfl, hi5, i6, _, x6, rfl, hi6, i7, _, x7, rfl, hi7, i8, _, x8, rfl, hi8, rfl, rfl⟩
  · rintro ⟨i1, _, x1, rfl, hi1, i2, _, x2, rfl, hi2, i3, _, x3, rfl, hi3, i4, _, x4, rfl, hi4, i5,
      _, x5, rfl, hi5, i6, _, x6, rfl, hi6, i7, _, x7, rfl, hi7, i8, _, x8, rfl, hi8, rfl, rfl⟩
    refine ⟨_, rfl, rfl, ?_⟩
    simp only [field_bind_iff]
    exact ⟨i1, _, x1, rfl, hi1, i2, _, x2, rfl, hi2, i3, _, x3, rfl, hi3, i4, _, x4, rfl, hi4, i5,
      _, x5, rfl, hi5, i6, _, x6, rfl, hi6, i7, _, x7, rfl, hi7, i8, _, x8, rfl, hi8, rfl⟩

/-- **The derived `RlpDecode` of `TxLike` reads the EthLib list of its fields**, exactly. -/
theorem TxLike.decodes : Decodes Spec.txLike verif_example.TxLike.Insts.LibrlpDecodeRlpDecode := by
  have hread := txLike_reads
  intro buf
  show verif_example.TxLike.Insts.LibrlpDecodeRlpDecode.decode buf ⦃ _ ⦄
  unfold verif_example.TxLike.Insts.LibrlpDecodeRlpDecode.decode
  step as ⟨ r, rest, hr ⟩
  cases r with
  | Err e => reduce_try; exact DecodePost.of_list_err hread hr
  | Ok p0 =>
  reduce_try
  have hp0 := hr.2
  step with U64.decodes p0 as ⟨ r1, p1, h1 ⟩
  cases r1 with
  | Err e => reduce_try; exact DecodePost.of_list hread hr (.field_err hp0 h1)
  | Ok x1 =>
  reduce_try
  have hp1 := Nat.le_trans h1.rest_le hp0
  step with U64.decodes p1 as ⟨ r2, p2, h2 ⟩
  cases r2 with
  | Err e => reduce_try; exact DecodePost.of_list hread hr (.field_ok h1 (.field_err hp1 h2))
  | Ok x2 =>
  reduce_try
  have hp2 := Nat.le_trans h2.rest_le hp1
  step with (ArrayU8N.decodes 20#usize) p2 as ⟨ r3, p3, h3 ⟩
  cases r3 with
  | Err e =>
    reduce_try
    exact DecodePost.of_list hread hr (.field_ok h1 (.field_ok h2 (.field_err hp2 h3)))
  | Ok x3 =>
  reduce_try
  have hp3 := Nat.le_trans h3.rest_le hp2
  step with U128.decodes p3 as ⟨ r4, p4, h4 ⟩
  cases r4 with
  | Err e =>
    reduce_try
    exact DecodePost.of_list hread hr (.field_ok h1 (.field_ok h2 (.field_ok h3
      (.field_err hp3 h4))))
  | Ok x4 =>
  reduce_try
  have hp4 := Nat.le_trans h4.rest_le hp3
  step with VecU8.decodes p4 as ⟨ r5, p5, h5 ⟩
  cases r5 with
  | Err e =>
    reduce_try
    exact DecodePost.of_list hread hr (.field_ok h1 (.field_ok h2 (.field_ok h3 (.field_ok h4
      (.field_err hp4 h5)))))
  | Ok x5 =>
  reduce_try
  have hp5 := Nat.le_trans h5.rest_le hp4
  step with Bool.decodes p5 as ⟨ r6, p6, h6 ⟩
  cases r6 with
  | Err e =>
    reduce_try
    exact DecodePost.of_list hread hr (.field_ok h1 (.field_ok h2 (.field_ok h3 (.field_ok h4
      (.field_ok h5 (.field_err hp5 h6))))))
  | Ok x6 =>
  reduce_try
  have hp6 := Nat.le_trans h6.rest_le hp5
  step with (ArrayU8N.decodes 32#usize) p6 as ⟨ r7, p7, h7 ⟩
  cases r7 with
  | Err e =>
    reduce_try
    exact DecodePost.of_list hread hr (.field_ok h1 (.field_ok h2 (.field_ok h3 (.field_ok h4
      (.field_ok h5 (.field_ok h6 (.field_err hp6 h7)))))))
  | Ok x7 =>
  reduce_try
  have hp7 := Nat.le_trans h7.rest_le hp6
  step with (ArrayU8N.decodes 32#usize) p7 as ⟨ r8, p8, h8 ⟩
  cases r8 with
  | Err e =>
    reduce_try
    exact DecodePost.of_list hread hr (.field_ok h1 (.field_ok h2 (.field_ok h3 (.field_ok h4
      (.field_ok h5 (.field_ok h6 (.field_ok h7 (.field_err hp7 h8))))))))
  | Ok x8 =>
  reduce_try
  step with check_list_consumed.spec p8 _ as ⟨ s, hs ⟩
  rcases hs with ⟨hs, rfl⟩ | ⟨hs, _, rfl, _⟩
  · reduce_try
    exact DecodePost.of_list hread hr (.field_ok h1 (.field_ok h2 (.field_ok h3 (.field_ok h4
      (.field_ok h5 (.field_ok h6 (.field_ok h7 (.field_ok h8 (.end_ok hs)))))))))
  · reduce_try
    exact DecodePost.of_list hread hr (.field_ok h1 (.field_ok h2 (.field_ok h3 (.field_ok h4
      (.field_ok h5 (.field_ok h6 (.field_ok h7 (.field_ok h8 (.end_err hs)))))))))

end Librlp.Proofs
