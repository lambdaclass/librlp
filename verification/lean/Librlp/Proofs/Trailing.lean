module
public import Librlp.Proofs.Structs
@[expose] public section

/-!
# Trailing optional fields

`OptionalTrailing` of `verif_example`, with the code that the derives generate for
`#[rlp(trailing)]`. An absent field is left out at the end of the list, and is `0x80` before a
present one. So there are four forms of the list, and the encoder is proved for each.

The decoder reads each optional field in one of three ways: nothing is left, or `0x80` with
something after it, or a value. `root_stage.spec` is what it does for the last field.
-/

open Aeneas Aeneas.Std Result
open EthLib.Serialization.Rlp
open librlp
open Librlp.StdModel (byte u8 byteArray)

set_option maxRecDepth 2048
set_option linter.unusedSimpArgs false

namespace Librlp.Proofs

/-- One byte was written into the rest of the slice. -/
theorem Written.push {out w : List Std.U8} {cur cur' : Slice Std.U8} {pos pos' : Std.Usize}
    {b : Std.U8} (h : Written out w cur pos) (hcur : cur' = cur.set pos b)
    (hpos : pos'.val = pos.val + 1) (hl : w.length + 1 ≤ out.length) :
    Written out (w ++ [b]) cur' pos' := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, by rw [hpos, h2, List.length_append, List.length_singleton], by
    rw [List.length_append, List.length_singleton]; omega⟩
  rw [hcur, Slice.set_val_eq, h1, h2, List.set_append_right _ _ (Nat.le_refl _), Nat.sub_self,
    set_zero_eq (by rw [List.length_drop]; omega), List.drop_drop, List.length_append,
    List.append_assoc]
  rfl

/-- Runs the tests on the optional fields, once it is known which ones are present. -/
macro "reduce_fields" : tactic =>
  `(tactic| try simp only [encode.RlpEncode.ENCODED_LEN.default, core.option.Option.is_none,
    core.option.Option.is_some, Option.isNone_none, Option.isSome_none, Option.isSome_some,
    Bool.false_eq_true, ↓reduceIte, bind_ok, bind_assoc_eq])

/-! ## Encoding -/

theorem OptionalTrailing.encoded_length.spec (x : verif_example.OptionalTrailing) (e : List Std.U8)
    (he : Enc (Spec.optionalTrailing.toItem x) e) (ho : e.length ≤ Usize.max) :
    verif_example.OptionalTrailing.Insts.LibrlpEncodeRlpEncode.encoded_length x
      ⦃ n => n.val = e.length ⦄ := by
  obtain ⟨number, base_fee, withdrawals_root⟩ := x
  cases base_fee with
  | none =>
    cases withdrawals_root with
    | none =>
      obtain ⟨p, hp, -, rfl⟩ := he.list_inv
      obtain ⟨e1, q1, h1, hq1, rfl⟩ := hp.cons_inv
      obtain rfl := encAll_nil_iff.mp hq1
      generalize hP : e1 ++ [] = p at *
      have hl : p.length = e1.length := by
        rw [← hP]; simp only [List.length_append, List.length_nil, List.length_singleton]; omega
      rw [list_length] at ho ⊢
      unfold verif_example.OptionalTrailing.Insts.LibrlpEncodeRlpEncode.encoded_length
      reduce_fields
      have hz : (0#usize).val = 0 := rfl
      have h1v : (1#usize).val = 1 := rfl
      step as ⟨ c0, hc0 ⟩
      step with U64.encodes.encoded_length number e1 h1 (by omega) as ⟨ i1, hi1 ⟩
      step as ⟨ l1, hl1 ⟩
      reduce_fields
      have hln : l1.val = p.length := by omega
      step with list_header_len.spec .list l1 as ⟨ i, hi ⟩
      rw [hln] at hi
      step as ⟨ r, hr ⟩
      omega
    | some root =>
      obtain ⟨p, hp, -, rfl⟩ := he.list_inv
      obtain ⟨e1, q1, h1, hq1, rfl⟩ := hp.cons_inv
      obtain ⟨e2, q2, h2, hq2, rfl⟩ := hq1.cons_inv
      obtain ⟨e3, q3, h3, hq3, rfl⟩ := hq2.cons_inv
      obtain rfl := encAll_nil_iff.mp hq3
      obtain rfl := h2.inj enc_empty
      generalize hP : e1 ++ ([128#u8] ++ (e3 ++ [])) = p at *
      have hl : p.length = e1.length + 1 + e3.length := by
        rw [← hP]; simp only [List.length_append, List.length_nil, List.length_singleton]; omega
      rw [list_length] at ho ⊢
      unfold verif_example.OptionalTrailing.Insts.LibrlpEncodeRlpEncode.encoded_length
      reduce_fields
      have hz : (0#usize).val = 0 := rfl
      have h1v : (1#usize).val = 1 := rfl
      step as ⟨ c0, hc0 ⟩
      step with U64.encodes.encoded_length number e1 h1 (by omega) as ⟨ i1, hi1 ⟩
      step as ⟨ l1, hl1 ⟩
      reduce_fields
      step as ⟨ l2, hl2 ⟩
      step with (ArrayU8N.encodes 32#usize).encoded_length root e3 h3 (by omega) as ⟨ i3, hi3 ⟩
      step as ⟨ l3, hl3 ⟩
      have hln : l3.val = p.length := by omega
      step with list_header_len.spec .list l3 as ⟨ i, hi ⟩
      rw [hln] at hi
      step as ⟨ r, hr ⟩
      omega
  | some fee =>
    cases withdrawals_root with
    | none =>
      obtain ⟨p, hp, -, rfl⟩ := he.list_inv
      obtain ⟨e1, q1, h1, hq1, rfl⟩ := hp.cons_inv
      obtain ⟨e2, q2, h2, hq2, rfl⟩ := hq1.cons_inv
      obtain rfl := encAll_nil_iff.mp hq2
      generalize hP : e1 ++ (e2 ++ []) = p at *
      have hl : p.length = e1.length + e2.length := by
        rw [← hP]; simp only [List.length_append, List.length_nil, List.length_singleton]; omega
      rw [list_length] at ho ⊢
      unfold verif_example.OptionalTrailing.Insts.LibrlpEncodeRlpEncode.encoded_length
      reduce_fields
      have hz : (0#usize).val = 0 := rfl
      have h1v : (1#usize).val = 1 := rfl
      step as ⟨ c0, hc0 ⟩
      step with U64.encodes.encoded_length number e1 h1 (by omega) as ⟨ i1, hi1 ⟩
      step as ⟨ l1, hl1 ⟩
      step with U64.encodes.encoded_length fee e2 h2 (by omega) as ⟨ i2, hi2 ⟩
      step as ⟨ l2, hl2 ⟩
      have hln : l2.val = p.length := by omega
      step with list_header_len.spec .list l2 as ⟨ i, hi ⟩
      rw [hln] at hi
      step as ⟨ r, hr ⟩
      omega
    | some root =>
      obtain ⟨p, hp, -, rfl⟩ := he.list_inv
      obtain ⟨e1, q1, h1, hq1, rfl⟩ := hp.cons_inv
      obtain ⟨e2, q2, h2, hq2, rfl⟩ := hq1.cons_inv
      obtain ⟨e3, q3, h3, hq3, rfl⟩ := hq2.cons_inv
      obtain rfl := encAll_nil_iff.mp hq3
      generalize hP : e1 ++ (e2 ++ (e3 ++ [])) = p at *
      have hl : p.length = e1.length + e2.length + e3.length := by
        rw [← hP]; simp only [List.length_append, List.length_nil, List.length_singleton]; omega
      rw [list_length] at ho ⊢
      unfold verif_example.OptionalTrailing.Insts.LibrlpEncodeRlpEncode.encoded_length
      reduce_fields
      have hz : (0#usize).val = 0 := rfl
      have h1v : (1#usize).val = 1 := rfl
      step as ⟨ c0, hc0 ⟩
      step with U64.encodes.encoded_length number e1 h1 (by omega) as ⟨ i1, hi1 ⟩
      step as ⟨ l1, hl1 ⟩
      step with U64.encodes.encoded_length fee e2 h2 (by omega) as ⟨ i2, hi2 ⟩
      step as ⟨ l2, hl2 ⟩
      step with (ArrayU8N.encodes 32#usize).encoded_length root e3 h3 (by omega) as ⟨ i3, hi3 ⟩
      step as ⟨ l3, hl3 ⟩
      have hln : l3.val = p.length := by omega
      step with list_header_len.spec .list l3 as ⟨ i, hi ⟩
      rw [hln] at hi
      step as ⟨ r, hr ⟩
      omega

theorem OptionalTrailing.encode_to_slice.spec (x : verif_example.OptionalTrailing) (e : List Std.U8)
    (out : Slice Std.U8) (he : Enc (Spec.optionalTrailing.toItem x) e)
    (ho : e.length ≤ out.val.length) :
    verif_example.OptionalTrailing.Insts.LibrlpEncodeRlpEncode.encode_to_slice x out ⦃ n out' =>
      n.val = e.length ∧ out'.val = e ++ out.val.drop e.length ⦄ := by
  have hmax := out.property
  obtain ⟨number, base_fee, withdrawals_root⟩ := x
  cases base_fee with
  | none =>
    cases withdrawals_root with
    | none =>
      obtain ⟨p, hp, -, rfl⟩ := he.list_inv
      obtain ⟨e1, q1, h1, hq1, rfl⟩ := hp.cons_inv
      obtain rfl := encAll_nil_iff.mp hq1
      generalize hP : e1 ++ [] = p at *
      have hl : p.length = e1.length := by
        rw [← hP]; simp only [List.length_append, List.length_nil, List.length_singleton]; omega
      rw [list_length] at ho
      unfold verif_example.OptionalTrailing.Insts.LibrlpEncodeRlpEncode.encode_to_slice
      reduce_fields
      have hz : (0#usize).val = 0 := rfl
      have h1v : (1#usize).val = 1 := rfl
      step as ⟨ c0, hc0 ⟩
      step with U64.encodes.encoded_length number e1 h1 (by omega) as ⟨ i1, hi1 ⟩
      step as ⟨ l1, hl1 ⟩
      reduce_fields
      have hln : l1.val = p.length := by omega
      step with encode_to.spec .list { list := true, payload_length := l1 } out rfl (by
        show (hdr .list l1.val).length ≤ out.val.length
        rw [hln]; omega) as ⟨ pos, cur, hpos, hcur ⟩
      simp only [hln] at hpos hcur
      have w0 : Written out.val (hdr .list p.length) cur pos := ⟨hcur, hpos, by omega⟩
      step as ⟨ fin, hfin ⟩
      have c1 := w0.length
      have m1 := w0.2.1
      step as ⟨ s1, back1, hs1, _, hback1 ⟩
      step with U64.encodes.encode_to_slice number e1 s1 h1
        (w0.room hs1 (by omega)) as ⟨ n1, t1, hn1, ht1 ⟩
      step as ⟨ pos1, hpos1 ⟩
      have w1 := w0.field hs1 hn1 ht1 (hback1 t1) hpos1
        (by omega)
      have hw : hdr .list p.length ++ e1 = hdr .list p.length ++ p := by
        rw [← hP]; simp only [List.append_assoc, List.append_nil]
      rw [hw] at w1
      obtain ⟨hw1, hw2, -⟩ := w1
      step with check_list_end.spec pos1 fin (UScalar.eq_of_val_eq (by
        rw [hw2, hfin, hpos, hln, list_length]))
      exact ⟨hw2, hw1⟩
    | some root =>
      obtain ⟨p, hp, -, rfl⟩ := he.list_inv
      obtain ⟨e1, q1, h1, hq1, rfl⟩ := hp.cons_inv
      obtain ⟨e2, q2, h2, hq2, rfl⟩ := hq1.cons_inv
      obtain ⟨e3, q3, h3, hq3, rfl⟩ := hq2.cons_inv
      obtain rfl := encAll_nil_iff.mp hq3
      obtain rfl := h2.inj enc_empty
      generalize hP : e1 ++ ([128#u8] ++ (e3 ++ [])) = p at *
      have hl : p.length = e1.length + 1 + e3.length := by
        rw [← hP]; simp only [List.length_append, List.length_nil, List.length_singleton]; omega
      rw [list_length] at ho
      unfold verif_example.OptionalTrailing.Insts.LibrlpEncodeRlpEncode.encode_to_slice
      reduce_fields
      have hz : (0#usize).val = 0 := rfl
      have h1v : (1#usize).val = 1 := rfl
      step as ⟨ c0, hc0 ⟩
      step with U64.encodes.encoded_length number e1 h1 (by omega) as ⟨ i1, hi1 ⟩
      step as ⟨ l1, hl1 ⟩
      reduce_fields
      step as ⟨ l2, hl2 ⟩
      step with (ArrayU8N.encodes 32#usize).encoded_length root e3 h3 (by omega) as ⟨ i3, hi3 ⟩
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
      step with U64.encodes.encode_to_slice number e1 s1 h1
        (w0.room hs1 (by omega)) as ⟨ n1, t1, hn1, ht1 ⟩
      step as ⟨ pos1, hpos1 ⟩
      have w1 := w0.field hs1 hn1 ht1 (hback1 t1) hpos1
        (by omega)
      have c2 := w1.length
      have m2 := w1.2.1
      simp only [List.length_append, List.length_singleton] at m2
      step as ⟨ cur2, hcur2 ⟩
      step as ⟨ pos2, hpos2 ⟩
      have w2 := w1.push hcur2 hpos2
        (by simp only [List.length_append, List.length_singleton]; omega)
      have c3 := w2.length
      have m3 := w2.2.1
      simp only [List.length_append, List.length_singleton] at m3
      step as ⟨ r3, hs3, _, hback3 ⟩
      obtain ⟨s3, back3⟩ := r3
      dsimp only at hs3 hback3
      step with (ArrayU8N.encodes 32#usize).encode_to_slice root e3 s3 h3
        (w2.room hs3 (by simp only [List.length_append, List.length_singleton]; omega)) as ⟨ u3,
          hn3, ht3 ⟩
      obtain ⟨n3, t3⟩ := u3
      dsimp only at hn3 ht3
      step as ⟨ pos3, hpos3 ⟩
      have w3 := w2.field hs3 hn3 ht3 (hback3 t3) hpos3
        (by simp only [List.length_append, List.length_singleton]; omega)
      have hw : hdr .list p.length ++ e1 ++ [128#u8] ++ e3 = hdr .list p.length ++ p := by
        rw [← hP]; simp only [List.append_assoc, List.append_nil]
      rw [hw] at w3
      obtain ⟨hw1, hw2, -⟩ := w3
      step with check_list_end.spec pos3 fin (UScalar.eq_of_val_eq (by
        rw [hw2, hfin, hpos, hln, list_length]))
      exact ⟨hw2, hw1⟩
  | some fee =>
    cases withdrawals_root with
    | none =>
      obtain ⟨p, hp, -, rfl⟩ := he.list_inv
      obtain ⟨e1, q1, h1, hq1, rfl⟩ := hp.cons_inv
      obtain ⟨e2, q2, h2, hq2, rfl⟩ := hq1.cons_inv
      obtain rfl := encAll_nil_iff.mp hq2
      generalize hP : e1 ++ (e2 ++ []) = p at *
      have hl : p.length = e1.length + e2.length := by
        rw [← hP]; simp only [List.length_append, List.length_nil, List.length_singleton]; omega
      rw [list_length] at ho
      unfold verif_example.OptionalTrailing.Insts.LibrlpEncodeRlpEncode.encode_to_slice
      reduce_fields
      have hz : (0#usize).val = 0 := rfl
      have h1v : (1#usize).val = 1 := rfl
      step as ⟨ c0, hc0 ⟩
      step with U64.encodes.encoded_length number e1 h1 (by omega) as ⟨ i1, hi1 ⟩
      step as ⟨ l1, hl1 ⟩
      step with U64.encodes.encoded_length fee e2 h2 (by omega) as ⟨ i2, hi2 ⟩
      step as ⟨ l2, hl2 ⟩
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
      step with U64.encodes.encode_to_slice number e1 s1 h1
        (w0.room hs1 (by omega)) as ⟨ n1, t1, hn1, ht1 ⟩
      step as ⟨ pos1, hpos1 ⟩
      have w1 := w0.field hs1 hn1 ht1 (hback1 t1) hpos1
        (by omega)
      have c2 := w1.length
      have m2 := w1.2.1
      simp only [List.length_append, List.length_singleton] at m2
      step as ⟨ r2, hs2, _, hback2 ⟩
      obtain ⟨s2, back2⟩ := r2
      dsimp only at hs2 hback2
      step with U64.encodes.encode_to_slice fee e2 s2 h2
        (w1.room hs2 (by simp only [List.length_append, List.length_singleton]; omega)) as ⟨ u2,
          hn2, ht2 ⟩
      obtain ⟨n2, t2⟩ := u2
      dsimp only at hn2 ht2
      step as ⟨ pos2, hpos2 ⟩
      have w2 := w1.field hs2 hn2 ht2 (hback2 t2) hpos2
        (by simp only [List.length_append, List.length_singleton]; omega)
      have hw : hdr .list p.length ++ e1 ++ e2 = hdr .list p.length ++ p := by
        rw [← hP]; simp only [List.append_assoc, List.append_nil]
      rw [hw] at w2
      obtain ⟨hw1, hw2, -⟩ := w2
      step with check_list_end.spec pos2 fin (UScalar.eq_of_val_eq (by
        rw [hw2, hfin, hpos, hln, list_length]))
      exact ⟨hw2, hw1⟩
    | some root =>
      obtain ⟨p, hp, -, rfl⟩ := he.list_inv
      obtain ⟨e1, q1, h1, hq1, rfl⟩ := hp.cons_inv
      obtain ⟨e2, q2, h2, hq2, rfl⟩ := hq1.cons_inv
      obtain ⟨e3, q3, h3, hq3, rfl⟩ := hq2.cons_inv
      obtain rfl := encAll_nil_iff.mp hq3
      generalize hP : e1 ++ (e2 ++ (e3 ++ [])) = p at *
      have hl : p.length = e1.length + e2.length + e3.length := by
        rw [← hP]; simp only [List.length_append, List.length_nil, List.length_singleton]; omega
      rw [list_length] at ho
      unfold verif_example.OptionalTrailing.Insts.LibrlpEncodeRlpEncode.encode_to_slice
      reduce_fields
      have hz : (0#usize).val = 0 := rfl
      have h1v : (1#usize).val = 1 := rfl
      step as ⟨ c0, hc0 ⟩
      step with U64.encodes.encoded_length number e1 h1 (by omega) as ⟨ i1, hi1 ⟩
      step as ⟨ l1, hl1 ⟩
      step with U64.encodes.encoded_length fee e2 h2 (by omega) as ⟨ i2, hi2 ⟩
      step as ⟨ l2, hl2 ⟩
      step with (ArrayU8N.encodes 32#usize).encoded_length root e3 h3 (by omega) as ⟨ i3, hi3 ⟩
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
      step with U64.encodes.encode_to_slice number e1 s1 h1
        (w0.room hs1 (by omega)) as ⟨ n1, t1, hn1, ht1 ⟩
      step as ⟨ pos1, hpos1 ⟩
      have w1 := w0.field hs1 hn1 ht1 (hback1 t1) hpos1
        (by omega)
      have c2 := w1.length
      have m2 := w1.2.1
      simp only [List.length_append, List.length_singleton] at m2
      step as ⟨ r2, hs2, _, hback2 ⟩
      obtain ⟨s2, back2⟩ := r2
      dsimp only at hs2 hback2
      step with U64.encodes.encode_to_slice fee e2 s2 h2
        (w1.room hs2 (by simp only [List.length_append, List.length_singleton]; omega)) as ⟨ u2,
          hn2, ht2 ⟩
      obtain ⟨n2, t2⟩ := u2
      dsimp only at hn2 ht2
      step as ⟨ pos2, hpos2 ⟩
      have w2 := w1.field hs2 hn2 ht2 (hback2 t2) hpos2
        (by simp only [List.length_append, List.length_singleton]; omega)
      have c3 := w2.length
      have m3 := w2.2.1
      simp only [List.length_append, List.length_singleton] at m3
      step as ⟨ r3, hs3, _, hback3 ⟩
      obtain ⟨s3, back3⟩ := r3
      dsimp only at hs3 hback3
      step with (ArrayU8N.encodes 32#usize).encode_to_slice root e3 s3 h3
        (w2.room hs3 (by simp only [List.length_append, List.length_singleton]; omega)) as ⟨ u3,
          hn3, ht3 ⟩
      obtain ⟨n3, t3⟩ := u3
      dsimp only at hn3 ht3
      step as ⟨ pos3, hpos3 ⟩
      have w3 := w2.field hs3 hn3 ht3 (hback3 t3) hpos3
        (by simp only [List.length_append, List.length_singleton]; omega)
      have hw : hdr .list p.length ++ e1 ++ e2 ++ e3 = hdr .list p.length ++ p := by
        rw [← hP]; simp only [List.append_assoc, List.append_nil]
      rw [hw] at w3
      obtain ⟨hw1, hw2, -⟩ := w3
      step with check_list_end.spec pos3 fin (UScalar.eq_of_val_eq (by
        rw [hw2, hfin, hpos, hln, list_length]))
      exact ⟨hw2, hw1⟩

theorem OptionalTrailing.encode_to_vec.spec (x : verif_example.OptionalTrailing) (e : List Std.U8)
    (out : alloc.vec.Vec Std.U8) (he : Enc (Spec.optionalTrailing.toItem x) e)
    (ho : out.val.length + e.length ≤ Usize.max) :
    verif_example.OptionalTrailing.Insts.LibrlpEncodeRlpEncode.encode_to_vec x out
      ⦃ out' => out'.val = out.val ++ e ⦄ := by
  have hslice := OptionalTrailing.encode_to_slice.spec x e
  obtain ⟨number, base_fee, withdrawals_root⟩ := x
  cases base_fee with
  | none =>
    cases withdrawals_root with
    | none =>
      obtain ⟨p, hp, -, rfl⟩ := he.list_inv
      obtain ⟨e1, q1, h1, hq1, rfl⟩ := hp.cons_inv
      obtain rfl := encAll_nil_iff.mp hq1
      generalize hP : e1 ++ [] = p at *
      have hl : p.length = e1.length := by
        rw [← hP]; simp only [List.length_append, List.length_nil, List.length_singleton]; omega
      have hel := list_length p
      rw [hel] at ho
      unfold verif_example.OptionalTrailing.Insts.LibrlpEncodeRlpEncode.encode_to_vec
      reduce_fields
      have hz : (0#usize).val = 0 := rfl
      have h1v : (1#usize).val = 1 := rfl
      step as ⟨ c0, hc0 ⟩
      step with U64.encodes.encoded_length number e1 h1 (by omega) as ⟨ i1, hi1 ⟩
      step as ⟨ l1, hl1 ⟩
      reduce_fields
      have hln : l1.val = p.length := by omega
      step with list_header_len.spec .list l1 as ⟨ i, hi ⟩
      rw [hln] at hi
      step as ⟨ len, hlen ⟩
      rw [OptionalTrailing.encode_short_list_pre]
      step with encode_short_list.spec verif_example.OptionalTrailing.Insts.LibrlpEncodeRlpEncode
        ⟨number, none, none⟩ (hdr .list p.length ++ p) len out (by omega) (by omega)
        (fun out => hslice out he) as ⟨ done, out1, hdone ⟩
      rcases hdone with ⟨-, rfl, h1⟩ | ⟨-, rfl, rfl⟩
      · simp only [↓reduceIte, WP.spec_ok]
        exact h1
      simp only [Bool.false_eq_true, ↓reduceIte]
      step with write_list_header.spec l1 out1 (by
        show out1.val.length + _ ≤ _
        rw [hln]; omega) as ⟨ v0, hv0 ⟩
      rw [hln] at hv0
      have n0 := congrArg List.length hv0
      rw [List.length_append] at n0
      have hv0l : (alloc.vec.Vec.len v0).val = v0.val.length := alloc.vec.Vec.len_val v0
      step as ⟨ fin, hfin ⟩
      step with U64.encodes.encode_to_vec number e1 v0 h1 (by omega)
        as ⟨ v1, hv1 ⟩
      have n1 := congrArg List.length hv1
      rw [List.length_append] at n1
      have hvl : (alloc.vec.Vec.len v1).val = v1.val.length := alloc.vec.Vec.len_val v1
      step with check_list_end.spec (alloc.vec.Vec.len v1) fin (UScalar.eq_of_val_eq (by omega))
      rw [hv1, hv0, ← hP]
      simp only [List.append_assoc, List.append_nil]
    | some root =>
      obtain ⟨p, hp, -, rfl⟩ := he.list_inv
      obtain ⟨e1, q1, h1, hq1, rfl⟩ := hp.cons_inv
      obtain ⟨e2, q2, h2, hq2, rfl⟩ := hq1.cons_inv
      obtain ⟨e3, q3, h3, hq3, rfl⟩ := hq2.cons_inv
      obtain rfl := encAll_nil_iff.mp hq3
      obtain rfl := h2.inj enc_empty
      generalize hP : e1 ++ ([128#u8] ++ (e3 ++ [])) = p at *
      have hl : p.length = e1.length + 1 + e3.length := by
        rw [← hP]; simp only [List.length_append, List.length_nil, List.length_singleton]; omega
      have hel := list_length p
      rw [hel] at ho
      unfold verif_example.OptionalTrailing.Insts.LibrlpEncodeRlpEncode.encode_to_vec
      reduce_fields
      have hz : (0#usize).val = 0 := rfl
      have h1v : (1#usize).val = 1 := rfl
      step as ⟨ c0, hc0 ⟩
      step with U64.encodes.encoded_length number e1 h1 (by omega) as ⟨ i1, hi1 ⟩
      step as ⟨ l1, hl1 ⟩
      reduce_fields
      step as ⟨ l2, hl2 ⟩
      step with (ArrayU8N.encodes 32#usize).encoded_length root e3 h3 (by omega) as ⟨ i3, hi3 ⟩
      step as ⟨ l3, hl3 ⟩
      have hln : l3.val = p.length := by omega
      step with list_header_len.spec .list l3 as ⟨ i, hi ⟩
      rw [hln] at hi
      step as ⟨ len, hlen ⟩
      rw [OptionalTrailing.encode_short_list_pre]
      step with encode_short_list.spec verif_example.OptionalTrailing.Insts.LibrlpEncodeRlpEncode
        ⟨number, none, some root⟩ (hdr .list p.length ++ p) len out (by omega) (by omega)
        (fun out => hslice out he) as ⟨ done, out1, hdone ⟩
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
      step with U64.encodes.encode_to_vec number e1 v0 h1 (by omega)
        as ⟨ v1, hv1 ⟩
      have n1 := congrArg List.length hv1
      rw [List.length_append] at n1
      step as ⟨ v2, hv2 ⟩
      have n2 := congrArg List.length hv2
      rw [List.length_append, List.length_singleton] at n2
      step with (ArrayU8N.encodes 32#usize).encode_to_vec root e3 v2 h3 (by omega)
        as ⟨ v3, hv3 ⟩
      have n3 := congrArg List.length hv3
      rw [List.length_append] at n3
      have hvl : (alloc.vec.Vec.len v3).val = v3.val.length := alloc.vec.Vec.len_val v3
      step with check_list_end.spec (alloc.vec.Vec.len v3) fin (UScalar.eq_of_val_eq (by omega))
      rw [hv3, hv2, hv1, hv0, ← hP]
      simp only [List.append_assoc, List.append_nil]
  | some fee =>
    cases withdrawals_root with
    | none =>
      obtain ⟨p, hp, -, rfl⟩ := he.list_inv
      obtain ⟨e1, q1, h1, hq1, rfl⟩ := hp.cons_inv
      obtain ⟨e2, q2, h2, hq2, rfl⟩ := hq1.cons_inv
      obtain rfl := encAll_nil_iff.mp hq2
      generalize hP : e1 ++ (e2 ++ []) = p at *
      have hl : p.length = e1.length + e2.length := by
        rw [← hP]; simp only [List.length_append, List.length_nil, List.length_singleton]; omega
      have hel := list_length p
      rw [hel] at ho
      unfold verif_example.OptionalTrailing.Insts.LibrlpEncodeRlpEncode.encode_to_vec
      reduce_fields
      have hz : (0#usize).val = 0 := rfl
      have h1v : (1#usize).val = 1 := rfl
      step as ⟨ c0, hc0 ⟩
      step with U64.encodes.encoded_length number e1 h1 (by omega) as ⟨ i1, hi1 ⟩
      step as ⟨ l1, hl1 ⟩
      step with U64.encodes.encoded_length fee e2 h2 (by omega) as ⟨ i2, hi2 ⟩
      step as ⟨ l2, hl2 ⟩
      have hln : l2.val = p.length := by omega
      step with list_header_len.spec .list l2 as ⟨ i, hi ⟩
      rw [hln] at hi
      step as ⟨ len, hlen ⟩
      rw [OptionalTrailing.encode_short_list_pre]
      step with encode_short_list.spec verif_example.OptionalTrailing.Insts.LibrlpEncodeRlpEncode
        ⟨number, some fee, none⟩ (hdr .list p.length ++ p) len out (by omega) (by omega)
        (fun out => hslice out he) as ⟨ done, out1, hdone ⟩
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
      step with U64.encodes.encode_to_vec number e1 v0 h1 (by omega)
        as ⟨ v1, hv1 ⟩
      have n1 := congrArg List.length hv1
      rw [List.length_append] at n1
      step with U64.encodes.encode_to_vec fee e2 v1 h2 (by omega)
        as ⟨ v2, hv2 ⟩
      have n2 := congrArg List.length hv2
      rw [List.length_append] at n2
      have hvl : (alloc.vec.Vec.len v2).val = v2.val.length := alloc.vec.Vec.len_val v2
      step with check_list_end.spec (alloc.vec.Vec.len v2) fin (UScalar.eq_of_val_eq (by omega))
      rw [hv2, hv1, hv0, ← hP]
      simp only [List.append_assoc, List.append_nil]
    | some root =>
      obtain ⟨p, hp, -, rfl⟩ := he.list_inv
      obtain ⟨e1, q1, h1, hq1, rfl⟩ := hp.cons_inv
      obtain ⟨e2, q2, h2, hq2, rfl⟩ := hq1.cons_inv
      obtain ⟨e3, q3, h3, hq3, rfl⟩ := hq2.cons_inv
      obtain rfl := encAll_nil_iff.mp hq3
      generalize hP : e1 ++ (e2 ++ (e3 ++ [])) = p at *
      have hl : p.length = e1.length + e2.length + e3.length := by
        rw [← hP]; simp only [List.length_append, List.length_nil, List.length_singleton]; omega
      have hel := list_length p
      rw [hel] at ho
      unfold verif_example.OptionalTrailing.Insts.LibrlpEncodeRlpEncode.encode_to_vec
      reduce_fields
      have hz : (0#usize).val = 0 := rfl
      have h1v : (1#usize).val = 1 := rfl
      step as ⟨ c0, hc0 ⟩
      step with U64.encodes.encoded_length number e1 h1 (by omega) as ⟨ i1, hi1 ⟩
      step as ⟨ l1, hl1 ⟩
      step with U64.encodes.encoded_length fee e2 h2 (by omega) as ⟨ i2, hi2 ⟩
      step as ⟨ l2, hl2 ⟩
      step with (ArrayU8N.encodes 32#usize).encoded_length root e3 h3 (by omega) as ⟨ i3, hi3 ⟩
      step as ⟨ l3, hl3 ⟩
      have hln : l3.val = p.length := by omega
      step with list_header_len.spec .list l3 as ⟨ i, hi ⟩
      rw [hln] at hi
      step as ⟨ len, hlen ⟩
      rw [OptionalTrailing.encode_short_list_pre]
      step with encode_short_list.spec verif_example.OptionalTrailing.Insts.LibrlpEncodeRlpEncode
        ⟨number, some fee, some root⟩ (hdr .list p.length ++ p) len out (by omega) (by omega)
        (fun out => hslice out he) as ⟨ done, out1, hdone ⟩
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
      step with U64.encodes.encode_to_vec number e1 v0 h1 (by omega)
        as ⟨ v1, hv1 ⟩
      have n1 := congrArg List.length hv1
      rw [List.length_append] at n1
      step with U64.encodes.encode_to_vec fee e2 v1 h2 (by omega)
        as ⟨ v2, hv2 ⟩
      have n2 := congrArg List.length hv2
      rw [List.length_append] at n2
      step with (ArrayU8N.encodes 32#usize).encode_to_vec root e3 v2 h3 (by omega)
        as ⟨ v3, hv3 ⟩
      have n3 := congrArg List.length hv3
      rw [List.length_append] at n3
      have hvl : (alloc.vec.Vec.len v3).val = v3.val.length := alloc.vec.Vec.len_val v3
      step with check_list_end.spec (alloc.vec.Vec.len v3) fin (UScalar.eq_of_val_eq (by omega))
      rw [hv3, hv2, hv1, hv0, ← hP]
      simp only [List.append_assoc, List.append_nil]

theorem OptionalTrailing.encode.spec (x : verif_example.OptionalTrailing) (e : List Std.U8)
    (b0 : buf.RlpBuf)
    (he : Enc (Spec.optionalTrailing.toItem x) e) (hr : Room b0 e.length) :
    verif_example.OptionalTrailing.Insts.LibrlpEncodeRlpEncode.encode x b0
      ⦃ b' => Appends b0 b' e ⦄ := by
  obtain ⟨number, base_fee, withdrawals_root⟩ := x
  cases base_fee with
  | none =>
    cases withdrawals_root with
    | none =>
      obtain ⟨p, hp, -, rfl⟩ := he.list_inv
      obtain ⟨e1, q1, h1, hq1, rfl⟩ := hp.cons_inv
      obtain rfl := encAll_nil_iff.mp hq1
      generalize hP : e1 ++ [] = p at *
      have hl : p.length = e1.length := by
        rw [← hP]; simp only [List.length_append, List.length_nil, List.length_singleton]; omega
      have hh := hdr_length_pos .list p.length
      rw [list_length] at hr
      have hmax : b0.data.val.length + b0.lists.val.length +
        ((hdr .list p.length).length + p.length) ≤ Usize.max := hr
      unfold verif_example.OptionalTrailing.Insts.LibrlpEncodeRlpEncode.encode
      reduce_fields
      step with begin_list.spec b0 (hr.mono (by omega)) as ⟨ b1, hopen, hroom ⟩
      have r1 : Room b1 p.length := hroom _ (hr.mono (by omega))
      have a0 := Appends.refl b1
      step with U64.encodes.encode number e1 b1 h1 (r1.mono (by omega))
        as ⟨ b2, w1 ⟩
      have a1 := a0.trans w1
      have hw : [] ++ e1 = p := by
        rw [← hP]; simp only [List.append_assoc, List.append_nil, List.nil_append]
      rw [hw] at a1
      exact end_list.spec b0 b1 b2 p hopen a1 (by omega)
    | some root =>
      obtain ⟨p, hp, -, rfl⟩ := he.list_inv
      obtain ⟨e1, q1, h1, hq1, rfl⟩ := hp.cons_inv
      obtain ⟨e2, q2, h2, hq2, rfl⟩ := hq1.cons_inv
      obtain ⟨e3, q3, h3, hq3, rfl⟩ := hq2.cons_inv
      obtain rfl := encAll_nil_iff.mp hq3
      obtain rfl := h2.inj enc_empty
      generalize hP : e1 ++ ([128#u8] ++ (e3 ++ [])) = p at *
      have hl : p.length = e1.length + 1 + e3.length := by
        rw [← hP]; simp only [List.length_append, List.length_nil, List.length_singleton]; omega
      have hh := hdr_length_pos .list p.length
      rw [list_length] at hr
      have hmax : b0.data.val.length + b0.lists.val.length +
        ((hdr .list p.length).length + p.length) ≤ Usize.max := hr
      unfold verif_example.OptionalTrailing.Insts.LibrlpEncodeRlpEncode.encode
      reduce_fields
      step with begin_list.spec b0 (hr.mono (by omega)) as ⟨ b1, hopen, hroom ⟩
      have r1 : Room b1 p.length := hroom _ (hr.mono (by omega))
      have a0 := Appends.refl b1
      step with U64.encodes.encode number e1 b1 h1 (r1.mono (by omega))
        as ⟨ b2, w1 ⟩
      have r2 : Room b2 (1 + e3.length) :=
        w1.room (r1.mono (by omega))
      have a1 := a0.trans w1
      step with put_u8.spec b2 128#u8 (r2.mono (by omega)) as ⟨ b3, w2 ⟩
      have r3 : Room b3 (e3.length) :=
        w2.room (r2.mono (by simp only [List.length_singleton]; omega))
      have a2 := a1.trans w2
      step with (ArrayU8N.encodes 32#usize).encode root e3 b3 h3 (r3.mono (by omega))
        as ⟨ b4, w3 ⟩
      have a3 := a2.trans w3
      have hw : [] ++ e1 ++ [128#u8] ++ e3 = p := by
        rw [← hP]; simp only [List.append_assoc, List.append_nil, List.nil_append]
      rw [hw] at a3
      exact end_list.spec b0 b1 b4 p hopen a3 (by omega)
  | some fee =>
    cases withdrawals_root with
    | none =>
      obtain ⟨p, hp, -, rfl⟩ := he.list_inv
      obtain ⟨e1, q1, h1, hq1, rfl⟩ := hp.cons_inv
      obtain ⟨e2, q2, h2, hq2, rfl⟩ := hq1.cons_inv
      obtain rfl := encAll_nil_iff.mp hq2
      generalize hP : e1 ++ (e2 ++ []) = p at *
      have hl : p.length = e1.length + e2.length := by
        rw [← hP]; simp only [List.length_append, List.length_nil, List.length_singleton]; omega
      have hh := hdr_length_pos .list p.length
      rw [list_length] at hr
      have hmax : b0.data.val.length + b0.lists.val.length +
        ((hdr .list p.length).length + p.length) ≤ Usize.max := hr
      unfold verif_example.OptionalTrailing.Insts.LibrlpEncodeRlpEncode.encode
      reduce_fields
      step with begin_list.spec b0 (hr.mono (by omega)) as ⟨ b1, hopen, hroom ⟩
      have r1 : Room b1 p.length := hroom _ (hr.mono (by omega))
      have a0 := Appends.refl b1
      step with U64.encodes.encode number e1 b1 h1 (r1.mono (by omega))
        as ⟨ b2, w1 ⟩
      have r2 : Room b2 (e2.length) :=
        w1.room (r1.mono (by omega))
      have a1 := a0.trans w1
      step with U64.encodes.encode fee e2 b2 h2 (r2.mono (by omega))
        as ⟨ b3, w2 ⟩
      have a2 := a1.trans w2
      have hw : [] ++ e1 ++ e2 = p := by
        rw [← hP]; simp only [List.append_assoc, List.append_nil, List.nil_append]
      rw [hw] at a2
      exact end_list.spec b0 b1 b3 p hopen a2 (by omega)
    | some root =>
      obtain ⟨p, hp, -, rfl⟩ := he.list_inv
      obtain ⟨e1, q1, h1, hq1, rfl⟩ := hp.cons_inv
      obtain ⟨e2, q2, h2, hq2, rfl⟩ := hq1.cons_inv
      obtain ⟨e3, q3, h3, hq3, rfl⟩ := hq2.cons_inv
      obtain rfl := encAll_nil_iff.mp hq3
      generalize hP : e1 ++ (e2 ++ (e3 ++ [])) = p at *
      have hl : p.length = e1.length + e2.length + e3.length := by
        rw [← hP]; simp only [List.length_append, List.length_nil, List.length_singleton]; omega
      have hh := hdr_length_pos .list p.length
      rw [list_length] at hr
      have hmax : b0.data.val.length + b0.lists.val.length +
        ((hdr .list p.length).length + p.length) ≤ Usize.max := hr
      unfold verif_example.OptionalTrailing.Insts.LibrlpEncodeRlpEncode.encode
      reduce_fields
      step with begin_list.spec b0 (hr.mono (by omega)) as ⟨ b1, hopen, hroom ⟩
      have r1 : Room b1 p.length := hroom _ (hr.mono (by omega))
      have a0 := Appends.refl b1
      step with U64.encodes.encode number e1 b1 h1 (r1.mono (by omega))
        as ⟨ b2, w1 ⟩
      have r2 : Room b2 (e2.length + e3.length) :=
        w1.room (r1.mono (by omega))
      have a1 := a0.trans w1
      step with U64.encodes.encode fee e2 b2 h2 (r2.mono (by omega))
        as ⟨ b3, w2 ⟩
      have r3 : Room b3 (e3.length) :=
        w2.room (r2.mono (by omega))
      have a2 := a1.trans w2
      step with (ArrayU8N.encodes 32#usize).encode root e3 b3 h3 (r3.mono (by omega))
        as ⟨ b4, w3 ⟩
      have a3 := a2.trans w3
      have hw : [] ++ e1 ++ e2 ++ e3 = p := by
        rw [← hP]; simp only [List.append_assoc, List.append_nil, List.nil_append]
      rw [hw] at a3
      exact end_list.spec b0 b1 b4 p hopen a3 (by omega)

/-- **The derived `RlpEncode` of a trailing struct** writes the EthLib list of its fields, without
the absent ones at the end. -/
theorem OptionalTrailing.encodes : Encodes Spec.optionalTrailing
    verif_example.OptionalTrailing.Insts.LibrlpEncodeRlpEncode :=
  Encodes.of_provided OptionalTrailing.encoded_length.spec
    (fun _ _ _ _ => by simp
      [verif_example.OptionalTrailing.Insts.LibrlpEncodeRlpEncode.ENCODED_LEN])
    OptionalTrailing.encode.spec OptionalTrailing.encode_to_vec.spec
    OptionalTrailing.encode_to_slice.spec (fun _ => rfl) (fun _ _ => rfl)

/-! ## Decoding -/

/-- The items after `number` and `base_fee` hold the value `mk root`. -/
def RootItems (mk : Option (Std.Array Std.U8 32#usize) → verif_example.OptionalTrailing)
    (xs : List Item) (v : verif_example.OptionalTrailing) : Prop :=
  match xs with
  | [] => v = mk none
  | [root] => ∃ r, Spec.hash.ofItem root = .ok r ∧ v = mk (some r)
  | _ => False

/-- The items after `number` hold the value. -/
def FeeItems (n : Std.U64) (xs : List Item) (v : verif_example.OptionalTrailing) : Prop :=
  match xs with
  | [] => v = ⟨n, none, none⟩
  | [fee] => ∃ f, Spec.u64.ofItem fee = .ok f ∧ v = ⟨n, some f, none⟩
  | [fee, root] => ∃ f r, (Spec.option Spec.u64).ofItem fee = .ok f ∧
      Spec.hash.ofItem root = .ok r ∧ v = ⟨n, f, some r⟩
  | _ => False

theorem optionalTrailing_reads : ReadsList Spec.optionalTrailing (Field Spec.u64 FeeItems) := by
  refine ⟨fun d v h => (by cases h), fun xs v => ?_⟩
  have err : ∀ {A : Type} {c : Codec A} {i : Item} {f : A → Except RlpError
    verif_example.OptionalTrailing}
      {y}, (c.ofItem i >>= f) = .ok y ↔ ∃ x, c.ofItem i = .ok x ∧ f x = .ok y := by
    intro A c i f y
    cases h : c.ofItem i with
    | error e =>
      constructor
      · intro h; cases h
      · rintro ⟨x, h, -⟩; cases h
    | ok x =>
      constructor
      · intro h; exact ⟨x, rfl, h⟩
      · rintro ⟨x', h, h'⟩; cases h; exact h'
  match xs with
  | [] => exact ⟨fun h => (by cases h), fun ⟨_, _, _, h, _⟩ => (by cases h)⟩
  | [n] =>
    refine Iff.trans err ?_
    constructor
    · rintro ⟨a, ha, h⟩; cases h; exact ⟨n, [], a, rfl, ha, rfl⟩
    · rintro ⟨_, _, a, h, ha, hv⟩; cases h; exact ⟨a, ha, congrArg Except.ok hv.symm⟩
  | [n, fee] =>
    refine Iff.trans err ?_
    constructor
    · rintro ⟨a, ha, h⟩
      obtain ⟨b, hb, h⟩ := err.mp h
      cases h
      exact ⟨n, [fee], a, rfl, ha, b, hb, rfl⟩
    · rintro ⟨_, _, a, h, ha, hv⟩
      cases h
      obtain ⟨b, hb, rfl⟩ := hv
      exact ⟨a, ha, err.mpr ⟨b, hb, rfl⟩⟩
  | [n, fee, root] =>
    refine Iff.trans err ?_
    constructor
    · rintro ⟨a, ha, h⟩
      obtain ⟨b, hb, h⟩ := err.mp h
      obtain ⟨c, hc, h⟩ := err.mp h
      cases h
      exact ⟨n, [fee, root], a, rfl, ha, b, c, hb, hc, rfl⟩
    · rintro ⟨_, _, a, h, ha, hv⟩
      cases h
      obtain ⟨b, c, hb, hc, rfl⟩ := hv
      exact ⟨a, ha, err.mpr ⟨b, hb, err.mpr ⟨c, hc, rfl⟩⟩⟩
  | _ :: _ :: _ :: _ :: _ =>
    exact ⟨fun h => (by cases h), fun ⟨_, _, _, h, _, hv⟩ => (by cases h; exact hv.elim)⟩

/-- An item at the front of bytes that start with `0x80` is the empty byte string. -/
theorem empty_of_head {x : Item} {e t l : List Std.U8} (hx : Enc x e) (h : 128#u8 :: l = e ++ t) :
    x = .bytes .empty ∧ t = l := by
  obtain ⟨h1, -, h2⟩ := enc_empty.prefix hx (r := l) (s := t) h
  exact ⟨h1.symm, h2.symm⟩

theorem hash_empty (r : Std.Array Std.U8 32#usize) :
    Spec.hash.ofItem (.bytes .empty) ≠ .ok r := by
  intro h
  have h1 : Item.bytes (byteArray r.val) = .bytes (byteArray []) := (hash_lawful _ r).mp h
  have h2 := byteArray_inj (Item.bytes.inj h1)
  have h3 : r.val.length = 32 := r.property
  rw [h2] at h3
  cases h3

/-- The code that reads `withdrawals_root` and the end of the list. `rest` is what is left of the
whole input. -/
theorem root_stage.spec
    (mk : Option (Std.Array Std.U8 32#usize) → verif_example.OptionalTrailing)
    (p : Slice Std.U8) (len : Std.Usize) (rest : Slice Std.U8) (hp : p.val.length ≤ maxPayload) :
    (do
      let b ← core.slice.Slice.is_empty p
      if b
      then
        let r ← decode.check_list_consumed p len
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue _ => ok (core.result.Result.Ok (mk none), rest)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            verif_example.OptionalTrailing (core.convert.FromSame error.RlpError) residual
          ok (r1, rest)
      else
        if p.len > 1#usize
        then
          let i ← Slice.index_usize p 0#usize
          if i = 128#u8
          then
            let p1 ← core.slice.index.SliceIndexRangeFromUsizeSlice.index { start := 1#usize } p
            let r ← decode.check_list_consumed p1 len
            let cf ← core.result.Result.Insts.CoreOpsTry.branch r
            match cf with
            | core.ops.control_flow.ControlFlow.Continue _ =>
              ok (core.result.Result.Ok (mk none), rest)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                verif_example.OptionalTrailing (core.convert.FromSame error.RlpError) residual
              ok (r1, rest)
          else
            let (r, p1) ← ArrayU8N.Insts.LibrlpDecodeRlpDecode.decode 32#usize p
            let cf ← core.result.Result.Insts.CoreOpsTry.branch r
            match cf with
            | core.ops.control_flow.ControlFlow.Continue val =>
              let r1 ← decode.check_list_consumed p1 len
              let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
              match cf1 with
              | core.ops.control_flow.ControlFlow.Continue _ =>
                ok (core.result.Result.Ok (mk (some val)), rest)
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r2 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                  verif_example.OptionalTrailing (core.convert.FromSame error.RlpError) residual
                ok (r2, rest)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                verif_example.OptionalTrailing (core.convert.FromSame error.RlpError) residual
              ok (r1, rest)
        else
          let (r, p1) ← ArrayU8N.Insts.LibrlpDecodeRlpDecode.decode 32#usize p
          let cf ← core.result.Result.Insts.CoreOpsTry.branch r
          match cf with
          | core.ops.control_flow.ControlFlow.Continue val =>
            let r1 ← decode.check_list_consumed p1 len
            let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
            match cf1 with
            | core.ops.control_flow.ControlFlow.Continue _ =>
              ok (core.result.Result.Ok (mk (some val)), rest)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r2 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                verif_example.OptionalTrailing (core.convert.FromSame error.RlpError) residual
              ok (r2, rest)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              verif_example.OptionalTrailing (core.convert.FromSame error.RlpError) residual
            ok (r1, rest)
      : Result (core.result.Result verif_example.OptionalTrailing error.RlpError × Slice Std.U8))
    ⦃ r rest' => ListPost (RootItems mk) p.val r ∧ rest' = rest ⦄ := by
  -- The branch that reads a hash.
  have hhash : p.val ≠ [] →
      (do
        let (r, p1) ← ArrayU8N.Insts.LibrlpDecodeRlpDecode.decode 32#usize p
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val =>
          let r1 ← decode.check_list_consumed p1 len
          let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
          match cf1 with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            ok (core.result.Result.Ok (mk (some val)), rest)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r2 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              verif_example.OptionalTrailing (core.convert.FromSame error.RlpError) residual
            ok (r2, rest)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            verif_example.OptionalTrailing (core.convert.FromSame error.RlpError) residual
          ok (r1, rest)
        : Result (core.result.Result verif_example.OptionalTrailing error.RlpError × Slice Std.U8))
      ⦃ r rest' => ListPost (RootItems mk) p.val r ∧ rest' = rest ⦄ := by
    intro h0
    -- One item more than the root, or none, is wrong.
    have hone : ∀ {xs v}, EncAll xs p.val → RootItems mk xs v →
        ∃ root r, xs = [root] ∧ Enc root p.val ∧ Spec.hash.ofItem root = .ok r := by
      intro xs v hxs hv
      match xs, hv with
      | [], _ => exact absurd (encAll_nil_iff.mp hxs) h0
      | [root], ⟨r, hr, _⟩ =>
        obtain ⟨l, m, hl, hm, hpe⟩ := hxs.cons_inv
        rw [encAll_nil_iff.mp hm, List.append_nil] at hpe
        exact ⟨root, r, rfl, hpe ▸ hl, hr⟩
    step with ArrayU8N.decodes 32#usize p as ⟨ r, p1, hr ⟩
    cases r with
    | Err e =>
      reduce_try
      refine ⟨fun xs v hxs hv => ?_, trivial⟩
      obtain ⟨root, r, -, hroot, hof⟩ := hone hxs hv
      have := hroot.payloadSize_le
      exact hr root _ [] r hroot (by simp) (by omega) hof
    | Ok val =>
      reduce_try
      obtain ⟨x, e, hx, hl, -, hv⟩ := hr
      step with check_list_consumed.spec p1 len as ⟨ s, hs ⟩
      rcases hs with ⟨hs, rfl⟩ | ⟨hs, _, rfl, _⟩
      · reduce_try
        rw [hs] at hl
        exact ⟨⟨[x], hl ▸ encAll_cons hx encAll_nil, val, hv, rfl⟩, trivial⟩
      · reduce_try
        refine ⟨fun xs v hxs hv => ?_, trivial⟩
        obtain ⟨root, r, -, hroot, -⟩ := hone hxs hv
        obtain ⟨-, -, h1⟩ := hx.prefix hroot (r := p1.val) (s := []) (by rw [← hl]; simp)
        exact hs h1
  have hpl : p.len.val = p.val.length := Slice.len_val p
  step as ⟨ b, hb ⟩
  by_cases h0 : p.val = []
  · have : b = true := by rw [hb]; simp [Slice.length, h0]
    simp only [this, ↓reduceIte]
    step with check_list_consumed.spec p len as ⟨ s, hs ⟩
    rcases hs with ⟨_, rfl⟩ | ⟨hs, _, rfl, _⟩
    · reduce_try
      exact ⟨⟨[], h0 ▸ encAll_nil, rfl⟩, trivial⟩
    · exact absurd h0 hs
  · have : ¬ b = true := by rw [hb]; simpa [Slice.length] using h0
    simp only [this, Bool.false_eq_true, ↓reduceIte]
    by_cases h1 : p.len > 1#usize
    · simp only [h1, ↓reduceIte]
      obtain ⟨c, tl, hc⟩ := List.exists_cons_of_ne_nil h0
      step as ⟨ i, hi ⟩
      have hic : i = c := by simp [hi, hc]
      subst hic
      by_cases h80 : i = 128#u8
      · -- An empty item is not a hash, and something comes after it.
        simp only [h80, ↓reduceIte]
        step as ⟨ p1, hp1, _ ⟩
        have hp1' : p1.val = tl := by rw [hp1, hc]; rfl
        have htl : tl ≠ [] := by
          rintro rfl
          have h2 : p.len.val = 1 := by rw [hpl, hc]; rfl
          have h3 : (1#usize).val < p.len.val := (UScalar.lt_equiv _ _).mp h1
          have h4 : (1#usize).val = 1 := rfl
          omega
        step with check_list_consumed.spec p1 len as ⟨ s, hs ⟩
        rcases hs with ⟨hs, _⟩ | ⟨_, _, rfl, _⟩
        · exact absurd (hp1' ▸ hs) htl
        · reduce_try
          refine ⟨fun xs v hxs hv => ?_, trivial⟩
          match xs, hv with
          | [], _ => exact h0 (encAll_nil_iff.mp hxs)
          | [root], ⟨r, hr, _⟩ =>
            obtain ⟨l, m, hl, hm, hpe⟩ := hxs.cons_inv
            rw [hc, h80] at hpe
            obtain ⟨rfl, -⟩ := empty_of_head hl hpe
            exact hash_empty r hr
      · rw [ite_eq_right h80]
        exact hhash h0
    · rw [ite_eq_right h1]
      exact hhash h0

/-- **The derived `RlpDecode` of a trailing struct** reads an EthLib list of one, two or three
items, and gives the value of `Spec.optionalTrailing`. -/
theorem OptionalTrailing.decodes : Decodes Spec.optionalTrailing
    verif_example.OptionalTrailing.Insts.LibrlpDecodeRlpDecode := by
  have hread := optionalTrailing_reads
  intro buf
  show verif_example.OptionalTrailing.Insts.LibrlpDecodeRlpDecode.decode buf ⦃ _ ⦄
  unfold verif_example.OptionalTrailing.Insts.LibrlpDecodeRlpDecode.decode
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
  -- What is left to prove: the items after the number.
  have hfin : ∀ {m : Result (core.result.Result verif_example.OptionalTrailing error.RlpError ×
      Slice Std.U8)}, m ⦃ r rest' => ListPost (FeeItems x1) p1.val r ∧ rest' = rest ⦄ →
      m ⦃ r rest' => DecodePost Spec.optionalTrailing buf.val r rest'.val ⦄ := by
    intro m hm
    refine WP.spec_mono hm ?_
    rintro ⟨r, rest'⟩ ⟨h, h'⟩
    rw [h']
    exact DecodePost.of_list hread hr (.field_ok h1 h)
  apply hfin
  have hpl : p1.len.val = p1.val.length := Slice.len_val p1
  have h1v : (1#usize).val = 1 := rfl
  -- The branch that reads `base_fee` as a value.
  have hfee : (p1.val.length ≤ 1 ∨ ∀ b ∈ p1.val.head?, b ≠ 128#u8) → p1.val ≠ [] →
      ∀ {r2 : core.result.Result Std.U64 error.RlpError} {p2 : Slice Std.U8},
      DecodePost Spec.u64 p1.val r2 p2.val →
      (∀ e, r2 = .Err e → ∀ e', ListPost (FeeItems x1) p1.val (.Err e')) ∧
      ∀ f, r2 = .Ok f → ∀ r, ListPost (RootItems fun root => ⟨x1, some f, root⟩) p2.val r →
        ListPost (FeeItems x1) p1.val r := by
    intro hc h0 r2 p2 h2
    -- The fee is not the empty byte string if something comes after it.
    have hne : ∀ {fee : Item} {l m : List Std.U8}, Enc fee l → m ≠ [] → p1.val = l ++ m →
        fee ≠ .bytes .empty := by
      rintro fee l m hl hm hpe rfl
      rw [hl.inj enc_empty] at hpe
      rcases hc with hc | hc
      · rw [hpe, List.length_append, List.length_singleton] at hc
        exact hm (List.length_eq_zero_iff.mp (by omega))
      · rw [hpe] at hc
        exact hc _ rfl rfl
    have hopt : ∀ {fee : Item} {f}, fee ≠ .bytes .empty →
        (Spec.option Spec.u64).ofItem fee = .ok f →
        ∃ g, Spec.u64.ofItem fee = .ok g ∧ f = some g := by
      intro fee f hn hf
      have h3 : (Spec.option Spec.u64).ofItem fee = Option.some <$> Spec.u64.ofItem fee :=
        ite_eq_right hn
      rw [h3] at hf
      cases hg : Spec.u64.ofItem fee with
      | error e => rw [hg] at hf; cases hf
      | ok g => rw [hg] at hf; cases hf; exact ⟨g, rfl, rfl⟩
    constructor
    · rintro e rfl e' xs v hxs hv
      match xs, hv with
      | [], _ => exact h0 (encAll_nil_iff.mp hxs)
      | [fee], ⟨f, hf, _⟩ =>
        obtain ⟨l, m, hl, hm, hpe⟩ := hxs.cons_inv
        have hsz := hl.payloadSize_le
        have hlen := congrArg List.length hpe
        rw [List.length_append] at hlen
        exact h2 fee l m f hl hpe (by omega) hf
      | [fee, root], ⟨f, r, hf, hr', _⟩ =>
        obtain ⟨l, m, hl, hm, hpe⟩ := hxs.cons_inv
        have hsz := hl.payloadSize_le
        have hlen := congrArg List.length hpe
        rw [List.length_append] at hlen
        obtain ⟨l', m', hl', -, hm'⟩ := hm.cons_inv
        obtain ⟨g, hg, -⟩ := hopt (hne hl (by
          rw [hm']; exact fun h => hl'.ne_nil (List.append_eq_nil_iff.mp h).1) hpe) hf
        exact h2 fee l m g hl hpe (by omega) hg
    · rintro f rfl r hroot
      obtain ⟨x, e, hx, hl, -, hf⟩ := h2
      cases r with
      | Ok v =>
        obtain ⟨xs, hxs, hv⟩ := hroot
        refine ⟨x :: xs, hl ▸ encAll_cons hx hxs, ?_⟩
        match xs, hv with
        | [], hv => exact ⟨f, hf, hv⟩
        | [root], ⟨r, hr', hv⟩ =>
          obtain ⟨l', m', hl', -, hm'⟩ := hxs.cons_inv
          refine ⟨some f, r, ?_, hr', hv⟩
          have hn := hne hx (by
            rw [hm']; exact fun h => hl'.ne_nil (List.append_eq_nil_iff.mp h).1) hl
          have h3 : (Spec.option Spec.u64).ofItem x = Option.some <$> Spec.u64.ofItem x :=
            ite_eq_right hn
          rw [h3, hf]
          rfl
      | Err e' =>
        intro xs v hxs hv
        match xs, hv with
        | [], _ => exact h0 (encAll_nil_iff.mp hxs)
        | [fee], ⟨g, hg, _⟩ =>
          obtain ⟨l, m, hl', hm, hpe⟩ := hxs.cons_inv
          obtain ⟨rfl, -, h3⟩ := hx.prefix hl' (hl.symm.trans hpe)
          exact hroot [] _ (h3 ▸ hm) rfl
        | [fee, root], ⟨g, r, hg, hr', _⟩ =>
          obtain ⟨l, m, hl', hm, hpe⟩ := hxs.cons_inv
          obtain ⟨rfl, -, h3⟩ := hx.prefix hl' (hl.symm.trans hpe)
          exact hroot [root] _ (h3 ▸ hm) ⟨r, hr', rfl⟩
  step as ⟨ b, hb ⟩
  by_cases h0 : p1.val = []
  · have : b = true := by rw [hb]; simp [Slice.length, h0]
    simp only [this, ↓reduceIte]
    step with check_list_consumed.spec p1 p0.len as ⟨ s, hs ⟩
    rcases hs with ⟨_, rfl⟩ | ⟨hs, _, rfl, _⟩
    · reduce_try
      exact ⟨⟨[], h0 ▸ encAll_nil, rfl⟩, trivial⟩
    · exact absurd h0 hs
  have : ¬ b = true := by rw [hb]; simpa [Slice.length] using h0
  simp only [this, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨c, tl, hc⟩ := List.exists_cons_of_ne_nil h0
  by_cases h2 : p1.len > 1#usize
  · simp only [h2, ↓reduceIte]
    step as ⟨ i, hi ⟩
    have hic : i = c := by simp [hi, hc]
    subst hic
    by_cases h80 : i = 128#u8
    · -- An absent fee: the rest is what follows the `0x80`.
      simp only [h80, ↓reduceIte]
      step as ⟨ p2, hp2, _ ⟩
      have hp2' : p2.val = tl := by rw [hp2, hc]; rfl
      have hp2l : p2.val.length ≤ maxPayload := by
        rw [hp2', ]
        rw [hc, List.length_cons] at hp1
        omega
      have htl : tl ≠ [] := by
        rintro rfl
        have h3 : p1.len.val = 1 := by rw [hpl, hc]; rfl
        have h4 : (1#usize).val < p1.len.val := (UScalar.lt_equiv _ _).mp h2
        omega
      refine WP.spec_mono (root_stage.spec (fun root => ⟨x1, none, root⟩) p2 p0.len rest hp2l) ?_
      rintro ⟨r, rest'⟩ ⟨h3, h4⟩
      refine ⟨?_, h4⟩
      show ListPost _ _ r
      rw [hp2'] at h3
      have hcons : p1.val = [128#u8] ++ tl := by rw [hc, h80]; rfl
      cases r with
      | Ok v =>
        obtain ⟨xs, hxs, hv⟩ := h3
        refine ⟨.bytes .empty :: xs, hcons ▸ encAll_cons enc_empty hxs, ?_⟩
        match xs, hv with
        | [], _ => exact absurd (encAll_nil_iff.mp hxs) htl
        | [root], ⟨r, hr', hv⟩ => exact ⟨none, r, rfl, hr', hv⟩
      | Err e =>
        intro xs v hxs hv
        match xs, hv with
        | [], _ => exact h0 (encAll_nil_iff.mp hxs)
        | [fee], ⟨g, hg, _⟩ =>
          obtain ⟨l, m, hl, hm, hpe⟩ := hxs.cons_inv
          obtain ⟨-, h5⟩ := empty_of_head hl (hcons.symm.trans hpe)
          have h6 : m = tl := h5
          exact htl (h6.symm.trans (encAll_nil_iff.mp hm))
        | [fee, root], ⟨g, r, hg, hr', _⟩ =>
          obtain ⟨l, m, hl, hm, hpe⟩ := hxs.cons_inv
          obtain ⟨-, h5⟩ := empty_of_head hl (hcons.symm.trans hpe)
          have h6 : m = tl := h5
          exact h3 [root] _ (by rw [← h6]; exact hm) ⟨r, hr', rfl⟩
    · rw [ite_eq_right h80]
      have hcond : p1.val.length ≤ 1 ∨ ∀ b ∈ p1.val.head?, b ≠ 128#u8 := by
        right; rw [hc]; simpa using h80
      step with U64.decodes p1 as ⟨ r2, p2, h3 ⟩
      obtain ⟨herr, hok⟩ := hfee hcond h0 h3
      cases r2 with
      | Err e => reduce_try; exact ⟨herr e rfl _, trivial⟩
      | Ok f =>
        reduce_try
        refine WP.spec_mono (root_stage.spec (fun root => ⟨x1, some f, root⟩) p2 p0.len rest
          (Nat.le_trans h3.rest_le hp1)) ?_
        rintro ⟨r, rest'⟩ ⟨h4, h5⟩
        exact ⟨hok f rfl r h4, h5⟩
  · rw [ite_eq_right h2]
    have hcond : p1.val.length ≤ 1 ∨ ∀ b ∈ p1.val.head?, b ≠ 128#u8 := by
      left
      by_contra h3
      exact h2 ((UScalar.lt_equiv _ _).mpr (by omega))
    step with U64.decodes p1 as ⟨ r2, p2, h3 ⟩
    obtain ⟨herr, hok⟩ := hfee hcond h0 h3
    cases r2 with
    | Err e => reduce_try; exact ⟨herr e rfl _, trivial⟩
    | Ok f =>
      reduce_try
      refine WP.spec_mono (root_stage.spec (fun root => ⟨x1, some f, root⟩) p2 p0.len rest
        (Nat.le_trans h3.rest_le hp1)) ?_
      rintro ⟨r, rest'⟩ ⟨h4, h5⟩
      exact ⟨hok f rfl r h4, h5⟩

end Librlp.Proofs
