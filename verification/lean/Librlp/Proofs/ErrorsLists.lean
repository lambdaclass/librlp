module
public import Librlp.Proofs.Errors
@[expose] public section

/-!
# Which error the decoders of `Option`, lists, tuples and derived types return

These decoders read a list, then its items. An error of the header of the list is the error of
`Header::decode`, and a byte string gives `UnexpectedString` (`listL`). After that, an error is one
that the decoder of an item allows on the bytes that are left of the payload, or
`ListLengthMismatch` if bytes are left at the close of the list (`ListError`). Which item fails is
not stated. The items before the last must decode as some codec (`Decodes`), so that each item reads
the bytes that the one before leaves. `Option` returns the error of the type inside, unless the
input starts with `0x80`.
-/

open Aeneas Aeneas.Std Result
open EthLib.Serialization.Rlp
open librlp
open Librlp.StdModel (byte u8 byteArray)

namespace Librlp.Proofs

/-- The list at the front of `l`: its payload and the bytes after it, or the error of its header,
or `UnexpectedString` for a byte string. -/
def listL (l : List Std.U8) : Except error.RlpError (List Std.U8 × List Std.U8) :=
  match headL l with
  | .error e => .error e
  | .ok (false, _, _) => .error .UnexpectedString
  | .ok (true, k, len) => .ok ((l.drop k).take len, l.drop (k + len))

/-- `e` is an error of a decoder that reads a list whose items have the errors `errs`: one of the
list, one that an item allows on some bytes at the back of the payload, or `ListLengthMismatch`
with the length of the payload and fewer bytes read. -/
def ListError (errs : List (List Std.U8 → error.RlpError → Prop)) (l : List Std.U8)
    (e : error.RlpError) : Prop :=
  match listL l with
  | .error e' => e = e'
  | .ok (p, _) =>
    (∃ err ∈ errs, ∃ s t, p = s ++ t ∧ err t e) ∨
    (∃ n m, e = .ListLengthMismatch n m ∧ n.val = p.length ∧ m.val < n.val)

/-- A header error is a list error. -/
theorem ListError.of_listL {errs : List (List Std.U8 → error.RlpError → Prop)} {l : List Std.U8}
    {e : error.RlpError} (h : listL l = .error e) : ListError errs l e := by
  unfold ListError
  rw [h]

/-- An error that an item allows on a suffix of the payload is a list error. -/
theorem ListError.of_item {errs : List (List Std.U8 → error.RlpError → Prop)} {l p rest s t : List Std.U8}
    {err : List Std.U8 → error.RlpError → Prop} {e : error.RlpError}
    (hl : listL l = .ok (p, rest)) (hm : err ∈ errs) (hp : p = s ++ t) (he : err t e) :
    ListError errs l e := by
  unfold ListError
  rw [hl]
  exact Or.inl ⟨err, hm, s, t, hp, he⟩

/-- A `ListLengthMismatch` that reads fewer bytes than the payload holds is a list error. -/
theorem ListError.of_mismatch {errs : List (List Std.U8 → error.RlpError → Prop)}
    {l p rest : List Std.U8} {n m : Std.Usize} (hl : listL l = .ok (p, rest))
    (hn : n.val = p.length) (hm : m.val < n.val) : ListError errs l (.ListLengthMismatch n m) := by
  unfold ListError
  rw [hl]
  exact Or.inr ⟨n, m, rfl, hn, hm⟩

/-- A mismatch that `check_list_consumed` reports is a list error, if the payload is not empty. -/
theorem ListError.of_check {errs : List (List Std.U8 → error.RlpError → Prop)}
    {l rest : List Std.U8} {val val3 : Slice Std.U8} {got : Std.Usize}
    (hl : listL l = .ok (val.val, rest)) (hpos : val.val ≠ []) (hne : val3.val ≠ [])
    (hgot : got.val = val.len.val - val3.val.length) :
    ListError errs l (.ListLengthMismatch val.len got) := by
  have hn : val.len.val = val.val.length := Slice.len_val val
  have : 0 < val.val.length := List.length_pos_iff.mpr hpos
  have : 0 < val3.val.length := List.length_pos_iff.mpr hne
  exact ListError.of_mismatch hl hn (by omega)

/-- What an item decoder gives on `v`: an error that `err` allows on `v`, and after a value a
rest that is `v` without a non-empty front. -/
def ItemPost {T : Type} (err : List Std.U8 → error.RlpError → Prop) (v : List Std.U8)
    (r : core.result.Result T error.RlpError) (rest : List Std.U8) : Prop :=
  (∀ e, r = .Err e → err v e) ∧ (∀ x, r = .Ok x → ∃ s, s ≠ [] ∧ v = s ++ rest)

/-- A decoder that has `Decodes` and `ErrorsAs` gives `ItemPost`. -/
theorem item_post {T : Type} {c : Codec T} {inst : decode.RlpDecode T}
    {err : List Std.U8 → error.RlpError → Prop} (hd : Decodes c inst) (h : ErrorsAs inst err)
    (buf : Slice Std.U8) : inst.decode buf ⦃ r rest => ItemPost err buf.val r rest.val ⦄ := by
  refine WP.spec_mono (WP.spec_and (hd buf) (h buf)) ?_
  rintro ⟨r, rest⟩ ⟨h1, h2⟩
  refine ⟨h2, ?_⟩
  intro x hx
  subst hx
  obtain ⟨_, e, he, hl, -⟩ := h1
  exact ⟨e, he.ne_nil, hl⟩

/-- What `decode_list_payload` gives, as `listL` reads it: the payload and the rest, or the error. -/
theorem decode_list_payload.listL_post (buf : Slice Std.U8) :
    decode.decode_list_payload buf ⦃ r rest =>
      match r with
      | .Ok d => listL buf.val = .ok (d.val, rest.val)
      | .Err e => listL buf.val = .error e ⦄ := by
  unfold decode.decode_list_payload
  step as ⟨ r, buf1, hr ⟩
  unfold HeadPost at hr
  match hh : headL buf.val with
  | .error e =>
    rw [hh] at hr
    obtain ⟨rfl, rfl⟩ := hr
    reduce_try
    simp [listL, hh]
  | .ok (list, k, len) =>
    rw [hh] at hr
    obtain ⟨h, rfl, hlist, hlen, hbuf1⟩ := hr
    reduce_try
    by_cases hl : h.list = true
    · simp only [hl, ↓reduceIte]
      have hle : len ≤ buf.val.length - k := by
        rcases headL_ok hh with ⟨-, rfl, rfl, c, tl', hc, -⟩ | ⟨kind, -, -, -, -, hle, -⟩
        · simp [hc]
        · simpa using hle
      have hb1 : h.payload_length.val ≤ buf1.length := by
        show _ ≤ buf1.val.length
        rw [hbuf1, List.length_drop, hlen]; exact hle
      step as ⟨ d, rest, _, _, hd, hrest ⟩
      have hlist' : list = true := by rw [← hlist]; simpa using hl
      simp [listL, hh, hlist', hd, hrest, hbuf1, hlen]
    · simp only [hl, Bool.false_eq_true, ↓reduceIte]
      reduce_try
      have hlist' : list = false := by rw [← hlist]; simpa using hl
      simp [listL, hh, hlist']

/-- **`decode_list_payload` returns the error of `listL`.** -/
theorem decode_list_payload.error (buf : Slice Std.U8) :
    decode.decode_list_payload buf ⦃ r _ =>
      ∀ e, r = .Err e → listL buf.val = .error e ⦄ := by
  have := decode_list_payload.listL_post buf
  refine WP.spec_mono this ?_
  rintro ⟨r, rest⟩ h e he
  simp only [WP.uncurry'] at h
  subst he
  exact h

/-- **`Option<T>` returns an error of `T`**, on an input that does not start with `0x80`. -/
theorem Option.errors {T : Type} {inst : decode.RlpDecode T}
    {err : List Std.U8 → error.RlpError → Prop} (h : ErrorsAs inst err) :
    ErrorsAs (core.option.Option.Insts.LibrlpDecodeRlpDecode inst)
      (fun l e => l.head? ≠ some 128#u8 ∧ err l e) := by
  intro buf
  show core.option.Option.Insts.LibrlpDecodeRlpDecode.decode inst buf ⦃ r _ => _ ⦄
  unfold core.option.Option.Insts.LibrlpDecodeRlpDecode.decode
  step as ⟨ b, hb ⟩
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
        ⦃ r _ => ∀ e, r = .Err e → buf.val.head? ≠ some 128#u8 ∧ err buf.val e ⦄ := by
    intro h80
    have hne : buf.val.head? ≠ some 128#u8 := fun h => h80 _ h rfl
    step with h buf as ⟨ r, rest, hr ⟩
    cases r with
    | Ok v => reduce_try; intro e he; cases he
    | Err e => reduce_try; intro e' he; cases he; exact ⟨hne, hr e rfl⟩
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
      intro e he; cases he
    · rw [ite_eq_right h80, ← hs]
      exact hsome (by rw [hs]; simpa using h80)

/-- **`decode_items_loop` returns an error that `err` allows on a suffix of the payload.** -/
theorem decode_items_loop.error {T : Type} {c : Codec T} {inst : decode.RlpDecode T}
    {err : List Std.U8 → error.RlpError → Prop} (hd : Decodes c inst) (h : ErrorsAs inst err)
    (n : Nat) (p : Slice Std.U8) (acc : alloc.vec.Vec T) (hn : p.val.length ≤ n)
    (hp : acc.val.length + p.val.length ≤ maxPayload) :
    decode.decode_items_loop inst p acc ⦃ r =>
      ∀ e, r = .Err e → ∃ s t, p.val = s ++ t ∧ err t e ⦄ := by
  have hmax := maxPayload_le_usize
  have hend : p.val = [] → decode.decode_items_loop inst p acc ⦃ r =>
      ∀ e, r = .Err e → ∃ s t, p.val = s ++ t ∧ err t e ⦄ := by
    intro h0
    rw [decode.decode_items_loop]
    step as ⟨ b, hb ⟩
    have : b = true := by rw [hb]; simp [Slice.length, h0]
    simp only [this, ↓reduceIte, WP.spec_ok]
    intro e he; cases he
  induction n generalizing p acc with
  | zero => exact hend (List.length_eq_zero_iff.mp (by omega))
  | succ n ih =>
    by_cases h0 : p.val = []
    · exact hend h0
    rw [decode.decode_items_loop]
    step as ⟨ b, hb ⟩
    have : ¬ b = true := by rw [hb]; simpa [Slice.length] using h0
    simp only [this, Bool.false_eq_true, ↓reduceIte]
    step with item_post hd h p as ⟨ r, rest, hr ⟩
    cases r with
    | Err e =>
      reduce_try
      intro e' he
      cases he
      exact ⟨[], p.val, rfl, hr.1 e rfl⟩
    | Ok y =>
      reduce_try
      obtain ⟨s1, hs1, hv1⟩ := hr.2 y rfl
      have hlen := congrArg List.length hv1
      rw [List.length_append] at hlen
      have hs1l := List.length_pos_iff.mpr hs1
      step as ⟨ acc1, hacc ⟩
      have hal := congrArg List.length hacc
      rw [List.length_append, List.length_singleton] at hal
      have hl : rest.val.length ≤ n := by
        have := congrArg List.length hv1
        rw [List.length_append] at this
        have := List.length_pos_iff.mpr hs1
        omega
      refine WP.spec_mono (ih rest acc1 hl (by omega) (fun h1 => by
        rw [decode.decode_items_loop]
        step as ⟨ b, hb ⟩
        have : b = true := by rw [hb]; simp [Slice.length, h1]
        simp only [this, ↓reduceIte, WP.spec_ok]
        intro e he; cases he)) ?_
      intro r hr2 e he
      obtain ⟨s2, t, hst, ht⟩ := hr2 e he
      exact ⟨s1 ++ s2, t, by rw [hv1, hst, List.append_assoc], ht⟩

/-- **`decode_list` returns an error of the list or of an item.** -/
theorem decode_list.errors {T : Type} {c : Codec T} {inst : decode.RlpDecode T}
    {err : List Std.U8 → error.RlpError → Prop} (hd : Decodes c inst) (h : ErrorsAs inst err) :
    ErrorsAs { decode := decode.decode_list inst } (ListError [err]) := by
  intro buf
  show decode.decode_list inst buf ⦃ r _ => _ ⦄
  unfold decode.decode_list
  step with WP.spec_and (decode_list_payload.listL_post buf) (decode_list_payload.spec buf) as ⟨ r, buf1, hr, hr' ⟩
  cases r with
  | Err e => reduce_try; intro e' he; cases he; exact ListError.of_listL hr
  | Ok p =>
    reduce_try
    unfold decode.decode_items
    step with decode_items_loop.error hd h _ p (alloc.vec.Vec.new T) (Nat.le_refl _)
      (by simpa using hr'.2) as ⟨ r1, hr1 ⟩
    intro e he
    obtain ⟨s, t, hst, ht⟩ := hr1 e he
    exact ListError.of_item hr (by simp) hst ht

/-- **A pair returns an error of the list or of an item.** -/
theorem Pair.errors {A B : Type} {a : Codec A} {da : decode.RlpDecode A}
    {db : decode.RlpDecode B} {ea eb : List Std.U8 → error.RlpError → Prop}
    (hda : Decodes a da) (ha : ErrorsAs da ea) (hb : ErrorsAs db eb) :
    ErrorsAs (Pair.Insts.LibrlpDecodeRlpDecode da db) (ListError [ea, eb]) := by
  intro buf
  show Pair.Insts.LibrlpDecodeRlpDecode.decode da db buf ⦃ r _ => _ ⦄
  unfold Pair.Insts.LibrlpDecodeRlpDecode.decode
  step with decode_list_payload.listL_post buf as ⟨ r, buf1, hr ⟩
  cases r with
  | Err e => reduce_try; intro e' he; cases he; exact ListError.of_listL hr
  | Ok val =>
    reduce_try
    step with item_post hda ha val as ⟨ r1, val1, hr1 ⟩
    cases r1 with
    | Err e => reduce_try; intro e' he; cases he; exact ListError.of_item hr (by simp) (s := []) rfl (hr1.1 e rfl)
    | Ok v1 =>
      reduce_try
      obtain ⟨s1, hs1, hv1⟩ := hr1.2 v1 rfl
      step with hb val1 as ⟨ r2, val3, hr2 ⟩
      cases r2 with
      | Err e => reduce_try; intro e' he; cases he; exact ListError.of_item hr (by simp) hv1 (hr2 e rfl)
      | Ok v2 =>
        reduce_try
        step as ⟨ r3, hr3 ⟩
        rcases hr3 with ⟨_, rfl⟩ | ⟨hne, got, rfl, hgot⟩
        · reduce_try; intro e he; cases he
        · reduce_try
          intro e he
          cases he
          exact ListError.of_check hr (by simp [hv1, hs1]) hne hgot

/-- **A tuple of 3 returns an error of the list or of an item.** -/
theorem TupleABC.errors {A B C : Type} {a : Codec A} {b : Codec B} {da : decode.RlpDecode A}
    {db : decode.RlpDecode B} {dc : decode.RlpDecode C}
    {ea eb ec : List Std.U8 → error.RlpError → Prop} (hda : Decodes a da) (hdb : Decodes b db)
    (ha : ErrorsAs da ea) (hb : ErrorsAs db eb) (hc : ErrorsAs dc ec) :
    ErrorsAs (TupleABC.Insts.LibrlpDecodeRlpDecode da db dc) (ListError [ea, eb, ec]) := by
  intro buf
  show TupleABC.Insts.LibrlpDecodeRlpDecode.decode da db dc buf ⦃ r _ => _ ⦄
  unfold TupleABC.Insts.LibrlpDecodeRlpDecode.decode
  step with decode_list_payload.listL_post buf as ⟨ r, buf1, hr ⟩
  cases r with
  | Err e => reduce_try; intro e' he; cases he; exact ListError.of_listL hr
  | Ok val =>
    reduce_try
    step with item_post hda ha val as ⟨ r1, w1, hr1 ⟩
    cases r1 with
    | Err e => reduce_try; intro e' he; cases he; exact ListError.of_item hr (by simp) (s := []) rfl (hr1.1 e rfl)
    | Ok v1 =>
      reduce_try
      obtain ⟨s1, hs1, hvv1⟩ := hr1.2 v1 rfl
      have hv1 : val.val = s1 ++ w1.val := by simpa using hvv1
      step with item_post hdb hb w1 as ⟨ r2, w2, hr2 ⟩
      cases r2 with
      | Err e => reduce_try; intro e' he; cases he; exact ListError.of_item hr (by simp) hv1 (hr2.1 e rfl)
      | Ok v2 =>
        reduce_try
        obtain ⟨s2, hs2, hvv2⟩ := hr2.2 v2 rfl
        have hv2 : val.val = (s1 ++ s2) ++ w2.val := by rw [hv1, hvv2]; simp
        step with hc w2 as ⟨ r3, w3, hr3 ⟩
        cases r3 with
        | Err e => reduce_try; intro e' he; cases he; exact ListError.of_item hr (by simp) hv2 (hr3 e rfl)
        | Ok v3 =>
          reduce_try
          step as ⟨ r9, hr9 ⟩
          rcases hr9 with ⟨_, rfl⟩ | ⟨hne, got, rfl, hgot⟩
          · reduce_try; intro e he; cases he
          · reduce_try
            intro e he
            cases he
            exact ListError.of_check hr (by simp [hv1, hs1]) hne hgot

/-- **A tuple of 4 returns an error of the list or of an item.** -/
theorem TupleABCD.errors {A B C D : Type} {a : Codec A} {b : Codec B} {c : Codec C}
    {da : decode.RlpDecode A} {db : decode.RlpDecode B} {dc : decode.RlpDecode C}
    {dd : decode.RlpDecode D} {ea eb ec ed : List Std.U8 → error.RlpError → Prop}
    (hda : Decodes a da) (hdb : Decodes b db) (hdc : Decodes c dc)
    (ha : ErrorsAs da ea) (hb : ErrorsAs db eb) (hc : ErrorsAs dc ec) (hd : ErrorsAs dd ed) :
    ErrorsAs (TupleABCD.Insts.LibrlpDecodeRlpDecode da db dc dd)
      (ListError [ea, eb, ec, ed]) := by
  intro buf
  show TupleABCD.Insts.LibrlpDecodeRlpDecode.decode da db dc dd buf ⦃ r _ => _ ⦄
  unfold TupleABCD.Insts.LibrlpDecodeRlpDecode.decode
  step with decode_list_payload.listL_post buf as ⟨ r, buf1, hr ⟩
  cases r with
  | Err e => reduce_try; intro e' he; cases he; exact ListError.of_listL hr
  | Ok val =>
    reduce_try
    step with item_post hda ha val as ⟨ r1, w1, hr1 ⟩
    cases r1 with
    | Err e => reduce_try; intro e' he; cases he; exact ListError.of_item hr (by simp) (s := []) rfl (hr1.1 e rfl)
    | Ok v1 =>
      reduce_try
      obtain ⟨s1, hs1, hvv1⟩ := hr1.2 v1 rfl
      have hv1 : val.val = s1 ++ w1.val := by simpa using hvv1
      step with item_post hdb hb w1 as ⟨ r2, w2, hr2 ⟩
      cases r2 with
      | Err e => reduce_try; intro e' he; cases he; exact ListError.of_item hr (by simp) hv1 (hr2.1 e rfl)
      | Ok v2 =>
        reduce_try
        obtain ⟨s2, hs2, hvv2⟩ := hr2.2 v2 rfl
        have hv2 : val.val = (s1 ++ s2) ++ w2.val := by rw [hv1, hvv2]; simp
        step with item_post hdc hc w2 as ⟨ r3, w3, hr3 ⟩
        cases r3 with
        | Err e => reduce_try; intro e' he; cases he; exact ListError.of_item hr (by simp) hv2 (hr3.1 e rfl)
        | Ok v3 =>
          reduce_try
          obtain ⟨s3, hs3, hvv3⟩ := hr3.2 v3 rfl
          have hv3 : val.val = ((s1 ++ s2) ++ s3) ++ w3.val := by rw [hv2, hvv3]; simp
          step with hd w3 as ⟨ r4, w4, hr4 ⟩
          cases r4 with
          | Err e => reduce_try; intro e' he; cases he; exact ListError.of_item hr (by simp) hv3 (hr4 e rfl)
          | Ok v4 =>
            reduce_try
            step as ⟨ r9, hr9 ⟩
            rcases hr9 with ⟨_, rfl⟩ | ⟨hne, got, rfl, hgot⟩
            · reduce_try; intro e he; cases he
            · reduce_try
              intro e he
              cases he
              exact ListError.of_check hr (by simp [hv1, hs1]) hne hgot

/-- **A tuple of 5 returns an error of the list or of an item.** -/
theorem TupleABCDE.errors {A B C D E : Type} {a : Codec A} {b : Codec B} {c : Codec C}
    {d : Codec D} {da : decode.RlpDecode A} {db : decode.RlpDecode B} {dc : decode.RlpDecode C}
    {dd : decode.RlpDecode D} {de : decode.RlpDecode E}
    {ea eb ec ed ee : List Std.U8 → error.RlpError → Prop}
    (hda : Decodes a da) (hdb : Decodes b db) (hdc : Decodes c dc) (hdd : Decodes d dd)
    (ha : ErrorsAs da ea) (hb : ErrorsAs db eb) (hc : ErrorsAs dc ec) (hd : ErrorsAs dd ed)
    (he : ErrorsAs de ee) :
    ErrorsAs (TupleABCDE.Insts.LibrlpDecodeRlpDecode da db dc dd de)
      (ListError [ea, eb, ec, ed, ee]) := by
  intro buf
  show TupleABCDE.Insts.LibrlpDecodeRlpDecode.decode da db dc dd de buf ⦃ r _ => _ ⦄
  unfold TupleABCDE.Insts.LibrlpDecodeRlpDecode.decode
  step with decode_list_payload.listL_post buf as ⟨ r, buf1, hr ⟩
  cases r with
  | Err e => reduce_try; intro e' he; cases he; exact ListError.of_listL hr
  | Ok val =>
    reduce_try
    step with item_post hda ha val as ⟨ r1, w1, hr1 ⟩
    cases r1 with
    | Err e => reduce_try; intro e' he; cases he; exact ListError.of_item hr (by simp) (s := []) rfl (hr1.1 e rfl)
    | Ok v1 =>
      reduce_try
      obtain ⟨s1, hs1, hvv1⟩ := hr1.2 v1 rfl
      have hv1 : val.val = s1 ++ w1.val := by simpa using hvv1
      step with item_post hdb hb w1 as ⟨ r2, w2, hr2 ⟩
      cases r2 with
      | Err e => reduce_try; intro e' he; cases he; exact ListError.of_item hr (by simp) hv1 (hr2.1 e rfl)
      | Ok v2 =>
        reduce_try
        obtain ⟨s2, hs2, hvv2⟩ := hr2.2 v2 rfl
        have hv2 : val.val = (s1 ++ s2) ++ w2.val := by rw [hv1, hvv2]; simp
        step with item_post hdc hc w2 as ⟨ r3, w3, hr3 ⟩
        cases r3 with
        | Err e => reduce_try; intro e' he; cases he; exact ListError.of_item hr (by simp) hv2 (hr3.1 e rfl)
        | Ok v3 =>
          reduce_try
          obtain ⟨s3, hs3, hvv3⟩ := hr3.2 v3 rfl
          have hv3 : val.val = ((s1 ++ s2) ++ s3) ++ w3.val := by rw [hv2, hvv3]; simp
          step with item_post hdd hd w3 as ⟨ r4, w4, hr4 ⟩
          cases r4 with
          | Err e => reduce_try; intro e' he; cases he; exact ListError.of_item hr (by simp) hv3 (hr4.1 e rfl)
          | Ok v4 =>
            reduce_try
            obtain ⟨s4, hs4, hvv4⟩ := hr4.2 v4 rfl
            have hv4 : val.val = (((s1 ++ s2) ++ s3) ++ s4) ++ w4.val := by rw [hv3, hvv4]; simp
            step with he w4 as ⟨ r5, w5, hr5 ⟩
            cases r5 with
            | Err e => reduce_try; intro e' he; cases he; exact ListError.of_item hr (by simp) hv4 (hr5 e rfl)
            | Ok v5 =>
              reduce_try
              step as ⟨ r9, hr9 ⟩
              rcases hr9 with ⟨_, rfl⟩ | ⟨hne, got, rfl, hgot⟩
              · reduce_try; intro e he; cases he
              · reduce_try
                intro e he
                cases he
                exact ListError.of_check hr (by simp [hv1, hs1]) hne hgot

/-- **A `u64` that decodes read a byte string**: `stringL` accepts the front of the input. -/
theorem U64.stringL_ok (buf : Slice Std.U8) :
    U64.Insts.LibrlpDecodeRlpDecode.decode buf ⦃ r _ =>
      ∀ v, r = .Ok v → ∃ d rest, stringL buf.val = .ok (d, rest) ⦄ := by
  unfold U64.Insts.LibrlpDecodeRlpDecode.decode
  step with decode_string_payload.stringL_post buf as ⟨ r, rest, hr ⟩
  cases r with
  | Err e => reduce_try; intro v hv; cases hv
  | Ok d =>
    reduce_try
    step with uint_from_payload.error 8#usize d (by decide) as ⟨ r1, hr1 ⟩
    cases r1 with
    | Err e => reduce_try; intro v hv; cases hv
    | Ok v =>
      reduce_try
      simp only [lift, bind_ok, WP.spec_ok, WP.uncurry'_pair]
      intro v' hv'
      exact ⟨d.val, rest.val, hr⟩

/-- A suffix of a suffix of the payload is a suffix of the payload. -/
theorem suffix_drop_one {v c : List Std.U8} (h : ∃ s, v = s ++ c) : ∃ s, v = s ++ c.drop 1 := by
  obtain ⟨s, rfl⟩ := h
  exact ⟨s ++ c.take 1, by rw [List.append_assoc, List.take_append_drop]⟩

/-- **The code that reads `withdrawals_root` and the close of the list returns a list error.** -/
theorem root_stage.error
    (mk : Option (Std.Array Std.U8 32#usize) → verif_example.OptionalTrailing)
    (buf val p rest : Slice Std.U8) (rest0 : List Std.U8)
    (hl : listL buf.val = .ok (val.val, rest0)) (hpos : val.val ≠ [])
    (hsuf : ∃ s, val.val = s ++ p.val) :
    (do
      let b ← core.slice.Slice.is_empty p
      if b
      then
        let r ← decode.check_list_consumed p val.len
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
            let r ← decode.check_list_consumed p1 val.len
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
            | core.ops.control_flow.ControlFlow.Continue val' =>
              let r1 ← decode.check_list_consumed p1 val.len
              let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
              match cf1 with
              | core.ops.control_flow.ControlFlow.Continue _ =>
                ok (core.result.Result.Ok (mk (some val')), rest)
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
          | core.ops.control_flow.ControlFlow.Continue val' =>
            let r1 ← decode.check_list_consumed p1 val.len
            let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
            match cf1 with
            | core.ops.control_flow.ControlFlow.Continue _ =>
              ok (core.result.Result.Ok (mk (some val')), rest)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r2 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                verif_example.OptionalTrailing (core.convert.FromSame error.RlpError) residual
              ok (r2, rest)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              verif_example.OptionalTrailing (core.convert.FromSame error.RlpError) residual
            ok (r1, rest)
      : Result (core.result.Result verif_example.OptionalTrailing error.RlpError × Slice Std.U8))
    ⦃ r _ => ∀ e, r = .Err e → ListError [PayloadError (uintL 8), PayloadError IsCustom] buf.val e ⦄ := by
  have hhash : p.val ≠ [] →
      (do
        let (r, p1) ← ArrayU8N.Insts.LibrlpDecodeRlpDecode.decode 32#usize p
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val' =>
          let r1 ← decode.check_list_consumed p1 val.len
          let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
          match cf1 with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            ok (core.result.Result.Ok (mk (some val')), rest)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r2 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              verif_example.OptionalTrailing (core.convert.FromSame error.RlpError) residual
            ok (r2, rest)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            verif_example.OptionalTrailing (core.convert.FromSame error.RlpError) residual
          ok (r1, rest)
        : Result (core.result.Result verif_example.OptionalTrailing error.RlpError × Slice Std.U8))
      ⦃ r _ => ∀ e, r = .Err e → ListError [PayloadError (uintL 8), PayloadError IsCustom] buf.val e ⦄ := by
    intro _
    obtain ⟨s, hs⟩ := hsuf
    step with item_post (ArrayU8N.decodes 32#usize) (ArrayU8N.errors 32#usize) p as ⟨ r, p1, hr ⟩
    cases r with
    | Err e => reduce_try; intro e' he; cases he; exact ListError.of_item hl (by simp) hs (hr.1 e rfl)
    | Ok v =>
      reduce_try
      step as ⟨ rc, hrc ⟩
      rcases hrc with ⟨_, rfl⟩ | ⟨hne, got, rfl, hgot⟩
      · reduce_try; intro e he; cases he
      · reduce_try
        intro e he
        cases he
        exact ListError.of_check hl hpos hne hgot
  step as ⟨ b, hb ⟩
  by_cases h0 : p.val = []
  · have : b = true := by rw [hb]; simp [Slice.length, h0]
    simp only [this, ↓reduceIte]
    step as ⟨ rc, hrc ⟩
    rcases hrc with ⟨_, rfl⟩ | ⟨hne, got, rfl, hgot⟩
    · reduce_try; intro e he; cases he
    · exact absurd h0 hne
  · have : ¬ b = true := by rw [hb]; simpa [Slice.length] using h0
    simp only [this, Bool.false_eq_true, ↓reduceIte]
    by_cases h1 : p.len > 1#usize
    · simp only [h1, ↓reduceIte]
      obtain ⟨c, tl, hc⟩ := List.exists_cons_of_ne_nil h0
      step as ⟨ i, hi ⟩
      have hic : i = c := by simp [hi, hc]
      subst hic
      by_cases h80 : i = 128#u8
      · simp only [h80, ↓reduceIte]
        step as ⟨ p1, hp1, _ ⟩
        step as ⟨ rc, hrc ⟩
        rcases hrc with ⟨_, rfl⟩ | ⟨hne, got, rfl, hgot⟩
        · reduce_try; intro e he; cases he
        · reduce_try
          intro e he
          cases he
          exact ListError.of_check hl hpos hne hgot
      · rw [ite_eq_right h80]
        exact hhash h0
    · rw [ite_eq_right h1]
      exact hhash h0

/-- **`SimpleStruct` returns an error of the list or of a field**: `[u8; 32]` or `u64`. -/
theorem SimpleStruct.errors :
    ErrorsAs verif_example.SimpleStruct.Insts.LibrlpDecodeRlpDecode
      (ListError [PayloadError IsCustom, PayloadError (uintL 8)]) := by
  intro buf
  show verif_example.SimpleStruct.Insts.LibrlpDecodeRlpDecode.decode buf ⦃ r _ => _ ⦄
  unfold verif_example.SimpleStruct.Insts.LibrlpDecodeRlpDecode.decode
  step with decode_list_payload.listL_post buf as ⟨ r, buf1, hr ⟩
  cases r with
  | Err e => reduce_try; intro e' he; cases he; exact ListError.of_listL hr
  | Ok val =>
    reduce_try
    step with item_post (ArrayU8N.decodes 32#usize) (ArrayU8N.errors 32#usize) val as ⟨ r1, w1, hr1 ⟩
    cases r1 with
    | Err e => reduce_try; intro e' he; cases he; exact ListError.of_item hr (by simp) (s := []) rfl (hr1.1 e rfl)
    | Ok v1 =>
      reduce_try
      obtain ⟨s1, hs1, hvv1⟩ := hr1.2 v1 rfl
      have hv1 : val.val = s1 ++ w1.val := by simpa using hvv1
      step with item_post (ArrayU8N.decodes 32#usize) (ArrayU8N.errors 32#usize) w1 as ⟨ r2, w2, hr2 ⟩
      cases r2 with
      | Err e => reduce_try; intro e' he; cases he; exact ListError.of_item hr (by simp) hv1 (hr2.1 e rfl)
      | Ok v2 =>
        reduce_try
        obtain ⟨s2, hs2, hvv2⟩ := hr2.2 v2 rfl
        have hv2 : val.val = (s1 ++ s2) ++ w2.val := by rw [hv1, hvv2]; simp
        step with item_post U64.decodes U64.errors w2 as ⟨ r3, w3, hr3 ⟩
        cases r3 with
        | Err e => reduce_try; intro e' he; cases he; exact ListError.of_item hr (by simp) hv2 (hr3.1 e rfl)
        | Ok v3 =>
          reduce_try
          obtain ⟨s3, hs3, hvv3⟩ := hr3.2 v3 rfl
          have hv3 : val.val = ((s1 ++ s2) ++ s3) ++ w3.val := by rw [hv2, hvv3]; simp
          step as ⟨ rc, hrc ⟩
          rcases hrc with ⟨_, rfl⟩ | ⟨hne, got, rfl, hgot⟩
          · reduce_try; intro e he; cases he
          · reduce_try
            intro e he
            cases he
            exact ListError.of_check hr (by simp [hv1, hs1]) hne hgot

/-- **`TxLike` returns an error of the list or of a field**: `u64`, `[u8; N]`, `u128`, `Vec<u8>`
or `bool`. -/
theorem TxLike.errors :
    ErrorsAs verif_example.TxLike.Insts.LibrlpDecodeRlpDecode
      (ListError [PayloadError (uintL 8), PayloadError IsCustom, PayloadError (uintL 16),
        PayloadError NoError]) := by
  intro buf
  show verif_example.TxLike.Insts.LibrlpDecodeRlpDecode.decode buf ⦃ r _ => _ ⦄
  unfold verif_example.TxLike.Insts.LibrlpDecodeRlpDecode.decode
  step with decode_list_payload.listL_post buf as ⟨ r, buf1, hr ⟩
  cases r with
  | Err e => reduce_try; intro e' he; cases he; exact ListError.of_listL hr
  | Ok val =>
    reduce_try
    step with item_post U64.decodes U64.errors val as ⟨ r1, w1, hr1 ⟩
    cases r1 with
    | Err e => reduce_try; intro e' he; cases he; exact ListError.of_item hr (by simp) (s := []) rfl (hr1.1 e rfl)
    | Ok v1 =>
      reduce_try
      obtain ⟨s1, hs1, hvv1⟩ := hr1.2 v1 rfl
      have hv1 : val.val = s1 ++ w1.val := by simpa using hvv1
      step with item_post U64.decodes U64.errors w1 as ⟨ r2, w2, hr2 ⟩
      cases r2 with
      | Err e => reduce_try; intro e' he; cases he; exact ListError.of_item hr (by simp) hv1 (hr2.1 e rfl)
      | Ok v2 =>
        reduce_try
        obtain ⟨s2, hs2, hvv2⟩ := hr2.2 v2 rfl
        have hv2 : val.val = (s1 ++ s2) ++ w2.val := by rw [hv1, hvv2]; simp
        step with item_post (ArrayU8N.decodes 20#usize) (ArrayU8N.errors 20#usize) w2 as ⟨ r3, w3, hr3 ⟩
        cases r3 with
        | Err e => reduce_try; intro e' he; cases he; exact ListError.of_item hr (by simp) hv2 (hr3.1 e rfl)
        | Ok v3 =>
          reduce_try
          obtain ⟨s3, hs3, hvv3⟩ := hr3.2 v3 rfl
          have hv3 : val.val = ((s1 ++ s2) ++ s3) ++ w3.val := by rw [hv2, hvv3]; simp
          step with item_post U128.decodes U128.errors w3 as ⟨ r4, w4, hr4 ⟩
          cases r4 with
          | Err e => reduce_try; intro e' he; cases he; exact ListError.of_item hr (by simp) hv3 (hr4.1 e rfl)
          | Ok v4 =>
            reduce_try
            obtain ⟨s4, hs4, hvv4⟩ := hr4.2 v4 rfl
            have hv4 : val.val = (((s1 ++ s2) ++ s3) ++ s4) ++ w4.val := by rw [hv3, hvv4]; simp
            step with item_post VecU8.decodes VecU8.errors w4 as ⟨ r5, w5, hr5 ⟩
            cases r5 with
            | Err e => reduce_try; intro e' he; cases he; exact ListError.of_item hr (by simp) hv4 (hr5.1 e rfl)
            | Ok v5 =>
              reduce_try
              obtain ⟨s5, hs5, hvv5⟩ := hr5.2 v5 rfl
              have hv5 : val.val = ((((s1 ++ s2) ++ s3) ++ s4) ++ s5) ++ w5.val := by rw [hv4, hvv5]; simp
              step with item_post Bool.decodes Bool.errors w5 as ⟨ r6, w6, hr6 ⟩
              cases r6 with
              | Err e => reduce_try; intro e' he; cases he; exact ListError.of_item hr (by simp) hv5 (hr6.1 e rfl)
              | Ok v6 =>
                reduce_try
                obtain ⟨s6, hs6, hvv6⟩ := hr6.2 v6 rfl
                have hv6 : val.val = (((((s1 ++ s2) ++ s3) ++ s4) ++ s5) ++ s6) ++ w6.val := by rw [hv5, hvv6]; simp
                step with item_post (ArrayU8N.decodes 32#usize) (ArrayU8N.errors 32#usize) w6 as ⟨ r7, w7, hr7 ⟩
                cases r7 with
                | Err e => reduce_try; intro e' he; cases he; exact ListError.of_item hr (by simp) hv6 (hr7.1 e rfl)
                | Ok v7 =>
                  reduce_try
                  obtain ⟨s7, hs7, hvv7⟩ := hr7.2 v7 rfl
                  have hv7 : val.val = ((((((s1 ++ s2) ++ s3) ++ s4) ++ s5) ++ s6) ++ s7) ++ w7.val := by rw [hv6, hvv7]; simp
                  step with item_post (ArrayU8N.decodes 32#usize) (ArrayU8N.errors 32#usize) w7 as ⟨ r8, w8, hr8 ⟩
                  cases r8 with
                  | Err e => reduce_try; intro e' he; cases he; exact ListError.of_item hr (by simp) hv7 (hr8.1 e rfl)
                  | Ok v8 =>
                    reduce_try
                    obtain ⟨s8, hs8, hvv8⟩ := hr8.2 v8 rfl
                    have hv8 : val.val = (((((((s1 ++ s2) ++ s3) ++ s4) ++ s5) ++ s6) ++ s7) ++ s8) ++ w8.val := by rw [hv7, hvv8]; simp
                    step as ⟨ rc, hrc ⟩
                    rcases hrc with ⟨_, rfl⟩ | ⟨hne, got, rfl, hgot⟩
                    · reduce_try; intro e he; cases he
                    · reduce_try
                      intro e he
                      cases he
                      exact ListError.of_check hr (by simp [hv1, hs1]) hne hgot

/-- **`OptionalTrailing` returns an error of the list or of a field**: `u64` or `[u8; 32]`. -/
theorem OptionalTrailing.errors :
    ErrorsAs verif_example.OptionalTrailing.Insts.LibrlpDecodeRlpDecode
      (ListError [PayloadError (uintL 8), PayloadError IsCustom]) := by
  intro buf
  show verif_example.OptionalTrailing.Insts.LibrlpDecodeRlpDecode.decode buf ⦃ r _ => _ ⦄
  unfold verif_example.OptionalTrailing.Insts.LibrlpDecodeRlpDecode.decode
  step with decode_list_payload.listL_post buf as ⟨ r, buf1, hr ⟩
  cases r with
  | Err e => reduce_try; intro e' he; cases he; exact ListError.of_listL hr
  | Ok val =>
    reduce_try
    step with item_post U64.decodes U64.errors val as ⟨ r1, p1, hr1 ⟩
    cases r1 with
    | Err e => reduce_try; intro e' he; cases he; exact ListError.of_item hr (by simp) (s := []) rfl (hr1.1 e rfl)
    | Ok v1 =>
      reduce_try
      obtain ⟨s1, hs1, hvv1⟩ := hr1.2 v1 rfl
      have hv1 : val.val = s1 ++ p1.val := by simpa using hvv1
      have hpos : val.val ≠ [] := by simp [hv1, hs1]
      step as ⟨ b, hb ⟩
      by_cases h0 : p1.val = []
      · have : b = true := by rw [hb]; simp [Slice.length, h0]
        simp only [this, ↓reduceIte]
        step as ⟨ rc, hrc ⟩
        rcases hrc with ⟨_, rfl⟩ | ⟨hne, got, rfl, hgot⟩
        · reduce_try; intro e he; cases he
        · exact absurd h0 hne
      have : ¬ b = true := by rw [hb]; simpa [Slice.length] using h0
      simp only [this, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨c, tl, hc⟩ := List.exists_cons_of_ne_nil h0
      by_cases h2 : p1.len > 1#usize
      · simp only [h2, ↓reduceIte]
        step as ⟨ i, hi ⟩
        have hic : i = c := by simp [hi, hc]
        subst hic
        by_cases h80 : i = 128#u8
        · simp only [h80, ↓reduceIte]
          step as ⟨ p2, hp2, _ ⟩
          have hp2' : p2.val = tl := by rw [hp2, hc]; rfl
          have hsuf : ∃ s, val.val = s ++ p2.val := ⟨s1 ++ [i], by rw [hv1, hc, hp2']; simp⟩
          refine WP.spec_mono (root_stage.error (fun root => ⟨v1, none, root⟩) buf val p2 buf1 buf1.val hr hpos hsuf) ?_
          rintro ⟨r, rest'⟩ h e he
          exact h e he
        · rw [ite_eq_right h80]
          step with item_post U64.decodes U64.errors p1 as ⟨ r2, p2, hr2 ⟩
          cases r2 with
          | Err e => reduce_try; intro e' he; cases he; exact ListError.of_item hr (by simp) hv1 (hr2.1 e rfl)
          | Ok v2 =>
            reduce_try
            obtain ⟨s2, hs2, hvv2⟩ := hr2.2 v2 rfl
            have hsuf : ∃ s, val.val = s ++ p2.val := ⟨s1 ++ s2, by rw [hv1, hvv2]; simp⟩
            refine WP.spec_mono (root_stage.error (fun root => ⟨v1, some v2, root⟩) buf val p2 buf1 buf1.val hr hpos hsuf) ?_
            rintro ⟨r, rest'⟩ h e he
            exact h e he
      · rw [ite_eq_right h2]
        step with item_post U64.decodes U64.errors p1 as ⟨ r2, p2, hr2 ⟩
        cases r2 with
        | Err e => reduce_try; intro e' he; cases he; exact ListError.of_item hr (by simp) hv1 (hr2.1 e rfl)
        | Ok v2 =>
          reduce_try
          obtain ⟨s2, hs2, hvv2⟩ := hr2.2 v2 rfl
          have hsuf : ∃ s, val.val = s ++ p2.val := ⟨s1 ++ s2, by rw [hv1, hvv2]; simp⟩
          refine WP.spec_mono (root_stage.error (fun root => ⟨v1, some v2, root⟩) buf val p2 buf1 buf1.val hr hpos hsuf) ?_
          rintro ⟨r, rest'⟩ h e he
          exact h e he

/-- **`Wrapper` returns the errors of `u64`.** -/
theorem Wrapper.errors :
    ErrorsAs verif_example.Wrapper.Insts.LibrlpDecodeRlpDecode (PayloadError (uintL 8)) := by
  intro buf
  show verif_example.Wrapper.Insts.LibrlpDecodeRlpDecode.decode buf ⦃ r _ => _ ⦄
  unfold verif_example.Wrapper.Insts.LibrlpDecodeRlpDecode.decode
  step with U64.errors buf as ⟨ r, rest, hr ⟩
  cases r with
  | Err e => reduce_try; intro e' he; cases he; exact hr e rfl
  | Ok v => reduce_try; intro e he; cases he

/-- **`TaggedEnum` returns an error of the list, of its `u64` tag or of a field**, or a `Custom`
error after a tag that names no variant. -/
theorem TaggedEnum.errors :
    ErrorsAs verif_example.TaggedEnum.Insts.LibrlpDecodeRlpDecode
      (ListError [PayloadError (uintL 8), PayloadError IsCustom, PayloadError NoError]) := by
  intro buf
  show verif_example.TaggedEnum.Insts.LibrlpDecodeRlpDecode.decode buf ⦃ r _ => _ ⦄
  unfold verif_example.TaggedEnum.Insts.LibrlpDecodeRlpDecode.decode
  step with decode_list_payload.listL_post buf as ⟨ r, buf1, hr ⟩
  cases r with
  | Err e => reduce_try; intro e' he; cases he; exact ListError.of_listL hr
  | Ok val =>
    reduce_try
    step with WP.spec_and (item_post U64.decodes U64.errors val) (U64.stringL_ok val) as ⟨ r1, w1, hr1, hstr ⟩
    cases r1 with
    | Err e => reduce_try; intro e' he; cases he; exact ListError.of_item hr (by simp) (s := []) rfl (hr1.1 e rfl)
    | Ok v1 =>
      reduce_try
      obtain ⟨s1, hs1, hvv1⟩ := hr1.2 v1 rfl
      have hv1 : val.val = s1 ++ w1.val := by simpa using hvv1
      obtain ⟨dd, rr, hdd⟩ := hstr v1 rfl
      split
      · -- Empty
        step as ⟨ rc, hrc ⟩
        rcases hrc with ⟨_, rfl⟩ | ⟨hne, got, rfl, hgot⟩
        · reduce_try; intro e he; cases he
        · reduce_try
          intro e he
          cases he
          exact ListError.of_check hr (by simp [hv1, hs1]) hne hgot
      · -- variant
        step with item_post U64.decodes U64.errors w1 as ⟨ r2, w2, hr2 ⟩
        cases r2 with
        | Err e => reduce_try; intro e' he; cases he; exact ListError.of_item hr (by simp) hv1 (hr2.1 e rfl)
        | Ok v2 =>
          reduce_try
          obtain ⟨s2, hs2, hvv2⟩ := hr2.2 v2 rfl
          have hv2 : val.val = (s1 ++ s2) ++ w2.val := by rw [hv1, hvv2]; simp
          step with item_post (ArrayU8N.decodes 20#usize) (ArrayU8N.errors 20#usize) w2 as ⟨ r3, w3, hr3 ⟩
          cases r3 with
          | Err e => reduce_try; intro e' he; cases he; exact ListError.of_item hr (by simp) hv2 (hr3.1 e rfl)
          | Ok v3 =>
            reduce_try
            obtain ⟨s3, hs3, hvv3⟩ := hr3.2 v3 rfl
            have hv3 : val.val = ((s1 ++ s2) ++ s3) ++ w3.val := by rw [hv2, hvv3]; simp
            step as ⟨ rc, hrc ⟩
            rcases hrc with ⟨_, rfl⟩ | ⟨hne, got, rfl, hgot⟩
            · reduce_try; intro e he; cases he
            · reduce_try
              intro e he
              cases he
              exact ListError.of_check hr (by simp [hv1, hs1]) hne hgot
      · -- variant
        step with item_post U64.decodes U64.errors w1 as ⟨ r2, w2, hr2 ⟩
        cases r2 with
        | Err e => reduce_try; intro e' he; cases he; exact ListError.of_item hr (by simp) hv1 (hr2.1 e rfl)
        | Ok v2 =>
          reduce_try
          obtain ⟨s2, hs2, hvv2⟩ := hr2.2 v2 rfl
          have hv2 : val.val = (s1 ++ s2) ++ w2.val := by rw [hv1, hvv2]; simp
          step with item_post VecU8.decodes VecU8.errors w2 as ⟨ r3, w3, hr3 ⟩
          cases r3 with
          | Err e => reduce_try; intro e' he; cases he; exact ListError.of_item hr (by simp) hv2 (hr3.1 e rfl)
          | Ok v3 =>
            reduce_try
            obtain ⟨s3, hs3, hvv3⟩ := hr3.2 v3 rfl
            have hv3 : val.val = ((s1 ++ s2) ++ s3) ++ w3.val := by rw [hv2, hvv3]; simp
            step as ⟨ rc, hrc ⟩
            rcases hrc with ⟨_, rfl⟩ | ⟨hne, got, rfl, hgot⟩
            · reduce_try; intro e he; cases he
            · reduce_try
              intro e he
              cases he
              exact ListError.of_check hr (by simp [hv1, hs1]) hne hgot
      · -- unknown tag
        obtain ⟨a, ha⟩ := new_display_ok U64.Insts.CoreFmtDisplay v1
        simp only [ha, bind_ok]
        obtain ⟨a1, ha1⟩ := arguments_new_ok (Array.make 25#usize _ _) (Array.make 1#usize [a] _)
        rw [ha1]
        simp only [bind_ok]
        obtain ⟨str, hs⟩ := format_ok a1
        simp only [hs, core.hint.must_use, bind_ok, WP.spec_ok, WP.uncurry'_pair]
        intro e he
        cases he
        exact ListError.of_item hr (by simp) (s := []) rfl (PayloadError.of_ok (check := IsCustom) hdd ⟨_, rfl⟩)

end Librlp.Proofs
