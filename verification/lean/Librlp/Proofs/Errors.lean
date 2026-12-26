module
public import Librlp.Proofs.RoundTrip
@[expose] public section

/-!
# Which error a decoder returns

`X.decodes` says when a decoder fails, but not with which error. The theorems here say which one.
A byte string is read first: an error of its header is the error of `Header::decode`, and a list
gives `UnexpectedList` (`stringL`). Then each type checks the payload. An integer rejects a leading
zero with `LeadingZero`, and more bytes than it holds with `Overflow` (`uintL`). `bool`, `()`,
`[u8; N]` and `String` reject a payload with a `Custom` error. `decode_exact` returns the error of
the decoder, or `TrailingBytes` with the number of bytes after the item.
-/

open Aeneas Aeneas.Std Result
open EthLib.Serialization.Rlp
open librlp
open Librlp.StdModel (byte u8 byteArray)

namespace Librlp.Proofs

/-- The byte string at the front of `l`: its payload and the bytes after it, or the error of its
header, or `UnexpectedList` for a list. -/
def stringL (l : List Std.U8) : Except error.RlpError (List Std.U8 × List Std.U8) :=
  match headL l with
  | .error e => .error e
  | .ok (true, _, _) => .error .UnexpectedList
  | .ok (false, k, len) => .ok ((l.drop k).take len, l.drop (k + len))

/-- `e` is the error of a decoder that reads a byte string, then checks its payload with `check`. -/
def PayloadError (check : List Std.U8 → error.RlpError → Prop) (l : List Std.U8)
    (e : error.RlpError) : Prop :=
  match stringL l with
  | .error e' => e = e'
  | .ok (d, _) => check d e

/-- The error of an integer of at most `m` bytes on the payload `d`: `LeadingZero` for a first
byte 0, and `Overflow` for more than `m` bytes. -/
def uintL (m : Nat) (d : List Std.U8) (e : error.RlpError) : Prop :=
  (d.head? = some 0#u8 ∧ e = .LeadingZero) ∨ (d.head? ≠ some 0#u8 ∧ m < d.length ∧ e = .Overflow)

/-- Any `Custom` error. -/
def IsCustom (_ : List Std.U8) (e : error.RlpError) : Prop := ∃ msg, e = .Custom msg

/-- No error: the payload is never rejected. -/
def NoError (_ : List Std.U8) (_ : error.RlpError) : Prop := False

/-- **Every error of `inst` is one that `err` allows**, for every input. -/
def ErrorsAs {T : Type} (inst : decode.RlpDecode T) (err : List Std.U8 → error.RlpError → Prop) :
    Prop :=
  ∀ buf, inst.decode buf ⦃ r _ => ∀ e, r = .Err e → err buf.val e ⦄

/-- What `decode_string_payload` gives, as `stringL` reads it: the payload and the rest, or the
error. -/
theorem decode_string_payload.stringL_post (buf : Slice Std.U8) :
    decode.decode_string_payload buf ⦃ r rest =>
      match r with
      | .Ok d => stringL buf.val = .ok (d.val, rest.val)
      | .Err e => stringL buf.val = .error e ⦄ := by
  unfold decode.decode_string_payload
  step as ⟨ b, hb ⟩
  rcases hs : buf.val with _ | ⟨c, tl⟩
  · have : b = true := by rw [hb]; simp [Slice.length, hs]
    simp [this, stringL, headL]
  · have : ¬ b = true := by rw [hb]; simp [Slice.length, hs]
    simp only [this, Bool.false_eq_true, ↓reduceIte]
    step as ⟨ first, hfirst ⟩
    have hic : first = c := by simp [hfirst, hs]
    subst hic
    by_cases h80 : first < 128#u8
    · have h80' : first.val < 0x80 := by scalar_tac
      simp only [h80, ↓reduceIte]
      step as ⟨ d, rest, _, _, hd, hrest ⟩
      simp [stringL, headL, h80', hd, hrest, hs]
    · have h80' : ¬ first.val < 0x80 := by scalar_tac
      simp only [h80, ↓reduceIte]
      step as ⟨ r, buf1, hr ⟩
      unfold HeadPost at hr
      rw [hs] at hr
      match hh : headL (first :: tl) with
      | .error e =>
        rw [hh] at hr
        obtain ⟨rfl, rfl⟩ := hr
        reduce_try
        simp [stringL, hh]
      | .ok (list, k, len) =>
        rw [hh] at hr
        obtain ⟨h, rfl, hlist, hlen, hbuf1⟩ := hr
        reduce_try
        by_cases hl : h.list = true
        · simp only [hl, ↓reduceIte]
          reduce_try
          simp [stringL, hh, ← hlist, hl]
        · simp only [hl, Bool.false_eq_true, ↓reduceIte]
          have hle : len ≤ (first :: tl).length - k := by
            rcases headL_ok hh with ⟨-, rfl, rfl, c, tl', hc, -⟩ | ⟨kind, -, -, -, -, hle, -⟩
            · simp
            · simpa using hle
          have hb1 : h.payload_length.val ≤ buf1.length := by
            show _ ≤ buf1.val.length
            rw [hbuf1, List.length_drop, hlen]; exact hle
          step as ⟨ d, rest, _, _, hd, hrest ⟩
          have hlist' : list = false := by rw [← hlist]; simpa using hl
          simp [stringL, hh, hlist', hd, hrest, hbuf1, hlen]

/-- **`decode_string_payload` returns the error of `stringL`.** -/
theorem decode_string_payload.error (buf : Slice Std.U8) :
    decode.decode_string_payload buf ⦃ r _ =>
      ∀ e, r = .Err e → stringL buf.val = .error e ⦄ := by
  have := decode_string_payload.stringL_post buf
  refine WP.spec_mono this ?_
  rintro ⟨r, rest⟩ h e he
  simp only [WP.uncurry'] at h
  subst he
  exact h

/-- A header error is a payload error, whatever the check. -/
theorem PayloadError.of_err {check : List Std.U8 → error.RlpError → Prop} {l : List Std.U8}
    {e : error.RlpError} (h : stringL l = .error e) : PayloadError check l e := by
  unfold PayloadError
  rw [h]

/-- The error of the check on the payload is a payload error. -/
theorem PayloadError.of_ok {check : List Std.U8 → error.RlpError → Prop} {l d rest : List Std.U8}
    {e : error.RlpError} (h : stringL l = .ok (d, rest)) (hc : check d e) :
    PayloadError check l e := by
  unfold PayloadError
  rw [h]
  exact hc

/-- A `Custom` error on a payload that the byte string holds is a payload error. -/
theorem PayloadError.custom {l d rest : List Std.U8} (h : stringL l = .ok (d, rest))
    (msg : String) : PayloadError IsCustom l (.Custom msg) :=
  PayloadError.of_ok h ⟨msg, rfl⟩

/-- **`decode_uint_from_payload` returns `uintL`.** -/
theorem uint_from_payload.error (max : Std.Usize) (d : Slice Std.U8) (hm : max.val ≤ 16) :
    decode.decode_uint_from_payload max d ⦃ r =>
      ∀ e, r = .Err e → uintL max.val d.val e ⦄ := by
  by_cases hgood : (∀ b ∈ d.val.head?, b.val ≠ 0) ∧ d.val.length ≤ max.val
  · refine WP.spec_mono (uint_from_payload.spec max d hm) ?_
    intro r h e he
    subst he
    exact absurd hgood h
  · unfold decode.decode_uint_from_payload
    step as ⟨ b, hb ⟩
    rcases hs : d.val with _ | ⟨c, tl⟩
    · exact absurd (by simp [hs]) hgood
    · have : ¬ b = true := by rw [hb]; simp [Slice.length, hs]
      simp only [this, Bool.false_eq_true, ↓reduceIte]
      step as ⟨ i, hi ⟩
      have hic : i = c := by simp [hi, hs]
      subst hic
      by_cases h0 : i = 0#u8
      · simp [h0, uintL]
      have h0' : ¬ i.val = 0 := by scalar_tac
      simp only [h0, ↓reduceIte]
      by_cases hbig : d.len > max
      · have hl : max.val < (i :: tl).length := by
          have := Slice.len_val d
          rw [Slice.length, hs] at this
          scalar_tac
        simp only [hbig, ↓reduceIte, WP.spec_ok]
        intro e he
        cases he
        right
        refine ⟨by simpa using h0', hl, rfl⟩
      · exfalso
        apply hgood
        refine ⟨by simpa [hs] using h0', ?_⟩
        have := Slice.len_val d
        rw [Slice.length, hs] at this
        rw [hs]
        scalar_tac

/-- **`Vec<u8>` fails only on the byte string.** -/
theorem VecU8.errors :
    ErrorsAs alloc.vec.VecU8.Insts.LibrlpDecodeRlpDecode (PayloadError NoError) := by
  intro buf
  show alloc.vec.VecU8.Insts.LibrlpDecodeRlpDecode.decode buf ⦃ r _ => _ ⦄
  unfold alloc.vec.VecU8.Insts.LibrlpDecodeRlpDecode.decode
  step with decode_string_payload.stringL_post buf as ⟨ r, rest, hr ⟩
  cases r with
  | Err e =>
    reduce_try
    intro e' he
    cases he
    exact PayloadError.of_err hr
  | Ok d =>
    reduce_try
    step with alloc.slice.Slice.to_vec_spec core.clone.CloneU8 d (fun _ _ => rfl) as ⟨ v, hv ⟩
    intro e he
    cases he

/-- **`u8` returns `LeadingZero` or `Overflow` on its payload.** -/
theorem U8.errors : ErrorsAs U8.Insts.LibrlpDecodeRlpDecode (PayloadError (uintL 1)) := by
  intro buf
  show U8.Insts.LibrlpDecodeRlpDecode.decode buf ⦃ r _ => _ ⦄
  unfold U8.Insts.LibrlpDecodeRlpDecode.decode
  step with decode_string_payload.stringL_post buf as ⟨ r, rest, hr ⟩
  cases r with
  | Err e =>
    reduce_try
    intro e' he
    cases he
    exact PayloadError.of_err hr
  | Ok d =>
    reduce_try
    step with uint_from_payload.error 1#usize d (by decide) as ⟨ r1, hr1 ⟩
    cases r1 with
    | Err e =>
      reduce_try
      intro e' he
      cases he
      exact PayloadError.of_ok hr (hr1 e rfl)
    | Ok v =>
      reduce_try
      simp only [lift, bind_ok, WP.spec_ok, WP.uncurry'_pair]
      intro e he
      cases he

/-- **`u16` returns `LeadingZero` or `Overflow` on its payload.** -/
theorem U16.errors : ErrorsAs U16.Insts.LibrlpDecodeRlpDecode (PayloadError (uintL 2)) := by
  intro buf
  show U16.Insts.LibrlpDecodeRlpDecode.decode buf ⦃ r _ => _ ⦄
  unfold U16.Insts.LibrlpDecodeRlpDecode.decode
  step with decode_string_payload.stringL_post buf as ⟨ r, rest, hr ⟩
  cases r with
  | Err e =>
    reduce_try
    intro e' he
    cases he
    exact PayloadError.of_err hr
  | Ok d =>
    reduce_try
    step with uint_from_payload.error 2#usize d (by decide) as ⟨ r1, hr1 ⟩
    cases r1 with
    | Err e =>
      reduce_try
      intro e' he
      cases he
      exact PayloadError.of_ok hr (hr1 e rfl)
    | Ok v =>
      reduce_try
      simp only [lift, bind_ok, WP.spec_ok, WP.uncurry'_pair]
      intro e he
      cases he

/-- **`u32` returns `LeadingZero` or `Overflow` on its payload.** -/
theorem U32.errors : ErrorsAs U32.Insts.LibrlpDecodeRlpDecode (PayloadError (uintL 4)) := by
  intro buf
  show U32.Insts.LibrlpDecodeRlpDecode.decode buf ⦃ r _ => _ ⦄
  unfold U32.Insts.LibrlpDecodeRlpDecode.decode
  step with decode_string_payload.stringL_post buf as ⟨ r, rest, hr ⟩
  cases r with
  | Err e =>
    reduce_try
    intro e' he
    cases he
    exact PayloadError.of_err hr
  | Ok d =>
    reduce_try
    step with uint_from_payload.error 4#usize d (by decide) as ⟨ r1, hr1 ⟩
    cases r1 with
    | Err e =>
      reduce_try
      intro e' he
      cases he
      exact PayloadError.of_ok hr (hr1 e rfl)
    | Ok v =>
      reduce_try
      simp only [lift, bind_ok, WP.spec_ok, WP.uncurry'_pair]
      intro e he
      cases he

/-- **`u64` returns `LeadingZero` or `Overflow` on its payload.** -/
theorem U64.errors : ErrorsAs U64.Insts.LibrlpDecodeRlpDecode (PayloadError (uintL 8)) := by
  intro buf
  show U64.Insts.LibrlpDecodeRlpDecode.decode buf ⦃ r _ => _ ⦄
  unfold U64.Insts.LibrlpDecodeRlpDecode.decode
  step with decode_string_payload.stringL_post buf as ⟨ r, rest, hr ⟩
  cases r with
  | Err e =>
    reduce_try
    intro e' he
    cases he
    exact PayloadError.of_err hr
  | Ok d =>
    reduce_try
    step with uint_from_payload.error 8#usize d (by decide) as ⟨ r1, hr1 ⟩
    cases r1 with
    | Err e =>
      reduce_try
      intro e' he
      cases he
      exact PayloadError.of_ok hr (hr1 e rfl)
    | Ok v =>
      reduce_try
      simp only [lift, bind_ok, WP.spec_ok, WP.uncurry'_pair]
      intro e he
      cases he

/-- **`u128` returns `LeadingZero` or `Overflow` on its payload.** -/
theorem U128.errors : ErrorsAs U128.Insts.LibrlpDecodeRlpDecode (PayloadError (uintL 16)) := by
  intro buf
  show U128.Insts.LibrlpDecodeRlpDecode.decode buf ⦃ r _ => _ ⦄
  unfold U128.Insts.LibrlpDecodeRlpDecode.decode
  step with decode_string_payload.stringL_post buf as ⟨ r, rest, hr ⟩
  cases r with
  | Err e =>
    reduce_try
    intro e' he
    cases he
    exact PayloadError.of_err hr
  | Ok d =>
    reduce_try
    step with uint_from_payload.error 16#usize d (by decide) as ⟨ r1, hr1 ⟩
    cases r1 with
    | Err e =>
      intro e' he
      cases he
      exact PayloadError.of_ok hr (hr1 e rfl)
    | Ok v =>
      intro e he
      cases he

/-- **`usize` returns `LeadingZero` or `Overflow` on its payload**, on a 64-bit target. -/
theorem Usize.errors (h64 : System.Platform.numBits = 64) :
    ErrorsAs Usize.Insts.LibrlpDecodeRlpDecode (PayloadError (uintL 8)) := by
  have _ := h64
  intro buf
  show Usize.Insts.LibrlpDecodeRlpDecode.decode buf ⦃ r _ => _ ⦄
  unfold Usize.Insts.LibrlpDecodeRlpDecode.decode
  step with decode_string_payload.stringL_post buf as ⟨ r, rest, hr ⟩
  cases r with
  | Err e =>
    reduce_try
    intro e' he
    cases he
    exact PayloadError.of_err hr
  | Ok d =>
    reduce_try
    step with uint_from_payload.error 8#usize d (by decide) as ⟨ r1, hr1 ⟩
    cases r1 with
    | Err e =>
      reduce_try
      intro e' he
      cases he
      exact PayloadError.of_ok hr (hr1 e rfl)
    | Ok v =>
      reduce_try
      simp only [lift, bind_ok, WP.spec_ok, WP.uncurry'_pair]
      intro e he
      cases he

/-- **`bool` returns a `Custom` error on its payload.** -/
theorem Bool.errors : ErrorsAs Bool.Insts.LibrlpDecodeRlpDecode (PayloadError IsCustom) := by
  intro buf
  show Bool.Insts.LibrlpDecodeRlpDecode.decode buf ⦃ r _ => _ ⦄
  unfold Bool.Insts.LibrlpDecodeRlpDecode.decode
  step with decode_string_payload.stringL_post buf as ⟨ r, rest, hr ⟩
  cases r with
  | Err e =>
    reduce_try
    intro e' he
    cases he
    exact PayloadError.of_err hr
  | Ok d =>
    reduce_try
    simp only [alloc.string.String.Insts.CoreConvertFromShared0Str.from, string_of_toStr,
      bind_ok]
    step as ⟨ b, hb ⟩
    by_cases h0 : d.val = []
    · have : b = true := by rw [hb]; simp [Slice.length, h0]
      simp only [this, ↓reduceIte]
      reduce_try
      intro e he
      cases he
    · have : ¬ b = true := by rw [hb]; simpa [Slice.length] using h0
      simp only [this, Bool.false_eq_true, ↓reduceIte]
      have hdl := Slice.len_val d
      by_cases h1 : d.len = 1#usize
      · simp only [h1, ↓reduceIte]
        obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp (show d.val.length = 1 by scalar_tac)
        step as ⟨ i, hi ⟩
        have hix : i = x := by simp [hi, hx]
        subst hix
        by_cases h2 : i = 1#u8
        · simp only [h2, ↓reduceIte]
          reduce_try
          intro e he
          cases he
        · simp only [h2, ↓reduceIte]
          reduce_try
          intro e he
          cases he
          exact PayloadError.custom hr _
      · simp only [h1, ↓reduceIte]
        reduce_try
        intro e he
        cases he
        exact PayloadError.custom hr _

/-- **`()` returns a `Custom` error on its payload.** -/
theorem Unit.errors : ErrorsAs Tuple.Insts.LibrlpDecodeRlpDecode (PayloadError IsCustom) := by
  intro buf
  show Tuple.Insts.LibrlpDecodeRlpDecode.decode buf ⦃ r _ => _ ⦄
  unfold Tuple.Insts.LibrlpDecodeRlpDecode.decode
  step with decode_string_payload.stringL_post buf as ⟨ r, rest, hr ⟩
  cases r with
  | Err e =>
    reduce_try
    intro e' he
    cases he
    exact PayloadError.of_err hr
  | Ok d =>
    reduce_try
    simp only [alloc.string.String.Insts.CoreConvertFromShared0Str.from, string_of_toStr,
      bind_ok]
    step as ⟨ b, hb ⟩
    by_cases h0 : d.val = []
    · have : b = true := by rw [hb]; simp [Slice.length, h0]
      simp only [this, ↓reduceIte]
      reduce_try
      intro e he
      cases he
    · have : ¬ b = true := by rw [hb]; simpa [Slice.length] using h0
      simp only [this, Bool.false_eq_true, ↓reduceIte]
      reduce_try
      intro e he
      cases he
      exact PayloadError.custom hr _

/-- **`[u8; N]` returns a `Custom` error on its payload.** -/
theorem ArrayU8N.errors (N : Std.Usize) :
    ErrorsAs (ArrayU8N.Insts.LibrlpDecodeRlpDecode N) (PayloadError IsCustom) := by
  intro buf
  show ArrayU8N.Insts.LibrlpDecodeRlpDecode.decode N buf ⦃ r _ => _ ⦄
  unfold ArrayU8N.Insts.LibrlpDecodeRlpDecode.decode
  step with decode_string_payload.stringL_post buf as ⟨ r, rest, hr ⟩
  cases r with
  | Err e =>
    reduce_try
    intro e' he
    cases he
    exact PayloadError.of_err hr
  | Ok d =>
    reduce_try
    have hdl := Slice.len_val d
    by_cases h1 : d.len = N
    · have : ¬ (d.len != N) = true := by simp [h1]
      rw [ite_eq_right this]
      have hd : d.val.length = N.val := by rw [← h1]; exact hdl.symm
      step as ⟨ s, back, hs, hback ⟩
      have hsl : s.length = d.length := by
        show s.val.length = d.val.length
        rw [hs, hd]
        exact (Array.repeat N 0#u8).property
      step as ⟨ s1, hs1 ⟩
      intro e he
      cases he
    · have : (d.len != N) = true := by simpa using h1
      rw [ite_eq_left this]
      obtain ⟨a, ha⟩ := new_display_ok Usize.Insts.CoreFmtDisplay N
      obtain ⟨a1, ha1⟩ := new_display_ok Usize.Insts.CoreFmtDisplay d.len
      simp only [ha, ha1, bind_ok]
      obtain ⟨a2, ha2⟩ := arguments_new_ok (Array.make 26#usize _ _) (Array.make 2#usize [a, a1] _)
      rw [ha2]
      simp only [bind_ok]
      obtain ⟨s, hs⟩ := format_ok a2
      simp only [hs, core.hint.must_use, bind_ok, WP.spec_ok, WP.uncurry'_pair]
      intro e he
      cases he
      exact PayloadError.custom hr _

/-- **`String` returns a `Custom` error on its payload.** -/
theorem String.errors :
    ErrorsAs alloc.string.String.Insts.LibrlpDecodeRlpDecode (PayloadError IsCustom) := by
  intro buf
  show alloc.string.String.Insts.LibrlpDecodeRlpDecode.decode buf ⦃ r _ => _ ⦄
  unfold alloc.string.String.Insts.LibrlpDecodeRlpDecode.decode
  step with decode_string_payload.stringL_post buf as ⟨ r, rest, hr ⟩
  cases r with
  | Err e =>
    reduce_try
    intro e' he
    cases he
    exact PayloadError.of_err hr
  | Ok d =>
    reduce_try
    step with alloc.slice.Slice.to_vec_spec core.clone.CloneU8 d (fun _ _ => rfl) as ⟨ v, hv ⟩
    have hd : v.val = d.val := by rw [hv]; rfl
    cases hu : String.fromUTF8? (byteArray d.val) with
    | some s =>
      have hf : alloc.string.String.from_utf8 v = ok (.Ok s) := by
        unfold alloc.string.String.from_utf8 StdModel.from_utf8
        rw [hd, hu]
        rfl
      rw [hf]
      simp only [bind_ok, core.result.Result.map_err, WP.spec_ok, WP.uncurry'_pair]
      intro e he
      cases he
    | none =>
      obtain ⟨e, hf⟩ : ∃ e, alloc.string.String.from_utf8 v = ok (.Err e) := ⟨⟨v⟩, by
        unfold alloc.string.String.from_utf8 StdModel.from_utf8
        rw [hd, hu]
        rfl⟩
      rw [hf]
      simp only [bind_ok, utf8_map_err, WP.spec_ok, WP.uncurry'_pair]
      intro e' he
      cases he
      exact PayloadError.custom hr _

/-- **`decode_exact` returns the error of the decoder, or `TrailingBytes`** with the number of
bytes after an item that the decoder accepts. -/
theorem ErrorsAs.decode_exact {T : Type} {inst : decode.RlpDecode T}
    {err : List Std.U8 → error.RlpError → Prop} (h : ErrorsAs inst err) (buf : Slice Std.U8) :
    decode.decode_exact inst buf ⦃ r =>
      ∀ e, r = .Err e → err buf.val e ∨
        ∃ v rest n, inst.decode buf = ok (.Ok v, rest) ∧ rest.val ≠ [] ∧
          n.val = rest.val.length ∧ e = .TrailingBytes n ⦄ := by
  obtain ⟨⟨r, rest⟩, heq, hpost⟩ := eq_ok_of_spec (h buf)
  unfold decode.decode_exact
  rw [heq, bind_ok]
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    exact hpost e rfl
  | Ok v =>
    simp [core.result.Result.Insts.CoreOpsTry.branch]
    split
    · rw [WP.spec_ok]
      intro e he
      cases he
    · rename_i h0
      rw [WP.spec_ok]
      intro e he
      cases he
      right
      refine ⟨fun h => h0 ?_, rest.len, Slice.len_val rest, rfl⟩
      rw [h]
      rfl

end Librlp.Proofs
