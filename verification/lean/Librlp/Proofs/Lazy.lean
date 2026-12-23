module
public import Librlp.Proofs.Defs
@[expose] public section

/-!
# `RlpRef`

An `RlpRef` is one item of which only the header was read. `frame list d` is the bytes of an item
with the payload `d`: a byte string, or a list whose items are not looked at. `Framed r` says that
`r` is such an item. The functions that walk a list split its payload into frames.

If the payload is the encodings of some items, as in any list that EthLib encodes, those frames are
the items (`item_count.items`, `get.items`).
-/

open Aeneas Aeneas.Std Result
open EthLib.Serialization.Rlp
open librlp
open Librlp.StdModel (byte u8 byteArray)

set_option maxRecDepth 2048

namespace Librlp.Proofs

/-- An item with the payload `d`. -/
def frame (list : Bool) (d : List Std.U8) : List Std.U8 :=
  if list then hdr .list d.length ++ d else strEnc d

/-- `r` is one item: its raw bytes are its header and its payload, of at most 1 GiB. -/
def Framed (r : lazy.RlpRef) : Prop :=
  r.raw.val = frame r.list r.payload.val ∧ r.payload.val.length ≤ maxPayload

theorem frame_length_pos (list : Bool) (d : List Std.U8) : 1 ≤ (frame list d).length := by
  unfold frame
  split
  · have := hdr_length_pos .list d.length
    rw [List.length_append]; omega
  · exact List.length_pos_iff.mpr (strEnc_ne_nil d)

/-- The header of a frame. -/
theorem headL_frame {list : Bool} {d : List Std.U8} (hd : d.length ≤ maxPayload)
    (t : List Std.U8) :
    (list = false ∧ isLow d = true ∧ headL (frame list d ++ t) = .ok (false, 0, 1)) ∨
      ∃ kind, headL (frame list d ++ t) = .ok (list, (hdr kind d.length).length, d.length) ∧
        frame list d = hdr kind d.length ++ d := by
  cases list with
  | true => exact .inr ⟨.list, headL_list hd t, rfl⟩
  | false =>
    by_cases hl : isLow d = true
    · left
      refine ⟨rfl, hl, ?_⟩
      match d, hl with
      | [b], hl =>
        have hb : b.val < 0x80 := by simpa [isLow] using hl
        have hf : frame false [b] = [b] := by simp [frame, strEnc, hl]
        rw [hf]
        simp only [List.singleton_append, headL, hb, ↓reduceIte]
    · have hl' : isLow d = false := by simpa using hl
      exact .inr ⟨.bytes, headL_strEnc hl' hd t, strEnc_of_not_low hl'⟩

/-- Two frames at the front of the same bytes are the same. -/
theorem frame_prefix {a b : Bool} {d d' t t' : List Std.U8} (hd : d.length ≤ maxPayload)
    (hd' : d'.length ≤ maxPayload) (h : frame a d ++ t = frame b d' ++ t') :
    a = b ∧ d = d' ∧ t = t' := by
  have low : ∀ {l : List Std.U8}, isLow l = true → strEnc l = l := fun h => by simp [strEnc, h]
  rcases headL_frame (list := a) hd t with ⟨rfl, hl, h1⟩ | ⟨k, h1, he⟩ <;>
    rcases headL_frame (list := b) hd' t' with ⟨rfl, hl', h2⟩ | ⟨k', h2, he'⟩ <;>
    rw [h, h2] at h1 <;> simp only [Except.ok.injEq, Prod.mk.injEq] at h1
  · have e1 : frame false d = d := low hl
    have e2 : frame false d' = d' := low hl'
    rw [e1, e2] at h
    obtain ⟨h3, h4⟩ := List.append_inj h
      ((isLow_iff.mp hl).1.trans (isLow_iff.mp hl').1.symm)
    exact ⟨rfl, h3, h4⟩
  · have := hdr_length_pos k' d'.length
    omega
  · have := hdr_length_pos k d.length
    omega
  · obtain ⟨rfl, hk, hlen⟩ := h1
    rw [he, he', List.append_assoc, List.append_assoc] at h
    obtain ⟨-, h3⟩ := List.append_inj h hk.symm
    obtain ⟨h4, h5⟩ := List.append_inj h3 hlen.symm
    exact ⟨rfl, h4, h5⟩

/-! ## `new` and `new_exact` -/

/-- What `RlpRef::new` gives for the input `l`: the item at the front of it, or the error of its
header. In the second case there is no item there. -/
def RefPost (l : List Std.U8) (r : core.result.Result lazy.RlpRef error.RlpError) : Prop :=
  match r with
  | .Ok r => Framed r ∧ ∃ t, l = r.raw.val ++ t
  | .Err e => Spec.head (byteArray l) = .error e ∧
      ∀ list d t, d.length ≤ maxPayload → l ≠ frame list d ++ t

/-- An error of the header leaves no frame. -/
theorem no_frame {l : List Std.U8} {e : error.RlpError} (h : headL l = .error e) (list : Bool)
    (d t : List Std.U8) (hd : d.length ≤ maxPayload) : l ≠ frame list d ++ t := by
  rintro rfl
  rcases headL_frame hd t with ⟨-, -, h1⟩ | ⟨k, h1, -⟩ <;> rw [h] at h1 <;> cases h1

/-- **`RlpRef::new` reads the header that EthLib reads.** -/
@[step]
theorem ref_new.spec (s : Slice Std.U8) : lazy.RlpRef.new s ⦃ r => RefPost s.val r ⦄ := by
  unfold lazy.RlpRef.new
  step as ⟨ b, hb ⟩
  rcases hs : s.val with _ | ⟨c, tl⟩
  · have : b = true := by rw [hb]; simp [Slice.length, hs]
    simp only [this, ↓reduceIte, WP.spec_ok]
    have h : headL [] = .error .InputTooShort := rfl
    exact ⟨by rw [head_eq, h], no_frame h⟩
  · have : ¬ b = true := by rw [hb]; simp [Slice.length, hs]
    simp only [this, Bool.false_eq_true, ↓reduceIte]
    step as ⟨ first, hfirst ⟩
    have hic : first = c := by simp [hfirst, hs]
    subst hic
    by_cases h80 : first < 128#u8
    · have h80' : first.val < 0x80 := by scalar_tac
      simp only [h80, ↓reduceIte]
      step as ⟨ p, hp, _ ⟩
      have hp' : p.val = [first] := by rw [hp, slice_eq, hs]; rfl
      refine ⟨⟨?_, by
        show p.val.length ≤ _
        rw [hp']
        exact (by decide : 1 ≤ maxPayload)⟩, tl, ?_⟩
      · show p.val = strEnc p.val
        have hl : isLow [first] = true := decide_eq_true h80'
        rw [hp', strEnc, ite_eq_left hl]
      · show _ = p.val ++ tl
        rw [hp']; rfl
    · have h80' : ¬ first.val < 0x80 := by scalar_tac
      simp only [h80, ↓reduceIte]
      step as ⟨ r, rest, hr ⟩
      unfold HeadPost at hr
      rw [hs] at hr
      match hh : headL (first :: tl) with
      | .error e =>
        rw [hh] at hr
        obtain ⟨rfl, -⟩ := hr
        reduce_try
        exact ⟨by rw [head_eq, hh], no_frame hh⟩
      | .ok (list, k, len) =>
        rw [hh] at hr
        obtain ⟨h, rfl, hlist, hlen, hrest⟩ := hr
        rcases headL_ok hh with ⟨-, -, -, c, tl', hc, hlt⟩ |
          ⟨kind, hkind, hl, hk, hmax, hle, hlow⟩
        · cases hc
          exact absurd hlt h80'
        reduce_try
        have hsl : s.len.val = (first :: tl).length := by rw [Slice.len_val, Slice.length, hs]
        have hrl : rest.len.val = (first :: tl).length - k := by
          rw [Slice.len_val, Slice.length, hrest, List.length_drop]
        have hkl : k + len ≤ (first :: tl).length := by
          rw [List.length_drop] at hle
          have := congrArg List.length hl
          rw [List.length_append] at this
          have := hdr_length_pos kind len
          omega
        step as ⟨ hl1, hhl1 ⟩
        have hk1 : hl1.val = k := by omega
        step as ⟨ total, htotal ⟩
        have ht : total.val = k + len := by omega
        have hn : ¬ s.len < total := fun h => by
          have := (UScalar.lt_equiv _ _).mp h
          omega
        simp only [hn, ↓reduceIte]
        step as ⟨ p, hp, _ ⟩
        step as ⟨ raw, hraw, _ ⟩
        have hp' : p.val = ((first :: tl).drop k).take len := by
          rw [hp, hs, slice_eq, hk1, ht, List.drop_take, Nat.add_sub_cancel_left]
        have hpl : p.val.length = len := by rw [hp', List.length_take]; omega
        have hraw' : raw.val = hdr kind len ++ p.val := by
          rw [hraw, hs, slice_eq, List.drop_zero, ht, hp', List.take_add]
          congr 1
          conv_lhs => rw [hl]
          exact List.take_left' hk.symm
        refine ⟨⟨?_, by show p.val.length ≤ _; omega⟩, (first :: tl).drop (k + len), ?_⟩
        · show raw.val = frame h.list p.val
          rw [hraw', hlist, hkind, ← hpl]
          cases kind with
          | list => rfl
          | bytes =>
            show _ = strEnc p.val
            rw [strEnc_of_not_low (by rw [hp']; exact hlow rfl)]
        · show _ = raw.val ++ _
          rw [hraw, hs, slice_eq, List.drop_zero, ht, List.take_append_drop]

/-- **`RlpRef::new_exact` accepts exactly one item**, and nothing after it. -/
theorem ref_new_exact.spec (s : Slice Std.U8) : lazy.RlpRef.new_exact s ⦃ r =>
    match r with
    | .Ok r => Framed r ∧ s.val = r.raw.val
    | .Err _ => ∀ list d, d.length ≤ maxPayload → s.val ≠ frame list d ⦄ := by
  unfold lazy.RlpRef.new_exact
  step as ⟨ r, hr ⟩
  cases r with
  | Err e =>
    reduce_try
    intro list d hd h
    exact hr.2 list d [] hd (by simpa using h)
  | Ok r =>
    reduce_try
    obtain ⟨hf, t, ht⟩ := hr
    have hl := congrArg List.length ht
    rw [List.length_append] at hl
    have hsl : s.len.val = s.val.length := Slice.len_val s
    have hrl : r.raw.len.val = r.raw.val.length := Slice.len_val r.raw
    step as ⟨ n, hn ⟩
    split
    · rename_i h0
      rw [WP.spec_ok]
      have : t = [] := List.length_eq_zero_iff.mp (by omega)
      rw [this, List.append_nil] at ht
      exact ⟨hf, ht⟩
    · rename_i h0
      rw [WP.spec_ok]
      intro list d hd h
      obtain ⟨-, -, h1⟩ := frame_prefix hf.2 hd (t := t) (t' := [])
        (by rw [← hf.1, ← ht, h, List.append_nil])
      rw [h1, List.length_nil] at hl
      exact h0 (by omega)

/-- **`RlpRef::as_bytes`** gives the payload of a byte string, and an error for a list. -/
theorem ref_as_bytes.spec (r : lazy.RlpRef) :
    lazy.RlpRef.as_bytes r = ok (if r.list then .Err .UnexpectedList else .Ok r.payload) := by
  unfold lazy.RlpRef.as_bytes
  cases r.list <;> rfl

/-- **`RlpRef::decode` is `decode_exact` of the bytes of the item**, so EthLib's typed decoder. -/
theorem ref_decode.spec {T : Type} {c : Codec T} {inst : decode.RlpDecode T} (h : Decodes c inst)
    (r : lazy.RlpRef) : lazy.RlpRef.decode inst r ⦃ x => ExactPost c r.raw.val x ⦄ :=
  h.decode_exact r.raw

/-! ## Walking a list -/

/-- The bytes of some references, one after another. -/
def raws (rs : List lazy.RlpRef) : List Std.U8 := (rs.map (·.raw.val)).flatten

/-- The payload `p` splits into the items `rs`. -/
def Frames (p : List Std.U8) (rs : List lazy.RlpRef) : Prop :=
  p = raws rs ∧ ∀ r ∈ rs, Framed r

theorem raws_cons (r : lazy.RlpRef) (rs : List lazy.RlpRef) :
    raws (r :: rs) = r.raw.val ++ raws rs := rfl

/-- The first of the items is the one that `new` reads. -/
theorem Frames.cons_inv {p t : List Std.U8} {r x : lazy.RlpRef} {rs : List lazy.RlpRef}
    (h : Frames p (x :: rs)) (hr : Framed r) (hp : p = r.raw.val ++ t) :
    x.raw.val = r.raw.val ∧ Frames t rs := by
  obtain ⟨h1, h2⟩ := h
  have hx := h2 x (by simp)
  rw [raws_cons] at h1
  obtain ⟨h3, h4, h5⟩ := frame_prefix hx.2 hr.2 (by rw [← hx.1, ← hr.1, ← h1, hp])
  refine ⟨by rw [hx.1, hr.1, h3, h4], h5.symm, fun y hy => h2 y (by simp [hy])⟩

theorem Frames.ne_nil {p : List Std.U8} {x : lazy.RlpRef} {rs : List lazy.RlpRef}
    (h : Frames p (x :: rs)) : p ≠ [] := by
  intro h0
  have hx := h.2 x (by simp)
  have h1 := h.1
  rw [raws_cons, h0, hx.1] at h1
  have := frame_length_pos x.list x.payload.val
  rw [(List.append_eq_nil_iff.mp h1.symm).1] at this
  simp at this

/-- Reading one item of the payload, from `pos` on. -/
theorem drop_step {p t : List Std.U8} {r : lazy.RlpRef} {pos : Nat} (hpos : pos ≤ p.length)
    (ht : p.drop pos = r.raw.val ++ t) :
    t = p.drop (pos + r.raw.val.length) ∧ pos + r.raw.val.length ≤ p.length := by
  have h1 := congrArg List.length ht
  rw [List.length_drop, List.length_append] at h1
  refine ⟨?_, by omega⟩
  rw [← List.drop_drop, ht, List.drop_left' rfl]

/-- The loop of `item_count` counts the items from `pos` on. -/
theorem count_items_loop.spec (p : Slice Std.U8) (n : Nat) (pos count : Std.Usize)
    (hn : p.val.length - pos.val ≤ n) (hpos : pos.val ≤ p.val.length)
    (hc : count.val ≤ pos.val) :
    lazy.count_items_loop p pos count ⦃ r =>
      match r with
      | .Ok k => ∃ rs, Frames (p.val.drop pos.val) rs ∧ k.val = count.val + rs.length
      | .Err _ => ∀ rs, ¬ Frames (p.val.drop pos.val) rs ⦄ := by
  have hpl : p.len.val = p.val.length := Slice.len_val p
  induction n generalizing pos count with
  | zero =>
    have hlt : ¬ pos < p.len := by scalar_tac
    rw [lazy.count_items_loop]
    simp only [hlt, ↓reduceIte, WP.spec_ok]
    exact ⟨[], ⟨List.drop_of_length_le (by omega), by simp⟩, rfl⟩
  | succ n ih =>
    rw [lazy.count_items_loop]
    by_cases hlt : pos < p.len
    · have hlt' : pos.val < p.val.length := by scalar_tac
      simp only [hlt, ↓reduceIte]
      step as ⟨ s, hs, _ ⟩
      step as ⟨ r, hr ⟩
      rw [hs] at hr
      cases r with
      | Err e =>
        reduce_try
        intro rs hf
        match rs with
        | [] =>
          have := congrArg List.length hf.1
          rw [List.length_drop] at this
          simp [raws] at this
          omega
        | x :: rs =>
          have hx := hf.2 x (by simp)
          exact hr.2 x.list x.payload.val (raws rs) hx.2 (by rw [← hx.1, ← raws_cons, ← hf.1])
      | Ok x =>
        reduce_try
        obtain ⟨hx, t, ht⟩ := hr
        obtain ⟨rfl, hle⟩ := drop_step hpos ht
        have hxl : x.raw.len.val = x.raw.val.length := Slice.len_val x.raw
        have hx1 : 1 ≤ x.raw.val.length := by rw [hx.1]; exact frame_length_pos _ _
        step as ⟨ pos1, hpos1 ⟩
        step as ⟨ count1, hcount1 ⟩
        rw [← hxl, ← hpos1] at ht hle
        step with ih pos1 count1 (by omega) hle (by omega) as ⟨ r, hr ⟩
        cases r with
        | Ok k =>
          obtain ⟨rs, hrs, hk⟩ := hr
          refine ⟨x :: rs, ⟨by rw [raws_cons, ← hrs.1]; exact ht, ?_⟩, by
            rw [hk, hcount1, List.length_cons]; omega⟩
          intro y hy
          rcases List.mem_cons.mp hy with rfl | hy
          · exact hx
          · exact hrs.2 y hy
        | Err e =>
          intro rs hf
          match rs with
          | [] =>
            have := congrArg List.length hf.1
            rw [List.length_drop] at this
            simp [raws] at this
            omega
          | y :: rs => exact hr rs (hf.cons_inv hx ht).2
    · have hge : p.val.length ≤ pos.val := by scalar_tac
      simp only [hlt, ↓reduceIte, WP.spec_ok]
      exact ⟨[], ⟨List.drop_of_length_le hge, by simp⟩, rfl⟩

/-- **`RlpRef::item_count`** is the number of items that the payload splits into, or an error if it
does not split into items, or if the item is not a list. -/
theorem ref_item_count.spec (r : lazy.RlpRef) : lazy.RlpRef.item_count r ⦃ x =>
    match x with
    | .Ok k => r.list = true ∧ ∃ rs, Frames r.payload.val rs ∧ k.val = rs.length
    | .Err _ => r.list = true → ∀ rs, ¬ Frames r.payload.val rs ⦄ := by
  unfold lazy.RlpRef.item_count
  cases hl : r.list with
  | false => simp
  | true =>
    simp only [↓reduceIte]
    unfold lazy.count_items
    step with count_items_loop.spec r.payload _ 0#usize 0#usize (Nat.le_refl _) (Nat.zero_le _)
      (Nat.le_refl _) as ⟨ x, hx ⟩
    have h0 : r.payload.val.drop (0#usize).val = r.payload.val := rfl
    cases x with
    | Ok k =>
      obtain ⟨rs, hrs, hk⟩ := hx
      exact ⟨rs, hrs, by rw [hk]; show 0 + _ = _; omega⟩
    | Err e => exact hx

/-- The loop of `get` walks to the item `index`, from the item `current` at `pos`. -/
theorem item_at_loop.spec (p : Slice Std.U8) (index : Std.Usize) (n : Nat)
    (pos current : Std.Usize) (hn : p.val.length - pos.val ≤ n) (hpos : pos.val ≤ p.val.length)
    (hc : current.val ≤ pos.val) (hi : current.val ≤ index.val) :
    lazy.item_at_loop p index pos current ⦃ r =>
      match r with
      | .Ok x => Framed x ∧ ∃ rs t, (∀ y ∈ rs, Framed y) ∧ current.val + rs.length = index.val ∧
          p.val.drop pos.val = raws rs ++ (x.raw.val ++ t)
      | .Err _ => ∀ rs x t, (∀ y ∈ rs, Framed y) → Framed x →
          current.val + rs.length = index.val →
          p.val.drop pos.val ≠ raws rs ++ (x.raw.val ++ t) ⦄ := by
  have hpl : p.len.val = p.val.length := Slice.len_val p
  -- No item is left.
  have hend : p.val.length ≤ pos.val → ∀ (rs : List lazy.RlpRef) (x : lazy.RlpRef) t, Framed x →
      p.val.drop pos.val ≠ raws rs ++ (x.raw.val ++ t) := by
    intro hge rs x t hx h
    rw [List.drop_of_length_le hge] at h
    have h1 := (List.append_eq_nil_iff.mp h.symm).2
    have h2 := (List.append_eq_nil_iff.mp h1).1
    have := frame_length_pos x.list x.payload.val
    rw [← hx.1, h2] at this
    simp at this
  induction n generalizing pos current with
  | zero =>
    have hlt : ¬ pos < p.len := by scalar_tac
    rw [lazy.item_at_loop]
    simp only [hlt, ↓reduceIte, WP.spec_ok]
    exact fun rs x t _ hx _ => hend (by omega) rs x t hx
  | succ n ih =>
    rw [lazy.item_at_loop]
    by_cases hlt : pos < p.len
    · have hlt' : pos.val < p.val.length := by scalar_tac
      simp only [hlt, ↓reduceIte]
      step as ⟨ s, hs, _ ⟩
      step as ⟨ r, hr ⟩
      rw [hs] at hr
      cases r with
      | Err e =>
        reduce_try
        intro rs x t hrs hx _ h
        match rs with
        | [] =>
          rw [show raws [] = [] from rfl, List.nil_append, hx.1] at h
          exact hr.2 _ _ t hx.2 h
        | y :: rs =>
          have hy := hrs y (by simp)
          rw [raws_cons, List.append_assoc, hy.1] at h
          exact hr.2 _ _ _ hy.2 h
      | Ok x =>
        reduce_try
        obtain ⟨hx, t, ht⟩ := hr
        by_cases heq : current = index
        · simp only [heq, ↓reduceIte, WP.spec_ok]
          exact ⟨hx, [], t, by simp, by simp, ht⟩
        · have hne : current.val < index.val := by scalar_tac
          simp only [heq, ↓reduceIte]
          obtain ⟨rfl, hle⟩ := drop_step hpos ht
          have hxl : x.raw.len.val = x.raw.val.length := Slice.len_val x.raw
          have hx1 : 1 ≤ x.raw.val.length := by rw [hx.1]; exact frame_length_pos _ _
          step as ⟨ pos1, hpos1 ⟩
          step as ⟨ cur1, hcur1 ⟩
          rw [← hxl, ← hpos1] at ht hle
          step with ih pos1 cur1 (by omega) hle (by omega) (by omega) (by
            intro hge rs x t hx h
            rw [List.drop_of_length_le hge] at h
            have h1 := (List.append_eq_nil_iff.mp h.symm).2
            have h2 := (List.append_eq_nil_iff.mp h1).1
            have := frame_length_pos x.list x.payload.val
            rw [← hx.1, h2] at this
            simp at this) as ⟨ r, hr ⟩
          cases r with
          | Ok y =>
            obtain ⟨hy, rs, t, hrs, hlen, h⟩ := hr
            refine ⟨hy, x :: rs, t, ?_, by rw [List.length_cons]; omega, ?_⟩
            · intro z hz
              rcases List.mem_cons.mp hz with rfl | hz
              · exact hx
              · exact hrs z hz
            · rw [ht, h, raws_cons, List.append_assoc]
          | Err e =>
            intro rs y t hrs hy hlen h
            match rs with
            | [] => simp at hlen; omega
            | z :: rs =>
              have hz := hrs z (by simp)
              rw [raws_cons, List.append_assoc] at h
              rw [ht, hx.1, hz.1] at h
              obtain ⟨-, -, h1⟩ := frame_prefix hx.2 hz.2 h
              rw [List.length_cons] at hlen
              exact hr rs y t (fun w hw => hrs w (by simp [hw])) hy (by omega) h1
    · have hge : p.val.length ≤ pos.val := by scalar_tac
      simp only [hlt, ↓reduceIte, WP.spec_ok]
      exact fun rs x t _ hx _ => hend hge rs x t hx

/-- **`RlpRef::get`** gives the item after the first `index` ones of the payload. If it fails, the
item is not a list, or no item comes after `index` well-formed ones. What follows the item is not
looked at. -/
theorem ref_get.spec (r : lazy.RlpRef) (index : Std.Usize) : lazy.RlpRef.get r index ⦃ x =>
    match x with
    | .Ok x => r.list = true ∧ Framed x ∧ ∃ rs t, (∀ y ∈ rs, Framed y) ∧ rs.length = index.val ∧
        r.payload.val = raws rs ++ (x.raw.val ++ t)
    | .Err _ => r.list = true → ∀ rs x t, (∀ y ∈ rs, Framed y) → Framed x →
        rs.length = index.val → r.payload.val ≠ raws rs ++ (x.raw.val ++ t) ⦄ := by
  unfold lazy.RlpRef.get
  cases hl : r.list with
  | false => simp
  | true =>
    simp only [↓reduceIte]
    unfold lazy.item_at
    step with item_at_loop.spec r.payload index _ 0#usize 0#usize (Nat.le_refl _) (Nat.zero_le _)
      (Nat.le_refl _) (Nat.zero_le _) as ⟨ x, hx ⟩
    have hz : (0#usize).val = 0 := rfl
    cases x with
    | Ok x =>
      obtain ⟨h1, rs, t, h2, h3, h4⟩ := hx
      exact ⟨h1, rs, t, h2, by omega, h4⟩
    | Err e => exact fun rs x t h1 h2 h3 => hx rs x t h1 h2 (by omega)

/-- **`RlpIter::next`** gives the item at the front of what is left and moves past it. It ends when
nothing is left, and after an error. -/
theorem iter_next.spec (it : lazy.RlpIter) :
    lazy.RlpIter.Insts.CoreIterTraitsIteratorIteratorResultRlpRefRlpError.next it ⦃ o it' =>
      match o with
      | none => it.remaining.val = []
      | some (.Ok r) => Framed r ∧ it.remaining.val = r.raw.val ++ it'.remaining.val
      | some (.Err _) => it.remaining.val ≠ [] ∧ it'.remaining.val = [] ∧
          ∀ list d t, d.length ≤ maxPayload → it.remaining.val ≠ frame list d ++ t ⦄ := by
  unfold lazy.RlpIter.Insts.CoreIterTraitsIteratorIteratorResultRlpRefRlpError.next
  step as ⟨ b, hb ⟩
  by_cases h0 : it.remaining.val = []
  · have : b = true := by rw [hb]; simp [Slice.length, h0]
    simp only [this, ↓reduceIte, WP.spec_ok, WP.uncurry'_pair]
    exact h0
  · have : ¬ b = true := by rw [hb]; simpa [Slice.length] using h0
    simp only [this, Bool.false_eq_true, ↓reduceIte]
    step as ⟨ r, hr ⟩
    cases r with
    | Ok x =>
      obtain ⟨hx, t, ht⟩ := hr
      have hl := congrArg List.length ht
      rw [List.length_append] at hl
      have hxl : x.raw.len.val = x.raw.val.length := Slice.len_val x.raw
      step as ⟨ s, hs, _ ⟩
      refine ⟨hx, ?_⟩
      show _ = _ ++ s.val
      rw [hs, hxl, ht, List.drop_left' rfl]
    | Err e =>
      simp only [lift, bind_ok, WP.spec_ok, WP.uncurry'_pair]
      exact ⟨h0, by simp [Std.Array.empty], hr.2⟩

/-! ## Lists of EthLib items -/

/-- An encoding of at most 1 GiB is a frame. -/
theorem Enc.frame {x : Item} {e : List Std.U8} (h : Enc x e) (hle : payloadSize x ≤ maxPayload) :
    ∃ list d, e = Librlp.Proofs.frame list d ∧ d.length ≤ maxPayload := by
  rcases h.cases with ⟨d, rfl, -, rfl⟩ | ⟨xs, p, rfl, hp, -, rfl⟩
  · exact ⟨false, d, rfl, by rwa [payloadSize_bytes] at hle⟩
  · exact ⟨true, p, rfl, by rwa [payloadSize_list hp] at hle⟩

/-- Splitting the encodings of some items gives the encoding of each of them. -/
theorem frames_items {xs : List Item} {p : List Std.U8} {rs : List lazy.RlpRef} {t : List Std.U8}
    (hx : EncAll xs p) (hp : p.length ≤ maxPayload) (hr : ∀ r ∈ rs, Framed r)
    (h : p = raws rs ++ t) :
    ∃ ys zs, xs = ys ++ zs ∧ List.Forall₂ (fun y r => Enc y r.raw.val) ys rs ∧ EncAll zs t := by
  induction rs generalizing xs p with
  | nil => exact ⟨[], xs, rfl, .nil, by rw [h] at hx; exact hx⟩
  | cons r rs ih =>
    have hr0 := hr r (by simp)
    rw [raws_cons, List.append_assoc] at h
    cases xs with
    | nil =>
      rw [encAll_nil_iff.mp hx] at h
      have h1 := (List.append_eq_nil_iff.mp h.symm).1
      have := frame_length_pos r.list r.payload.val
      rw [← hr0.1, h1] at this
      simp at this
    | cons x xs =>
      obtain ⟨l, m, hl, hm, hlm⟩ := hx.cons_inv
      have hlen := congrArg List.length hlm
      rw [List.length_append] at hlen
      have hsz := hl.payloadSize_le
      obtain ⟨list, d, rfl, hd⟩ := hl.frame (by omega)
      rw [hr0.1] at h
      obtain ⟨h1, h2, h3⟩ := frame_prefix hd hr0.2 (hlm.symm.trans h)
      subst h3
      obtain ⟨ys, zs, rfl, hys, hzs⟩ := ih hm (by omega) (fun y hy => hr y (by simp [hy])) rfl
      exact ⟨x :: ys, zs, rfl, .cons (by rw [hr0.1, ← h1, ← h2]; exact hl) hys, hzs⟩

/-- The items of a payload split it. -/
theorem items_frames {xs : List Item} {p : List Std.U8} (hx : EncAll xs p)
    (hp : p.length ≤ maxPayload) :
    ∃ rs : List lazy.RlpRef, Frames p rs ∧ rs.length = xs.length := by
  induction xs generalizing p with
  | nil => exact ⟨[], ⟨encAll_nil_iff.mp hx, by simp⟩, rfl⟩
  | cons x xs ih =>
    obtain ⟨l, m, hl, hm, rfl⟩ := hx.cons_inv
    rw [List.length_append] at hp
    have hsz := hl.payloadSize_le
    obtain ⟨list, d, rfl, hd⟩ := hl.frame (by omega)
    obtain ⟨rs, ⟨rfl, hrs⟩, hlen⟩ := ih hm (by omega)
    have hmax := maxPayload_le_usize
    let r : lazy.RlpRef :=
      { list, payload := .from d (by omega), raw := .from (frame list d) (by omega) }
    refine ⟨r :: rs, ⟨by rw [raws_cons]; simp [r], ?_⟩, by simp [hlen]⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨by simp [r], by simpa [r] using hd⟩
    · exact hrs y hy

/-- **For a list that EthLib encodes, `item_count` is its number of items.** -/
theorem ref_item_count.items (r : lazy.RlpRef) (xs : List Item) (hl : r.list = true)
    (hx : EncAll xs r.payload.val) (hr : Framed r) :
    lazy.RlpRef.item_count r ⦃ x => ∃ k, x = .Ok k ∧ k.val = xs.length ⦄ := by
  step with ref_item_count.spec r as ⟨ x, h ⟩
  cases x with
  | Err e =>
    obtain ⟨rs, hrs, -⟩ := items_frames hx hr.2
    exact absurd hrs (h hl rs)
  | Ok k =>
    obtain ⟨-, rs, hrs, hk⟩ := h
    refine ⟨k, rfl, ?_⟩
    obtain ⟨ys, zs, rfl, hys, hzs⟩ := frames_items hx hr.2 hrs.2 (t := []) (by simpa using hrs.1)
    cases zs with
    | nil => rw [hk, List.append_nil]; exact hys.length_eq.symm
    | cons z zs =>
      obtain ⟨l, m, hl, -, h0⟩ := hzs.cons_inv
      exact absurd (List.append_eq_nil_iff.mp h0.symm).1 hl.ne_nil

/-- **For a list that EthLib encodes, `get` gives the encoding of each item**, and fails after the
last one. -/
theorem ref_get.items (r : lazy.RlpRef) (xs : List Item) (index : Std.Usize) (hl : r.list = true)
    (hx : EncAll xs r.payload.val) (hr : Framed r) :
    lazy.RlpRef.get r index ⦃ x =>
      match x with
      | .Ok y => ∃ item, xs[index.val]? = some item ∧ Enc item y.raw.val ∧ Framed y
      | .Err _ => xs.length ≤ index.val ⦄ := by
  step with ref_get.spec r index as ⟨ x, h ⟩
  cases x with
  | Ok y =>
    obtain ⟨-, hy, rs, t, hrs, hlen, hp⟩ := h
    obtain ⟨ys, zs, rfl, hys, hzs⟩ := frames_items (rs := rs ++ [y]) (t := t) hx hr.2
      (fun z hz => by
        rcases List.mem_append.mp hz with hz | hz
        · exact hrs z hz
        · rw [List.mem_singleton.mp hz]; exact hy)
      (by rw [hp]; simp [raws, List.append_assoc])
    have hyl := hys.length_eq
    rw [List.length_append, List.length_singleton] at hyl
    have h1 : index.val < ys.length := by omega
    refine ⟨ys[index.val], by rw [List.getElem?_append_left h1, List.getElem?_eq_getElem h1], ?_,
      hy⟩
    have := hys.get h1 (by rw [List.length_append, List.length_singleton]; omega)
    simpa [← hlen] using this
  | Err e =>
    by_contra hlt
    have hlt : index.val < xs.length := by omega
    obtain ⟨rs, hrs, hlen⟩ := items_frames hx hr.2
    have h1 : index.val < rs.length := by omega
    refine h hl (rs.take index.val) rs[index.val] (raws (rs.drop (index.val + 1)))
      (fun y hy => hrs.2 y (List.mem_of_mem_take hy)) (hrs.2 _ (List.getElem_mem h1))
      (by rw [List.length_take]; omega) ?_
    rw [hrs.1, ← raws_cons, ← List.drop_eq_getElem_cons h1]
    simp only [raws]
    rw [← List.flatten_append, ← List.map_append, List.take_append_drop]

end Librlp.Proofs
