module
public import Librlp.Proofs.HeaderDecode
import all Aeneas.Std.Scalar.SaturatingOps
@[expose] public section

/-!
# Payloads

`decode_string_payload` and `decode_list_payload` split the front item off the input. Each accepts
exactly the inputs that start with the encoding of a byte string, or with a list header and its
payload, of at most 1 GiB. An error says that there is no such start. Nothing is said about which
error it is: `header_decode.spec` does that.
-/

open Aeneas Aeneas.Std Result
open EthLib.Serialization.Rlp
open librlp
open Librlp.StdModel (byte u8 byteArray)

set_option maxRecDepth 2048

namespace Librlp.Proofs

/-- The largest payload that librlp decodes: 1 GiB. -/
def maxPayload : Nat := 2 ^ 30

theorem maxPayload_lt : maxPayload < 2 ^ 64 := by decide

theorem maxPayload_le_usize : maxPayload ≤ Usize.max := by
  unfold maxPayload; scalar_tac

/-- Whether a kind of payload is that of a list, as `Header` says it. -/
def isList : PayloadKind → Bool
  | .list => true
  | .bytes => false

/-! ## `headL` and `hdr` -/

theorem isLow_iff {d : List Std.U8} : isLow d = true ↔ d.length = 1 ∧ ∃ b ∈ d[0]?, b.val < 0x80 :=
    by
  match d with
  | [] => simp [isLow]
  | [b] => simp [isLow]
  | a :: b :: l => simp [isLow]

/-- What `Header::decode` reads from a header that EthLib writes, if the payload is there. -/
theorem headL_hdr (kind : PayloadKind) (n : Nat) (r : List Std.U8) (hn : n ≤ maxPayload)
    (hr : n ≤ r.length) (hlow : kind = .bytes → isLow (r.take n) = false) :
    headL (hdr kind n ++ r) =
      .ok (isList kind, (hdr kind n).length, n) := by
  have hmax := maxPayload_le_usize
  have h30 : ¬ 2 ^ 30 < n := by unfold maxPayload at hn; omega
  have hu : ¬ Usize.max < n := by omega
  -- The checks once the length is known.
  have hfin : ∀ (p : List Std.U8), finishL (p ++ r) kind p.length n =
      .ok (isList kind, 1 + p.length, n) := by
    intro p
    have hs : ¬ (p ++ r).length < p.length + n := by rw [List.length_append]; omega
    unfold finishL
    simp only [hu, h30, hs, ↓reduceIte]
    cases kind with
    | list => rfl
    | bytes =>
      have hl := hlow rfl
      have : ¬ (n = 1 ∧ ∃ b ∈ (p ++ r)[p.length]?, b.val < 0x80) := by
        rintro ⟨rfl, b, hb, hlt⟩
        have : isLow (r.take 1) = true := by
          rw [isLow_iff]
          refine ⟨by rw [List.length_take]; omega, b, ?_, hlt⟩
          rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hb
          rwa [List.getElem?_take_of_lt (by omega)]
        rw [hl] at this
        cases this
      simp only [this, ↓reduceIte]
      rfl
  by_cases h56 : n < 56
  · have hf := hfin []
    simp only [List.nil_append, List.length_nil] at hf
    simp only [hdr, h56, ↓reduceIte, List.singleton_append, headL, ofNat8_val,
      List.length_singleton]
    cases kind with
    | list =>
      have : (PayloadKind.list.offset + n) % 256 = 0xc0 + n := by
        simp only [PayloadKind.offset]; omega
      rw [this]
      simp only [show ¬ 0xc0 + n < 0x80 by omega, show ¬ 0xc0 + n < 0xb8 by omega,
        show ¬ 0xc0 + n < 0xc0 by omega, show 0xc0 + n < 0xf8 by omega, ↓reduceIte,
        Nat.add_sub_cancel_left]
      exact hf
    | bytes =>
      have : (PayloadKind.bytes.offset + n) % 256 = 0x80 + n := by
        simp only [PayloadKind.offset]; omega
      rw [this]
      simp only [show ¬ 0x80 + n < 0x80 by omega, show 0x80 + n < 0xb8 by omega, ↓reduceIte,
        Nat.add_sub_cancel_left]
      exact hf
  · have hd := hasDigits_digits (n := n) (by omega)
    have hk1 := hd.1
    have hk8 : (digits n).length ≤ 8 := digits_length_le (by unfold maxPayload at hn; omega)
    obtain ⟨c, tl, hc⟩ := List.exists_cons_of_length_pos hk1
    have hc0 : c.val ≠ 0 := by
      intro h0
      have := bigEndian_head_ne_zero n (byte c) (by
        have : (digits n).map byte = (bigEndian n).data.toList := by rw [digits, map_byte_u8]
        rw [← this, hc]; rfl)
      exact this (UInt8.toNat_inj.mp (by rw [byte_toNat, h0]; rfl))
    have hlong : longL (digits n ++ r) kind (digits n).length =
        .ok (isList kind, 1 + (digits n).length, n) := by
      have h1 : ¬ (digits n ++ r).length < (digits n).length := by rw [List.length_append]; omega
      have h2 : ¬ ∃ b ∈ (digits n ++ r).head?, b.val = 0 := by rw [hc]; simpa using hc0
      have h3 : beValue 0 ((digits n ++ r).take (digits n).length) = n := by
        rw [List.take_left', beValue_digits]; rfl
      unfold longL
      simp only [h1, h2, h3, h56, ↓reduceIte]
      exact hfin (digits n)
    simp only [hdr, h56, ↓reduceIte, List.cons_append, headL, ofNat8_val, List.length_cons]
    rw [Nat.add_comm (digits n).length 1, ← hlong]
    generalize (digits n).length = k at *
    cases kind with
    | list =>
      have : (PayloadKind.list.offset + 55 + k) % 256 = 0xf7 + k := by
        simp only [PayloadKind.offset]; omega
      rw [this]
      simp only [show ¬ 0xf7 + k < 0x80 by omega, show ¬ 0xf7 + k < 0xb8 by omega,
        show ¬ 0xf7 + k < 0xc0 by omega, show ¬ 0xf7 + k < 0xf8 by omega, ↓reduceIte,
        Nat.add_sub_cancel_left]
    | bytes =>
      have : (PayloadKind.bytes.offset + 55 + k) % 256 = 0xb7 + k := by
        simp only [PayloadKind.offset]; omega
      rw [this]
      simp only [show ¬ 0xb7 + k < 0x80 by omega, show ¬ 0xb7 + k < 0xb8 by omega,
        show 0xb7 + k < 0xc0 by omega, ↓reduceIte, Nat.add_sub_cancel_left]

theorem finishL_ok {tl : List Std.U8} {kind : PayloadKind} {k len k' len' : Nat} {list : Bool}
    (h : finishL tl kind k len = .ok (list, k', len')) :
    list = isList kind ∧ k' = 1 + k ∧ len' = len ∧
      len ≤ maxPayload ∧ k + len ≤ tl.length ∧
      (kind = .bytes → isLow ((tl.drop k).take len) = false) := by
  unfold finishL at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  rename_i h30 hlen
  have hle : len ≤ maxPayload := by unfold maxPayload; omega
  cases kind with
  | list =>
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨rfl, rfl, rfl, hle, by omega, by simp⟩
  | bytes =>
    simp only at h
    split at h
    · cases h
    · rename_i hn
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      refine ⟨rfl, rfl, rfl, hle, by omega, fun _ => ?_⟩
      by_contra hl
      rw [Bool.not_eq_false, isLow_iff] at hl
      obtain ⟨h1, b, hb, hlt⟩ := hl
      rw [List.length_take, List.length_drop] at h1
      have h1' : len = 1 := by omega
      subst h1'
      rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, Nat.add_zero] at hb
      exact hn ⟨rfl, b, hb, hlt⟩

/-- A header that `Header::decode` accepts is the one that EthLib writes. -/
theorem headL_ok {l : List Std.U8} {k len : Nat} {list : Bool}
    (h : headL l = .ok (list, k, len)) :
    (list = false ∧ k = 0 ∧ len = 1 ∧ ∃ b tl, l = b :: tl ∧ b.val < 0x80) ∨
      ∃ kind : PayloadKind, list = isList kind ∧
        l = hdr kind len ++ l.drop k ∧ k = (hdr kind len).length ∧ len ≤ maxPayload ∧
        len ≤ (l.drop k).length ∧ (kind = .bytes → isLow ((l.drop k).take len) = false) := by
  match l with
  | [] => cases h
  | b :: tl =>
    -- The short forms: the length is in the first byte.
    have hshort : ∀ (kind : PayloadKind) (n : Nat), n < 56 → b.val = kind.offset + n →
        finishL tl kind 0 n = .ok (list, k, len) →
        ∃ kind : PayloadKind, list = isList kind ∧
          b :: tl = hdr kind len ++ (b :: tl).drop k ∧ k = (hdr kind len).length ∧
          len ≤ maxPayload ∧ len ≤ ((b :: tl).drop k).length ∧
          (kind = .bytes → isLow (((b :: tl).drop k).take len) = false) := by
      intro kind n h56 hb hf
      obtain ⟨h1, rfl, rfl, h4, h5, h6⟩ := finishL_ok hf
      have hh : hdr kind len = [b] := by
        rw [hdr, ite_eq_left h56, ← hb]
        congr 1
        exact (eq_ofNat8 (Nat.mod_eq_of_lt b.hBounds).symm).symm
      refine ⟨kind, h1, by simp [hh], by simp [hh], h4, by simpa using h5, by simpa using h6⟩
    -- The long forms: the length is on the next bytes.
    have hlong : ∀ (kind : PayloadKind) (n : Nat), 1 ≤ n → n ≤ 8 → b.val = kind.offset + 55 + n →
        longL tl kind n = .ok (list, k, len) →
        ∃ kind : PayloadKind, list = isList kind ∧
          b :: tl = hdr kind len ++ (b :: tl).drop k ∧ k = (hdr kind len).length ∧
          len ≤ maxPayload ∧ len ≤ ((b :: tl).drop k).length ∧
          (kind = .bytes → isLow (((b :: tl).drop k).take len) = false) := by
      intro kind n hn1 hn8 hb hf
      unfold longL at hf
      split at hf
      · cases hf
      split at hf
      · cases hf
      split at hf
      · cases hf
      rename_i a1 a2 a3
      obtain ⟨h1, rfl, h3, h4, h5, h6⟩ := finishL_ok hf
      have hdig : digits len = tl.take n := by
        rw [h3]
        apply digits_beValue
        intro c hc h0
        rw [List.head?_take, ite_eq_right (by omega)] at hc
        exact a2 ⟨c, hc, h0⟩
      have hlen : (tl.take n).length = n := by rw [List.length_take]; omega
      have hh : hdr kind len = b :: tl.take n := by
        rw [hdr, ite_eq_right (by omega), hdig, hlen, ← hb]
        congr 1
        exact (eq_ofNat8 (Nat.mod_eq_of_lt b.hBounds).symm).symm
      have hdrop : (b :: tl).drop (1 + n) = tl.drop n := by rw [Nat.add_comm]; rfl
      rw [hdrop]
      refine ⟨kind, h1, by simp [hh], by simp [hh, hlen, Nat.add_comm], h3 ▸ h4, ?_, h3 ▸ h6⟩
      rw [List.length_drop]
      omega
    simp only [headL] at h
    split at h
    · rename_i hb
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact .inl ⟨rfl, rfl, rfl, b, tl, rfl, hb⟩
    right
    have hbb := b.hBounds
    simp only [UScalarTy.U8_numBits_eq] at hbb
    split at h
    · exact hshort .bytes _ (by omega) (by simp only [PayloadKind.offset]; omega) h
    split at h
    · exact hlong .bytes _ (by omega) (by omega) (by simp only [PayloadKind.offset]; omega) h
    split at h
    · exact hshort .list _ (by omega) (by simp only [PayloadKind.offset]; omega) h
    · exact hlong .list _ (by omega) (by omega) (by simp only [PayloadKind.offset]; omega) h

theorem branch_ok {T E : Type} (v : T) :
    core.result.Result.Insts.CoreOpsTry.branch (.Ok v : core.result.Result T E) =
      ok (.Continue v) := rfl

theorem branch_err {T E : Type} (e : E) :
    core.result.Result.Insts.CoreOpsTry.branch (.Err e : core.result.Result T E) =
      ok (.Break (.Err e)) := rfl

theorem from_residual_err (T : Type) {E : Type} (e : E) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual T
      (core.convert.FromSame E) (.Err e) = ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

/-- Runs the `?` operator of Rust on a known `Ok` or `Err`, and the final `ok`. -/
macro "reduce_try" : tactic =>
  `(tactic| simp only [branch_ok, branch_err, from_residual_err, bind_ok, bind_tc_ok, WP.spec_ok,
    WP.uncurry'_pair])

/-! ## What the two functions accept -/

theorem strEnc_of_not_low {d : List Std.U8} (h : isLow d = false) :
    strEnc d = hdr .bytes d.length ++ d := by
  simp [strEnc, h]

theorem headL_strEnc {d : List Std.U8} (h : isLow d = false) (hd : d.length ≤ maxPayload)
    (t : List Std.U8) :
    headL (strEnc d ++ t) = .ok (false, (hdr .bytes d.length).length, d.length) := by
  rw [strEnc_of_not_low h, List.append_assoc]
  exact headL_hdr .bytes d.length (d ++ t) hd (by simp) (fun _ => by simpa using h)

theorem headL_list {p : List Std.U8} (hp : p.length ≤ maxPayload) (t : List Std.U8) :
    headL (hdr .list p.length ++ p ++ t) = .ok (true, (hdr .list p.length).length, p.length) := by
  rw [List.append_assoc]
  exact headL_hdr .list p.length (p ++ t) hp (by simp) (fun h => by cases h)

/-- What `decode_string_payload` gives for the input `l`: the payload of the byte string that is
encoded at the front of it and the bytes after that encoding, or an error if there is none. -/
def StringPost (l : List Std.U8) (r : core.result.Result (Slice Std.U8) error.RlpError)
    (rest : List Std.U8) : Prop :=
  match r with
  | .Ok d => l = strEnc d.val ++ rest ∧ d.val.length ≤ maxPayload
  | .Err _ => ∀ d t, l = strEnc d ++ t → d.length ≤ maxPayload → False

/-- What `decode_list_payload` gives: the same for a list, whose items are not looked at. -/
def ListPayloadPost (l : List Std.U8) (r : core.result.Result (Slice Std.U8) error.RlpError)
    (rest : List Std.U8) : Prop :=
  match r with
  | .Ok p => l = hdr .list p.val.length ++ p.val ++ rest ∧ p.val.length ≤ maxPayload
  | .Err _ => ∀ p t, l = hdr .list p.length ++ p ++ t → p.length ≤ maxPayload → False

@[step]
theorem decode_string_payload.spec (buf : Slice Std.U8) :
    decode.decode_string_payload buf ⦃ r rest => StringPost buf.val r rest.val ⦄ := by
  unfold decode.decode_string_payload
  step as ⟨ b, hb ⟩
  rcases hs : buf.val with _ | ⟨c, tl⟩
  · have : b = true := by rw [hb]; simp [Slice.length, hs]
    simp only [this, ↓reduceIte, WP.spec_ok, WP.uncurry'_pair, StringPost]
    intro d t h _
    exact strEnc_ne_nil d (List.append_eq_nil_iff.mp h.symm).1
  · have : ¬ b = true := by rw [hb]; simp [Slice.length, hs]
    simp only [this, Bool.false_eq_true, ↓reduceIte]
    step as ⟨ first, hfirst ⟩
    have hic : first = c := by simp [hfirst, hs]
    subst hic
    by_cases h80 : first < 128#u8
    · have h80' : first.val < 0x80 := by scalar_tac
      simp only [h80, ↓reduceIte]
      step as ⟨ d, rest, _, _, hd, hrest ⟩
      have hd' : d.val = [first] := by rw [hd, hs]; rfl
      refine ⟨?_, by rw [hd', List.length_singleton]; decide⟩
      rw [hrest, hd', hs]
      simp [strEnc, isLow, h80']
    · have h80' : ¬ first.val < 0x80 := by scalar_tac
      simp only [h80, ↓reduceIte]
      step as ⟨ r, buf1, hr ⟩
      -- No byte string starts here unless the header is that of a byte string.
      have hno : ∀ d t, first :: tl = strEnc d ++ t → d.length ≤ maxPayload →
          headL (first :: tl) = .ok (false, (hdr .bytes d.length).length, d.length) := by
        intro d t h hd
        by_cases hl : isLow d = true
        · obtain ⟨-, c, hc, hlt⟩ := isLow_iff.mp hl
          rw [strEnc, ite_eq_left hl] at h
          match d, hc with
          | c' :: _, hc =>
            simp only [List.cons_append, List.cons.injEq] at h
            simp only [List.getElem?_cons_zero, Option.mem_def, Option.some.injEq] at hc
            rw [h.1, hc] at h80'
            exact absurd hlt h80'
        · rw [h]
          exact headL_strEnc (by simpa using hl) hd t
      unfold HeadPost at hr
      rw [hs] at hr
      match hh : headL (first :: tl) with
      | .error e =>
        rw [hh] at hr
        obtain ⟨rfl, rfl⟩ := hr
        reduce_try
        intro d t h hd
        rw [hno d t h hd] at hh
        cases hh
      | .ok (list, k, len) =>
        rw [hh] at hr
        obtain ⟨h, rfl, hlist, hlen, hbuf1⟩ := hr
        rcases headL_ok hh with ⟨-, -, -, c, tl', hc, hlt⟩ |
          ⟨kind, hkind, hl, hk, hmax, hle, hlow⟩
        · cases hc
          exact absurd hlt h80'
        reduce_try
        cases kind with
        | list =>
          simp only [hlist, hkind, isList, ↓reduceIte]
          reduce_try
          intro d t h hd
          have := hno d t h hd
          rw [hh, hkind] at this
          cases this
        | bytes =>
          simp only [hlist, hkind, isList, Bool.false_eq_true, ↓reduceIte]
          have hb1 : len ≤ buf1.length := by show len ≤ buf1.val.length; rw [hbuf1]; exact hle
          step as ⟨ d, rest, _, _, hd, hrest ⟩
          have hd' : d.val = ((first :: tl).drop k).take len := by rw [hd, hbuf1, hlen]
          have hdl : d.val.length = len := by rw [hd', List.length_take]; omega
          refine ⟨?_, by omega⟩
          rw [strEnc_of_not_low (by rw [hd']; exact hlow rfl), hdl, hd', hrest, hbuf1, hlen,
            List.append_assoc, List.take_append_drop]
          exact hl

@[step]
theorem decode_list_payload.spec (buf : Slice Std.U8) :
    decode.decode_list_payload buf ⦃ r rest => ListPayloadPost buf.val r rest.val ⦄ := by
  unfold decode.decode_list_payload
  step as ⟨ r, buf1, hr ⟩
  unfold HeadPost at hr
  have hno : ∀ p t, buf.val = hdr .list p.length ++ p ++ t → p.length ≤ maxPayload →
      headL buf.val = .ok (true, (hdr .list p.length).length, p.length) := by
    intro p t h hp
    rw [h]
    exact headL_list hp t
  match hh : headL buf.val with
  | .error e =>
    rw [hh] at hr
    obtain ⟨rfl, rfl⟩ := hr
    reduce_try
    intro d t h hd
    rw [hno d t h hd] at hh
    cases hh
  | .ok (list, k, len) =>
    rw [hh] at hr
    obtain ⟨h, rfl, hlist, hlen, hbuf1⟩ := hr
    reduce_try
    cases list with
    | false =>
      simp only [hlist, Bool.false_eq_true, ↓reduceIte]
      reduce_try
      intro d t h hd
      have := hno d t h hd
      rw [hh] at this
      cases this
    | true =>
      simp only [hlist, ↓reduceIte]
      rcases headL_ok hh with ⟨h, -⟩ | ⟨kind, hkind, hl, hk, hmax, hle, -⟩
      · cases h
      cases kind with
      | bytes => cases hkind
      | list =>
        have hb1 : len ≤ buf1.length := by show len ≤ buf1.val.length; rw [hbuf1]; exact hle
        step as ⟨ d, rest, _, _, hd, hrest ⟩
        have hd' : d.val = (buf.val.drop k).take len := by rw [hd, hbuf1, hlen]
        have hdl : d.val.length = len := by rw [hd', List.length_take]; omega
        refine ⟨?_, by omega⟩
        rw [hdl, hd', hrest, hbuf1, hlen, List.append_assoc, List.take_append_drop]
        exact hl

/-- `check_list_consumed` accepts exactly an empty rest. -/
@[step]
theorem check_list_consumed.spec (rest : Slice Std.U8) (n : Std.Usize) :
    decode.check_list_consumed rest n ⦃ r =>
      (rest.val = [] ∧ r = .Ok ()) ∨ (rest.val ≠ [] ∧ ∃ got,
        r = .Err (.ListLengthMismatch n got) ∧ got.val = n.val - rest.val.length) ⦄ := by
  unfold decode.check_list_consumed
  step as ⟨ b, hb ⟩
  by_cases h : rest.val = []
  · have : b = true := by rw [hb]; simp [Slice.length, h]
    simp [this, h]
  · have : ¬ b = true := by rw [hb]; simpa [Slice.length] using h
    simp only [this, Bool.false_eq_true, ↓reduceIte, h, false_and, not_false_eq_true, true_and,
      false_or, ne_eq]
    simp only [lift, bind_ok, WP.spec_ok]
    refine ⟨_, rfl, ?_⟩
    show (UScalar.saturating_sub n rest.len).val = _
    show (BitVec.ofNat _ (max 0 (n.val - rest.len.val))).toNat = _
    rw [BitVec.toNat_ofNat, Nat.zero_max, Slice.len_val]
    have := n.hBounds
    exact Nat.mod_eq_of_lt (by omega)

end Librlp.Proofs
