module
public import Librlp.Proofs.Defs
public import Librlp.Proofs.Lawful
import EthLib.Base.Proofs.Bytes
@[expose] public section

/-!
# `bool`, `()`, byte strings and strings

`[u8; N]`, `&[u8]`, `Vec<u8>`, `str` and `String` are all written by the same three functions, from
their bytes. `strEnc` is what these write (`encode_bytes_to_vec.spec` and the next two), and
`enc_bytes` says that it is EthLib's encoding of a byte string.
-/

open Aeneas Aeneas.Std Result
open EthLib.Serialization.Rlp
open librlp
open Librlp.StdModel (byte u8 byteArray)

set_option maxRecDepth 2048

namespace Librlp.Proofs

/-! ## The three functions -/

theorem isLow_cons (b : Std.U8) (tl : List Std.U8) :
    isLow (b :: tl) = true ↔ tl = [] ∧ b.val < 0x80 := by
  cases tl <;> simp [isLow]

/-- The test that the three functions start with. -/
theorem isLow_of_len {s : Slice Std.U8} {i : Std.U8} (h1 : s.len = 1#usize)
    (hi : ∀ h : 0 < s.val.length, i = s.val[0]) :
    s.val = [i] ∧ (isLow s.val = true ↔ i.val < 0x80) := by
  have hl : s.val.length = 1 := by
    have := Slice.len_val s
    rw [h1] at this
    exact this.symm
  obtain ⟨b, hb⟩ := List.length_eq_one_iff.mp hl
  have : i = b := by rw [hi (by omega)]; simp [hb]
  subst this
  exact ⟨hb, by rw [hb]; simp [isLow]⟩

theorem isLow_of_len_ne {s : Slice Std.U8} (h1 : ¬ s.len = 1#usize) : isLow s.val = false := by
  by_contra h
  have := (isLow_iff.mp (by simpa using h)).1
  have hl := Slice.len_val s
  exact h1 (by scalar_tac)

theorem strEnc_low {d : List Std.U8} (h : isLow d = true) : strEnc d = d := by simp [strEnc, h]

@[step]
theorem encode_bytes_to_vec.spec (s : Slice Std.U8) (out : alloc.vec.Vec Std.U8)
    (h : out.val.length + (strEnc s.val).length ≤ Usize.max) :
    encode.encode_bytes_to_vec s out ⦃ out' => out'.val = out.val ++ strEnc s.val ⦄ := by
  -- A byte string with a header.
  have hlong : isLow s.val = false →
      (do
        let out1 ← encode.write_header 128#u8 s.len out
        alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s)
        ⦃ out' => out'.val = out.val ++ strEnc s.val ⦄ := by
    intro hl
    rw [strEnc_of_not_low hl, List.length_append] at h
    rw [strEnc_of_not_low hl]
    have hsl : s.len.val = s.val.length := Slice.len_val s
    step with write_header.spec .bytes 128#u8 s.len out rfl (by
      show out.val.length + _ ≤ _
      rw [hsl]; omega) as ⟨ out1, hout1 ⟩
    rw [hsl] at hout1
    have : out1.val.length = out.val.length + (hdr .bytes s.val.length).length := by
      rw [hout1, List.length_append]
    step as ⟨ out', hout ⟩
    rw [hout, hout1, List.append_assoc]
  unfold encode.encode_bytes_to_vec
  by_cases h1 : s.len = 1#usize
  · simp only [h1, ↓reduceIte]
    step as ⟨ i, hi ⟩
    obtain ⟨hs, hlow⟩ := isLow_of_len h1 (fun _ => hi)
    by_cases h80 : i < 128#u8
    · have hl := hlow.mpr (by scalar_tac)
      simp only [h80, ↓reduceIte]
      rw [strEnc_low hl, hs] at h ⊢
      step as ⟨ out', hout ⟩
      exact hout
    · have hl : isLow s.val = false := by
        by_contra hc
        exact h80 (by have := hlow.mp (by simpa using hc); scalar_tac)
      simp only [h80, ↓reduceIte]
      rw [← h1]
      exact hlong hl
  · simp only [h1, ↓reduceIte]
    exact hlong (isLow_of_len_ne h1)

@[step]
theorem encode_bytes_to_slice.spec (s : Slice Std.U8) (out : Slice Std.U8)
    (h : (strEnc s.val).length ≤ out.val.length) :
    encode.encode_bytes_to_slice s out ⦃ n out' =>
      n.val = (strEnc s.val).length ∧
        out'.val = strEnc s.val ++ out.val.drop (strEnc s.val).length ⦄ := by
  have hsl : s.len.val = s.val.length := Slice.len_val s
  have hlong : isLow s.val = false →
      (do
        let (start, out1) ← header.Header.encode_to { list := false, payload_length := s.len } out
        let «end» ← start + s.len
        let (t, back) ← core.slice.index.SliceIndexRangeUsizeSlice.index_mut { start, «end» } out1
        let s1 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 t s
        ok («end», back s1))
        ⦃ n out' => n.val = (strEnc s.val).length ∧
          out'.val = strEnc s.val ++ out.val.drop (strEnc s.val).length ⦄ := by
    intro hl
    rw [strEnc_of_not_low hl, List.length_append] at h ⊢
    step with encode_to.spec .bytes { list := false, payload_length := s.len } out rfl
      (by
        show (hdr .bytes s.len.val).length ≤ out.val.length
        rw [hsl]; omega) as ⟨ start, out1, hstart, hout1 ⟩
    simp only [hsl] at hstart hout1
    have hout1l : out1.val.length = out.val.length := by
      rw [hout1, List.length_append, List.length_drop]; omega
    step as ⟨ fin, hfin ⟩
    step as ⟨ t, back, ht, htl, hback ⟩
    have htl' : t.length = s.length := by
      show _ = s.val.length
      omega
    step as ⟨ s1, hs1 ⟩
    subst hs1
    refine ⟨by omega, ?_⟩
    rw [hback, Slice.setSlice!_val, setSlice_eq _ _ _ (by omega), hstart, hout1]
    exact splice _ _ _
  unfold encode.encode_bytes_to_slice
  by_cases h1 : s.len = 1#usize
  · simp only [h1, ↓reduceIte]
    step as ⟨ i, hi ⟩
    obtain ⟨hs, hlow⟩ := isLow_of_len h1 (fun _ => hi)
    by_cases h80 : i < 128#u8
    · have hl := hlow.mpr (by scalar_tac)
      simp only [h80, ↓reduceIte]
      rw [strEnc_low hl, hs] at h ⊢
      step as ⟨ out', hout ⟩
      refine ⟨rfl, ?_⟩
      rw [hout, Slice.set_val_eq]
      exact set_zero_eq h _
    · have hl : isLow s.val = false := by
        by_contra hc
        exact h80 (by have := hlow.mp (by simpa using hc); scalar_tac)
      simp only [h80, ↓reduceIte]
      rw [← h1]
      exact hlong hl
  · simp only [h1, ↓reduceIte]
    exact hlong (isLow_of_len_ne h1)

@[step]
theorem encode_bytes.spec (s : Slice Std.U8) (b : buf.RlpBuf) (h : Room b (strEnc s.val).length) :
    encode.encode_bytes s b ⦃ b' => Appends b b' (strEnc s.val) ⦄ := by
  unfold encode.encode_bytes buf.RlpBuf.payload_mut
  unfold Room at h
  simp only [bind_ok]
  step as ⟨ v, hv ⟩
  exact appends_data b v _ hv

/-- A type that is written as the byte string `g x`. -/
theorem Encodes.of_bytes {T : Type} {c : Codec T} {inst : encode.RlpEncode T}
    (g : T → List Std.U8) (hc : ∀ x, c.toItem x = .bytes (byteArray (g x)))
    (h1 : ∀ x, (strEnc (g x)).length ≤ Usize.max →
      inst.encoded_length x ⦃ n => n.val = (strEnc (g x)).length ⦄)
    (h2 : ∀ x, (strEnc (g x)).length ≤ Usize.max →
      inst.ENCODED_LEN ⦃ o => ∀ n, o = some n → n.val = (strEnc (g x)).length ⦄)
    (h3 : ∀ x b, Room b (strEnc (g x)).length →
      inst.encode x b ⦃ b' => Appends b b' (strEnc (g x)) ⦄)
    (h4 : ∀ x (out : alloc.vec.Vec Std.U8),
      out.val.length + (strEnc (g x)).length ≤ Usize.max →
      inst.encode_to_vec x out ⦃ out' => out'.val = out.val ++ strEnc (g x) ⦄)
    (h5 : ∀ x (out : Slice Std.U8), (strEnc (g x)).length ≤ out.val.length →
      inst.encode_to_slice x out ⦃ n out' => n.val = (strEnc (g x)).length ∧
        out'.val = strEnc (g x) ++ out.val.drop (strEnc (g x)).length ⦄)
    (h6 : ∀ x, inst.to_rlp x = encode.RlpEncode.to_rlp.default inst x)
    (h7 : ∀ x out, inst.encode_into x out = encode.RlpEncode.encode_into.default inst x out) :
    Encodes c inst := by
  have hx : ∀ x e, Enc (c.toItem x) e → e = strEnc (g x) := by
    intro x e h
    rw [hc] at h
    exact h.bytes_inv.2
  refine Encodes.of_provided ?_ ?_ ?_ ?_ ?_ h6 h7
  · intro x e h he
    rw [hx x e h] at he ⊢
    exact h1 x he
  · intro x e h he
    rw [hx x e h] at he ⊢
    exact h2 x he
  · intro x e b h hr
    rw [hx x e h] at hr ⊢
    exact h3 x b hr
  · intro x e out h ho
    rw [hx x e h] at ho ⊢
    exact h4 x out ho
  · intro x e out h ho
    rw [hx x e h] at ho ⊢
    exact h5 x out ho

/-! ## `&[u8]`, `Vec<u8>` and references -/

/-- **`&[u8]` encodes as an EthLib byte string.** -/
theorem SliceU8.encodes : Encodes Spec.slice SliceU8.Insts.LibrlpEncodeRlpEncode := by
  refine Encodes.of_bytes (·.val) (fun _ => rfl) ?_ ?_ ?_ ?_ ?_ (fun _ => rfl) (fun _ _ => rfl)
  · intro x h
    show SliceU8.Insts.LibrlpEncodeRlpEncode.encoded_length x ⦃ _ ⦄
    unfold SliceU8.Insts.LibrlpEncodeRlpEncode.encoded_length
    step as ⟨ k, hk ⟩
    have hl : x.len.val = x.val.length := Slice.len_val x
    have hk' : k.val + x.val.length = (strEnc x.val).length := hk
    step as ⟨ n, hn ⟩
    omega
  · intro x _
    simp [encode.RlpEncode.ENCODED_LEN.default]
  · exact fun x b h => encode_bytes.spec x b h
  · exact fun x out h => encode_bytes_to_vec.spec x out h
  · exact fun x out h => encode_bytes_to_slice.spec x out h

/-- **`Vec<u8>` encodes as an EthLib byte string.** -/
theorem VecU8.encodes : Encodes Spec.vecU8 alloc.vec.VecU8.Insts.LibrlpEncodeRlpEncode := by
  refine Encodes.of_bytes (·.val) (fun _ => rfl) ?_ ?_ ?_ ?_ ?_ (fun _ => rfl) (fun _ _ => rfl)
  · intro x h
    show alloc.vec.VecU8.Insts.LibrlpEncodeRlpEncode.encoded_length x ⦃ _ ⦄
    unfold alloc.vec.VecU8.Insts.LibrlpEncodeRlpEncode.encoded_length alloc.vec.Vec.index
      core.slice.index.SliceIndexRangeFullSlice core.slice.index.SliceIndexRangeFullSlice.index
    simp only [bind_ok]
    exact SliceU8.encodes.encoded_length x.slice _ (enc_bytes (d := x.val)
      (Nat.lt_of_le_of_lt x.property usize_max_lt)) h
  · intro x _
    simp [encode.RlpEncode.ENCODED_LEN.default]
  · intro x b h
    have := encode_bytes.spec (alloc.vec.Vec.deref x) b (by rwa [deref_val])
    rwa [deref_val] at this
  · intro x out h
    have := encode_bytes_to_vec.spec (alloc.vec.Vec.deref x) out (by rwa [deref_val])
    rwa [deref_val] at this
  · intro x out h
    have := encode_bytes_to_slice.spec (alloc.vec.Vec.deref x) out (by rwa [deref_val])
    rwa [deref_val] at this

/-- **`&T` encodes as `T`.** -/
theorem Ref.encodes {T : Type} {c : Codec T} {inst : encode.RlpEncode T} (h : Encodes c inst) :
    Encodes c (Shared0T.Insts.LibrlpEncodeRlpEncode inst) := by
  refine Encodes.of_provided h.encoded_length ?_ h.encode h.encode_to_vec h.encode_to_slice
    (fun _ => rfl) (fun _ _ => rfl)
  intro x e hx he
  show Shared0T.Insts.LibrlpEncodeRlpEncode.ENCODED_LEN inst ⦃ _ ⦄
  unfold Shared0T.Insts.LibrlpEncodeRlpEncode.ENCODED_LEN
  exact h.encoded_len x e hx he

/-- **`Vec<u8>` decodes as an EthLib byte string.** -/
theorem VecU8.decodes : Decodes Spec.vecU8 alloc.vec.VecU8.Insts.LibrlpDecodeRlpDecode := by
  intro buf
  show alloc.vec.VecU8.Insts.LibrlpDecodeRlpDecode.decode buf ⦃ _ ⦄
  unfold alloc.vec.VecU8.Insts.LibrlpDecodeRlpDecode.decode
  have hlist : ∀ xs v, Spec.vecU8.ofItem (.list xs) ≠ .ok v := by
    intro xs v h
    cases h
  step as ⟨ r, rest, hr ⟩
  cases r with
  | Err e =>
    reduce_try
    exact DecodePost.of_string_err hr hlist
  | Ok d =>
    reduce_try
    step with alloc.slice.Slice.to_vec_spec core.clone.CloneU8 d (fun _ _ => rfl) as ⟨ v, hv ⟩
    refine DecodePost.of_string hr fun w => ?_
    have hof : Spec.vecU8.ofItem (.bytes (byteArray d.val)) = .ok v := by
      show (fun s => (⟨s⟩ : alloc.vec.Vec Std.U8)) <$> Spec.slice.ofItem (.bytes
        (byteArray d.val)) = _
      rw [slice_ofItem, hv]
      rfl
    rw [hof]
    constructor <;> intro h <;> cases h <;> rfl

/-! ## `[u8; N]` -/

/-- **`[u8; N]` encodes as an EthLib byte string of length `N`**, for every `N`. -/
theorem ArrayU8N.encodes (N : Std.Usize) :
    Encodes (Spec.array N) (ArrayU8N.Insts.LibrlpEncodeRlpEncode N) := by
  have hN : ∀ x : Std.Array Std.U8 N, x.val.length = N.val := fun x => x.property
  have hlen : ∀ x : Std.Array Std.U8 N, ¬ N.val = 1 →
      (strEnc x.val).length = (hdr .bytes N.val).length + N.val := by
    intro x h1
    have hl : isLow x.val = false := by
      by_contra h
      exact h1 ((hN x) ▸ (isLow_iff.mp (by simpa using h)).1)
    rw [strEnc_of_not_low hl, List.length_append, hN]
  refine Encodes.of_bytes (·.val) (fun _ => rfl) ?_ ?_ ?_ ?_ ?_ (fun _ => rfl) (fun _ _ => rfl)
  · intro x h
    show ArrayU8N.Insts.LibrlpEncodeRlpEncode.encoded_length x ⦃ _ ⦄
    unfold ArrayU8N.Insts.LibrlpEncodeRlpEncode.encoded_length
    split
    · rename_i h1
      step as ⟨ i, hi ⟩
      obtain ⟨b, hb⟩ := List.length_eq_one_iff.mp ((hN x).trans h1)
      have hib : i = b := by rw [hi]; simp [hb]
      subst hib
      by_cases h80 : i < 128#u8
      · have : i.val < 0x80 := by scalar_tac
        simp [h80, hb, strEnc, isLow, this]
      · have : ¬ i.val < 0x80 := by scalar_tac
        simp [h80, hb, strEnc, isLow, this, hdr_length]
    · rename_i h1
      rw [hlen x h1, hdr_length] at h ⊢
      by_cases h55 : N ≤ 55#usize
      · have : N.val < 56 := by scalar_tac
        simp only [this, ↓reduceIte] at h ⊢
        simp only [h55, ↓reduceIte]
        step as ⟨ n, hn ⟩
        exact hn
      · have : ¬ N.val < 56 := by scalar_tac
        simp only [this, ↓reduceIte] at h ⊢
        simp only [h55, ↓reduceIte]
        step as ⟨ i, hi ⟩
        step as ⟨ i1, hi1 ⟩
        step as ⟨ n, hn ⟩
        omega
  · intro x h
    show ArrayU8N.Insts.LibrlpEncodeRlpEncode.ENCODED_LEN N ⦃ _ ⦄
    unfold ArrayU8N.Insts.LibrlpEncodeRlpEncode.ENCODED_LEN
    by_cases h1 : N = 1#usize
    · simp [h1]
    · have h1' : ¬ N.val = 1 := by scalar_tac
      rw [hlen x h1', hdr_length] at h ⊢
      simp only [h1, ↓reduceIte]
      by_cases h55 : N ≤ 55#usize
      · have : N.val < 56 := by scalar_tac
        simp only [this, ↓reduceIte] at h ⊢
        simp only [h55, ↓reduceIte]
        step as ⟨ n, hn ⟩
        intro m hm
        cases hm
        exact hn
      · have : ¬ N.val < 56 := by scalar_tac
        simp only [this, ↓reduceIte] at h ⊢
        simp only [h55, ↓reduceIte]
        step as ⟨ i, hi ⟩
        step as ⟨ i1, hi1 ⟩
        step as ⟨ n, hn ⟩
        intro m hm
        cases hm
        omega
  · intro x b h
    have := encode_bytes.spec x.to_slice b (by rwa [Array.val_to_slice])
    rw [Array.val_to_slice] at this
    show ArrayU8N.Insts.LibrlpEncodeRlpEncode.encode x b ⦃ _ ⦄
    unfold ArrayU8N.Insts.LibrlpEncodeRlpEncode.encode
    simp only [lift, bind_ok]
    exact this
  · intro x out h
    have := encode_bytes_to_vec.spec x.to_slice out (by rwa [Array.val_to_slice])
    rw [Array.val_to_slice] at this
    show ArrayU8N.Insts.LibrlpEncodeRlpEncode.encode_to_vec x out ⦃ _ ⦄
    unfold ArrayU8N.Insts.LibrlpEncodeRlpEncode.encode_to_vec
    simp only [lift, bind_ok]
    exact this
  · intro x out h
    have := encode_bytes_to_slice.spec x.to_slice out (by rwa [Array.val_to_slice])
    rw [Array.val_to_slice] at this
    show ArrayU8N.Insts.LibrlpEncodeRlpEncode.encode_to_slice x out ⦃ _ ⦄
    unfold ArrayU8N.Insts.LibrlpEncodeRlpEncode.encode_to_slice
    simp only [lift, bind_ok]
    exact this

/-! ## `bool` and `()` -/

/-- **`bool` encodes as EthLib's**: `0x01` for true and `0x80` for false. -/
theorem Bool.encodes : Encodes Spec.bool Bool.Insts.LibrlpEncodeRlpEncode := by
  have he : ∀ x : Bool, strEnc (if x then [1#u8] else []) = [if x then 1#u8 else 128#u8] := by
    intro x; cases x <;> rfl
  refine Encodes.of_bytes (fun x => if x then [1#u8] else []) ?_ ?_ ?_ ?_ ?_ ?_ (fun _ => rfl)
    (fun _ _ => rfl)
  · intro x; cases x <;> rfl
  · intro x _
    rw [he]
    show Bool.Insts.LibrlpEncodeRlpEncode.encoded_length x ⦃ _ ⦄
    simp [Bool.Insts.LibrlpEncodeRlpEncode.encoded_length]
  · intro x _
    rw [he]
    simp [Bool.Insts.LibrlpEncodeRlpEncode.ENCODED_LEN]
  · intro x b h
    rw [he] at h ⊢
    show Bool.Insts.LibrlpEncodeRlpEncode.encode x b ⦃ _ ⦄
    unfold Bool.Insts.LibrlpEncodeRlpEncode.encode
    cases x <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> exact put_u8.spec b _ h
  · intro x out h
    rw [he] at h ⊢
    simp only [List.length_singleton] at h
    show Bool.Insts.LibrlpEncodeRlpEncode.encode_to_vec x out ⦃ _ ⦄
    unfold Bool.Insts.LibrlpEncodeRlpEncode.encode_to_vec
    cases x <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      exact alloc.vec.Vec.push_spec out _ (by omega)
  · intro x out h
    rw [he] at h ⊢
    simp only [List.length_singleton] at h ⊢
    show Bool.Insts.LibrlpEncodeRlpEncode.encode_to_slice x out ⦃ _ ⦄
    unfold Bool.Insts.LibrlpEncodeRlpEncode.encode_to_slice
    cases x <;> simp only [Bool.false_eq_true, ↓reduceIte]
    all_goals
      step as ⟨ out', hout ⟩
      refine ⟨rfl, ?_⟩
      rw [hout, Slice.set_val_eq]
      exact set_zero_eq h _

/-- **`()` encodes as the empty byte string.** -/
theorem Unit.encodes : Encodes Spec.unit Tuple.Insts.LibrlpEncodeRlpEncode := by
  have he : strEnc [] = [128#u8] := rfl
  refine Encodes.of_bytes (fun _ => []) ?_ ?_ ?_ ?_ ?_ ?_ (fun _ => rfl) (fun _ _ => rfl)
  · intro x; rfl
  · intro x _
    rw [he]
    show Tuple.Insts.LibrlpEncodeRlpEncode.encoded_length x ⦃ _ ⦄
    simp [Tuple.Insts.LibrlpEncodeRlpEncode.encoded_length]
  · intro x _
    rw [he]
    simp [Tuple.Insts.LibrlpEncodeRlpEncode.ENCODED_LEN]
  · intro x b h
    rw [he] at h ⊢
    exact put_u8.spec b _ h
  · intro x out h
    rw [he] at h ⊢
    simp only [List.length_singleton] at h
    exact alloc.vec.Vec.push_spec out _ (by omega)
  · intro x out h
    rw [he] at h ⊢
    simp only [List.length_singleton] at h ⊢
    show Tuple.Insts.LibrlpEncodeRlpEncode.encode_to_slice x out ⦃ _ ⦄
    unfold Tuple.Insts.LibrlpEncodeRlpEncode.encode_to_slice
    step as ⟨ out', hout ⟩
    refine ⟨rfl, ?_⟩
    rw [hout, Slice.set_val_eq]
    exact set_zero_eq h _

/-! ## Constant lengths

`Encodes` says that `ENCODED_LEN`, where it is a length, is that of every encoding. These say
where it is one: for `bool`, `()` and every `[u8; N]` but `[u8; 1]`, whose length depends on the
byte. -/

/-- `ENCODED_LEN` of `bool` is 1. -/
theorem Bool.encoded_len_some : Bool.Insts.LibrlpEncodeRlpEncode.ENCODED_LEN = some 1#usize := by
  simp [Bool.Insts.LibrlpEncodeRlpEncode.ENCODED_LEN]

/-- `ENCODED_LEN` of `()` is 1. -/
theorem Unit.encoded_len_some : Tuple.Insts.LibrlpEncodeRlpEncode.ENCODED_LEN = some 1#usize := by
  simp [Tuple.Insts.LibrlpEncodeRlpEncode.ENCODED_LEN]

/-- `ENCODED_LEN` of `[u8; N]` is the length of the header and the `N` bytes, if `N` is not 1. -/
theorem ArrayU8N.encoded_len_some (N : Std.Usize) (h1 : N.val ≠ 1)
    (h : (hdr .bytes N.val).length + N.val ≤ Usize.max) :
    ArrayU8N.Insts.LibrlpEncodeRlpEncode.ENCODED_LEN N ⦃ o =>
      ∃ n, o = some n ∧ n.val = (hdr .bytes N.val).length + N.val ⦄ := by
  rw [hdr_length] at h ⊢
  unfold ArrayU8N.Insts.LibrlpEncodeRlpEncode.ENCODED_LEN
  have a1 : ¬ N = 1#usize := by scalar_tac
  simp only [a1, ↓reduceIte]
  split
  · have : N.val < 56 := by scalar_tac
    simp only [this, ↓reduceIte] at h ⊢
    step as ⟨ n, hn ⟩
    exact ⟨n, rfl, by omega⟩
  · have : ¬ N.val < 56 := by scalar_tac
    simp only [this, ↓reduceIte] at h ⊢
    step as ⟨ k, hk ⟩
    step as ⟨ k1, hk1 ⟩
    step as ⟨ n, hn ⟩
    exact ⟨n, rfl, by omega⟩

/-- A codec that reads only byte strings: `hc` for the lists. -/
theorem decode_of_string {T : Type} {c : Codec T} {l rest : List Std.U8} {d : Slice Std.U8} {x : T}
    (h : StringPost l (.Ok d) rest) (hx : c.ofItem (.bytes (byteArray d.val)) = .ok x) :
    DecodePost c l (.Ok x) rest := by
  refine DecodePost.of_string h fun v => ?_
  rw [hx]
  constructor <;> intro h <;> cases h <;> rfl

theorem decode_of_string_bad {T : Type} {c : Codec T} {l rest : List Std.U8} {d : Slice Std.U8}
    {e : error.RlpError} (h : StringPost l (.Ok d) rest)
    (hx : ∀ v, c.ofItem (.bytes (byteArray d.val)) ≠ .ok v) : DecodePost c l (.Err e) rest := by
  refine DecodePost.of_string h fun v => ?_
  constructor
  · intro h; exact absurd h (hx v)
  · intro h; cases h

/-! ### Error messages -/

theorem toList_loop (b : ByteArray) (i : Nat) (r : List UInt8) :
    ByteArray.toList.loop b i r = r.reverse ++ b.data.toList.drop i := by
  fun_induction ByteArray.toList.loop b i r with
  | case1 i r h ih =>
    rw [ih, List.reverse_cons, List.append_assoc]
    congr 1
    have h' : i < b.data.toList.length := by simpa using h
    rw [List.drop_eq_getElem_cons h']
    simp only [List.singleton_append, List.cons.injEq, and_true]
    rw [← byteArray_getElem_eq_get b i h]
    simp [ByteArray.getElem_eq_getElem_data]
  | case2 i r h =>
    rw [List.drop_of_length_le (by
      have : b.data.toList.length = b.size := Array.length_toList
      omega), List.append_nil]

theorem byteArray_toStr (s : String) (h : s.toByteArray.size ≤ U32.max) :
    byteArray (Slice.val (toStr s h)) = s.toByteArray := by
  apply EthLib.Base.byteArray_eq_of_toList
  rw [byteArray_toList]
  unfold toStr
  rw [Slice.from_val, List.map_map]
  have h1 : s.toByteArray.toList = s.toByteArray.data.toList := by
    unfold ByteArray.toList
    rw [toList_loop]
    simp
  rw [h1]
  conv_rhs => rw [← List.map_id s.toByteArray.data.toList]
  rfl

/-- `String::from` of a literal. -/
theorem string_of_toStr (s : String) (h : s.toByteArray.size ≤ U32.max) :
    StdModel.string_of_str (toStr s h) = ok s := by
  unfold StdModel.string_of_str
  rw [byteArray_toStr]
  have : String.fromUTF8? s.toByteArray = some s := by
    unfold String.fromUTF8?
    rw [dite_eq_left s.isValidUTF8]
    rfl
  rw [this]

/-- Formatting never fails. What it writes is not modelled. -/
theorem new_display_ok {T : Type} (i : core.fmt.Display T) (x : T) :
    ∃ a, core.fmt.rt.Argument.new_display i x = ok a := ⟨_, rfl⟩

theorem arguments_new_ok {N M : Std.Usize} (x : Std.Array Std.U8 N)
    (y : Std.Array core.fmt.rt.Argument M) : ∃ a, core.fmt.Arguments.new x y = ok a := ⟨_, rfl⟩

theorem format_ok (a : core.fmt.Arguments) : ∃ s, alloc.fmt.format a = ok s := ⟨_, rfl⟩

/-! ### Decoding -/

/-- **`bool` decodes as EthLib's.** -/
theorem Bool.decodes : Decodes Spec.bool Bool.Insts.LibrlpDecodeRlpDecode := by
  intro buf
  show Bool.Insts.LibrlpDecodeRlpDecode.decode buf ⦃ _ ⦄
  unfold Bool.Insts.LibrlpDecodeRlpDecode.decode
  have hlist : ∀ xs v, Spec.bool.ofItem (.list xs) ≠ .ok v := by
    intro xs v h
    cases h
  -- Only the empty byte string and `[1]` hold a value.
  have hof : ∀ (d : List Std.U8) (v : Bool), Spec.bool.ofItem (.bytes (byteArray d)) = .ok v ↔
      (if v then [1#u8] else []) = d := by
    intro d v
    have h1 : (Codec.ofItem (.bytes (byteArray d)) : Except RlpError Bool) = .ok v ↔
        Codec.toItem v = .bytes (byteArray d) := Codec.ofItem_eq_ok_iff
    have h2 : (Codec.toItem v : Item) = .bytes (byteArray (if v then [1#u8] else [])) := by
      cases v <;> rfl
    refine h1.trans ?_
    rw [h2, Item.bytes.injEq]
    exact ⟨byteArray_inj, fun h => by rw [h]⟩
  step as ⟨ r, rest, hr ⟩
  cases r with
  | Err e =>
    reduce_try
    exact DecodePost.of_string_err hr hlist
  | Ok d =>
    reduce_try
    simp only [alloc.string.String.Insts.CoreConvertFromShared0Str.from, string_of_toStr,
      bind_ok]
    step as ⟨ b, hb ⟩
    have hdl := Slice.len_val d
    by_cases h0 : d.val = []
    · have : b = true := by rw [hb]; simp [Slice.length, h0]
      simp only [this, ↓reduceIte]
      reduce_try
      exact decode_of_string hr ((hof _ _).mpr (by rw [h0]; rfl))
    · have : ¬ b = true := by rw [hb]; simpa [Slice.length] using h0
      simp only [this, Bool.false_eq_true, ↓reduceIte]
      have hbad : d.val ≠ [1#u8] → ∀ v, Spec.bool.ofItem (.bytes (byteArray d.val)) ≠ .ok v := by
        intro h1 v hv
        have := (hof _ _).mp hv
        cases v
        · exact h0 this.symm
        · exact h1 this.symm
      by_cases h1 : d.len = 1#usize
      · simp only [h1, ↓reduceIte]
        obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp (show d.val.length = 1 by scalar_tac)
        step as ⟨ i, hi ⟩
        have hix : i = x := by simp [hi, hx]
        subst hix
        by_cases h2 : i = 1#u8
        · simp only [h2, ↓reduceIte]
          reduce_try
          exact decode_of_string hr ((hof _ _).mpr (by rw [hx, h2]; rfl))
        · simp only [h2, ↓reduceIte]
          reduce_try
          refine decode_of_string_bad hr (hbad fun h => ?_)
          rw [hx] at h
          exact h2 (List.cons.inj h).1
      · simp only [h1, ↓reduceIte]
        reduce_try
        refine decode_of_string_bad hr (hbad fun h => ?_)
        have := congrArg List.length h
        simp only [List.length_singleton] at this
        exact h1 (by scalar_tac)

/-- **`()` decodes from the empty byte string only.** -/
theorem Unit.decodes : Decodes Spec.unit Tuple.Insts.LibrlpDecodeRlpDecode := by
  intro buf
  show Tuple.Insts.LibrlpDecodeRlpDecode.decode buf ⦃ _ ⦄
  unfold Tuple.Insts.LibrlpDecodeRlpDecode.decode
  have hlist : ∀ xs v, Spec.unit.ofItem (.list xs) ≠ .ok v := by
    intro xs v h
    cases h
  step as ⟨ r, rest, hr ⟩
  cases r with
  | Err e =>
    reduce_try
    exact DecodePost.of_string_err hr hlist
  | Ok d =>
    reduce_try
    simp only [alloc.string.String.Insts.CoreConvertFromShared0Str.from, string_of_toStr,
      bind_ok]
    step as ⟨ b, hb ⟩
    by_cases h0 : d.val = []
    · have : b = true := by rw [hb]; simp [Slice.length, h0]
      simp only [this, ↓reduceIte]
      reduce_try
      exact decode_of_string hr (by rw [h0]; rfl)
    · have : ¬ b = true := by rw [hb]; simpa [Slice.length] using h0
      simp only [this, Bool.false_eq_true, ↓reduceIte]
      reduce_try
      refine decode_of_string_bad hr fun v hv => ?_
      have h1 : Item.bytes (byteArray []) = .bytes (byteArray d.val) := (unit_lawful _ v).mp hv
      exact h0 (byteArray_inj (Item.bytes.inj h1)).symm

/-- **`[u8; N]` decodes as an EthLib byte string of length `N`**, for every `N`. -/
theorem ArrayU8N.decodes (N : Std.Usize) :
    Decodes (Spec.array N) (ArrayU8N.Insts.LibrlpDecodeRlpDecode N) := by
  intro buf
  show ArrayU8N.Insts.LibrlpDecodeRlpDecode.decode N buf ⦃ _ ⦄
  unfold ArrayU8N.Insts.LibrlpDecodeRlpDecode.decode
  have hlist : ∀ xs v, (Spec.array N).ofItem (.list xs) ≠ .ok v := by
    intro xs v h
    cases h
  have hof : ∀ (d : List Std.U8) (v : Std.Array Std.U8 N),
      (Spec.array N).ofItem (.bytes (byteArray d)) = .ok v ↔ v.val = d := by
    intro d v
    refine (array_lawful N _ v).trans ?_
    show Item.bytes (byteArray v.val) = .bytes (byteArray d) ↔ _
    rw [Item.bytes.injEq]
    exact ⟨byteArray_inj, fun h => by rw [h]⟩
  step as ⟨ r, rest, hr ⟩
  cases r with
  | Err e =>
    reduce_try
    exact DecodePost.of_string_err hr hlist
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
      subst hs1
      refine decode_of_string hr ((hof _ _).mpr ?_)
      rw [hback, Array.from_slice_val _ _ hd]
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
      refine decode_of_string_bad hr fun v hv => h1 ?_
      have hv' := (hof _ _).mp hv
      apply UScalar.eq_of_val_eq
      rw [hdl, Slice.length, ← hv']
      exact v.property

/-- The error for bytes that are not UTF-8. -/
theorem utf8_error (e : alloc.string.FromUtf8Error) :
    decode.RlpDecodeString.decode.closure.Insts.CoreOpsFunctionFnOnceTupleFromUtf8ErrorRlpError.call_once
      () e = ok (.Custom "invalid UTF-8") := by
  unfold
    decode.RlpDecodeString.decode.closure.Insts.CoreOpsFunctionFnOnceTupleFromUtf8ErrorRlpError.call_once
  simp only [core.convert.IntoFrom.into, alloc.string.String.Insts.CoreConvertFromShared0Str.from,
    string_of_toStr, bind_ok]

theorem utf8_map_err (e : alloc.string.FromUtf8Error) :
    core.result.Result.map_err (T := String)
      decode.RlpDecodeString.decode.closure.Insts.CoreOpsFunctionFnOnceTupleFromUtf8ErrorRlpError
      (.Err e) () = ok (.Err (.Custom "invalid UTF-8")) := by
  show Std.bind
    (decode.RlpDecodeString.decode.closure.Insts.CoreOpsFunctionFnOnceTupleFromUtf8ErrorRlpError.call_once
    () e) _ = _
  rw [utf8_error]
  exact bind_ok _ _

/-- **`String` decodes as an EthLib byte string that is UTF-8.** -/
theorem String.decodes : Decodes Spec.string alloc.string.String.Insts.LibrlpDecodeRlpDecode := by
  intro buf
  show alloc.string.String.Insts.LibrlpDecodeRlpDecode.decode buf ⦃ _ ⦄
  unfold alloc.string.String.Insts.LibrlpDecodeRlpDecode.decode
  have hlist : ∀ xs v, Spec.string.ofItem (.list xs) ≠ .ok v := by
    intro xs v h
    cases h
  step as ⟨ r, rest, hr ⟩
  cases r with
  | Err e =>
    reduce_try
    exact DecodePost.of_string_err hr hlist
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
      exact decode_of_string hr ((string_lawful _ s).mpr (by
        show Item.bytes s.toByteArray = _
        rw [(fromUTF8_iff _ s).mp hu]))
    | none =>
      obtain ⟨e, hf⟩ : ∃ e, alloc.string.String.from_utf8 v = ok (.Err e) := ⟨⟨v⟩, by
        unfold alloc.string.String.from_utf8 StdModel.from_utf8
        rw [hd, hu]
        rfl⟩
      rw [hf]
      simp only [bind_ok, utf8_map_err, WP.spec_ok, WP.uncurry'_pair]
      refine decode_of_string_bad hr fun s hs => ?_
      have h1 : Item.bytes s.toByteArray = .bytes (byteArray d.val) := (string_lawful _ s).mp hs
      rw [(fromUTF8_iff _ s).mpr (Item.bytes.inj h1)] at hu
      cases hu

/-! ## `str` and `String` -/

/-- `str` is written as the slice of its bytes. -/
theorem str_eq (x : Str) :
    Str.Insts.LibrlpEncodeRlpEncode.encoded_length x =
      SliceU8.Insts.LibrlpEncodeRlpEncode.encoded_length x ∧
    (∀ b, Str.Insts.LibrlpEncodeRlpEncode.encode x b = encode.encode_bytes x b) ∧
    (∀ out, Str.Insts.LibrlpEncodeRlpEncode.encode_to_vec x out =
      encode.encode_bytes_to_vec x out) ∧
    ∀ out, Str.Insts.LibrlpEncodeRlpEncode.encode_to_slice x out =
      encode.encode_bytes_to_slice x out := by
  refine ⟨?_, fun _ => ?_, fun _ => ?_, fun _ => ?_⟩
  · unfold Str.Insts.LibrlpEncodeRlpEncode.encoded_length
    exact bind_ok (α := Slice Std.U8) x _
  · unfold Str.Insts.LibrlpEncodeRlpEncode.encode
    exact bind_ok (α := Slice Std.U8) x _
  · unfold Str.Insts.LibrlpEncodeRlpEncode.encode_to_vec
    exact bind_ok (α := Slice Std.U8) x _
  · unfold Str.Insts.LibrlpEncodeRlpEncode.encode_to_slice
    exact bind_ok (α := Slice Std.U8) x _

/-- **`str` encodes as the EthLib byte string of its bytes.** -/
theorem Str.encodes : Encodes Spec.str Str.Insts.LibrlpEncodeRlpEncode := by
  refine Encodes.of_bytes (T := Str) (fun s => Slice.val s) (fun _ => rfl) ?_ ?_ ?_ ?_ ?_
    (fun _ => rfl) (fun _ _ => rfl)
  · intro x h
    show Str.Insts.LibrlpEncodeRlpEncode.encoded_length x ⦃ _ ⦄
    rw [(str_eq x).1]
    exact SliceU8.encodes.encoded_length x _ (enc_bytes (d := Slice.val x)
      (Nat.lt_of_le_of_lt (Slice.property x) usize_max_lt)) h
  · intro x _
    simp [encode.RlpEncode.ENCODED_LEN.default]
  · intro x b h
    show Str.Insts.LibrlpEncodeRlpEncode.encode x b ⦃ _ ⦄
    rw [(str_eq x).2.1]
    exact encode_bytes.spec x b h
  · intro x out h
    show Str.Insts.LibrlpEncodeRlpEncode.encode_to_vec x out ⦃ _ ⦄
    rw [(str_eq x).2.2.1]
    exact encode_bytes_to_vec.spec x out h
  · intro x out h
    show Str.Insts.LibrlpEncodeRlpEncode.encode_to_slice x out ⦃ _ ⦄
    rw [(str_eq x).2.2.2]
    exact encode_bytes_to_slice.spec x out h

/-- The bytes of a string. -/
def strBytes (s : String) : List Std.U8 := s.toByteArray.data.toList.map StdModel.u8

theorem string_as_bytes_eq {s : String} (h : (strBytes s).length ≤ Usize.max) :
    StdModel.string_as_bytes s = ok (Slice.from (strBytes s) h) := by
  unfold StdModel.string_as_bytes
  exact dite_eq_left h

theorem length_le_strEnc (d : List Std.U8) : d.length ≤ (strEnc d).length := by
  unfold strEnc
  split
  · exact Nat.le_refl _
  · rw [List.length_append]; omega

/-- **`String` encodes as the EthLib byte string of its bytes.** -/
theorem String.encodes : Encodes Spec.string alloc.string.String.Insts.LibrlpEncodeRlpEncode := by
  -- Whatever fits, the bytes of the string fit in a slice.
  have hb : ∀ s : String, ∀ n, n + (strEnc (strBytes s)).length ≤ Usize.max →
      ∃ h, StdModel.string_as_bytes s = ok (Slice.from (strBytes s) h) := by
    intro s n h
    have := length_le_strEnc (strBytes s)
    exact ⟨by omega, string_as_bytes_eq (by omega)⟩
  refine Encodes.of_bytes strBytes (fun s => ?_) ?_ ?_ ?_ ?_ ?_ (fun _ => rfl) (fun _ _ => rfl)
  · show Item.bytes s.toByteArray = _
    rw [strBytes, ← eq_byteArray]
  · intro s h
    obtain ⟨h1, hs⟩ := hb s 0 (by omega)
    show alloc.string.String.Insts.LibrlpEncodeRlpEncode.encoded_length s ⦃ _ ⦄
    have hs' : alloc.string.String.Insts.LibrlpEncodeRlpEncode.encoded_length s =
        Str.Insts.LibrlpEncodeRlpEncode.encoded_length (Slice.from (strBytes s) h1) := by
      unfold alloc.string.String.Insts.LibrlpEncodeRlpEncode.encoded_length
        alloc.string.String.as_str
      rw [hs]
      exact bind_ok (α := Str) _ _
    rw [hs']
    have := Str.encodes.encoded_length (Slice.from (strBytes s) h1) (strEnc (strBytes s)) (by
      show Enc (.bytes (byteArray (Slice.val (Slice.from _ _)))) _
      rw [Slice.from_val]
      exact enc_bytes (Nat.lt_of_le_of_lt h1 usize_max_lt)) h
    exact this
  · intro s _
    simp [encode.RlpEncode.ENCODED_LEN.default]
  · intro s b h
    obtain ⟨h1, hs⟩ := hb s _ h
    show alloc.string.String.Insts.LibrlpEncodeRlpEncode.encode s b ⦃ _ ⦄
    unfold alloc.string.String.Insts.LibrlpEncodeRlpEncode.encode alloc.string.String.as_bytes
    rw [hs]
    simp only [bind_ok]
    have := encode_bytes.spec (Slice.from (strBytes s) h1) b (by rwa [Slice.from_val])
    rwa [Slice.from_val] at this
  · intro s out h
    obtain ⟨h1, hs⟩ := hb s _ h
    show alloc.string.String.Insts.LibrlpEncodeRlpEncode.encode_to_vec s out ⦃ _ ⦄
    unfold alloc.string.String.Insts.LibrlpEncodeRlpEncode.encode_to_vec
      alloc.string.String.as_bytes
    rw [hs]
    simp only [bind_ok]
    have := encode_bytes_to_vec.spec (Slice.from (strBytes s) h1) out (by rwa [Slice.from_val])
    rwa [Slice.from_val] at this
  · intro s out h
    have ho : out.val.length ≤ Usize.max := out.property
    obtain ⟨h1, hs⟩ := hb s 0 (by omega)
    show alloc.string.String.Insts.LibrlpEncodeRlpEncode.encode_to_slice s out ⦃ _ ⦄
    unfold alloc.string.String.Insts.LibrlpEncodeRlpEncode.encode_to_slice
      alloc.string.String.as_bytes
    rw [hs]
    simp only [bind_ok]
    have := encode_bytes_to_slice.spec (Slice.from (strBytes s) h1) out (by rwa [Slice.from_val])
    rwa [Slice.from_val] at this

end Librlp.Proofs
