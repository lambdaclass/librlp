module
public import Librlp.Proofs.Buf
@[expose] public section

/-!
# What the theorems say about a type

* `Encodes c inst`: the seven members of `inst : RlpEncode T` agree with EthLib's encoding of the
  item that the codec `c` gives for each value.
* `Decodes c inst`: `inst : RlpDecode T` reads from the front of the input exactly the items that
  hold a value of the type according to `c`, and returns that value.

The codecs are in `Librlp/Spec.lean`. `verification/README.md` lists all that one has to read to
know what the theorems say.

The rest of this file is what follows for any type: the provided methods of the traits, and
`decode_exact`. The last part (`ListPost`) is how the decoders of tuples, structs and lists are
proved, one field at a time.
-/

open Aeneas Aeneas.Std Result
open EthLib.Serialization.Rlp
open librlp
open Librlp.StdModel (byte u8 byteArray)

set_option maxRecDepth 2048

namespace Librlp.Proofs

variable {T : Type}

/-- A run that satisfies some specification returns a value that satisfies it. -/
theorem eq_ok_of_spec {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ x, m = ok x ∧ P x := by
  cases m with
  | ret x => exact ⟨x, rfl, by simpa using h⟩
  | vis i k => simp at h
  | div => simp at h

/-! ## Encoding -/

/-- **`inst` encodes as EthLib does.** `e` is the encoding of the item of the value `x`. If it fits
where it is written, no method panics, and each writes `e` or gives its length. -/
structure Encodes (c : Codec T) (inst : encode.RlpEncode T) : Prop where
  /-- `encoded_length` is the number of bytes of the encoding. -/
  encoded_length : ∀ x e, Enc (c.toItem x) e → e.length ≤ Usize.max →
    inst.encoded_length x ⦃ n => n.val = e.length ⦄
  /-- `ENCODED_LEN`, if there is one, is that length for every value. -/
  encoded_len : ∀ x e, Enc (c.toItem x) e → e.length ≤ Usize.max →
    inst.ENCODED_LEN ⦃ o => ∀ n, o = some n → n.val = e.length ⦄
  /-- `encode` writes the encoding to the buffer. -/
  encode : ∀ x e b, Enc (c.toItem x) e → Room b e.length →
    inst.encode x b ⦃ b' => Appends b b' e ⦄
  /-- `encode_to_vec` appends the encoding to the vector. -/
  encode_to_vec : ∀ x e (out : alloc.vec.Vec Std.U8), Enc (c.toItem x) e →
    out.val.length + e.length ≤ Usize.max →
    inst.encode_to_vec x out ⦃ out' => out'.val = out.val ++ e ⦄
  /-- `encode_to_slice` writes the encoding at the start of the slice, leaves the rest as it is, and
  returns the length. -/
  encode_to_slice : ∀ x e (out : Slice Std.U8), Enc (c.toItem x) e → e.length ≤ out.val.length →
    inst.encode_to_slice x out ⦃ n out' =>
      n.val = e.length ∧ out'.val = e ++ out.val.drop e.length ⦄
  /-- `to_rlp` returns the encoding. -/
  to_rlp : ∀ x e, Enc (c.toItem x) e → e.length ≤ Usize.max → inst.to_rlp x ⦃ v => v.val = e ⦄
  /-- `encode_into` replaces what the vector holds by the encoding. -/
  encode_into : ∀ x e out, Enc (c.toItem x) e → e.length ≤ Usize.max →
    inst.encode_into x out ⦃ v => v.val = e ⦄

/-! ### The provided methods -/

theorem to_rlp_default.spec (inst : encode.RlpEncode T) (x : T) (e : List Std.U8)
    (hl : inst.encoded_length x ⦃ n => n.val = e.length ⦄)
    (hv : inst.encode_to_vec x (alloc.vec.Vec.new Std.U8) ⦃ out => out.val = e ⦄) :
    encode.RlpEncode.to_rlp.default inst x ⦃ v => v.val = e ⦄ := by
  unfold encode.RlpEncode.to_rlp.default
  step with hl as ⟨ n, _ ⟩
  unfold alloc.vec.Vec.with_capacity
  exact hv

theorem encode_into_default.spec (inst : encode.RlpEncode T) (x : T) (e : List Std.U8)
    (out : alloc.vec.Vec Std.U8) (hl : inst.encoded_length x ⦃ n => n.val = e.length ⦄)
    (hv : inst.encode_to_vec x (alloc.vec.Vec.new Std.U8) ⦃ out => out.val = e ⦄) :
    encode.RlpEncode.encode_into.default inst x out ⦃ v => v.val = e ⦄ := by
  unfold encode.RlpEncode.encode_into.default alloc.vec.Vec.clear alloc.vec.Vec.reserve
  simp only [bind_ok]
  step with hl as ⟨ n, _ ⟩
  exact hv

theorem encode_to_vec_default.spec (inst : encode.RlpEncode T) (x : T) (e : List Std.U8)
    (out : alloc.vec.Vec Std.U8) (h : out.val.length + e.length ≤ Usize.max)
    (hb : ∀ b, Room b e.length → inst.encode x b ⦃ b' => Appends b b' e ⦄) :
    encode.RlpEncode.encode_to_vec.default inst x out ⦃ out' => out'.val = out.val ++ e ⦄ := by
  unfold encode.RlpEncode.encode_to_vec.default
  step as ⟨ b, hn ⟩
  step with hb b (hn.room (by omega)) as ⟨ b', hb' ⟩
  step with finish.spec b b' e hn hb' (by omega) as ⟨ v, hv ⟩
  have hd : (alloc.vec.Vec.deref v).length = e.length := by
    show List.length _ = _
    rw [deref_val, hv]
  step as ⟨ out', hout ⟩
  rw [hout, deref_val, hv]

theorem encode_to_slice_default.spec (inst : encode.RlpEncode T) (x : T) (e : List Std.U8)
    (out : Slice Std.U8) (h : e.length ≤ out.val.length)
    (hr : inst.to_rlp x ⦃ v => v.val = e ⦄) :
    encode.RlpEncode.encode_to_slice.default inst x out ⦃ n out' =>
      n.val = e.length ∧ out'.val = e ++ out.val.drop e.length ⦄ := by
  unfold encode.RlpEncode.encode_to_slice.default
  step with hr as ⟨ v, hv ⟩
  have hvl : (alloc.vec.Vec.len v).val = e.length := by rw [alloc.vec.Vec.len_val, ← hv]
  step as ⟨ s, back, hs, hsl, hback ⟩
  have hds : (alloc.vec.Vec.deref v).length = e.length := by
    show List.length _ = _
    rw [deref_val, hv]
  step as ⟨ s2, hs2 ⟩
  subst hs2
  refine ⟨hvl, ?_⟩
  rw [hback, deref_val, hv, setSlice_eq _ _ _ (by omega)]
  simp

/-- An implementation that keeps the provided `to_rlp` and `encode_into`. -/
theorem Encodes.of_provided {c : Codec T} {inst : encode.RlpEncode T}
    (encoded_length : ∀ x e, Enc (c.toItem x) e → e.length ≤ Usize.max →
      inst.encoded_length x ⦃ n => n.val = e.length ⦄)
    (encoded_len : ∀ x e, Enc (c.toItem x) e → e.length ≤ Usize.max →
      inst.ENCODED_LEN ⦃ o => ∀ n, o = some n → n.val = e.length ⦄)
    (encode_buf : ∀ x e b, Enc (c.toItem x) e → Room b e.length →
      inst.encode x b ⦃ b' => Appends b b' e ⦄)
    (encode_to_vec : ∀ x e (out : alloc.vec.Vec Std.U8), Enc (c.toItem x) e →
      out.val.length + e.length ≤ Usize.max →
      inst.encode_to_vec x out ⦃ out' => out'.val = out.val ++ e ⦄)
    (encode_to_slice : ∀ x e (out : Slice Std.U8), Enc (c.toItem x) e →
      e.length ≤ out.val.length → inst.encode_to_slice x out ⦃ n out' =>
        n.val = e.length ∧ out'.val = e ++ out.val.drop e.length ⦄)
    (h1 : ∀ x, inst.to_rlp x = encode.RlpEncode.to_rlp.default inst x)
    (h2 : ∀ x out, inst.encode_into x out = encode.RlpEncode.encode_into.default inst x out) :
    Encodes c inst where
  encoded_length
  encoded_len
  encode := encode_buf
  encode_to_vec
  encode_to_slice
  to_rlp x e h he := by
    rw [h1]
    refine to_rlp_default.spec inst x e (encoded_length x e h he) ?_
    simpa using encode_to_vec x e (alloc.vec.Vec.new Std.U8) h (by simpa using he)
  encode_into x e out h he := by
    rw [h2]
    refine encode_into_default.spec inst x e out (encoded_length x e h he) ?_
    simpa using encode_to_vec x e (alloc.vec.Vec.new Std.U8) h (by simpa using he)

/-- `encode_short_list` appends the list if it has at most 1024 bytes, and says whether it did. -/
theorem encode_short_list.spec (inst : encode.RlpEncode T) (x : T) (e : List Std.U8)
    (len : Std.Usize) (out : alloc.vec.Vec Std.U8) (hlen : len.val = e.length)
    (h : out.val.length + e.length ≤ Usize.max)
    (hs : ∀ out : Slice Std.U8, e.length ≤ out.val.length →
      inst.encode_to_slice x out ⦃ n out' =>
        n.val = e.length ∧ out'.val = e ++ out.val.drop e.length ⦄) :
    encode.encode_short_list inst x len out ⦃ done out' =>
      (e.length ≤ 1024 ∧ done = true ∧ out'.val = out.val ++ e) ∨
      (1024 < e.length ∧ done = false ∧ out' = out) ⦄ := by
  unfold encode.encode_short_list
  have hmax : encode.MAX_SLICE_LEN.val = 1024 := by simp [encode.MAX_SLICE_LEN]
  by_cases hbig : len > encode.MAX_SLICE_LEN
  · have hm : 1024 < e.length := by
      have : encode.MAX_SLICE_LEN.val < len.val := hbig
      omega
    simp [hbig, hm]
  · have hm : e.length ≤ 1024 := by
      have : ¬ encode.MAX_SLICE_LEN.val < len.val := hbig
      omega
    simp only [hbig, ↓reduceIte]
    have hol : (alloc.vec.Vec.len out).val = out.val.length := alloc.vec.Vec.len_val _
    step as ⟨ i, hi ⟩
    step as ⟨ out1, hout1 ⟩
    have hout1' : out1.val = out.val ++ List.replicate e.length 0#u8 := by
      rw [hout1, resize_grow _ _ _ (by omega), show i.val - out.val.length = e.length by omega]
    have hout1l : out1.val.length = out.val.length + e.length := by
      rw [hout1', List.length_append, List.length_replicate]
    step as ⟨ s, back, hsv, _, hback ⟩
    have hsv' : s.val = List.replicate e.length 0#u8 := by
      rw [hsv, hout1', hol]
      exact List.drop_left' rfl
    step with hs s (by rw [hsv']; simp) as ⟨ n, s1, hn, hs1 ⟩
    step
    refine Or.inl ⟨hm, ?_⟩
    rw [hback, hs1, hsv', hout1', hol, setSlice_eq _ _ _ (by simp)]
    simp

/-! ## Decoding -/

/-- What a decoder gives for the input `l`, where `rest` is what it leaves: a value that the item at
the front of `l` holds, or an error if the front of `l` is not an item that holds a value. An item
whose payload has more than 1 GiB is always an error. -/
def DecodePost (c : Codec T) (l : List Std.U8) (r : core.result.Result T error.RlpError)
    (rest : List Std.U8) : Prop :=
  match r with
  | .Ok v => ∃ x e, Enc x e ∧ l = e ++ rest ∧ payloadSize x ≤ maxPayload ∧ c.ofItem x = .ok v
  | .Err _ => ∀ x e t v, Enc x e → l = e ++ t → payloadSize x ≤ maxPayload → c.ofItem x ≠ .ok v

/-- **`inst` decodes as EthLib does**, for every input, and never panics. -/
def Decodes (c : Codec T) (inst : decode.RlpDecode T) : Prop :=
  ∀ buf, inst.decode buf ⦃ r rest => DecodePost c buf.val r rest.val ⦄

/-- What `decode_exact` gives for the input `l`: what EthLib's typed decoder does, except that it
rejects a payload of more than 1 GiB. -/
def ExactPost (c : Codec T) (l : List Std.U8) (r : core.result.Result T error.RlpError) : Prop :=
  match r with
  | .Ok v => @Codec.decode T c (byteArray l) = .ok v
  | .Err _ => ∀ v, @Codec.decode T c (byteArray l) = .ok v →
      ∃ x, Enc x l ∧ maxPayload < payloadSize x

/-- EthLib decodes some bytes to a value if they are the encoding of an item that holds it. -/
theorem codec_decode_iff (c : Codec T) (l : List Std.U8) (v : T) :
    @Codec.decode T c (byteArray l) = .ok v ↔ ∃ x, Enc x l ∧ c.ofItem x = .ok v := by
  unfold Codec.decode
  constructor
  · intro h
    cases hd : EthLib.Serialization.Rlp.decode (byteArray l) with
    | error e => simp [hd, Bind.bind, Except.bind] at h
    | ok x =>
      simp only [hd, Bind.bind, Except.bind] at h
      exact ⟨x, encode_decode _ _ hd, h⟩
  · rintro ⟨x, hx, hv⟩
    simp only [decode_encode x _ hx, Bind.bind, Except.bind]
    exact hv

/-- **`decode_exact` is EthLib's typed decoder**, up to the limit of 1 GiB. -/
theorem Decodes.decode_exact {c : Codec T} {inst : decode.RlpDecode T} (h : Decodes c inst)
    (buf : Slice Std.U8) : decode.decode_exact inst buf ⦃ r => ExactPost c buf.val r ⦄ := by
  unfold decode.decode_exact
  step with h buf as ⟨ r, rest, hr ⟩
  cases r with
  | Err e =>
    reduce_try
    intro v hv
    obtain ⟨x, hx, hv⟩ := (codec_decode_iff c _ v).mp hv
    refine ⟨x, hx, ?_⟩
    by_contra hle
    exact hr x _ [] v hx (by simp) (by omega) hv
  | Ok v =>
    reduce_try
    obtain ⟨x, e, hx, hl, hle, hv⟩ := hr
    split
    · rename_i h0
      have : rest.val = [] := List.length_eq_zero_iff.mp ((Slice.len_val rest).symm.trans h0)
      rw [WP.spec_ok]
      rw [this, List.append_nil] at hl
      exact (codec_decode_iff c _ v).mpr ⟨x, hl ▸ hx, hv⟩
    · rename_i h0
      rw [WP.spec_ok]
      intro w hw
      obtain ⟨y, hy, -⟩ := (codec_decode_iff c _ w).mp hw
      obtain ⟨-, -, h1⟩ := hx.prefix hy (r := rest.val) (s := []) (by rw [← hl]; simp)
      exact absurd (by rw [Slice.len_val, Slice.length, h1]; rfl) h0

/-! ## Lists, one item at a time -/

/-- What is known once a payload `p` is read: `K xs v` says that the items `xs` hold the value
`v`. -/
def ListPost (K : List Item → T → Prop) (p : List Std.U8)
    (r : core.result.Result T error.RlpError) : Prop :=
  match r with
  | .Ok v => ∃ xs, EncAll xs p ∧ K xs v
  | .Err _ => ∀ xs v, EncAll xs p → ¬ K xs v

/-- The first item holds a value `a`, and the other ones satisfy `K a`. -/
def Field {A : Type} (c : Codec A) (K : A → List Item → T → Prop) (xs : List Item) (v : T) : Prop :=
  ∃ x xs' a, xs = x :: xs' ∧ c.ofItem x = .ok a ∧ K a xs' v

/-- There are no more items, and the value is `w`. -/
def End (w : T) (xs : List Item) (v : T) : Prop := xs = [] ∧ v = w

theorem DecodePost.rest_le {A : Type} {c : Codec A} {p rest : List Std.U8} {a : A}
    (h : DecodePost c p (.Ok a) rest) : rest.length ≤ p.length := by
  obtain ⟨x, e, -, hl, -⟩ := h
  rw [hl, List.length_append]
  omega

theorem ListPost.field_ok {A : Type} {c : Codec A} {K : A → List Item → T → Prop}
    {p rest : List Std.U8} {a : A} {r : core.result.Result T error.RlpError}
    (h : DecodePost c p (.Ok a) rest) (hr : ListPost (K a) rest r) : ListPost (Field c K) p r := by
  obtain ⟨x, e, hx, hl, -, ha⟩ := h
  cases r with
  | Ok v =>
    obtain ⟨xs, hxs, hv⟩ := hr
    exact ⟨x :: xs, hl ▸ encAll_cons hx hxs, x, xs, a, rfl, ha, hv⟩
  | Err e' =>
    rintro xs v hxs ⟨y, ys, b, rfl, hb, hK⟩
    obtain ⟨l, m, hy, hys, hp⟩ := hxs.cons_inv
    obtain ⟨rfl, -, rfl⟩ := hx.prefix hy (hl.symm.trans hp)
    rw [ha] at hb
    cases hb
    exact hr ys v hys hK

theorem ListPost.field_err {A : Type} {c : Codec A} {K : A → List Item → T → Prop}
    {p rest : List Std.U8} {e e' : error.RlpError} (hp : p.length ≤ maxPayload)
    (h : DecodePost c p (.Err e) rest) : ListPost (Field c K) p (.Err e') := by
  rintro xs v hxs ⟨y, ys, b, rfl, hb, -⟩
  obtain ⟨l, m, hy, -, rfl⟩ := hxs.cons_inv
  have := hy.payloadSize_le
  rw [List.length_append] at hp
  exact h y l m b hy rfl (by omega) hb

theorem ListPost.end_ok {p : List Std.U8} {w : T} (h : p = []) : ListPost (End w) p (.Ok w) :=
  ⟨[], h ▸ encAll_nil, rfl, rfl⟩

theorem ListPost.end_err {p : List Std.U8} {w : T} {e : error.RlpError} (h : p ≠ []) :
    ListPost (End w) p (.Err e) := by
  rintro xs v hxs ⟨rfl, -⟩
  exact h (encAll_nil_iff.mp hxs)

/-- A codec that only reads lists, whose items must satisfy `K`. -/
def ReadsList (c : Codec T) (K : List Item → T → Prop) : Prop :=
  (∀ d v, c.ofItem (.bytes d) ≠ .ok v) ∧ ∀ xs v, c.ofItem (.list xs) = .ok v ↔ K xs v

theorem DecodePost.of_list {c : Codec T} {K : List Item → T → Prop} (hc : ReadsList c K)
    {l rest : List Std.U8} {p : Slice Std.U8} {r : core.result.Result T error.RlpError}
    (h : ListPayloadPost l (.Ok p) rest) (hr : ListPost K p.val r) : DecodePost c l r rest := by
  obtain ⟨hl, hp⟩ := h
  have h64 := maxPayload_lt
  cases r with
  | Ok v =>
    obtain ⟨xs, hxs, hv⟩ := hr
    exact ⟨.list xs, _, enc_list hxs (by omega), hl, by rwa [payloadSize_list hxs],
      (hc.2 xs v).mpr hv⟩
  | Err e =>
    intro x f t v hx ht hle hv
    rcases hx.cases with ⟨d, rfl, -, -⟩ | ⟨xs, q, rfl, hq, -, rfl⟩
    · exact hc.1 _ v hv
    · rw [payloadSize_list hq] at hle
      -- Both headers are at the front of the input, so they are the same.
      have h1 := headL_list hp rest
      rw [← hl, ht, headL_list hle t] at h1
      simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at h1
      have h2 := hl.symm.trans ht
      rw [h1.2, List.append_assoc, List.append_assoc] at h2
      obtain ⟨h3, -⟩ := List.append_inj (List.append_cancel_left h2) h1.2.symm
      exact hr xs v (h3 ▸ hq) ((hc.2 xs v).mp hv)

theorem DecodePost.of_list_err {c : Codec T} {K : List Item → T → Prop} (hc : ReadsList c K)
    {l rest rest' : List Std.U8} {e e' : error.RlpError} (h : ListPayloadPost l (.Err e) rest) :
    DecodePost c l (.Err e') rest' := by
  intro x f t v hx ht hle hv
  rcases hx.cases with ⟨d, rfl, -, -⟩ | ⟨xs, q, rfl, hq, -, rfl⟩
  · exact hc.1 _ v hv
  · rw [payloadSize_list hq] at hle
    exact h q t ht hle

/-- Reading the next field of a structure gives a value exactly when the next item holds one. -/
theorem field_bind_iff {A : Type} (c : Codec A) {n : Nat} {items : List Item}
    {f : A × List Item → Except RlpError T} {y : T} :
    (Spec.field c n items >>= f) = .ok y ↔
      ∃ i rest x, items = i :: rest ∧ c.ofItem i = .ok x ∧ f (x, rest) = .ok y := by
  cases items with
  | nil =>
    constructor
    · intro h; cases h
    · rintro ⟨i, rest, x, h, -⟩; cases h
  | cons i rest =>
    have hf : Spec.field c n (i :: rest) = ((c.ofItem i).mapError (.inField (n - (rest.length + 1)))
        >>= fun x => .ok (x, rest)) := rfl
    rw [hf]
    cases hx : c.ofItem i with
    | error e =>
      constructor
      · intro h; cases h
      · rintro ⟨i', rest', x, h, hx', -⟩
        cases h
        rw [hx] at hx'
        cases hx'
    | ok x =>
      constructor
      · intro h; exact ⟨i, rest, x, rfl, hx, h⟩
      · rintro ⟨i', rest', x', h, hx', hy⟩
        cases h
        rw [hx] at hx'
        cases hx'
        exact hy

/-- A type that is written as a byte string, from its payload. -/
theorem DecodePost.of_string {c : Codec T} {l rest : List Std.U8} {d : Slice Std.U8}
    {r : core.result.Result T error.RlpError} (h : StringPost l (.Ok d) rest)
    (hr : ∀ v, c.ofItem (.bytes (byteArray d.val)) = .ok v ↔ r = .Ok v) :
    DecodePost c l r rest := by
  obtain ⟨hl, hd⟩ := h
  have h64 := maxPayload_lt
  have he := enc_bytes (d := d.val) (by omega)
  cases r with
  | Ok v => exact ⟨_, _, he, hl, by rwa [payloadSize_bytes], (hr v).mpr rfl⟩
  | Err e =>
    intro x f t v hx ht _ hv
    obtain ⟨rfl, -, -⟩ := he.prefix hx (hl.symm.trans ht)
    cases (hr v).mp hv

theorem DecodePost.of_string_err {c : Codec T} {l rest rest' : List Std.U8}
    {e e' : error.RlpError} (h : StringPost l (.Err e) rest)
    (hc : ∀ xs v, c.ofItem (.list xs) ≠ .ok v) : DecodePost c l (.Err e') rest' := by
  intro x f t v hx ht hle hv
  rcases hx.cases with ⟨d, rfl, -, rfl⟩ | ⟨xs, q, rfl, -⟩
  · rw [payloadSize_bytes] at hle
    exact h d t ht hle
  · exact hc xs v hv

end Librlp.Proofs
