module
public import Librlp.Proofs.Bytes
@[expose] public section

/-!
# EthLib's encoding, on lists of Rust bytes

`Enc x l` says that `l` is the encoding of the item `x`, and `EncAll xs l` that `l` is the encodings
of the items `xs`, one after another. Both are EthLib's functions, only with the bytes as a list of
`Std.U8`. The theorems say how an encoding is built and taken apart (`hdr`, `strEnc`), and that two
items at the front of the same bytes are the same item (`Enc.prefix`), which is EthLib's theorem
that decoding undoes encoding.
-/

open Aeneas Aeneas.Std Result
open EthLib.Serialization.Rlp
open Librlp.StdModel (byte u8 byteArray)

namespace Librlp.Proofs

/-- `l` is the encoding of `x`. -/
def Enc (x : Item) (l : List Std.U8) : Prop :=
  EthLib.Serialization.Rlp.encode x = .ok (byteArray l)

/-- `l` is the encodings of `xs`, one after another. -/
def EncAll (xs : List Item) (l : List Std.U8) : Prop := joinEncodings xs = .ok (byteArray l)

/-- The header of `n` bytes: EthLib's `lengthPrefix`. -/
def hdr (kind : PayloadKind) (n : Nat) : List Std.U8 :=
  if n < 56 then [ofNat8 (kind.offset + n)]
  else ofNat8 (kind.offset + 55 + (digits n).length) :: digits n

/-- Whether some bytes are a single one below `0x80`, which has no header. -/
def isLow : List Std.U8 → Bool
  | [b] => b.val < 0x80
  | _ => false

/-- The encoding of a byte string. -/
def strEnc (d : List Std.U8) : List Std.U8 :=
  if isLow d then d else hdr .bytes d.length ++ d

theorem lengthPrefix_eq (kind : PayloadKind) {n : Nat} (h : n < 2 ^ 64) :
    lengthPrefix kind n = .ok (byteArray (hdr kind n)) := by
  unfold lengthPrefix hdr
  by_cases h56 : n < 56
  · simp only [h56, ↓reduceIte]
    rfl
  · simp only [h56, h, ↓reduceIte, Except.ok.injEq]
    apply EthLib.Base.byteArray_eq_of_toList
    rw [byteArray_toList, List.map_cons, digits_length, digits, map_byte_u8]
    simp [byte_ofNat8]

theorem hdr_length (kind : PayloadKind) (n : Nat) :
    (hdr kind n).length = if n < 56 then 1 else 1 + (digits n).length := by
  unfold hdr
  split <;> simp [Nat.add_comm]

theorem hdr_length_pos (kind : PayloadKind) (n : Nat) : 1 ≤ (hdr kind n).length := by
  rw [hdr_length]; split <;> omega

theorem hdr_length_le (kind : PayloadKind) {n : Nat} (h : n < 2 ^ 64) :
    (hdr kind n).length ≤ 9 := by
  have := digits_length_le (n := n) (k := 8) (by simpa using h)
  rw [hdr_length]; split <;> omega

theorem isSingleLowByte_byteArray (d : List Std.U8) : isSingleLowByte (byteArray d) = isLow d := by
  unfold isSingleLowByte isLow
  match d with
  | [] => rfl
  | [b] => rfl
  | a :: b :: l => simp [byteArray_size]

/-! ## Building encodings -/

theorem enc_bytes {d : List Std.U8} (h : d.length < 2 ^ 64) :
    Enc (.bytes (byteArray d)) (strEnc d) := by
  unfold Enc strEnc
  rw [EthLib.Serialization.Rlp.encode, encodeBytes, isSingleLowByte_byteArray]
  by_cases hl : isLow d
  · simp [hl]
  · simp [hl, lengthPrefix_eq .bytes h, Bind.bind, Except.bind, pure, Except.pure]

theorem enc_list {xs : List Item} {p : List Std.U8} (h : EncAll xs p) (hp : p.length < 2 ^ 64) :
    Enc (.list xs) (hdr .list p.length ++ p) := by
  unfold Enc
  rw [EthLib.Serialization.Rlp.encode, h]
  simp [lengthPrefix_eq .list hp, Bind.bind, Except.bind, pure, Except.pure]

theorem encAll_nil : EncAll [] [] := rfl

theorem encAll_cons {x : Item} {xs : List Item} {l m : List Std.U8} (hx : Enc x l)
    (hxs : EncAll xs m) : EncAll (x :: xs) (l ++ m) := by
  unfold EncAll
  rw [joinEncodings_cons, hx, hxs]
  simp [Bind.bind, Except.bind, pure, Except.pure]

theorem encAll_append {xs ys : List Item} {l m : List Std.U8} (hx : EncAll xs l)
    (hy : EncAll ys m) : EncAll (xs ++ ys) (l ++ m) := by
  induction xs generalizing l with
  | nil =>
    have : l = [] := byteArray_inj (Except.ok.inj hx).symm
    subst this
    exact hy
  | cons x xs ih =>
    obtain ⟨a, b, ha, hb, hab⟩ := joinEncodings_cons_ok x xs _ hx
    rw [eq_byteArray a] at ha hab
    rw [eq_byteArray b] at hb hab
    rw [← byteArray_append] at hab
    rw [byteArray_inj hab, List.append_assoc, List.cons_append]
    exact encAll_cons ha (ih hb)

/-! ## Taking encodings apart -/

theorem Enc.inj {x : Item} {l m : List Std.U8} (hl : Enc x l) (hm : Enc x m) : l = m :=
  byteArray_inj (Except.ok.inj (hl.symm.trans hm))

theorem EncAll.inj {xs : List Item} {l m : List Std.U8} (hl : EncAll xs l) (hm : EncAll xs m) :
    l = m :=
  byteArray_inj (Except.ok.inj (hl.symm.trans hm))

theorem encAll_nil_iff {l : List Std.U8} : EncAll [] l ↔ l = [] :=
  ⟨fun h => h.inj encAll_nil, fun h => h ▸ encAll_nil⟩

theorem EncAll.cons_inv {x : Item} {xs : List Item} {p : List Std.U8} (h : EncAll (x :: xs) p) :
    ∃ l m, Enc x l ∧ EncAll xs m ∧ p = l ++ m := by
  obtain ⟨a, b, ha, hb, hab⟩ := joinEncodings_cons_ok x xs _ h
  rw [eq_byteArray a] at ha hab
  rw [eq_byteArray b] at hb hab
  rw [← byteArray_append] at hab
  exact ⟨_, _, ha, hb, byteArray_inj hab⟩

theorem Enc.list_inv {xs : List Item} {e : List Std.U8} (h : Enc (.list xs) e) :
    ∃ p, EncAll xs p ∧ p.length < 2 ^ 64 ∧ e = hdr .list p.length ++ p := by
  obtain ⟨payload, pre, hp, hPre, -⟩ := encode_list_ok xs _ h
  rw [eq_byteArray payload] at hp
  have hlt : payload.size < 2 ^ 64 := by
    apply Nat.lt_of_not_le
    intro hle
    rw [lengthPrefix_too_long .list _ hle] at hPre
    cases hPre
  have hlen : (payload.data.toList.map u8).length = payload.size := by
    rw [List.length_map]; exact Array.length_toList
  exact ⟨_, hp, by rwa [hlen], h.inj (enc_list hp (by rwa [hlen]))⟩

theorem Enc.bytes_inv {d e : List Std.U8} (h : Enc (.bytes (byteArray d)) e) :
    d.length < 2 ^ 64 ∧ e = strEnc d := by
  have := (encode_bytes_succeeds_iff (byteArray d)).mp ⟨_, h⟩
  rw [byteArray_size] at this
  exact ⟨this, h.inj (enc_bytes this)⟩

/-- Whatever has an encoding is a byte string or a list. -/
theorem Enc.cases {x : Item} {e : List Std.U8} (h : Enc x e) :
    (∃ d, x = .bytes (byteArray d) ∧ d.length < 2 ^ 64 ∧ e = strEnc d) ∨
      (∃ xs p, x = .list xs ∧ EncAll xs p ∧ p.length < 2 ^ 64 ∧
        e = hdr .list p.length ++ p) := by
  cases x with
  | bytes data =>
    rw [eq_byteArray data] at h ⊢
    exact .inl ⟨_, rfl, h.bytes_inv⟩
  | list xs =>
    obtain ⟨p, hp⟩ := h.list_inv
    exact .inr ⟨xs, p, rfl, hp⟩

theorem strEnc_ne_nil (d : List Std.U8) : strEnc d ≠ [] := by
  unfold strEnc
  split
  · rename_i h
    intro h0
    rw [h0] at h
    simp [isLow] at h
  · intro h0
    have h1 := congrArg List.length h0
    have h2 := hdr_length_pos .bytes d.length
    rw [List.length_append, List.length_nil] at h1
    omega

theorem Enc.ne_nil {x : Item} {e : List Std.U8} (h : Enc x e) : e ≠ [] := by
  rcases h.cases with ⟨d, -, -, rfl⟩ | ⟨xs, p, -, -, -, rfl⟩
  · exact strEnc_ne_nil d
  · intro h0
    have h1 := congrArg List.length h0
    have h2 := hdr_length_pos .list p.length
    rw [List.length_append, List.length_nil] at h1
    omega

theorem Enc.length_pos {x : Item} {e : List Std.U8} (h : Enc x e) : 1 ≤ e.length :=
  List.length_pos_iff.mpr h.ne_nil

/-- What EthLib's decoder reads at the front of an encoding and more bytes. -/
theorem Enc.decodeItem {x : Item} {b l r : List Std.U8} (h : Enc x l) (hb : b = l ++ r) :
    ∃ hn, EthLib.Serialization.Rlp.decodeItem (byteArray b) 0 (byteArray b).size
      = .ok (x, ⟨l.length, hn⟩) := by
  subst hb
  obtain ⟨hn, hd⟩ := decodeItem_encode x _ h (input := byteArray (l ++ r)) (pos := 0)
    (stop := (byteArray (l ++ r)).size) (rest := r.map byte) (Nat.le_refl _)
    (by rw [ByteArray.extract_zero_size]; simp)
  have he : 0 + (byteArray l).size = l.length := by simp
  exact ⟨by rw [← he]; exact hn, by simp only [he] at hd; exact hd⟩

/-- Two items at the front of the same bytes are the same item. -/
theorem Enc.prefix {x y : Item} {l m r s : List Std.U8} (hx : Enc x l) (hy : Enc y m)
    (h : l ++ r = m ++ s) : x = y ∧ l = m ∧ r = s := by
  obtain ⟨_, h1⟩ := hx.decodeItem (r := r) rfl
  obtain ⟨_, h2⟩ := hy.decodeItem (r := s) h
  rw [h1] at h2
  simp only [Except.ok.injEq, Prod.mk.injEq] at h2
  obtain ⟨rfl, -⟩ := h2
  have := hx.inj hy
  subst this
  exact ⟨rfl, rfl, List.append_cancel_left h⟩

/-- The items of a payload are the only ones with those encodings. -/
theorem EncAll.unique {xs ys : List Item} {p : List Std.U8} (hx : EncAll xs p)
    (hy : EncAll ys p) : xs = ys := by
  induction xs generalizing ys p with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      obtain ⟨l, m, hl, -, hp⟩ := hy.cons_inv
      rw [encAll_nil_iff.mp hx] at hp
      exact absurd (List.append_eq_nil_iff.mp hp.symm).1 hl.ne_nil
  | cons x xs ih =>
    obtain ⟨l, m, hl, hm, hp⟩ := hx.cons_inv
    cases ys with
    | nil =>
      rw [encAll_nil_iff.mp hy] at hp
      exact absurd (List.append_eq_nil_iff.mp hp.symm).1 hl.ne_nil
    | cons y ys =>
      obtain ⟨l', m', hl', hm', hp'⟩ := hy.cons_inv
      obtain ⟨rfl, -, rfl⟩ := hl.prefix hl' (hp.symm.trans hp')
      rw [ih hm hm']

/-! ## The size of the payload -/

/-- The number of bytes after the header of an item: the bytes of a byte string, or the encodings of
the items of a list. This is what librlp limits to 1 GiB. -/
def payloadSize : Item → Nat
  | .bytes d => d.size
  | .list xs => match joinEncodings xs with
    | .ok p => p.size
    | .error _ => 0

theorem payloadSize_bytes (d : List Std.U8) : payloadSize (.bytes (byteArray d)) = d.length :=
  byteArray_size d

theorem payloadSize_list {xs : List Item} {p : List Std.U8} (h : EncAll xs p) :
    payloadSize (.list xs) = p.length := by
  have h' : joinEncodings xs = .ok (byteArray p) := h
  simp only [payloadSize, h']
  exact byteArray_size p

theorem Enc.payloadSize_le {x : Item} {e : List Std.U8} (h : Enc x e) :
    payloadSize x ≤ e.length := by
  rcases h.cases with ⟨d, rfl, -, rfl⟩ | ⟨xs, p, rfl, hp, -, rfl⟩
  · rw [payloadSize_bytes, strEnc]
    split <;> simp
  · rw [payloadSize_list hp]
    simp

end Librlp.Proofs
