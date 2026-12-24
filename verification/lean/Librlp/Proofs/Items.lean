module
public import Librlp.Proofs.Lazy
public import Librlp.Proofs.ByteTypes
@[expose] public section

/-!
# Headers and buffers, for any item

What the other files prove about headers and `RlpBuf`, said about EthLib's items: the header of any
item is accepted, each form that is not canonical is rejected with its own error, and an `RlpBuf`
writes any tree of items, however deep, as EthLib does.
-/

open Aeneas Aeneas.Std Result
open EthLib.Serialization.Rlp
open librlp
open Librlp.StdModel (byte u8 byteArray)

set_option maxRecDepth 2048

namespace Librlp.Proofs

/-! ## `Header::decode` on items -/

/-- Whether an item is a list. -/
def isListItem : Item → Bool
  | .bytes _ => false
  | .list _ => true

/-- **`Header::decode` accepts the header of every item of at most 1 GiB**, and gives the kind and
the length of its payload. -/
theorem header_decode.item (x : Item) (e t : List Std.U8) (buf : Slice Std.U8) (hx : Enc x e)
    (hle : payloadSize x ≤ maxPayload) (hb : buf.val = e ++ t) :
    header.Header.decode buf ⦃ r _ => ∃ h, r = .Ok h ∧ h.list = isListItem x ∧
      h.payload_length.val = payloadSize x ⦄ := by
  step as ⟨ r, rest, hr ⟩
  unfold HeadPost at hr
  rw [hb] at hr
  rcases hx.cases with ⟨d, rfl, -, rfl⟩ | ⟨xs, p, rfl, hp, -, rfl⟩
  · rw [payloadSize_bytes] at hle ⊢
    rcases headL_frame (list := false) hle t with ⟨-, hl, h1⟩ | ⟨k, h1, -⟩ <;>
      rw [show frame false d = strEnc d from rfl] at h1 <;> rw [h1] at hr <;>
      obtain ⟨h, rfl, h2, h3, -⟩ := hr
    · exact ⟨h, rfl, h2, by rw [h3, (isLow_iff.mp hl).1]⟩
    · exact ⟨h, rfl, h2, h3⟩
  · rw [payloadSize_list hp] at hle ⊢
    rw [headL_list hle t] at hr
    obtain ⟨h, rfl, h2, h3, -⟩ := hr
    exact ⟨h, rfl, h2, h3⟩

/-- What `Header::decode` gives when `headL` is an error. -/
theorem header_decode_err {buf : Slice Std.U8} {l : List Std.U8} {e : error.RlpError}
    (hb : buf.val = l) (h : headL l = .error e) :
    header.Header.decode buf = ok (.Err e, buf) := by
  obtain ⟨⟨r, rest⟩, h1, h2⟩ := eq_ok_of_spec (header_decode.spec buf)
  have h3 : HeadPost buf r rest := h2
  unfold HeadPost at h3
  rw [hb, h] at h3
  obtain ⟨rfl, rfl⟩ := h3
  exact h1

/-- **A single byte below `0x80` must not have a prefix.** -/
theorem header_decode.single_byte (b : Std.U8) (t : List Std.U8) (buf : Slice Std.U8)
    (hb : b.val < 0x80) (h : buf.val = 129#u8 :: b :: t) :
    header.Header.decode buf = ok (.Err .NonCanonicalSingleByte, buf) := by
  refine header_decode_err h ?_
  have h1 : ¬ Usize.max < 1 := by scalar_tac
  have h2 : ¬ (b :: t).length < 0 + 1 := by simp
  show finishL (b :: t) .bytes 0 1 = _
  unfold finishL
  rw [ite_eq_right h1, ite_eq_right (by decide), ite_eq_right h2]
  exact ite_eq_left ⟨rfl, b, rfl, hb⟩

/-- The kind and the number of length bytes that a first byte of `0xb8` or more announces. -/
theorem headL_long {f : Std.U8} (kind : PayloadKind) (k : Nat) (tl : List Std.U8) (hk : 1 ≤ k)
    (hk8 : k ≤ 8) (hf : f.val = kind.offset + 55 + k) : headL (f :: tl) = longL tl kind k := by
  cases kind with
  | bytes =>
    have hf' : f.val = 0xb7 + k := by simp only [PayloadKind.offset] at hf; omega
    simp only [headL, hf', show ¬ 0xb7 + k < 0x80 by omega, show ¬ 0xb7 + k < 0xb8 by omega,
      show 0xb7 + k < 0xc0 by omega, ↓reduceIte, Nat.add_sub_cancel_left]
  | list =>
    have hf' : f.val = 0xf7 + k := by simp only [PayloadKind.offset] at hf; omega
    simp only [headL, hf', show ¬ 0xf7 + k < 0x80 by omega, show ¬ 0xf7 + k < 0xb8 by omega,
      show ¬ 0xf7 + k < 0xc0 by omega, show ¬ 0xf7 + k < 0xf8 by omega, ↓reduceIte,
      Nat.add_sub_cancel_left]

/-- **A length must not start with a zero byte**, for strings and for lists. -/
theorem header_decode.leading_zero (kind : PayloadKind) (k : Nat) (f : Std.U8)
    (l t : List Std.U8) (buf : Slice Std.U8) (hk : 1 ≤ k) (hk8 : k ≤ 8)
    (hf : f.val = kind.offset + 55 + k) (hl : l.length + 1 = k)
    (h : buf.val = f :: 0#u8 :: (l ++ t)) :
    header.Header.decode buf = ok (.Err .LeadingZero, buf) := by
  refine header_decode_err h ?_
  rw [headL_long kind k _ hk hk8 hf]
  unfold longL
  rw [ite_eq_right (by rw [List.length_cons, List.length_append]; omega)]
  exact ite_eq_left ⟨0#u8, rfl, rfl⟩

/-- **A length below 56 must be in the short form**, for strings and for lists. -/
theorem header_decode.short_length (kind : PayloadKind) (f n : Std.U8) (t : List Std.U8)
    (buf : Slice Std.U8) (hf : f.val = kind.offset + 56) (h0 : n.val ≠ 0) (hn : n.val < 56)
    (h : buf.val = f :: n :: t) :
    header.Header.decode buf = ok (.Err .NonCanonicalSize, buf) := by
  refine header_decode_err h ?_
  rw [headL_long kind 1 _ (Nat.le_refl _) (by omega) hf]
  unfold longL
  rw [ite_eq_right (by simp), ite_eq_right (by simpa using h0)]
  refine ite_eq_left ?_
  show 256 * 0 + n.val < 56
  omega

/-- **A payload of more than 1 GiB is rejected with its own error**, whether it is there or not. -/
theorem header_decode.too_large (kind : PayloadKind) (n : Std.Usize) (t : List Std.U8)
    (buf : Slice Std.U8) (hn : maxPayload < n.val) (h64 : n.val < 2 ^ 64)
    (h : buf.val = hdr kind n.val ++ t) :
    ∃ m : Std.Usize, m.val = 2 ^ 30 ∧
      header.Header.decode buf = ok (.Err (.PayloadTooLarge n m), buf) := by
  have hmax : maxPayload = 2 ^ 30 := rfl
  have h30 : 2 ^ 30 ≤ Usize.max := maxPayload_le_usize
  refine ⟨⟨BitVec.ofNat _ (2 ^ 30)⟩, ?_, ?_⟩
  · show (BitVec.ofNat _ (2 ^ 30)).toNat = _
    rw [BitVec.toNat_ofNat]
    refine Nat.mod_eq_of_lt ?_
    show 2 ^ 30 < 2 ^ System.Platform.numBits
    exact Nat.pow_lt_pow_right (by omega) (by have := numBits_ge; omega)
  refine header_decode_err h ?_
  have h56 : ¬ n.val < 56 := by omega
  have hd := hasDigits_digits (n := n.val) (by omega)
  have hk8 : (digits n.val).length ≤ 8 := digits_length_le (by simpa using h64)
  obtain ⟨c, tl, hc⟩ := List.exists_cons_of_length_pos hd.1
  have hc0 : c.val ≠ 0 := by
    have h1 := hd.digits_eq
    intro h0
    have := bigEndian_head_ne_zero n.val (byte c) (by
      have : (digits n.val).map byte = (bigEndian n.val).data.toList := by rw [digits, map_byte_u8]
      rw [← this, hc]; rfl)
    exact this (UInt8.toNat_inj.mp (by rw [byte_toNat, h0]; rfl))
  have hko : kind.offset ≤ 0xc0 := by cases kind <;> decide
  rw [hdr, ite_eq_right h56, List.cons_append, headL_long kind (digits n.val).length _ hd.1 hk8
    (by rw [ofNat8_val]; omega)]
  unfold longL
  rw [ite_eq_right (by rw [List.length_append]; omega),
    ite_eq_right (by rw [hc]; simpa using hc0), List.take_left' rfl, beValue_digits,
    ite_eq_right h56]
  unfold finishL
  rw [ite_eq_right (by scalar_tac), ite_eq_left (by omega), usize_mk n rfl]

/-! ## `RlpBuf` on items -/

mutual

/-- Writes an item to an `RlpBuf` with the functions of librlp: `encode_bytes` for a byte string,
and `begin_list` and `end_list` around the items of a list. -/
def writeItem : Item → buf.RlpBuf → Result buf.RlpBuf
  | .bytes data, b =>
    if h : (data.data.toList.map StdModel.u8).length ≤ Usize.max
    then encode.encode_bytes (Slice.from _ h) b
    else fail .maximumSizeExceeded
  | .list items, b => do
    let b1 ← buf.RlpBuf.begin_list b
    let b2 ← writeItems items b1
    buf.RlpBuf.end_list b2
  termination_by structural item => item

/-- Writes some items, one after another. -/
def writeItems : List Item → buf.RlpBuf → Result buf.RlpBuf
  | [], b => ok b
  | item :: rest, b => do
    let b1 ← writeItem item b
    writeItems rest b1
  termination_by structural items => items

end

mutual

theorem writeItem.spec : (x : Item) → (e : List Std.U8) → (b : buf.RlpBuf) → Enc x e →
    Room b e.length → writeItem x b ⦃ b' => Appends b b' e ⦄
  | .bytes data, e, b, hx, hr => by
    rw [eq_byteArray data] at hx
    generalize hd : data.data.toList.map u8 = d at hx
    obtain ⟨-, rfl⟩ := hx.bytes_inv
    have hr' : b.data.val.length + b.lists.val.length + (strEnc d).length ≤ Usize.max := hr
    have hle := length_le_strEnc d
    have h : (data.data.toList.map StdModel.u8).length ≤ Usize.max := by rw [hd]; omega
    unfold writeItem
    rw [dite_eq_left h]
    have := encode_bytes.spec (Slice.from _ h) b (by rwa [Slice.from_val, hd])
    rw [Slice.from_val] at this
    rw [← hd]
    exact this
  | .list xs, e, b, hx, hr => by
    obtain ⟨p, hp, -, rfl⟩ := hx.list_inv
    have hh := hdr_length_pos .list p.length
    rw [List.length_append] at hr
    have hmax : b.data.val.length + b.lists.val.length +
      ((hdr .list p.length).length + p.length) ≤ Usize.max := hr
    unfold writeItem
    step with begin_list.spec b (hr.mono (by omega)) as ⟨ b1, hopen, hroom ⟩
    step with writeItems.spec xs p b1 hp (hroom _ (hr.mono (by omega))) as ⟨ b2, hb2 ⟩
    exact end_list.spec b b1 b2 p hopen hb2 (by omega)

theorem writeItems.spec : (xs : List Item) → (p : List Std.U8) → (b : buf.RlpBuf) → EncAll xs p →
    Room b p.length → writeItems xs b ⦃ b' => Appends b b' p ⦄
  | [], p, b, hp, _ => by
    obtain rfl := encAll_nil_iff.mp hp
    unfold writeItems
    simp only [WP.spec_ok]
    exact Appends.refl b
  | x :: xs, p, b, hp, hr => by
    obtain ⟨e, q, he, hq, rfl⟩ := hp.cons_inv
    rw [List.length_append] at hr
    unfold writeItems
    step with writeItem.spec x e b he (hr.mono (by omega)) as ⟨ b1, hb1 ⟩
    step with writeItems.spec xs q b1 hq (hb1.room hr) as ⟨ b2, hb2 ⟩
    exact hb1.trans hb2

end

/-- **An `RlpBuf` writes any item as EthLib encodes it**: a flat list, or lists in lists to any
depth. -/
theorem buf_item (x : Item) (e : List Std.U8) (hx : Enc x e) (he : e.length ≤ Usize.max) :
    (do
      let b ← buf.RlpBuf.new
      let b1 ← writeItem x b
      buf.RlpBuf.finish b1) ⦃ v => v.val = e ⦄ := by
  step as ⟨ b, hn ⟩
  step with writeItem.spec x e b hx (hn.room he) as ⟨ b1, hb1 ⟩
  exact finish.spec b b1 e hn hb1 he

end Librlp.Proofs
