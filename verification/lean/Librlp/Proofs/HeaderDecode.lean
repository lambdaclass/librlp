module
public import Librlp.Proofs.Header
import EthLib.Base.Proofs.Bytes
@[expose] public section

/-!
# `Header::decode`

`Header::decode` gives exactly what `Spec.head` says, for every input: the same header, or the error
that corresponds to EthLib's. `Spec.head` is EthLib's `readPrefix` and the checks that `decodeItem`
makes after it, with the two limits of librlp. `headL` is the same function on a list of bytes,
which the proofs compare with the Rust code.
-/

open Aeneas Aeneas.Std Result
open EthLib.Serialization.Rlp
open librlp
open Librlp.StdModel (byte u8 byteArray)

set_option maxRecDepth 2048

namespace Librlp.Proofs

/-! ## Reading digits with shifts -/

/-- One more digit: `r << 8 | b`. -/
theorem shift_or {w r b : Nat} (hb : b < 256) (h : 256 * r + b < 2 ^ w) :
    ((r <<< 8) % 2 ^ w) ||| b = 256 * r + b := by
  have h1 : r <<< 8 = 256 * r := by rw [Nat.shiftLeft_eq]; omega
  rw [Nat.mod_eq_of_lt (by omega), ← Nat.shiftLeft_add_eq_or_of_lt (by simpa using hb), h1]

theorem beValue_take_succ (l : List Std.U8) (i : Nat) (h : i < l.length) :
    beValue 0 (l.take (i + 1)) = 256 * beValue 0 (l.take i) + l[i].val := by
  rw [List.take_add_one, beValue_append]
  simp [h, beValue]

theorem usize_size : Usize.size = 2 ^ System.Platform.numBits := by
  rw [← UScalar.size_UScalarTyUsize, UScalar.size]
  rfl

theorem pow_256_numBits : 256 ^ (System.Platform.numBits / 8) = 2 ^ System.Platform.numBits := by
  rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide

theorem numBits_ge : 32 ≤ System.Platform.numBits := by
  rcases System.Platform.numBits_eq with h | h <;> omega

/-- No `usize` is `2^64` or more, so no slice is too long for RLP. -/
theorem usize_max_lt : Usize.max < 2 ^ 64 := by
  have h1 : Usize.max < 2 ^ System.Platform.numBits := by rw [← usize_size]; scalar_tac
  refine Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) ?_)
  rcases System.Platform.numBits_eq with h | h <;> omega

/-- The loop of `decode_length` reads the digits from position `i` on. -/
theorem decode_length_loop.spec (s : Slice Std.U8) (r i : Std.Usize)
    (hs : s.length ≤ System.Platform.numBits / 8) (hi : i.val ≤ s.length)
    (hr : r.val = beValue 0 (s.val.take i.val)) :
    header.decode_length_loop s r i ⦃ v => v.val = beValue 0 s.val ⦄ := by
  rw [header.decode_length_loop]
  by_cases h : i < s.len
  · have h' : i.val < s.val.length := by scalar_tac
    simp only [h, ↓reduceIte]
    have hb := System.Platform.numBits_eq
    step as ⟨ i2, hi2, _ ⟩
    step as ⟨ i3, hi3 ⟩
    step as ⟨ i4, hi4 ⟩
    step as ⟨ r1, hr1 ⟩
    step as ⟨ i5, hi5 ⟩
    have hlt : 256 * r.val + i3.val < 2 ^ System.Platform.numBits := by
      rw [← pow_256_numBits, hr, hi3, ← beValue_take_succ _ _ h']
      refine Nat.lt_of_lt_of_le (beValue_lt _) (Nat.pow_le_pow_right (by omega) ?_)
      rw [List.length_take]
      exact Nat.le_trans (Nat.min_le_right _ _) hs
    apply decode_length_loop.spec s r1 i5 hs (by scalar_tac)
    rw [hi5, beValue_take_succ _ _ h', ← hr, hr1, UScalar.val_or, hi2, usize_size, hi4,
      U8.cast_Usize_val_eq,
      ← hi3]
    exact shift_or i3.hBounds hlt
  · have h' : i.val = s.val.length := by scalar_tac
    simp only [h, ↓reduceIte, WP.spec_ok]
    rw [hr, h', List.take_length]
termination_by s.length - i.val
decreasing_by scalar_decr_tac

/-- What `decode_length` gives for the bytes of a length. -/
def lengthL (l : List Std.U8) : Except error.RlpError Nat :=
  match l with
  | [] => .ok 0
  | b :: _ =>
    if b.val = 0 then .error .LeadingZero
    else if System.Platform.numBits / 8 < l.length then .error .Overflow
    else .ok (beValue 0 l)

/-- A result of librlp that is the given one, with the value as a number. -/
def Matches {α β : Type} (f : α → β) (r : core.result.Result α error.RlpError)
    (e : Except error.RlpError β) : Prop :=
  match e with
  | .ok y => ∃ x, r = .Ok x ∧ f x = y
  | .error e => r = .Err e

/-- `decode_length`: the big-endian number, or an error for a leading zero or for more bytes than a
`usize` has. -/
@[step]
theorem decode_length.spec (s : Slice Std.U8) :
    header.decode_length s ⦃ r => Matches (·.val) r (lengthL s.val) ⦄ := by
  unfold header.decode_length
  step as ⟨ b, hb ⟩
  rcases hs : s.val with _ | ⟨c, tl⟩
  · have : b = true := by rw [hb]; simp [Slice.length, hs]
    simp [this, lengthL, Matches]
  · have : ¬ b = true := by rw [hb]; simp [Slice.length, hs]
    simp only [this, Bool.false_eq_true, ↓reduceIte]
    step as ⟨ i, hi ⟩
    have hic : i = c := by simp [hi, hs]
    subst hic
    simp only [lengthL]
    by_cases h0 : i = 0#u8
    · simp [h0, Matches]
    · have h0' : ¬ i.val = 0 := by scalar_tac
      simp only [h0, h0', ↓reduceIte]
      step as ⟨ i2, hi2 ⟩
      step as ⟨ i3, hi3 ⟩
      have hi3' : i3.val = System.Platform.numBits / 8 := by
        rw [hi3, U32.cast_Usize_val_eq, hi2]
        simp
      have hl : s.len.val = (i :: tl).length := by rw [← hs]; exact s.len_val
      by_cases h : s.len > i3
      · have h' : System.Platform.numBits / 8 < (i :: tl).length := by scalar_tac
        simp only [h, h', ↓reduceIte, WP.spec_ok, Matches]
      · have h' : ¬ System.Platform.numBits / 8 < (i :: tl).length := by scalar_tac
        simp only [h, h', ↓reduceIte]
        step with decode_length_loop.spec s 0#usize 0#usize (by
          show s.val.length ≤ _; rw [hs]; omega) (Nat.zero_le _) (by simp [beValue]) as ⟨ v, hv ⟩
        exact ⟨v, rfl, by show v.val = _; rw [hv, hs]⟩

/-! ## `Spec.head` on a list of bytes -/

/-- The checks that a header passes once its length is known: `k` bytes of `tl` hold the length. -/
def finishL (tl : List Std.U8) (kind : PayloadKind) (k len : Nat) :
    Except error.RlpError (Bool × Nat × Nat) :=
  if Usize.max < len then .error .Overflow
  else if 2 ^ 30 < len then
    .error (.PayloadTooLarge ⟨BitVec.ofNat _ len⟩ ⟨BitVec.ofNat _ (2 ^ 30)⟩)
  else if tl.length < k + len then .error .InputTooShort
  else match kind with
    | .list => .ok (true, 1 + k, len)
    | .bytes =>
      if len = 1 ∧ ∃ b ∈ tl[k]?, b.val < 0x80 then .error .NonCanonicalSingleByte
      else .ok (false, 1 + k, len)

/-- A header whose length is on the first `k` bytes of `tl`. -/
def longL (tl : List Std.U8) (kind : PayloadKind) (k : Nat) :
    Except error.RlpError (Bool × Nat × Nat) :=
  if tl.length < k then .error .InputTooShort
  else if ∃ b ∈ tl.head?, b.val = 0 then .error .LeadingZero
  else if beValue 0 (tl.take k) < 56 then .error .NonCanonicalSize
  else finishL tl kind k (beValue 0 (tl.take k))

/-- `Spec.head`, on a list of bytes. -/
def headL : List Std.U8 → Except error.RlpError (Bool × Nat × Nat)
  | [] => .error .InputTooShort
  | b :: tl =>
    if b.val < 0x80 then .ok (false, 0, 1)
    else if b.val < 0xb8 then finishL tl .bytes 0 (b.val - 0x80)
    else if b.val < 0xc0 then longL tl .bytes (b.val - 0xb7)
    else if b.val < 0xf8 then finishL tl .list 0 (b.val - 0xc0)
    else longL tl .list (b.val - 0xf7)

theorem byteArray_getElem (l : List Std.U8) (i : Nat) (h : i < (byteArray l).size) :
    (byteArray l)[i] = byte (l[i]'(by simpa using h)) := by
  simp [byteArray, ByteArray.getElem_eq_getElem_data]

theorem extract_byteArray (l : List Std.U8) (i j : Nat) :
    ((byteArray l).extract i j).data.toList = ((l.take j).drop i).map byte := by
  simp [byteArray, List.extract_eq_take_drop, List.drop_take]

theorem readLongLength_byteArray (b : Std.U8) (tl : List Std.U8) (kind : PayloadKind) (k : Nat)
    (hk : 1 ≤ k) (hb : (byteArray (b :: tl)).size ≤ (byteArray (b :: tl)).size) :
    readPrefix.readLongLength (byteArray (b :: tl)) 1 (byteArray (b :: tl)).size hb kind k =
      if tl.length < k then .error (.inputTooShort k tl.length)
      else if ∃ c ∈ tl.head?, c.val = 0 then .error .leadingZeroInLength
      else if beValue 0 (tl.take k) < 56 then
        .error (.longFormForShortLength (beValue 0 (tl.take k)))
      else .ok (kind, k, beValue 0 (tl.take k)) := by
  unfold readPrefix.readLongLength
  have hsize : (byteArray (b :: tl)).size - 1 = tl.length := by simp
  simp only [hsize]
  by_cases h1 : tl.length < k
  · simp [h1]
  · obtain ⟨c, tl', rfl⟩ : ∃ c tl', tl = c :: tl' := by
      cases tl with
      | nil => simp at h1; omega
      | cons c tl' => exact ⟨c, tl', rfl⟩
    have h0 : ¬ k = 0 := by omega
    have hv : readBigEndian (byteArray (b :: c :: tl')) 1 k 0 (by simp at h1 ⊢; omega) =
        beValue 0 ((c :: tl').take k) := by
      rw [readBigEndian_zero, extract_byteArray, ofBigEndian_map_byte, Nat.add_comm 1 k]
      rfl
    have hc : ((byteArray (b :: c :: tl'))[1]'(by simp) = 0) ↔ c.val = 0 := by
      rw [byteArray_getElem, ← UInt8.toNat_inj]
      rfl
    simp only [h1, h0, hv, hc, ↓reduceDIte, ↓reduceIte, List.head?_cons, Option.mem_def,
      Option.some.injEq, exists_eq_left']

/-- `Spec.head` is `headL`. -/
theorem head_eq (l : List Std.U8) : Spec.head (byteArray l) = headL l := by
  cases l with
  | nil => simp [Spec.head, headL]
  | cons b tl =>
    have hsize : (byteArray (b :: tl)).size = tl.length + 1 := by simp
    have hpos : 0 < (byteArray (b :: tl)).size := by omega
    have hfirst : (byteArray (b :: tl))[0]'hpos = byte b := by rw [byteArray_getElem]; rfl
    have hlt : ∀ n : Nat, n < 256 → (byte b < UInt8.ofNat n ↔ b.val < n) := by
      intro n hn
      rw [UInt8.lt_iff_toNat_lt, byte_toNat, UInt8.toNat_ofNat', Nat.mod_eq_of_lt hn]
    have h80 : byte b < 0x80 ↔ b.val < 0x80 := hlt 0x80 (by omega)
    have hb8 : byte b < 0xb8 ↔ b.val < 0xb8 := hlt 0xb8 (by omega)
    have hc0 : byte b < 0xc0 ↔ b.val < 0xc0 := hlt 0xc0 (by omega)
    have hf8 : byte b < 0xf8 ↔ b.val < 0xf8 := hlt 0xf8 (by omega)
    -- The checks after `readPrefix`.
    have hfin : ∀ (kind : PayloadKind) (k len : Nat),
        (if Usize.max < len then (.error .Overflow : Except error.RlpError (Bool × Nat × Nat))
          else if 2 ^ 30 < len then
            .error (.PayloadTooLarge ⟨BitVec.ofNat _ len⟩ ⟨BitVec.ofNat _ (2 ^ 30)⟩)
          else if (byteArray (b :: tl)).size < 1 + k + len then .error .InputTooShort
          else match kind with
            | .list => .ok (true, 1 + k, len)
            | .bytes =>
              if len = 1 ∧ (byteArray (b :: tl)).get! (1 + k) < 0x80 then
                .error .NonCanonicalSingleByte
              else .ok (false, 1 + k, len)) = finishL tl kind k len := by
      intro kind k len
      have hs : ((byteArray (b :: tl)).size < 1 + k + len) = (tl.length < k + len) := by
        rw [hsize]; exact propext (by omega)
      unfold finishL
      simp only [hs]
      split
      · rfl
      split
      · rfl
      split
      · rfl
      rename_i hlen
      cases kind with
      | list => rfl
      | bytes =>
        by_cases h1 : len = 1
        · have hk : k < tl.length := by omega
          have hg : (byteArray (b :: tl)).get! (1 + k) = byte tl[k] := by
            rw [← EthLib.Base.byteArray_getElem_eq_get! _ _ (by rw [hsize]; omega),
              byteArray_getElem]
            simp [Nat.add_comm 1 k]
          have hl : byte tl[k] < 0x80 ↔ tl[k].val < 0x80 := by
            rw [UInt8.lt_iff_toNat_lt]; rfl
          simp only [h1, hg, hl, true_and, List.getElem?_eq_getElem hk, Option.mem_def,
            Option.some.injEq, exists_eq_left']
        · simp [h1]
    -- The long form: the errors of `readPrefix`, then those checks.
    have hlong : ∀ (kind : PayloadKind) (k : Nat), 1 ≤ k →
        (match readPrefix.readLongLength (byteArray (b :: tl)) 1 (byteArray (b :: tl)).size
            (Nat.le_refl _) kind k with
          | .error (.inputTooShort _ _) =>
            (.error .InputTooShort : Except error.RlpError (Bool × Nat × Nat))
          | .error .leadingZeroInLength => .error .LeadingZero
          | .error _ => .error .NonCanonicalSize
          | .ok (kind, k, length) =>
            if Usize.max < length then .error .Overflow
            else if 2 ^ 30 < length then
              .error (.PayloadTooLarge ⟨BitVec.ofNat _ length⟩ ⟨BitVec.ofNat _ (2 ^ 30)⟩)
            else if (byteArray (b :: tl)).size < 1 + k + length then .error .InputTooShort
            else match kind with
              | .list => .ok (true, 1 + k, length)
              | .bytes =>
                if length = 1 ∧ (byteArray (b :: tl)).get! (1 + k) < 0x80 then
                  .error .NonCanonicalSingleByte
                else .ok (false, 1 + k, length)) = longL tl kind k := by
      intro kind k hk
      rw [readLongLength_byteArray b tl kind k hk]
      unfold longL
      by_cases a1 : tl.length < k
      · simp only [a1, ↓reduceIte]
      by_cases a2 : ∃ c ∈ tl.head?, c.val = 0
      · simp only [a1, a2, ↓reduceIte]
      by_cases a3 : beValue 0 (tl.take k) < 56
      · simp only [a1, a2, a3, ↓reduceIte]
      simp only [a1, a2, a3, ↓reduceIte]
      exact hfin kind k _
    unfold Spec.head headL
    simp only [hpos, ↓reduceDIte, hfirst, h80]
    by_cases c1 : b.val < 0x80
    · simp [c1]
    simp only [c1, ↓reduceIte]
    unfold readPrefix
    simp only [hb8, hc0, hf8, byte_toNat]
    by_cases c2 : b.val < 0xb8
    · simp only [c2, ↓reduceIte]
      exact hfin .bytes 0 _
    by_cases c3 : b.val < 0xc0
    · simp only [c2, c3, ↓reduceIte]
      exact hlong .bytes _ (by omega)
    by_cases c4 : b.val < 0xf8
    · simp only [c2, c3, c4, ↓reduceIte]
      exact hfin .list 0 _
    simp only [c2, c3, c4, ↓reduceIte]
    exact hlong .list _ (by omega)

/-! ## The Rust function -/

/-- What `Header::decode` leaves for each result of `headL`. -/
def HeadPost (buf : Slice Std.U8) (r : core.result.Result header.Header error.RlpError)
    (rest : Slice Std.U8) : Prop :=
  match headL buf.val with
  | .ok (list, k, len) =>
    ∃ h, r = .Ok h ∧ h.list = list ∧ h.payload_length.val = len ∧ rest.val = buf.val.drop k
  | .error e => r = .Err e ∧ rest = buf

theorem usize_mk (x : Std.Usize) {n : Nat} (h : x.val = n) :
    (⟨BitVec.ofNat _ n⟩ : Std.Usize) = x := by
  apply UScalar.eq_of_val_eq
  show (BitVec.ofNat _ n).toNat = _
  rw [BitVec.toNat_ofNat, ← h]
  exact Nat.mod_eq_of_lt x.hBounds

/-- The limit of 1 GiB. -/
@[step]
theorem max_payload_size.spec : header.MAX_PAYLOAD_SIZE ⦃ m => m.val = 2 ^ 30 ⦄ := by
  unfold header.MAX_PAYLOAD_SIZE
  have := System.Platform.numBits_eq
  step as ⟨ m, hm, _ ⟩
  · show (30 : Int) < _
    omega
  · rw [hm, usize_size]
    rcases this with h | h <;> rw [h] <;> decide

/-- The code that every branch of `Header::decode` ends with, once it has the length. -/
theorem header_finish.spec (list : Bool) (buf : Slice Std.U8) (k len : Std.Usize) (b : Std.U8)
    (tl : List Std.U8) (hs : buf.val = b :: tl) (hk : 1 ≤ k.val ∧ k.val ≤ 9)
    (hlow : list = false → len.val = 1 → ∀ c ∈ tl[k.val - 1]?, ¬ c.val < 0x80)
    (hh : headL (b :: tl) = finishL tl (if list then .list else .bytes) (k.val - 1) len.val) :
    (do
      let m ← header.MAX_PAYLOAD_SIZE
      if len > m
      then ok (core.result.Result.Err (error.RlpError.PayloadTooLarge len m), buf)
      else
        let i1 ← k + len
        if buf.len < i1
        then ok (core.result.Result.Err error.RlpError.InputTooShort, buf)
        else
          let buf1 ← core.slice.index.SliceIndexRangeFromUsizeSlice.index { start := k } buf
          ok (core.result.Result.Ok ({ list := list, payload_length := len } : header.Header), buf1)
      : Result (core.result.Result header.Header error.RlpError × Slice Std.U8))
      ⦃ r rest => HeadPost buf r rest ⦄ := by
  have hlen := buf.len_val
  have hl : buf.len.val = tl.length + 1 := by rw [hlen, Slice.length, hs]; rfl
  have hu : ¬ Usize.max < len.val := by scalar_tac
  step as ⟨ m, hm ⟩
  unfold HeadPost
  rw [hs, hh]
  unfold finishL
  simp only [hu, ↓reduceIte]
  by_cases h1 : len > m
  · have h1' : 2 ^ 30 < len.val := by scalar_tac
    simp only [h1, h1', ↓reduceIte, WP.spec_ok, WP.uncurry'_pair, and_true]
    rw [usize_mk len rfl, usize_mk m hm]
  · have h1' : ¬ 2 ^ 30 < len.val := by scalar_tac
    simp only [h1, h1', ↓reduceIte]
    step as ⟨ i1, hi1 ⟩
    by_cases h2 : buf.len < i1
    · have h2' : tl.length < k.val - 1 + len.val := by scalar_tac
      simp [h2, h2']
    · have h2' : ¬ tl.length < k.val - 1 + len.val := by scalar_tac
      simp only [h2, h2', ↓reduceIte]
      step as ⟨ buf1, hbuf1, _ ⟩
      have hk1 : 1 + (k.val - 1) = k.val := by omega
      cases list with
      | true => exact ⟨_, rfl, rfl, rfl, by rw [hbuf1, hs, hk1]⟩
      | false =>
        have hn : ¬ (len.val = 1 ∧ ∃ c ∈ tl[k.val - 1]?, c.val < 0x80) := by
          rintro ⟨h3, c, hc, hlt⟩
          exact hlow rfl h3 c hc hlt
        simp only [Bool.false_eq_true, ↓reduceIte, hn]
        exact ⟨_, rfl, rfl, rfl, by rw [hbuf1, hs, hk1]⟩

/-- Bytes without a leading zero write a number of that many digits. -/
theorem le_beValue {b : Std.U8} {l : List Std.U8} (h : b.val ≠ 0) :
    256 ^ l.length ≤ beValue 0 (b :: l) := by
  have hd := digits_beValue (b :: l) (by simpa using h)
  have h0 : beValue 0 (b :: l) ≠ 0 := by
    intro h0
    rw [h0, digits_zero] at hd
    cases hd
  have := (hasDigits_digits h0).2.1
  rwa [hd, List.length_cons, Nat.add_sub_cancel] at this

/-- The code of the two long forms: the length is on the `k` bytes after the first one. -/
theorem header_long.spec (list : Bool) (buf : Slice Std.U8) (k : Std.Usize) (b : Std.U8)
    (tl : List Std.U8) (hs : buf.val = b :: tl) (hk : 1 ≤ k.val ∧ k.val ≤ 8)
    (hh : headL (b :: tl) = longL tl (if list then .list else .bytes) k.val) :
    (do
      let i2 ← 1#usize + k
      if buf.len < i2 then ok (core.result.Result.Err error.RlpError.InputTooShort, buf)
      else
        let s ← core.slice.index.SliceIndexRangeUsizeSlice.index { start := 1#usize, «end» := i2 }
          buf
        let r ← header.decode_length s
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val =>
          if val < 56#usize then ok (core.result.Result.Err error.RlpError.NonCanonicalSize, buf)
          else
            let m ← header.MAX_PAYLOAD_SIZE
            if val > m then ok (core.result.Result.Err (error.RlpError.PayloadTooLarge val m), buf)
            else
              let i5 ← i2 + val
              if buf.len < i5 then ok (core.result.Result.Err error.RlpError.InputTooShort, buf)
              else
                let buf1 ← core.slice.index.SliceIndexRangeFromUsizeSlice.index { start := i2 } buf
                ok (core.result.Result.Ok ({ list := list, payload_length := val } : header.Header),
                  buf1)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            header.Header (core.convert.FromSame error.RlpError) residual
          ok (r1, buf)
      : Result (core.result.Result header.Header error.RlpError × Slice Std.U8))
      ⦃ r rest => HeadPost buf r rest ⦄ := by
  have hlen := buf.len_val
  have hl : buf.len.val = tl.length + 1 := by rw [hlen, Slice.length, hs]; rfl
  step as ⟨ i2, hi2 ⟩
  by_cases h1 : buf.len < i2
  · have h1' : tl.length < k.val := by scalar_tac
    simp only [h1, ↓reduceIte, WP.spec_ok, WP.uncurry'_pair, HeadPost, hs, hh, longL, h1',
      and_self]
  have h1' : ¬ tl.length < k.val := by scalar_tac
  simp only [h1, ↓reduceIte]
  step as ⟨ s, hsv, _ ⟩
  obtain ⟨c, tl', rfl⟩ : ∃ c tl', tl = c :: tl' := by
    cases tl with
    | nil => simp at h1'; omega
    | cons c tl' => exact ⟨c, tl', rfl⟩
  have hsv' : s.val = (c :: tl').take k.val := by
    rw [hsv, hs, slice_eq, hi2, Nat.add_comm]
    rfl
  obtain ⟨n, hn⟩ : ∃ n, k.val = n + 1 := ⟨k.val - 1, by omega⟩
  have htake : (c :: tl').take k.val = c :: tl'.take n := by rw [hn]; rfl
  have hslen : ((c :: tl').take k.val).length = k.val := by
    rw [List.length_take]; omega
  step as ⟨ r, hr ⟩
  rw [hsv', htake] at hr
  simp only [lengthL] at hr
  rw [← htake, hslen] at hr
  have hh' : headL (b :: c :: tl') = if c.val = 0 then .error .LeadingZero
      else if beValue 0 ((c :: tl').take k.val) < 56 then .error .NonCanonicalSize
      else finishL (c :: tl') (if list then .list else .bytes) k.val
        (beValue 0 ((c :: tl').take k.val)) := by
    rw [hh]
    unfold longL
    simp only [h1', ↓reduceIte, List.head?_cons, Option.mem_def, Option.some.injEq,
      exists_eq_left']
  by_cases h2 : c.val = 0
  · simp only [h2, ↓reduceIte, Matches] at hr hh'
    subst hr
    simp [core.result.Result.Insts.CoreOpsTry.branch, HeadPost, hs, hh',
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  simp only [h2, ↓reduceIte] at hr hh'
  by_cases h3 : System.Platform.numBits / 8 < k.val
  · -- More bytes than a `usize` has, without a leading zero: the length does not fit.
    simp only [h3, ↓reduceIte, Matches] at hr
    subst hr
    have hv : 2 ^ System.Platform.numBits ≤ beValue 0 ((c :: tl').take k.val) := by
      rw [htake, ← pow_256_numBits]
      refine Nat.le_trans (Nat.pow_le_pow_right (by omega) ?_) (le_beValue h2)
      rw [List.length_take]
      simp only [List.length_cons] at h1'
      omega
    have hmax : Usize.max < 2 ^ System.Platform.numBits := by
      rw [← usize_size]; scalar_tac
    have h56 : ¬ beValue 0 ((c :: tl').take k.val) < 56 := by
      have : 56 ≤ 2 ^ System.Platform.numBits := by
        rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide
      omega
    simp only [h56, ↓reduceIte, finishL, Nat.lt_of_lt_of_le hmax hv] at hh'
    simp [core.result.Result.Insts.CoreOpsTry.branch, HeadPost, hs, hh',
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  simp only [h3, ↓reduceIte, Matches] at hr
  obtain ⟨val, rfl, hval⟩ := hr
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  by_cases h4 : val < 56#usize
  · have h4' : beValue 0 ((c :: tl').take k.val) < 56 := by scalar_tac
    simp only [h4', ↓reduceIte] at hh'
    simp [h4, HeadPost, hs, hh']
  have h4' : ¬ beValue 0 ((c :: tl').take k.val) < 56 := by scalar_tac
  simp only [h4', ↓reduceIte] at hh'
  rw [← hval] at hh'
  simp only [h4, ↓reduceIte]
  refine header_finish.spec list buf i2 val b (c :: tl') hs (by omega) (fun _ h => by scalar_tac) ?_
  rw [hh', hi2, Nat.add_sub_cancel_left]

/-- **`Header::decode` is EthLib's header.** For every input it gives the header or the error of
`Spec.head`. On a header, the input is left after the bytes of the header, and on an error it is
left as it was. It never panics. -/
@[step]
theorem header_decode.spec (buf : Slice Std.U8) :
    header.Header.decode buf ⦃ r rest => HeadPost buf r rest ⦄ := by
  unfold header.Header.decode
  step as ⟨ b, hb ⟩
  rcases hs : buf.val with _ | ⟨c, tl⟩
  · have : b = true := by rw [hb]; simp [Slice.length, hs]
    simp [this, HeadPost, hs, headL]
  · have : ¬ b = true := by rw [hb]; simp [Slice.length, hs]
    simp only [this, Bool.false_eq_true, ↓reduceIte]
    step as ⟨ first, hfirst ⟩
    have hic : first = c := by simp [hfirst, hs]
    subst hic
    step as ⟨ h ⟩
    clear h
    step as ⟨ h ⟩
    clear h
    have h0 : 0#u8 ≤ first := by scalar_tac
    simp only [h0, ↓reduceIte]
    by_cases c1 : first ≤ 127#u8
    · have c1' : first.val < 0x80 := by scalar_tac
      simp only [c1, ↓reduceIte, WP.spec_ok, WP.uncurry'_pair]
      simp [HeadPost, hs, headL, c1']
    have c1' : ¬ first.val < 0x80 := by scalar_tac
    have c1a : 128#u8 ≤ first := by scalar_tac
    simp only [c1, c1a, ↓reduceIte]
    by_cases c2 : first ≤ 183#u8
    · have c2' : first.val < 0xb8 := by scalar_tac
      have hh : headL (first :: tl) = finishL tl .bytes 0 (first.val - 0x80) := by
        simp only [headL, c1', c2', ↓reduceIte]
      have hlen := buf.len_val
      have hl : buf.len.val = tl.length + 1 := by rw [hlen, Slice.length, hs]; rfl
      simp only [c2, ↓reduceIte]
      by_cases h81 : first = 129#u8
      · have h81' : first.val = 129 := by scalar_tac
        simp only [h81, ↓reduceIte]
        by_cases hgt : buf.len > 1#usize
        · obtain ⟨c, tl', rfl⟩ : ∃ c tl', tl = c :: tl' := by
            cases tl with
            | nil => simp at hl; scalar_tac
            | cons c tl' => exact ⟨c, tl', rfl⟩
          simp only [hgt, ↓reduceIte]
          step as ⟨ i1, hi1 ⟩
          have hi1c : i1 = c := by simp [hi1, hs]
          subst hi1c
          by_cases hlow : i1 < 128#u8
          · have hlow' : i1.val < 0x80 := by scalar_tac
            have hu : ¬ Usize.max < 129 - 0x80 := by scalar_tac
            simp only [hlow, ↓reduceIte, WP.spec_ok, WP.uncurry'_pair]
            simp [HeadPost, hs, hh, finishL, h81', hlow', hu]
          · have hlow' : ¬ i1.val < 0x80 := by scalar_tac
            simp only [hlow, ↓reduceIte]
            step as ⟨ i2, hi2 ⟩
            step as ⟨ len, hlen1 ⟩
            have hlen2 : len.val = first.val - 0x80 := by
              rw [hlen1, U8.cast_Usize_val_eq]; scalar_tac
            refine header_finish.spec false buf 1#usize len first _ hs (by decide) ?_
              (by rw [hh, hlen2]; rfl)
            intro _ _ c hc
            simp at hc
            subst hc
            exact hlow'
        · have htl : tl = [] := by
            cases tl with
            | nil => rfl
            | cons c tl' => simp at hl; scalar_tac
          subst htl
          simp only [hgt, ↓reduceIte]
          step as ⟨ i2, hi2 ⟩
          step as ⟨ len, hlen1 ⟩
          have hlen2 : len.val = first.val - 0x80 := by
            rw [hlen1, U8.cast_Usize_val_eq]; scalar_tac
          exact header_finish.spec false buf 1#usize len first _ hs (by decide) (by simp)
            (by rw [hh, hlen2]; rfl)
      · simp only [h81, ↓reduceIte]
        step as ⟨ i2, hi2 ⟩
        step as ⟨ len, hlen1 ⟩
        have hlen2 : len.val = first.val - 0x80 := by
          rw [hlen1, U8.cast_Usize_val_eq]; scalar_tac
        refine header_finish.spec false buf 1#usize len first _ hs (by decide) ?_
          (by rw [hh, hlen2]; rfl)
        intro _ h1
        scalar_tac
    have c2' : ¬ first.val < 0xb8 := by scalar_tac
    have c2a : 184#u8 ≤ first := by scalar_tac
    simp only [c2, c2a, ↓reduceIte]
    by_cases c3 : first ≤ 191#u8
    · have c3' : first.val < 0xc0 := by scalar_tac
      simp only [c3, ↓reduceIte]
      step as ⟨ i, hi ⟩
      step as ⟨ k, hk ⟩
      have hk' : k.val = first.val - 0xb7 := by rw [hk, U8.cast_Usize_val_eq]; scalar_tac
      exact header_long.spec false buf k first tl hs (by omega)
        (by simp only [headL, c1', c2', c3', hk', Bool.false_eq_true, ↓reduceIte])
    have c3' : ¬ first.val < 0xc0 := by scalar_tac
    have c3a : 192#u8 ≤ first := by scalar_tac
    simp only [c3, c3a, ↓reduceIte]
    by_cases c4 : first ≤ 247#u8
    · have c4' : first.val < 0xf8 := by scalar_tac
      simp only [c4, ↓reduceIte]
      step as ⟨ i, hi ⟩
      step as ⟨ len, hlen ⟩
      have hlen' : len.val = first.val - 0xc0 := by rw [hlen, U8.cast_Usize_val_eq]; scalar_tac
      exact header_finish.spec true buf 1#usize len first tl hs (by decide) (by simp)
        (by simp only [headL, c1', c2', c3', c4', hlen', ↓reduceIte]; rfl)
    have c4' : ¬ first.val < 0xf8 := by scalar_tac
    simp only [c4, ↓reduceIte]
    step as ⟨ i, hi ⟩
    step as ⟨ k, hk ⟩
    have hk' : k.val = first.val - 0xf7 := by rw [hk, U8.cast_Usize_val_eq]; scalar_tac
    exact header_long.spec true buf k first tl hs (by scalar_tac)
      (by simp only [headL, c1', c2', c3', c4', hk', ↓reduceIte])

end Librlp.Proofs
