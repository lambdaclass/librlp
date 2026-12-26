module
public import Librlp.Spec
public import EthLib.Serialization.Proofs.Rlp.Codec
public import EthLib.Base.Proofs.Bytes
import all Aeneas.Data.List.List
@[expose] public section

/-!
# Bytes and big-endian digits

Rust bytes are `Std.U8` and EthLib's are `UInt8`. `byte` and `u8` translate one into the other, and
`byteArray` a list of Rust bytes into a `ByteArray`. They lose nothing.

librlp writes the digits of a number in three ways: with shifts, from `to_be_bytes` without its
leading zeros, and as the bytes of a length. EthLib writes them with `bigEndian`. `beDigits k n` is
in the middle: the `k` low digits of `n` in base 256. All of them are `beDigits k n` for the `k`
that `n` needs.
-/

open Aeneas Aeneas.Std Result
open EthLib.Serialization.Rlp
open Librlp.StdModel (byte u8 byteArray)
open EthLib.Base (byteArray_eq_of_toList)
open EthLib.Base.ByteOrder (ofBE)

namespace Librlp.Proofs

/-! ## Translations -/

@[simp] theorem byte_u8 (b : UInt8) : byte (u8 b) = b := rfl

@[simp] theorem u8_byte (b : Std.U8) : u8 (byte b) = b := rfl

@[simp] theorem byte_toNat (b : Std.U8) : (byte b).toNat = b.val := rfl

theorem byte_inj {a b : Std.U8} (h : byte a = byte b) : a = b := by
  rw [← u8_byte a, h, u8_byte]

@[simp] theorem map_byte_u8 (l : List UInt8) : (l.map u8).map byte = l := by
  rw [List.map_map]
  exact List.map_id l

@[simp] theorem map_u8_byte (l : List Std.U8) : (l.map byte).map u8 = l := by
  rw [List.map_map]
  exact List.map_id l

@[simp] theorem byteArray_toList (l : List Std.U8) : (byteArray l).data.toList = l.map byte := by
  simp [byteArray]

@[simp] theorem byteArray_size (l : List Std.U8) : (byteArray l).size = l.length := by
  simp [byteArray, ByteArray.size]

theorem byteArray_inj {l m : List Std.U8} (h : byteArray l = byteArray m) : l = m := by
  have := congrArg (fun b => b.data.toList.map u8) h
  simpa only [byteArray_toList, map_u8_byte] using this

/-- Every `ByteArray` is a list of Rust bytes. -/
theorem eq_byteArray (b : ByteArray) : b = byteArray (b.data.toList.map u8) := by
  apply byteArray_eq_of_toList
  rw [byteArray_toList, map_byte_u8]

@[simp] theorem byteArray_append (l m : List Std.U8) :
    byteArray (l ++ m) = byteArray l ++ byteArray m := by
  apply byteArray_eq_of_toList
  simp

/-- An index inside a `ByteArray` reads the byte that `get!` reads. -/
theorem byteArray_getElem_eq_get (bytes : ByteArray) (index : Nat) (inside : index < bytes.size) :
    bytes[index]'inside = bytes.get! index := by
  change bytes.data[index] = bytes.data[index]!
  exact (getElem!_pos bytes.data index inside).symm

@[simp] theorem byteArray_nil : byteArray [] = .empty := rfl

/-- A Rust byte from a number below 256. -/
def ofNat8 (n : Nat) : Std.U8 := ⟨BitVec.ofNat 8 n⟩

theorem ofNat8_val (n : Nat) : (ofNat8 n).val = n % 256 := by
  show (BitVec.ofNat 8 n).toNat = _
  simp

theorem byte_ofNat8 (n : Nat) : byte (ofNat8 n) = UInt8.ofNat n := rfl

theorem u8_ofNat (n : Nat) : u8 (UInt8.ofNat n) = ofNat8 n := rfl

theorem eq_ofNat8 {b : Std.U8} {n : Nat} (h : b.val = n % 256) : b = ofNat8 n := by
  apply UScalar.eq_of_val_eq
  rw [h, ofNat8_val]

/-! ## Digits -/

/-- The `k` low digits of `n` in base 256, most significant first. -/
def beDigits : Nat → Nat → List Std.U8
  | 0, _ => []
  | k + 1, n => beDigits k (n / 256) ++ [ofNat8 n]

@[simp] theorem beDigits_length (k n : Nat) : (beDigits k n).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [beDigits, ih]

/-- The digits of `n` are those of its high part, then those of its low part. -/
theorem beDigits_add (j k n : Nat) :
    beDigits (j + k) n = beDigits j (n / 256 ^ k) ++ beDigits k n := by
  induction k generalizing n with
  | zero => simp [beDigits]
  | succ k ih =>
    rw [← Nat.add_assoc, beDigits, ih, beDigits, List.append_assoc, Nat.div_div_eq_div_mul,
      Nat.pow_succ, Nat.mul_comm 256]

theorem beDigits_getElem (k n i : Nat) (h : i < k) :
    (beDigits k n)[i]'(by simpa using h) = ofNat8 (n / 256 ^ (k - 1 - i)) := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
    simp only [beDigits]
    by_cases hi : i < k
    · rw [List.getElem_append_left (by simpa using hi), ih _ hi, Nat.div_div_eq_div_mul]
      congr 2
      rw [show k + 1 - 1 - i = (k - 1 - i) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
    · have : i = k := by omega
      subst this
      simp

/-- Reading some bytes back in base 256, from a value `acc`. -/
def beValue (acc : Nat) (l : List Std.U8) : Nat := l.foldl (fun acc b => 256 * acc + b.val) acc

theorem beValue_append (acc : Nat) (l m : List Std.U8) :
    beValue acc (l ++ m) = beValue (beValue acc l) m := by
  simp [beValue]

theorem ofBE_map_byte (l : List Std.U8) : ofBE (l.map byte) = beValue 0 l := by
  rw [EthLib.Base.ByteOrder.ofBE_eq_foldl, beValue, List.foldl_map]
  rfl

theorem beValue_lt (l : List Std.U8) : beValue 0 l < 256 ^ l.length := by
  have := EthLib.Base.ByteOrder.ofBE_lt (l.map byte)
  rwa [ofBE_map_byte, List.length_map] at this

theorem beValue_beDigits (k n : Nat) : beValue 0 (beDigits k n) = n % 256 ^ k := by
  induction k generalizing n with
  | zero => simp [beDigits, beValue, Nat.mod_one]
  | succ k ih =>
    rw [beDigits, beValue_append, ih]
    simp only [beValue, List.foldl_cons, List.foldl_nil, ofNat8_val]
    rw [Nat.pow_succ, Nat.mul_comm (256 ^ k), Nat.mod_mul]
    omega

/-- The digits that EthLib writes: no leading zero. -/
def digits (n : Nat) : List Std.U8 := (bigEndian n).data.toList.map u8

theorem digits_length (n : Nat) : (digits n).length = (bigEndian n).size := by
  rw [digits, List.length_map]
  exact Array.length_toList

theorem byteArray_digits (n : Nat) : byteArray (digits n) = bigEndian n := (eq_byteArray _).symm

@[simp] theorem digits_zero : digits 0 = [] := rfl

theorem beValue_digits (n : Nat) : beValue 0 (digits n) = n := by
  rw [← ofBE_map_byte, digits, map_byte_u8, bigEndian_value]

/-- Bytes without a leading zero are the digits of the number they write. -/
theorem digits_beValue (l : List Std.U8) (h : ∀ b ∈ l.head?, b.val ≠ 0) :
    digits (beValue 0 l) = l := by
  have := bigEndian_unique (l.map byte) (by
    intro b hb
    rw [List.head?_map] at hb
    obtain ⟨a, ha, rfl⟩ := Option.mem_map.mp hb
    intro h0
    exact h a ha (by rw [← byte_toNat, h0]; rfl))
  rw [ofBE_map_byte] at this
  rw [digits, this, map_u8_byte]

/-- `n` has exactly `k` digits, of which there is at least one. -/
def HasDigits (n k : Nat) : Prop := 1 ≤ k ∧ 256 ^ (k - 1) ≤ n ∧ n < 256 ^ k

theorem HasDigits.digits_eq {n k : Nat} (h : HasDigits n k) : digits n = beDigits k n := by
  obtain ⟨hk, hLo, hHi⟩ := h
  have hv : beValue 0 (beDigits k n) = n := by rw [beValue_beDigits, Nat.mod_eq_of_lt hHi]
  conv_lhs => rw [← hv]
  apply digits_beValue
  intro b hb
  rw [List.head?_eq_getElem?, Option.mem_def, List.getElem?_eq_getElem (by simp; omega)] at hb
  rw [← Option.some.inj hb, beDigits_getElem k n 0 (by omega), ofNat8_val]
  have hq : n / 256 ^ (k - 1 - 0) < 256 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), Nat.sub_zero, ← Nat.pow_succ']
    rwa [show (k - 1).succ = k by omega]
  have hp : 1 ≤ n / 256 ^ (k - 1 - 0) := by
    rw [Nat.le_div_iff_mul_le (by positivity)]
    simpa using hLo
  rw [Nat.mod_eq_of_lt hq]
  omega

theorem HasDigits.length {n k : Nat} (h : HasDigits n k) : (digits n).length = k := by
  rw [h.digits_eq, beDigits_length]

theorem hasDigits_digits {n : Nat} (h : n ≠ 0) : HasDigits n (digits n).length := by
  -- Between two consecutive powers of 256 there is only one count of digits.
  have hex : ∃ k, n < 256 ^ k := ⟨n, Nat.lt_pow_self (by omega)⟩
  classical
  have hk := Nat.find_spec hex
  have h1 : 1 ≤ Nat.find hex := by
    rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | h0
    · rw [h0] at hk; simp at hk; omega
    · exact h0
  have : HasDigits n (Nat.find hex) :=
    ⟨h1, Nat.le_of_not_lt (Nat.find_min hex (by omega)), hk⟩
  rw [this.length]
  exact this

theorem digits_length_le {n k : Nat} (h : n < 256 ^ k) : (digits n).length ≤ k := by
  rw [digits_length]
  exact bigEndian_size_le n k h

/-- The number of digits from the number of bits, as `leading_zeros` and `div_ceil` give it. -/
theorem hasDigits_of_log {n : Nat} (h : n ≠ 0) : HasDigits n ((Nat.log 2 n + 8) / 8) := by
  have hLo := Nat.pow_log_le_self 2 h
  have hHi := Nat.lt_pow_succ_log_self (b := 2) (by omega) n
  have h256 : ∀ k, 256 ^ k = 2 ^ (8 * k) := fun k => by rw [Nat.pow_mul]
  refine ⟨by omega, ?_, ?_⟩
  · rw [h256]
    exact Nat.le_trans (Nat.pow_le_pow_right (by omega) (by omega)) hLo
  · rw [h256]
    exact Nat.lt_of_lt_of_le hHi (Nat.pow_le_pow_right (by omega) (by omega))

/-- The digits of `n` in a field of `w` bytes come after `w - k` leading zeros. -/
theorem HasDigits.drop_beDigits {n k w : Nat} (h : HasDigits n k) (hw : k ≤ w) :
    (beDigits w n).drop (w - k) = digits n := by
  conv_lhs => rw [show w = (w - k) + k by omega, beDigits_add]
  rw [List.drop_append_of_le_length (by simp), h.digits_eq]
  rw [List.drop_of_length_le (by simp), List.nil_append]

/-- The bytes of `to_be_bytes`. -/
theorem toBEBytes_eq (k : Nat) : ∀ {w : Nat} (b : BitVec w), w = 8 * k →
    b.toBEBytes.map (@UScalar.mk UScalarTy.U8) = beDigits k b.toNat := by
  induction k with
  | zero =>
    intro w b hw
    subst hw
    simp [BitVec.toBEBytes, BitVec.toLEBytes, beDigits]
  | succ k ih =>
    intro w b hw
    subst hw
    rw [BitVec.toBEBytes, BitVec.toLEBytes]
    simp only [show 8 * (k + 1) > 0 by omega, ↓reduceIte, List.reverse_cons, List.map_append]
    rw [beDigits]
    have := ih (b.ushiftRight 8 |>.setWidth (8 * (k + 1) - 8)) (by omega)
    rw [BitVec.toBEBytes] at this
    congr 1
    · convert this using 2
      have hb := b.isLt
      rw [BitVec.toNat_setWidth]
      have h1 : (b.ushiftRight 8).toNat = b.toNat / 256 := by
        simp [Nat.shiftRight_eq_div_pow]
      rw [h1, Nat.mod_eq_of_lt]
      apply Nat.div_lt_of_lt_mul
      rwa [show 256 * 2 ^ (8 * (k + 1) - 8) = 2 ^ (8 * (k + 1)) by
        rw [show 8 * (k + 1) = 8 + (8 * (k + 1) - 8) by omega, Nat.pow_add]; simp]
    · simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
      apply UScalar.eq_of_val_eq
      rw [ofNat8_val]
      show (b.setWidth 8).toNat = _
      simp

/-- `usize::to_be_bytes`. -/
theorem usize_to_be_bytes_val (x : Std.Usize) :
    (core.num.Usize.to_be_bytes x).val = beDigits (System.Platform.numBits / 8) x.val := by
  unfold core.num.Usize.to_be_bytes
  rw [Array.from_val]
  refine toBEBytes_eq _ x.bv ?_
  show System.Platform.numBits = _
  rcases System.Platform.numBits_eq with h | h <;> rw [h]

/-! ## Casts, slices and `Vec` -/

/-- Writing `s` over `l` at position `i`. -/
theorem setSlice_eq {α : Type} (l s : List α) (i : Nat) (h : i + s.length ≤ l.length) :
    l.setSlice! i s = l.take i ++ s ++ l.drop (i + s.length) := by
  simp only [List.setSlice!]
  rw [Nat.min_eq_left (by omega), List.take_length]

/-- Writing `s` right after `h`, over what followed it. -/
theorem splice {α : Type} (h s out : List α) :
    (h ++ out.drop h.length).take h.length ++ s ++
      (h ++ out.drop h.length).drop (h.length + s.length) =
    h ++ s ++ out.drop (h.length + s.length) := by
  rw [List.take_left' rfl, List.drop_append, List.drop_of_length_le (by omega),
    List.nil_append, List.drop_drop]
  congr 2
  omega

/-- Growing a list fills it with copies of a value. -/
theorem resize_grow {α : Type} (l : List α) (n : Nat) (x : α) (h : l.length ≤ n) :
    l.resize n x = l ++ List.replicate (n - l.length) x := by
  simp [List.resize, List.take_of_length_le h]

theorem set_zero_eq {α : Type} {l : List α} (h : 1 ≤ l.length) (x : α) :
    l.set 0 x = x :: l.drop 1 := by
  cases l with
  | nil => simp at h
  | cons a l => simp

/-- One more position of `l` agrees with `m` once `l` holds the value of `m` there. -/
theorem take_succ_set {α : Type} {l m : List α} {i : Nat} (hl : i < l.length) (hm : i < m.length)
    (h : l.take i = m.take i) : (l.set i m[i]).take (i + 1) = m.take (i + 1) := by
  rw [List.take_add_one, List.take_set_of_le (Nat.le_refl i), h, List.take_add_one]
  simp [hl, hm]

/-- The digit at position `i` of `k`, as a shift gives it. -/
theorem beDigits_getElem_shift {k n i : Nat} (h : i < k) :
    (beDigits k n)[i]'(by simpa using h) = ofNat8 (n >>> (8 * (k - 1 - i))) := by
  rw [beDigits_getElem k n i h, Nat.shiftRight_eq_div_pow, Nat.pow_mul]

theorem slice_eq {α : Type} (l : List α) (i j : Nat) : l.slice i j = (l.take j).drop i := by
  rw [List.slice, List.drop_take]

/-- `x as u8` keeps the low byte. -/
theorem cast_u8 {ty : UScalarTy} (x : UScalar ty) : UScalar.cast .U8 x = ofNat8 x.val := by
  apply eq_ofNat8
  rw [UScalar.cast_val_eq]
  rfl

/-- A `Vec` as a slice holds the same elements. -/
@[simp] theorem deref_val {T : Type} (v : alloc.vec.Vec T) :
    (alloc.vec.Vec.deref v).val = v.val := by
  unfold alloc.vec.Vec.deref
  exact Slice.from_val _ _

/-- `Vec<u8>::extend_from_slice` appends the bytes, if the result fits in a `Vec`. -/
@[step]
theorem extend_from_slice_u8.spec (v : alloc.vec.Vec Std.U8) (s : Slice Std.U8)
    (h : v.length + s.length ≤ Usize.max) :
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s ⦃ v' => v'.val = v.val ++ s.val ⦄ := by
  unfold alloc.vec.Vec.extend_from_slice
  simp only [h, ↓reduceDIte]
  step with List.clone_spec (fun _ _ => rfl) as ⟨ s', hs', _ ⟩
  simp [hs']

end Librlp.Proofs
