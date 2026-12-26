module
public import Aeneas
@[expose] public section

/-!
# Hand-written models of `core` and `alloc` functions

librlp uses a few standard-library functions that the Lean library of Aeneas does not model.
`scripts/complete_externals.py` gives each of them a definition, from here when it needs more than
one line. **They are part of what one has to trust**: a definition that does not match the Rust
function would make the theorems speak about another program. None of them is an axiom. The
differential test runs the model of the codec, and so the functions that it calls, except for the
implementations for `Cow`, `Box` and `Arc`, `RlpIter::next` and `RlpRef::decode`.

A Rust `String` is a Lean `String`: both are byte strings that are valid UTF-8. A Rust `str` is a
slice of bytes in Aeneas, without that guarantee.
-/

open Aeneas Aeneas.Std Result

namespace Librlp.StdModel

/-- A Rust byte as a Lean one: the same 8 bits. -/
def byte (b : Std.U8) : UInt8 := UInt8.ofBitVec b.bv

/-- A Lean byte as a Rust one: the same 8 bits. -/
def u8 (b : UInt8) : Std.U8 := ⟨b.toBitVec⟩

/-- The bytes of a `Vec<u8>` or a `&[u8]` as a `ByteArray`. -/
def byteArray (l : List Std.U8) : ByteArray := ⟨(l.map byte).toArray⟩

/-- `alloc::string::FromUtf8Error`: the bytes that were not UTF-8. The Rust type also says where
the first error is, which librlp does not read. -/
structure FromUtf8Error where
  bytes : alloc.vec.Vec Std.U8

/-- `String::from_utf8`: the same bytes if they are valid UTF-8, and an error if not. -/
def from_utf8 (v : alloc.vec.Vec Std.U8) :
    Result (core.result.Result String FromUtf8Error) :=
  match String.fromUTF8? (byteArray v.val) with
  | some s => ok (.Ok s)
  | none => ok (.Err ⟨v⟩)

/-- `String::from(&str)`: the same bytes. A Rust `str` is always valid UTF-8, so the other case
does not exist in Rust, and the model fails there. -/
def string_of_str (s : Str) : Result String :=
  match String.fromUTF8? (byteArray (Slice.val s)) with
  | some s => ok s
  | none => fail .undef

/-- `String::as_bytes`: the bytes of the string. A Lean string has no maximum length, so the
model fails for one that no Rust program can hold. -/
def string_as_bytes (s : String) : Result (Slice Std.U8) :=
  if h : (s.toByteArray.data.toList.map u8).length ≤ Usize.max then
    ok (Slice.from (s.toByteArray.data.toList.map u8) h)
  else fail .maximumSizeExceeded

/-- The number of bytes of a `usize`. -/
def usizeBytes : Std.Usize := ⟨BitVec.ofNat _ (System.Platform.numBits / 8)⟩

theorem usizeBytes_val : usizeBytes.val = System.Platform.numBits / 8 := by
  show (BitVec.ofNat UScalarTy.Usize.numBits (System.Platform.numBits / 8)).toNat = _
  rw [BitVec.toNat_ofNat, UScalarTy.Usize_numBits_eq]
  apply Nat.mod_eq_of_lt
  rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide

/-! ## `ruint::Uint<BITS, LIMBS>`

The models of the four items of `ruint` that librlp calls. A `Uint` holds `LIMBS` limbs of 64 bits,
the least significant first, and its value is below `2^BITS`. `ruint` does not compile a `Uint`
whose `LIMBS` is not `ceil(BITS / 64)`, so the theorems assume that.
-/

/-- The number that some limbs write, the least significant first. -/
def limbsValue (limbs : List Std.U64) : Nat :=
  limbs.foldr (fun limb acc => limb.val + 2 ^ 64 * acc) 0

/-- The `k` low limbs of the number `n`, the least significant first. -/
def limbsList : Nat → Nat → List Std.U64
  | 0, _ => []
  | k + 1, n => ⟨BitVec.ofNat 64 n⟩ :: limbsList k (n / 2 ^ 64)

theorem limbsList_length (k n : Nat) : (limbsList k n).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [limbsList, ih]

theorem limbsValue_limbsList (k n : Nat) : limbsValue (limbsList k n) = n % 2 ^ (64 * k) := by
  induction k generalizing n with
  | zero => simp [limbsList, limbsValue, Nat.mod_one]
  | succ k ih =>
    have h := ih (n / 2 ^ 64)
    simp only [limbsValue, limbsList, List.foldr_cons] at h ⊢
    rw [h, Nat.mul_succ, Nat.pow_add, Nat.mul_comm (2 ^ (64 * k)), Nat.mod_mul]
    simp [UScalar.val, BitVec.toNat_ofNat]

/-- `LIMBS` limbs of the number `n`, the least significant first. -/
def limbsOf (LIMBS : Std.Usize) (n : Nat) : Std.Array Std.U64 LIMBS :=
  Std.Array.make LIMBS (limbsList LIMBS.val n) (limbsList_length _ _)

/-- `ruint::Uint<BITS, LIMBS>`: limbs whose value is below `2^BITS`. -/
structure Uint (BITS LIMBS : Std.Usize) where
  limbs : Std.Array Std.U64 LIMBS
  lt : limbsValue limbs.val < 2 ^ BITS.val

/-- The value of a `Uint`. -/
def Uint.value {BITS LIMBS : Std.Usize} (x : Uint BITS LIMBS) : Nat := limbsValue x.limbs.val

/-- The number of bytes of `n` without its leading zeros: 0 for 0. -/
def byteCount (n : Nat) : Nat := if n = 0 then 0 else byteCount (n / 256) + 1
decreasing_by omega

/-- The limbs of the number `n`, below `2^BITS`, as a `Uint`. -/
def Uint.ofNat (BITS LIMBS : Std.Usize) (n : Nat) (h : n < 2 ^ BITS.val) : Uint BITS LIMBS :=
  ⟨limbsOf LIMBS n, by
    rw [limbsOf, Std.Array.make_val, limbsValue_limbsList]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) h⟩

/-- `Uint::ZERO`: no limb is set. -/
def uint_zero (BITS LIMBS : Std.Usize) : Result (Uint BITS LIMBS) :=
  ok (Uint.ofNat BITS LIMBS 0 (Nat.two_pow_pos _))

/-- `Uint::as_limbs`: the limbs. -/
def uint_as_limbs {BITS LIMBS : Std.Usize} (x : Uint BITS LIMBS) :
    Result (Std.Array Std.U64 LIMBS) :=
  ok x.limbs

/-- `Uint::byte_len`: `ceil(bit_len / 8)`, which is the number of bytes of the value without its
leading zeros. It is at most `ceil(BITS / 8)`, so it fits in a `usize`. -/
def uint_byte_len {BITS LIMBS : Std.Usize} (x : Uint BITS LIMBS) : Result Std.Usize :=
  ok ⟨BitVec.ofNat _ (byteCount x.value)⟩

/-- `Uint::try_from_be_slice`: the number that the bytes write, most significant first, if there
are at most `ceil(BITS / 8)` of them and it is below `2^BITS`. -/
def uint_try_from_be_slice (BITS LIMBS : Std.Usize) (bytes : Slice Std.U8) :
    Result (Option (Uint BITS LIMBS)) :=
  let n := bytes.val.foldl (fun acc b => 256 * acc + b.val) 0
  if (BITS.val + 7) / 8 < bytes.val.length then ok none
  else if h : n < 2 ^ BITS.val then ok (some (Uint.ofNat BITS LIMBS n h))
  else ok none

end Librlp.StdModel

/-- `usize::to_be_bytes`: the bytes of the integer, most significant first. Aeneas models it for
every other integer type, and leaves out `usize` because its width depends on the platform. -/
@[rust_fun "core::num::{usize}::to_be_bytes"]
def core.num.Usize.to_be_bytes (x : Std.Usize) : Array Std.U8 Librlp.StdModel.usizeBytes :=
  Array.from (x.bv.toBEBytes.map (@UScalar.mk UScalarTy.U8)) (by
    rw [List.length_map, BitVec.toBEBytes_length, Librlp.StdModel.usizeBytes_val]
    rcases System.Platform.numBits_eq with h | h <;> rw [h])
