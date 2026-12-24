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

end Librlp.StdModel

/-- `usize::to_be_bytes`: the bytes of the integer, most significant first. Aeneas models it for
every other integer type, and leaves out `usize` because its width depends on the platform. -/
@[rust_fun "core::num::{usize}::to_be_bytes"]
def core.num.Usize.to_be_bytes (x : Std.Usize) : Array Std.U8 Librlp.StdModel.usizeBytes :=
  Array.from (x.bv.toBEBytes.map (@UScalar.mk UScalarTy.U8)) (by
    rw [List.length_map, BitVec.toBEBytes_length, Librlp.StdModel.usizeBytes_val]
    rcases System.Platform.numBits_eq with h | h <;> rw [h])
