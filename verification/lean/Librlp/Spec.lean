module
public import Librlp.Code.Funs
public import EthLib.Serialization.Rlp.Codec
@[expose] public section

/-!
# The RLP form of each Rust type, in EthLib

The theorems of `Librlp/Proofs/` say that librlp encodes and decodes what EthLib does. This file
says **what** that is for each type: an EthLib `Codec`, which gives the RLP item of each value
(`toItem`) and the value that each item holds, if any (`ofItem`). The bytes of an item are EthLib's
`Rlp.encode`. The differential test runs the same definitions. `verification/README.md` lists all
that one has to read to know what the theorems say.

Where EthLib has a codec for the Lean type that corresponds to the Rust one, that codec is used,
through `via`. It has none for `u128`, `usize`, `()`, strings, tuples and the derived types, so
theirs are built here from the same pieces (`Item.scalar`, `Item.fields`, `Item.readField`).

They are plain definitions and not instances: EthLib has an instance for `Option α` only if no value
of `α` is the empty byte string, and librlp accepts any `Option<T>`.
-/

open Aeneas Aeneas.Std
open EthLib.Serialization.Rlp
open Librlp.StdModel (byte u8 byteArray)

-- These are definitions on purpose (see above), so they need not unfold in instance search.
set_option warn.classDefReducibility false

namespace Librlp.Spec

/-- The codec of `α` through a type `β` that has one. -/
def via {α β : Type} (c : Codec β) (f : α → β) (g : β → α) : Codec α where
  toItem x := c.toItem (f x)
  ofItem item := g <$> c.ofItem item

/-- The next field of a structure of `count` fields, and the items after it. -/
def field {α : Type} (c : Codec α) (count : Nat) (items : List Item) :
    Except RlpError (α × List Item) :=
  @Item.readField α c count items

/-! ## Headers -/

/-- What `Header::decode` must return for `input`: whether the item is a list, the number of bytes
of its header, and the length of its payload. A single byte below `0x80` has no header.

It is EthLib's `readPrefix`, with the errors of librlp, followed by the checks that EthLib's
`decodeItem` makes next: the payload must be there, and a single byte below `0x80` must not have a
prefix. The two checks before those are the limits of librlp, which RLP does not have: the length
must fit in a `usize`, which no 64-bit length fails on a 64-bit platform, and be at most 1 GiB. -/
def head (input : ByteArray) : Except librlp.error.RlpError (Bool × Nat × Nat) :=
  if h : 0 < input.size then
    if input[0] < 0x80 then .ok (false, 0, 1)
    else match readPrefix input input[0] 1 input.size with
      | .error (.inputTooShort _ _) => .error .InputTooShort
      | .error .leadingZeroInLength => .error .LeadingZero
      | .error _ => .error .NonCanonicalSize
      | .ok (kind, k, length) =>
        if Usize.max < length then .error .Overflow
        else if 2 ^ 30 < length then
          .error (.PayloadTooLarge ⟨BitVec.ofNat _ length⟩ ⟨BitVec.ofNat _ (2 ^ 30)⟩)
        else if input.size < 1 + k + length then .error .InputTooShort
        else match kind with
          | .list => .ok (true, 1 + k, length)
          | .bytes =>
            if length = 1 ∧ input.get! (1 + k) < 0x80 then .error .NonCanonicalSingleByte
            else .ok (false, 1 + k, length)
  else .error .InputTooShort

/-! ## Integers, `bool` and `()` -/

/-- `u8`: EthLib's codec of `UInt8`. -/
def u8 : Codec Std.U8 := via (inferInstanceAs (Codec UInt8)) byte StdModel.u8

/-- `u16`: EthLib's codec of `UInt16`. -/
def u16 : Codec Std.U16 :=
  via (inferInstanceAs (Codec UInt16)) (fun x => UInt16.ofBitVec x.bv) (fun x => ⟨x.toBitVec⟩)

/-- `u32`: EthLib's codec of `UInt32`. -/
def u32 : Codec Std.U32 :=
  via (inferInstanceAs (Codec UInt32)) (fun x => UInt32.ofBitVec x.bv) (fun x => ⟨x.toBitVec⟩)

/-- `u64`: EthLib's codec of `UInt64`. -/
def u64 : Codec Std.U64 :=
  via (inferInstanceAs (Codec UInt64)) (fun x => UInt64.ofBitVec x.bv) (fun x => ⟨x.toBitVec⟩)

/-- `u128`: a scalar below 2^128. -/
def u128 : Codec Std.U128 where
  toItem x := .scalar x.val
  ofItem item := do return ⟨BitVec.ofNat _ (← item.toScalarBelow 128)⟩

/-- `usize`: a scalar that fits in the word of the platform. -/
def usize : Codec Std.Usize where
  toItem x := .scalar x.val
  ofItem item := do return ⟨BitVec.ofNat _ (← item.toScalarBelow System.Platform.numBits)⟩

/-- `bool`: EthLib's codec, the scalar 0 or 1. -/
def bool : Codec Bool := inferInstance

/-- `()`: the byte string of length 0. -/
def unit : Codec Unit := via (inferInstance : Codec (Vector UInt8 0)) (fun _ => #v[]) (fun _ => ())

/-! ## Byte strings -/

/-- `[u8; N]`: EthLib's codec of the byte strings of length `N`. -/
def array (N : Std.Usize) : Codec (Std.Array Std.U8 N) :=
  via (inferInstanceAs (Codec (Vector UInt8 N.val)))
    (fun a => ⟨(a.val.map byte).toArray, by simp⟩)
    (fun (v : Vector UInt8 N.val) => .from (v.toList.map StdModel.u8) (by simp))

/-- `&[u8]`: any byte string. A longer one than a slice can be has no value. -/
def slice : Codec (Slice Std.U8) where
  toItem s := .bytes (byteArray s.val)
  ofItem item := do
    let data ← item.toByteString
    if h : (data.data.toList.map StdModel.u8).length ≤ Usize.max then .ok (.from _ h)
    else .error (.payloadTooLong data.size)

/-- `Vec<u8>`: any byte string, as `&[u8]`. -/
def vecU8 : Codec (alloc.vec.Vec Std.U8) := via slice (·.slice) (fun s => ⟨s⟩)

/-- `str`: its bytes. In Aeneas a `str` is a slice, so this says nothing about UTF-8. -/
def str : Codec Str := slice

/-- `String`: its bytes, which must be UTF-8. EthLib has no strings, so it has no error for bytes
that are not UTF-8. The one here only says that they are rejected. -/
def string : Codec String where
  toItem s := .bytes s.toByteArray
  ofItem item := do
    let data ← item.toByteString
    match String.fromUTF8? data with
    | some s => .ok s
    | none => .error (.wrongLength 0 data.size)

/-! ## `ruint` -/

/-- `ruint::Uint<BITS, LIMBS>`: a scalar below `2^BITS`, as `u128` is one below `2^128`. For
`Uint<256, 4>`, which is the `U256` of `alloy`, it is EthLib's codec of `U256`
(`uint256_eq_ethlib`). -/
def uint (BITS LIMBS : Std.Usize) : Codec (ruint.Uint BITS LIMBS) where
  toItem x := .scalar (StdModel.Uint.value x)
  ofItem item := do
    let n ← item.toScalarBelow BITS.val
    if h : n < 2 ^ BITS.val then .ok (StdModel.Uint.ofNat BITS LIMBS n h)
    else .error (.scalarTooLarge n BITS.val)

/-! ## `std::net`, `bytes`, `smallvec`, `arrayvec` and `ethereum-types` -/

/-- `Ipv4Addr`: its 4 octets, as `[u8; 4]`. -/
def ipv4 : Codec core.net.ip_addr.Ipv4Addr := array 4#usize

/-- `Ipv6Addr`: its 16 octets, as `[u8; 16]`. -/
def ipv6 : Codec core.net.ip_addr.Ipv6Addr := array 16#usize

/-- `IpAddr`: the octets of the address, a byte string of 4 or 16 bytes, read back by its length.
EthLib has no such type, so it has no error for another length. The one here only says that it is
rejected. -/
def ipAddr : Codec librlp.core.net.ip_addr.IpAddr where
  toItem
    | .V4 a => ipv4.toItem a
    | .V6 a => ipv6.toItem a
  ofItem item := do
    let data ← item.toByteString
    if data.size = 4 then .V4 <$> ipv4.ofItem item
    else if data.size = 16 then .V6 <$> ipv6.ofItem item
    else .error (.wrongLength 16 data.size)

/-- `bytes::Bytes`: any byte string, as `Vec<u8>`. -/
def bytesBytes : Codec bytes.bytes.Bytes := vecU8

/-- `bytes::BytesMut`: any byte string, as `Vec<u8>`. -/
def bytesMut : Codec bytes.bytes_mut.BytesMut := vecU8

/-- `SmallVec<A>` of bytes: any byte string, as `Vec<u8>`, whatever its inline capacity. -/
def smallVec (A : Type) : Codec (smallvec.SmallVec A Std.U8) := vecU8

/-- `ArrayVec<u8, N>`: a byte string of at most `N` bytes. EthLib has no such type, so it has no
error for a longer one. The one here only says that it is rejected. -/
def arrayVec (N : Std.Usize) : Codec (arrayvec.arrayvec.ArrayVec Std.U8 N) where
  toItem v := .bytes (byteArray (StdModel.ArrayVec.items v).val)
  ofItem item := do
    let data ← item.toByteString
    if h : data.size ≤ N.val then
      .ok (⟨.from (data.data.toList.map StdModel.u8) (by
        have : N.val ≤ Usize.max := by scalar_tac
        simp only [List.length_map, Array.length_toList]
        exact Nat.le_trans h this), by
        simp only [Slice.from_val, List.length_map, Array.length_toList]
        exact h⟩ : StdModel.ArrayVec Std.U8 N)
    else .error (.wrongLength N.val data.size)

/-- `U256` of `primitive-types`: EthLib's codec of `U256`, through the value of its four limbs. -/
def u256 : Codec librlp.primitive_types.U256 :=
  via (inferInstanceAs (Codec EthLib.Base.U256))
    (fun x => BitVec.ofNat 256 (StdModel.limbsValue x.val))
    (fun w => StdModel.limbsOf 4#usize w.toNat)

/-! ## `Option`, tuples and lists -/

/-- `Option<T>`: the empty byte string for `None`, and the item of the value for `Some`.

It is EthLib's codec of `Option α`, but for any type. If `T` writes a value as the empty byte
string, as integers do for 0, that value and `None` have the same item, which holds `None`. -/
def option {T : Type} (c : Codec T) : Codec (Option T) where
  toItem
    | none => .bytes .empty
    | some x => c.toItem x
  ofItem item := if item = .bytes .empty then .ok none else some <$> c.ofItem item

/-- `(A, B)`: a list of two items. -/
def pair {A B : Type} (a : Codec A) (b : Codec B) : Codec (A × B) where
  toItem x := .list [a.toItem x.1, b.toItem x.2]
  ofItem item := do
    let items ← item.fields 2
    let (x, items) ← field a 2 items
    let (y, _) ← field b 2 items
    return (x, y)

/-- `(A, B, C)`: a list of three items. -/
def triple {A B C : Type} (a : Codec A) (b : Codec B) (c : Codec C) : Codec (A × B × C) where
  toItem x := .list [a.toItem x.1, b.toItem x.2.1, c.toItem x.2.2]
  ofItem item := do
    let items ← item.fields 3
    let (x, items) ← field a 3 items
    let (y, items) ← field b 3 items
    let (z, _) ← field c 3 items
    return (x, y, z)

/-- `(A, B, C, D)`: a list of four items. -/
def tuple4 {A B C D : Type} (a : Codec A) (b : Codec B) (c : Codec C) (d : Codec D) :
    Codec (A × B × C × D) where
  toItem x := .list [a.toItem x.1, b.toItem x.2.1, c.toItem x.2.2.1, d.toItem x.2.2.2]
  ofItem item := do
    let items ← item.fields 4
    let (x, items) ← field a 4 items
    let (y, items) ← field b 4 items
    let (z, items) ← field c 4 items
    let (w, _) ← field d 4 items
    return (x, y, z, w)

/-- `(A, B, C, D, E)`: a list of five items. -/
def tuple5 {A B C D E : Type} (a : Codec A) (b : Codec B) (c : Codec C) (d : Codec D)
    (e : Codec E) : Codec (A × B × C × D × E) where
  toItem x :=
    .list [a.toItem x.1, b.toItem x.2.1, c.toItem x.2.2.1, d.toItem x.2.2.2.1, e.toItem x.2.2.2.2]
  ofItem item := do
    let items ← item.fields 5
    let (x, items) ← field a 5 items
    let (y, items) ← field b 5 items
    let (z, items) ← field c 5 items
    let (w, items) ← field d 5 items
    let (v, _) ← field e 5 items
    return (x, y, z, w, v)

/-- `Vec<T>` as `encode_list` writes it and `decode_list` reads it: the list of the items of its
elements, which is EthLib's codec of `List α`. More items than a `Vec` can hold have no value. -/
def list {T : Type} (c : Codec T) : Codec (alloc.vec.Vec T) where
  toItem v := .list (v.val.map c.toItem)
  ofItem item := do
    let xs ← (← item.toItems).mapM c.ofItem
    if h : xs.length ≤ Usize.max then .ok (.from xs h) else .error (.payloadTooLong xs.length)

/-! ## The derived types of `verif_example` -/

open librlp

/-- `[u8; 32]`. -/
def hash : Codec (Std.Array Std.U8 32#usize) := array 32#usize

/-- `[u8; 20]`. -/
def address : Codec (Std.Array Std.U8 20#usize) := array 20#usize

/-- `SimpleStruct`: the list of its fields. -/
def simpleStruct : Codec verif_example.SimpleStruct where
  toItem x := .list [hash.toItem x.hash1, hash.toItem x.hash2,
    u64.toItem x.value]
  ofItem item := do
    let items ← item.fields 3
    let (hash1, items) ← field hash 3 items
    let (hash2, items) ← field hash 3 items
    let (value, _) ← field u64 3 items
    return { hash1, hash2, value }

/-- `TxLike`: the list of its fields. -/
def txLike : Codec verif_example.TxLike where
  toItem x := .list [u64.toItem x.nonce, u64.toItem x.gas_limit, address.toItem x.to,
    u128.toItem x.value, vecU8.toItem x.data, bool.toItem x.y_parity, hash.toItem x.r,
    hash.toItem x.s]
  ofItem item := do
    let items ← item.fields 8
    let (nonce, items) ← field u64 8 items
    let (gas_limit, items) ← field u64 8 items
    let («to», items) ← field address 8 items
    let (value, items) ← field u128 8 items
    let (data, items) ← field vecU8 8 items
    let (y_parity, items) ← field bool 8 items
    let (r, items) ← field hash 8 items
    let (s, _) ← field hash 8 items
    return { nonce, gas_limit, «to», value, data, y_parity, r, s }

/-- `OptionalTrailing`: the list of its fields, without the absent ones at the end. An absent field
before a present one is the empty byte string.

An empty byte string that ends the list is a value of the last field and not an absent field, which
would not have been written. So `base_fee` can be `Some(0)` if it comes last. Before
`withdrawals_root` the item of `Some(0)` is also that of `None`, and holds `None`. -/
def optionalTrailing : Codec verif_example.OptionalTrailing where
  toItem x := .list (u64.toItem x.number ::
    match x.base_fee, x.withdrawals_root with
    | none, none => []
    | some fee, none => [u64.toItem fee]
    | fee, some root => [(option u64).toItem fee, hash.toItem root])
  ofItem item := do
    match ← item.toItems with
    | [n] => return { number := ← u64.ofItem n, base_fee := none, withdrawals_root := none }
    | [n, fee] =>
      return { number := ← u64.ofItem n, base_fee := some (← u64.ofItem fee),
               withdrawals_root := none }
    | [n, fee, root] =>
      return { number := ← u64.ofItem n, base_fee := ← (option u64).ofItem fee,
               withdrawals_root := some (← hash.ofItem root) }
    | items => .error (.wrongFieldCount 3 items.length)

/-- `Wrapper`: its only field. -/
def wrapper : Codec verif_example.Wrapper := u64

/-- The variant of number `tag` with the given fields. -/
def variant (tag : Nat) (fields : List Item) : Except RlpError verif_example.TaggedEnum :=
  match tag, fields with
  | 0, [] => .ok .Empty
  | 1, [amount, «to»] => do return .Transfer (← u64.ofItem amount) (← address.ofItem «to»)
  | 2, [gas, data] => do return .Call (← u64.ofItem gas) (← vecU8.ofItem data)
  | _, _ => .error (.wrongFieldCount 3 (fields.length + 1))

/-- `TaggedEnum`: the list of the number of the variant and the fields of the variant. -/
def taggedEnum : Codec verif_example.TaggedEnum where
  toItem
    | .Empty => .list [u64.toItem 0#u64]
    | .Transfer amount «to» =>
      .list [u64.toItem 1#u64, u64.toItem amount, address.toItem «to»]
    | .Call gas data => .list [u64.toItem 2#u64, u64.toItem gas, vecU8.toItem data]
  ofItem item := do
    match ← item.toItems with
    | [] => .error (.wrongFieldCount 1 0)
    | tag :: fields => variant (← u64.ofItem tag).val fields

end Librlp.Spec
