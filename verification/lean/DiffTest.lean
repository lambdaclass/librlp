module
import Librlp.Spec

/-!
# Differential test: the Lean model of librlp and EthLib, executed

Reads one request per line from stdin and prints one line for each. The first fields of the answer
come from the **Aeneas model** of librlp, and the rest from **EthLib** through the codecs of
`Librlp/Spec.lean`. The Rust test (`../difftest`) writes the requests, runs this executable and
compares every field with what the compiled librlp gives.

| Request | Model | EthLib |
|---|---|---|
| `t <type> <hex>` | `decode_exact`, `decode` and the encoding of its value | the same three |
| `h <hex>` | `Header::decode` | `Spec.head` |
| `l <0 or 1> <n>` | the header of a string or a list of `n` bytes | `lengthPrefix` |
| `r <hex>` | everything that `RlpRef` gives | the same, from `Spec.head` |
| `b <program>` | what an `RlpBuf` gives after those calls | the encoding of the items |
| `o <n>` | the encoding of an `Option<u64>` | the same |
| `e <n> <fee> <root>` | the encoding of an `OptionalTrailing` | the same |
| `s <request>` | nothing | what it gives for the request |

`o` and `e` are for values that no encoding decodes to, such as `Some(0)`. `s` is for long inputs:
Aeneas makes a slice in quadratic time, so the model takes minutes on them.

A value is encoded in every way that librlp has. If two ways do not give the same bytes, or if a
length is wrong, the field says so instead of the bytes.
-/

open Aeneas Aeneas.Std Result
open librlp
open EthLib.Serialization.Rlp (Codec Item)
open Librlp.StdModel (byte byteArray)
open Librlp

/-! ## Text -/

def hexDigit (n : Nat) : Char := "0123456789abcdef".toList[n]!

def hex (l : List Std.U8) : String :=
  String.ofList (l.flatMap fun b => [hexDigit (b.val / 16), hexDigit (b.val % 16)])

def parseHex (s : String) : Option (List Std.U8) :=
  let digit (c : Char) : Option Nat :=
    if c.isDigit then some (c.toNat - '0'.toNat)
    else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10) else none
  let rec go (acc : List Std.U8) : List Char → Option (List Std.U8)
    | [] => some acc.reverse
    | a :: b :: rest => do go (⟨BitVec.ofNat 8 (16 * (← digit a) + (← digit b))⟩ :: acc) rest
    | [_] => none
  go [] s.toList

def fromBytes (b : ByteArray) : List Std.U8 := b.data.toList.map StdModel.u8

/-- An error of librlp, as the Rust test writes it. The text of `Custom` is not compared: Aeneas
does not model formatted text. -/
def showErr : error.RlpError → String
  | .InputTooShort => "InputTooShort"
  | .LeadingZero => "LeadingZero"
  | .NonCanonicalSize => "NonCanonicalSize"
  | .NonCanonicalSingleByte => "NonCanonicalSingleByte"
  | .Overflow => "Overflow"
  | .UnexpectedList => "UnexpectedList"
  | .UnexpectedString => "UnexpectedString"
  | .ListLengthMismatch e g => s!"ListLengthMismatch({e.val}, {g.val})"
  | .TrailingBytes n => s!"TrailingBytes({n.val})"
  | .PayloadTooLarge s m => s!"PayloadTooLarge({s.val}, {m.val})"
  | .IndexOutOfBounds i n => s!"IndexOutOfBounds({i.val}, {n.val})"
  | .Custom _ => "Custom"

/-! ## Running the model -/

/-- The value of a run of the model, or why it has none. -/
def run {α : Type} (r : Result α) : Except String α :=
  match r.match with
  | .ok x => .ok x
  | .vis _ _ => .error "PANIC"
  | .div => .error "DIV"

def text (r : Except String String) : String :=
  match r with
  | .ok s => s
  | .error s => s

def mkSlice (l : List Std.U8) : Except String (Slice Std.U8) :=
  if h : l.length ≤ Usize.max then .ok (.from l h) else .error "TOO_LONG"

def mkVec (l : List Std.U8) : Except String (alloc.vec.Vec Std.U8) := (⟨·⟩) <$> mkSlice l

def showResult {α : Type} (f : α → String) : core.result.Result α error.RlpError → String
  | .Ok x => s!"Ok({f x})"
  | .Err e => s!"Err({showErr e})"

/-! ## Encoding in every way -/

/-- What an output already holds before the encoding is written. -/
def before : List Std.U8 := [0x5a#u8, 0xa5#u8, 0x00#u8]

/-- `bytes`, if every other way gives the same. -/
def agree (bytes : List Std.U8) (others : List (String × Except String (List Std.U8))) : String :=
  let differs (r : Except String (List Std.U8)) : Bool :=
    match r with
    | .ok l => l != bytes
    | .error _ => true
  match others.filter (differs ·.2) with
  | [] => hex bytes
  | bad => "; ".intercalate (s!"to_rlp={hex bytes}" ::
      bad.map (fun other => other.1 ++ "=" ++ text (hex <$> other.2)))

/-- The six methods of `RlpEncode` and `ENCODED_LEN`. -/
def allWays {T : Type} (e : encode.RlpEncode T) (x : T) : String := text do
  let bytes := (← run (e.to_rlp x)).val
  let buffer : Except String (List Std.U8) := do
    let written ← run (e.encode x (← run buf.RlpBuf.new))
    return (← run (buf.RlpBuf.finish written)).val
  let vec : Except String (List Std.U8) := do
    let out := (← run (e.encode_to_vec x (← mkVec before))).val
    if out.take 3 = before then return out.drop 3 else throw "PREFIX"
  let slice : Except String (List Std.U8) := do
    let (n, out) ← run (e.encode_to_slice x (← mkSlice (List.replicate bytes.length 0xee#u8 ++
      before)))
    if out.val.drop n.val = before then return out.val.take n.val else throw "SUFFIX"
  let into : Except String (List Std.U8) := do
    return (← run (e.encode_into x (← mkVec before))).val
  let length : Except String (List Std.U8) := do
    let n ← run (e.encoded_length x)
    if n.val = bytes.length then return bytes else throw s!"{n.val}"
  let const : Except String (List Std.U8) := do
    match ← run e.ENCODED_LEN with
    | none => return bytes
    | some n => if n.val = bytes.length then return bytes else throw s!"{n.val}"
  return agree bytes [("encode", buffer), ("encode_to_vec", vec), ("encode_to_slice", slice),
    ("encode_into", into), ("encoded_length", length), ("ENCODED_LEN", const)]

/-- The two functions that encode a slice of items. -/
def listWays {T : Type} (e : encode.RlpEncode T) (v : alloc.vec.Vec T) : String := text do
  let bytes := (← run (encode.encode_list_to_rlp e v.slice)).val
  let buffer : Except String (List Std.U8) := do
    let written ← run (encode.encode_list e v.slice (← run buf.RlpBuf.new))
    return (← run (buf.RlpBuf.finish written)).val
  return agree bytes [("encode_list", buffer)]

/-! ## Types -/

/-- A type of librlp: how to decode it, encode it and print it, and its codec. -/
structure Ty where
  T : Type
  dec : decode.RlpDecode T
  enc : T → String
  fmt : T → String
  spec : Codec T

def bytesText (l : List Std.U8) : String := "0x" ++ hex l

def stringText (s : String) : String := "0x" ++ hex (fromBytes s.toByteArray)

def std {T : Type} (dec : decode.RlpDecode T) (enc : encode.RlpEncode T) (fmt : T → String)
    (spec : Codec T) : Ty := { T, dec, enc := allWays enc, fmt, spec }

def boolT := std Bool.Insts.LibrlpDecodeRlpDecode Bool.Insts.LibrlpEncodeRlpEncode toString
    Spec.bool
def unitT := std Tuple.Insts.LibrlpDecodeRlpDecode Tuple.Insts.LibrlpEncodeRlpEncode (fun _ =>
    "()") Spec.unit
def u8T := std U8.Insts.LibrlpDecodeRlpDecode U8.Insts.LibrlpEncodeRlpEncode
    (toString ·.val) Spec.u8
def u16T := std U16.Insts.LibrlpDecodeRlpDecode U16.Insts.LibrlpEncodeRlpEncode
    (toString ·.val) Spec.u16
def u32T := std U32.Insts.LibrlpDecodeRlpDecode U32.Insts.LibrlpEncodeRlpEncode
    (toString ·.val) Spec.u32
def u64T := std U64.Insts.LibrlpDecodeRlpDecode U64.Insts.LibrlpEncodeRlpEncode
    (toString ·.val) Spec.u64
def u128T := std U128.Insts.LibrlpDecodeRlpDecode U128.Insts.LibrlpEncodeRlpEncode
    (toString ·.val) Spec.u128
def usizeT := std Usize.Insts.LibrlpDecodeRlpDecode Usize.Insts.LibrlpEncodeRlpEncode
    (toString ·.val) Spec.usize

def uintT (bits limbs : Nat) : Ty :=
  let B : Std.Usize := ⟨BitVec.ofNat _ bits⟩
  let L : Std.Usize := ⟨BitVec.ofNat _ limbs⟩
  std (ruint.Uint.Insts.LibrlpDecodeRlpDecode B L) (ruint.Uint.Insts.LibrlpEncodeRlpEncode B L)
    (fun x => toString (StdModel.Uint.value x)) (Spec.uint B L)

def arrayT (n : Nat) : Ty :=
  let N : Std.Usize := ⟨BitVec.ofNat _ n⟩
  std (ArrayU8N.Insts.LibrlpDecodeRlpDecode N) (ArrayU8N.Insts.LibrlpEncodeRlpEncode N)
    (bytesText ·.val) (Spec.array N)

/-- The fixed-size byte strings of `alloy-primitives` and `ethereum-types`, which are `[u8; N]` in
the model. -/
def fixedT (N : Std.Usize) (dec : decode.RlpDecode (Std.Array Std.U8 N))
    (enc : encode.RlpEncode (Std.Array Std.U8 N)) : Ty :=
  std dec enc (bytesText ·.val) (Spec.array N)

def u256T := std primitive_types.U256.Insts.LibrlpDecodeRlpDecode
  primitive_types.U256.Insts.LibrlpEncodeRlpEncode (fun x => toString (StdModel.limbsValue x.val))
  Spec.u256

def ipv4T := std core.net.ip_addr.Ipv4Addr.Insts.LibrlpDecodeRlpDecode
  core.net.ip_addr.Ipv4Addr.Insts.LibrlpEncodeRlpEncode (bytesText ·.val) Spec.ipv4
def ipv6T := std core.net.ip_addr.Ipv6Addr.Insts.LibrlpDecodeRlpDecode
  core.net.ip_addr.Ipv6Addr.Insts.LibrlpEncodeRlpEncode (bytesText ·.val) Spec.ipv6
def ipT := std core.net.ip_addr.IpAddr.Insts.LibrlpDecodeRlpDecode
  core.net.ip_addr.IpAddr.Insts.LibrlpEncodeRlpEncode
  (fun
    | .V4 a => s!"V4({bytesText a.val})"
    | .V6 a => s!"V6({bytesText a.val})") Spec.ipAddr

def bytesT := std bytes.bytes.Bytes.Insts.LibrlpDecodeRlpDecode
  bytes.bytes.Bytes.Insts.LibrlpEncodeRlpEncode (bytesText ·.val) Spec.bytesBytes
def bytesMutT := std bytes.bytes_mut.BytesMut.Insts.LibrlpDecodeRlpDecode
  bytes.bytes_mut.BytesMut.Insts.LibrlpEncodeRlpEncode (bytesText ·.val) Spec.bytesMut

/-- `SmallVec<[u8; 8]>`: the trait `Array` only gives the inline capacity. -/
def smallVecT : Ty :=
  let arr : smallvec.Array (Std.Array Std.U8 8#usize) Std.U8 := { size := ok 8#usize }
  std (smallvec.SmallVecAU8.Insts.LibrlpDecodeRlpDecode arr)
    (smallvec.SmallVecAU8.Insts.LibrlpEncodeRlpEncode arr) (bytesText ·.val)
    (Spec.smallVec (Std.Array Std.U8 8#usize))

def arrayVecT (n : Nat) : Ty :=
  let N : Std.Usize := ⟨BitVec.ofNat _ n⟩
  std (arrayvec.arrayvec.ArrayVecU8N.Insts.LibrlpDecodeRlpDecode N)
    (arrayvec.arrayvec.ArrayVecU8N.Insts.LibrlpEncodeRlpEncode N)
    (fun v => bytesText (StdModel.ArrayVec.items v).val) (Spec.arrayVec N)

def vecT := std alloc.vec.VecU8.Insts.LibrlpDecodeRlpDecode
    alloc.vec.VecU8.Insts.LibrlpEncodeRlpEncode
  (bytesText ·.val) Spec.vecU8
def stringT := std alloc.string.String.Insts.LibrlpDecodeRlpDecode
  alloc.string.String.Insts.LibrlpEncodeRlpEncode stringText Spec.string

/-- `&[u8]` and `str` have no decoder: they are read as `Vec<u8>` and `String`. -/
def sliceT : Ty := { vecT with
  enc := fun (v : alloc.vec.Vec Std.U8) =>
    allWays (Shared0T.Insts.LibrlpEncodeRlpEncode SliceU8.Insts.LibrlpEncodeRlpEncode) v.slice }
def strT : Ty := { stringT with
  enc := fun (s : String) => text do
    return allWays Str.Insts.LibrlpEncodeRlpEncode (← run (alloc.string.String.as_str s)) }

def optT {T : Type} (d : decode.RlpDecode T) (e : encode.RlpEncode T) (f : T → String)
    (c : Codec T) :
    Ty :=
  std (core.option.Option.Insts.LibrlpDecodeRlpDecode d)
    (core.option.Option.Insts.LibrlpEncodeRlpEncode e)
    (fun | none => "None" | some x => s!"Some({f x})") (Spec.option c)

def listT {T : Type} (d : decode.RlpDecode T) (e : encode.RlpEncode T) (f : T → String)
    (c : Codec T) :
    Ty where
  T := alloc.vec.Vec T
  dec := { decode := decode.decode_list d }
  enc := listWays e
  fmt v := "[" ++ ", ".intercalate (v.val.map f) ++ "]"
  spec := Spec.list c

section Instances
abbrev dU8 := U8.Insts.LibrlpDecodeRlpDecode
abbrev eU8 := U8.Insts.LibrlpEncodeRlpEncode
abbrev dU16 := U16.Insts.LibrlpDecodeRlpDecode
abbrev eU16 := U16.Insts.LibrlpEncodeRlpEncode
abbrev dU64 := U64.Insts.LibrlpDecodeRlpDecode
abbrev eU64 := U64.Insts.LibrlpEncodeRlpEncode
abbrev dU128 := U128.Insts.LibrlpDecodeRlpDecode
abbrev eU128 := U128.Insts.LibrlpEncodeRlpEncode
abbrev dBool := Bool.Insts.LibrlpDecodeRlpDecode
abbrev eBool := Bool.Insts.LibrlpEncodeRlpEncode
abbrev dUnit := Tuple.Insts.LibrlpDecodeRlpDecode
abbrev eUnit := Tuple.Insts.LibrlpEncodeRlpEncode
abbrev dVec := alloc.vec.VecU8.Insts.LibrlpDecodeRlpDecode
abbrev eVec := alloc.vec.VecU8.Insts.LibrlpEncodeRlpEncode
abbrev dString := alloc.string.String.Insts.LibrlpDecodeRlpDecode
abbrev eString := alloc.string.String.Insts.LibrlpEncodeRlpEncode
abbrev dArr (N : Std.Usize) := ArrayU8N.Insts.LibrlpDecodeRlpDecode N
abbrev eArr (N : Std.Usize) := ArrayU8N.Insts.LibrlpEncodeRlpEncode N
end Instances

def pairT := std (Pair.Insts.LibrlpDecodeRlpDecode dU64 dVec)
    (Pair.Insts.LibrlpEncodeRlpEncode eU64 eVec)
  (fun (a, b) => s!"({a.val}, {bytesText b.val})") (Spec.pair Spec.u64 Spec.vecU8)

/-- `((), (u8, bool))`: a list in a list. -/
def nestedT := std
  (Pair.Insts.LibrlpDecodeRlpDecode dUnit (Pair.Insts.LibrlpDecodeRlpDecode dU8 dBool))
  (Pair.Insts.LibrlpEncodeRlpEncode eUnit (Pair.Insts.LibrlpEncodeRlpEncode eU8 eBool))
  (fun (_, b, c) => s!"((), ({b.val}, {c}))") (Spec.pair Spec.unit (Spec.pair Spec.u8 Spec.bool))

def tripleT := std (TupleABC.Insts.LibrlpDecodeRlpDecode dU8 (dArr 1#usize) dVec)
  (TupleABC.Insts.LibrlpEncodeRlpEncode eU8 (eArr 1#usize) eVec)
  (fun (a, b, c) => s!"({a.val}, {bytesText b.val}, {bytesText c.val})")
  (Spec.triple Spec.u8 (Spec.array 1#usize) Spec.vecU8)

def tuple4T := std (TupleABCD.Insts.LibrlpDecodeRlpDecode dU16 dU128 dString dBool)
  (TupleABCD.Insts.LibrlpEncodeRlpEncode eU16 eU128 eString eBool)
  (fun (a, b, c, d) => s!"({a.val}, {b.val}, {stringText c}, {d})")
  (Spec.tuple4 Spec.u16 Spec.u128 Spec.string Spec.bool)

def tuple5T := std (TupleABCDE.Insts.LibrlpDecodeRlpDecode dU64 dU8 dVec dUnit dBool)
  (TupleABCDE.Insts.LibrlpEncodeRlpEncode eU64 eU8 eVec eUnit eBool)
  (fun (a, b, c, _, e) => s!"({a.val}, {b.val}, {bytesText c.val}, (), {e})")
  (Spec.tuple5 Spec.u64 Spec.u8 Spec.vecU8 Spec.unit Spec.bool)

def simpleT := std verif_example.SimpleStruct.Insts.LibrlpDecodeRlpDecode
  verif_example.SimpleStruct.Insts.LibrlpEncodeRlpEncode
  (fun x => s!"({bytesText x.hash1.val}, {bytesText x.hash2.val}, {x.value.val})") Spec.simpleStruct

def txT := std verif_example.TxLike.Insts.LibrlpDecodeRlpDecode
  verif_example.TxLike.Insts.LibrlpEncodeRlpEncode
  (fun x => s!"({x.nonce.val}, {x.gas_limit.val}, {bytesText x.to.val}, {x.value.val}, " ++
    s!"{bytesText x.data.val}, {x.y_parity}, {bytesText x.r.val}, {bytesText x.s.val})") Spec.txLike

def showOpt {T : Type} (f : T → String) : Option T → String
  | none => "None"
  | some x => s!"Some({f x})"

def trailingEnc := allWays verif_example.OptionalTrailing.Insts.LibrlpEncodeRlpEncode

def trailingT := std verif_example.OptionalTrailing.Insts.LibrlpDecodeRlpDecode
  verif_example.OptionalTrailing.Insts.LibrlpEncodeRlpEncode
  (fun x => s!"({x.number.val}, {showOpt (toString ·.val) x.base_fee}, " ++
    s!"{showOpt (bytesText ·.val) x.withdrawals_root})") Spec.optionalTrailing

def wrapperT := std verif_example.Wrapper.Insts.LibrlpDecodeRlpDecode
  verif_example.Wrapper.Insts.LibrlpEncodeRlpEncode (fun (x : Std.U64) =>
    toString x.val) Spec.wrapper

def enumT := std verif_example.TaggedEnum.Insts.LibrlpDecodeRlpDecode
  verif_example.TaggedEnum.Insts.LibrlpEncodeRlpEncode
  (fun
    | .Empty => "Empty"
    | .Transfer a t => s!"Transfer({a.val}, {bytesText t.val})"
    | .Call g d => s!"Call({g.val}, {bytesText d.val})") Spec.taggedEnum

def types : List (String × Ty) :=
  [("bool", boolT), ("unit", unitT), ("u8", u8T), ("u16", u16T), ("u32", u32T), ("u64", u64T),
   ("u128", u128T), ("usize", usizeT), ("u0", uintT 0 0), ("u12", uintT 12 1),
   ("u256", uintT 256 4), ("u512", uintT 512 8),
   ("address", fixedT 20#usize alloy_primitives.bits.address.Address.Insts.LibrlpDecodeRlpDecode
     alloy_primitives.bits.address.Address.Insts.LibrlpEncodeRlpEncode),
   ("b256h", fixedT 32#usize alloy_primitives.bits.fixed.FixedBytes32.Insts.LibrlpDecodeRlpDecode
     alloy_primitives.bits.fixed.FixedBytes32.Insts.LibrlpEncodeRlpEncode),
   ("b512h", fixedT 64#usize alloy_primitives.bits.fixed.FixedBytes64.Insts.LibrlpDecodeRlpDecode
     alloy_primitives.bits.fixed.FixedBytes64.Insts.LibrlpEncodeRlpEncode),
   ("bloom", fixedT 256#usize alloy_primitives.bits.bloom.Bloom.Insts.LibrlpDecodeRlpDecode
     alloy_primitives.bits.bloom.Bloom.Insts.LibrlpEncodeRlpEncode),
   ("h32", fixedT 4#usize ethereum_types.hash.H32.Insts.LibrlpDecodeRlpDecode
     ethereum_types.hash.H32.Insts.LibrlpEncodeRlpEncode),
   ("h64", fixedT 8#usize ethereum_types.hash.H64.Insts.LibrlpDecodeRlpDecode
     ethereum_types.hash.H64.Insts.LibrlpEncodeRlpEncode),
   ("h128", fixedT 16#usize primitive_types.H128.Insts.LibrlpDecodeRlpDecode
     primitive_types.H128.Insts.LibrlpEncodeRlpEncode),
   ("h160", fixedT 20#usize primitive_types.H160.Insts.LibrlpDecodeRlpDecode
     primitive_types.H160.Insts.LibrlpEncodeRlpEncode),
   ("h256", fixedT 32#usize primitive_types.H256.Insts.LibrlpDecodeRlpDecode
     primitive_types.H256.Insts.LibrlpEncodeRlpEncode),
   ("h264", fixedT 33#usize ethereum_types.hash.H264.Insts.LibrlpDecodeRlpDecode
     ethereum_types.hash.H264.Insts.LibrlpEncodeRlpEncode),
   ("h512", fixedT 64#usize primitive_types.H512.Insts.LibrlpDecodeRlpDecode
     primitive_types.H512.Insts.LibrlpEncodeRlpEncode),
   ("h520", fixedT 65#usize ethereum_types.hash.H520.Insts.LibrlpDecodeRlpDecode
     ethereum_types.hash.H520.Insts.LibrlpEncodeRlpEncode),
   ("eth_bloom", fixedT 256#usize ethbloom.Bloom.Insts.LibrlpDecodeRlpDecode
     ethbloom.Bloom.Insts.LibrlpEncodeRlpEncode),
   ("eth_u256", u256T), ("ipv4", ipv4T), ("ipv6", ipv6T), ("ip", ipT),
   ("b0", arrayT 0), ("b1", arrayT 1),
   ("b2", arrayT 2), ("b20", arrayT 20), ("b32", arrayT 32), ("b55", arrayT 55), ("b56", arrayT 56),
   ("b64", arrayT 64), ("b256", arrayT 256), ("vec", vecT), ("slice", sliceT),
   ("bytes", bytesT), ("bytes_mut", bytesMutT), ("smallvec", smallVecT),
   ("arrayvec0", arrayVecT 0), ("arrayvec4", arrayVecT 4), ("arrayvec56", arrayVecT 56),
   ("string", stringT),
   ("str", strT), ("opt_u64", optT dU64 eU64 (toString ·.val) Spec.u64),
   ("opt_b20", optT (dArr 20#usize) (eArr 20#usize) (bytesText ·.val) (Spec.array 20#usize)),
   ("opt_unit", optT dUnit eUnit (fun _ => "()") Spec.unit),
   ("opt_pair", optT (Pair.Insts.LibrlpDecodeRlpDecode dU8 dU8)
     (Pair.Insts.LibrlpEncodeRlpEncode eU8 eU8) (fun (a, b) => s!"({a.val}, {b.val})")
     (Spec.pair Spec.u8 Spec.u8)),
   ("pair", pairT), ("nested", nestedT), ("triple", tripleT), ("tuple4", tuple4T),
   ("tuple5", tuple5T), ("list_u64", listT dU64 eU64 (toString ·.val) Spec.u64),
   ("list_vec", listT dVec eVec (bytesText ·.val) Spec.vecU8),
   ("list_pair", listT (Pair.Insts.LibrlpDecodeRlpDecode dU8 dVec)
     (Pair.Insts.LibrlpEncodeRlpEncode eU8 eVec) (fun (a, b) => s!"({a.val}, {bytesText b.val})")
     (Spec.pair Spec.u8 Spec.vecU8)),
   ("simple", simpleT), ("tx", txT), ("trailing", trailingT), ("wrapper", wrapperT),
   ("enum", enumT)]

/-! ## `t`: a type -/

def modelTyped (c : Ty) (input : List Std.U8) : List String :=
  let exact := text do
    return showResult c.fmt (← run (decode.decode_exact c.dec (← mkSlice input)))
  match mkSlice input >>= fun s => run (c.dec.decode s) with
  | .error e => [exact, e, "-"]
  | .ok (.Ok x, rest) => [exact, s!"Ok({c.fmt x}) {rest.length}", c.enc x]
  | .ok (.Err e, _) => [exact, s!"Err({showErr e})", "-"]

/-- EthLib's answers. Its errors are not those of librlp, so they are all written `Err`. -/
def specTyped (c : Ty) (input : List Std.U8) : List String :=
  let bytes := byteArray input
  let exact := match @Codec.decode _ c.spec bytes with
    | .ok x => s!"Ok({c.fmt x})"
    | .error _ => "Err"
  match EthLib.Serialization.Rlp.decodeItem bytes 0 bytes.size with
  | .error _ => [exact, "Err", "-"]
  | .ok (item, next) =>
    match c.spec.ofItem item with
    | .error _ => [exact, "Err", "-"]
    | .ok x =>
      let encoding := match @Codec.encode _ c.spec x with
        | .ok b => hex (fromBytes b)
        | .error _ => "Err"
      [exact, s!"Ok({c.fmt x}) {bytes.size - next.val}", encoding]

/-! ## `h`: a header -/

def modelHeader (input : List Std.U8) : String := text do
  let (r, rest) ← run (header.Header.decode (← mkSlice input))
  return s!"{showResult (fun h => s!"{h.list}, {h.payload_length.val}") r} {rest.length}"

/-- On an error `Header::decode` leaves the input as it was. -/
def specHeader (input : List Std.U8) : String :=
  match Spec.head (byteArray input) with
  | .ok (list, k, length) => s!"Ok({list}, {length}) {input.length - k}"
  | .error e => s!"Err({showErr e}) {input.length}"

/-! ## `l`: the header of a length -/

/-- `Header::encode_to`, if `write_list_header` and the functions that give its length agree. -/
def modelLength (list : Bool) (n : Std.Usize) : String := text do
  let h : header.Header := { list, payload_length := n }
  let (k, out) ← run (header.Header.encode_to h (← mkSlice (List.replicate 9 0xee#u8)))
  let bytes := out.val.take k.val
  let length (f : Std.Usize → Result Std.Usize) : Except String (List Std.U8) := do
    let k ← run (f n)
    if k.val = bytes.length then return bytes else throw s!"{k.val}"
  let vec : Except String (List Std.U8) := do
    if list then return (← run (encode.write_list_header n (alloc.vec.Vec.new Std.U8))).val
    else return bytes
  return agree bytes [("write_list_header", vec),
    ("list_header_len", length header.Header.list_header_len),
    ("string_header_len", length header.Header.string_header_len)]

def specLength (list : Bool) (n : Nat) : String :=
  match EthLib.Serialization.Rlp.lengthPrefix (if list then .list else .bytes) n with
  | .ok b => hex (fromBytes b)
  | .error _ => "Err"

/-! ## `r`: a lazy reference -/

def showRef (r : lazy.RlpRef) : String := s!"{r.list} {hex r.payload.val} {hex r.raw.val}"

/-- The indices to `get` in a list of `n` items: the first ones, the last one and the next. -/
def indices (n : Nat) : List Nat := (List.range (n + 1)).filter fun i => i < 8 ∨ n < i + 2

/-- `new`, `new_exact`, `as_bytes`, `item_count`, and `get` of the indices above, or of the first
three if the items cannot be counted. -/
def modelRef (input : List Std.U8) : String := text do
  let s ← mkSlice input
  match ← run (lazy.RlpRef.new s) with
  | .Err e => return s!"Err({showErr e})"
  | .Ok r =>
    let exact := showResult showRef (← run (lazy.RlpRef.new_exact s))
    let bytes := showResult (hex ·.val) (← run (lazy.RlpRef.as_bytes r))
    let count ← run (lazy.RlpRef.item_count r)
    let which := match count with | .Ok n => indices n.val | .Err _ => [0, 1, 2]
    let items ← which.mapM fun i => do
      return showResult showRef (← run (lazy.RlpRef.get r ⟨BitVec.ofNat _ i⟩))
    return "|".intercalate
      ([showRef r, exact, bytes, showResult (toString ·.val) count] ++ items)

/-- An item split from the front of some bytes: whether it is a list, its payload, its bytes and
the bytes after it. -/
def split (l : List Std.U8) :
    Except error.RlpError (Bool × List Std.U8 × List Std.U8 × List Std.U8) := do
  let (list, k, length) ← Spec.head (byteArray l)
  return (list, (l.drop k).take length, l.take (k + length), l.drop (k + length))

/-- The items of a payload, until the end or the first error. -/
partial def splitAll (l : List Std.U8) : List String × Option error.RlpError :=
  if l.isEmpty then ([], none)
  else match split l with
    | .error e => ([], some e)
    | .ok (list, payload, raw, rest) =>
      let (items, e) := splitAll rest
      (s!"{list} {hex payload} {hex raw}" :: items, e)

def specRef (input : List Std.U8) : String :=
  match split input with
  | .error e => s!"Err({showErr e})"
  | .ok (list, payload, raw, rest) =>
    let shown := s!"{list} {hex payload} {hex raw}"
    let exact := if rest.isEmpty then s!"Ok({shown})" else s!"Err(TrailingBytes({rest.length}))"
    if list then
      let (items, e) := splitAll payload
      let count := match e with | none => s!"Ok({items.length})" | some e => s!"Err({showErr e})"
      let which := if e.isNone then indices items.length else [0, 1, 2]
      let get (i : Nat) := match items[i]?, e with
        | some item, _ => s!"Ok({item})"
        | none, some e => s!"Err({showErr e})"
        | none, none => s!"Err(IndexOutOfBounds({i}, {items.length}))"
      "|".intercalate ([shown, exact, "Err(UnexpectedList)", count] ++ which.map get)
    else
      let no := "Err(UnexpectedString)"
      "|".intercalate [shown, exact, s!"Ok({hex payload})", no, no, no, no]

/-! ## `b`: a program for an `RlpBuf`

`[` begins a list, `]` ends one, `s<hex>` writes a byte string, `u<hex>` puts one byte and
`p<hex>` puts bytes that are already encoded. -/

def modelBuf (program : List String) : String := text do
  let step (b : buf.RlpBuf) (op : String) : Except String buf.RlpBuf := do
    let arg := (parseHex (String.ofList (op.toList.drop 1))).getD []
    match op.toList.head? with
    | some '[' => run (buf.RlpBuf.begin_list b)
    | some ']' => run (buf.RlpBuf.end_list b)
    | some 's' => run (encode.encode_bytes (← mkSlice arg) b)
    | some 'u' => run (buf.RlpBuf.put_u8 b (arg.headD 0#u8))
    | some 'p' => do run (buf.RlpBuf.put_bytes b (← mkSlice arg))
    | _ => throw "BAD_PROGRAM"
  let b ← program.foldlM step (← run buf.RlpBuf.new)
  return hex (← run (buf.RlpBuf.finish b)).val

/-- The items that the program writes, encoded one after another. The state is the items of each
open list, innermost first, and the items outside every list, all in reverse order. -/
def specBuf (program : List String) : String := text do
  let step (state : List (List Item)) (op : String) : Except String (List (List Item)) := do
    let arg := byteArray ((parseHex (String.ofList (op.toList.drop 1))).getD [])
    let add (items : List Item) : List (List Item) :=
      match state with
      | [] => []
      | now :: outer => (items.reverse ++ now) :: outer
    match op.toList.head?, state with
    | some '[', _ => return [] :: state
    | some ']', items :: outer :: rest => return (.list items.reverse :: outer) :: rest
    | some ']', _ => throw "PANIC"
    | some 's', _ => return add [.bytes arg]
    | some _, _ =>
      match EthLib.Serialization.Rlp.decodeItems arg 0 arg.size with
      | .ok items => return add items
      | .error _ => throw "NOT_ITEMS"
    | none, _ => throw "BAD_PROGRAM"
  match ← program.foldlM step [[]] with
  | [items] =>
    match EthLib.Serialization.Rlp.joinEncodings items.reverse with
    | .ok b => return hex (fromBytes b)
    | .error _ => throw "TOO_LONG"
  | _ => throw "PANIC"

/-! ## Requests -/

def specEncode {T : Type} (c : Codec T) (x : T) : String :=
  match @Codec.encode _ c x with
  | .ok b => hex (fromBytes b)
  | .error _ => "Err"

def parseU64 (s : String) : Option Std.U64 :=
  if s = "-" then none else (⟨BitVec.ofNat _ ·⟩) <$> s.toNat?

def parseHash (s : String) : Option (Std.Array Std.U8 32#usize) := do
  let l ← if s = "-" then none else parseHex s
  if h : l.length = (32#usize : Std.Usize).val then some (.from l h) else none

/-- What the model and EthLib answer to a request. -/
def answers (words : List String) : Option ((Unit → List String) × (Unit → List String)) := do
  match words with
  | ["t", ty, input] =>
    let input ← parseHex input
    match types.lookup ty with
    | some c => return (fun _ => modelTyped c input, fun _ => specTyped c input)
    | none => none
  | ["h", input] =>
    let input ← parseHex input
    return (fun _ => [modelHeader input], fun _ => [specHeader input])
  | ["l", list, n] =>
    let n ← n.toNat?
    let list := list = "1"
    return (fun _ => [modelLength list ⟨BitVec.ofNat _ n⟩], fun _ => [specLength list n])
  | ["r", input] =>
    let input ← parseHex input
    return (fun _ => [modelRef input], fun _ => [specRef input])
  | "b" :: program => return (fun _ => [modelBuf program], fun _ => [specBuf program])
  | ["o", n] =>
    let x := parseU64 n
    return (fun _ => [allWays (core.option.Option.Insts.LibrlpEncodeRlpEncode eU64) x],
      fun _ => [specEncode (Spec.option Spec.u64) x])
  | ["e", n, fee, root] =>
    let x : verif_example.OptionalTrailing :=
      { number := ← parseU64 n, base_fee := parseU64 fee, withdrawals_root := parseHash root }
    return (fun _ => [trailingEnc x], fun _ => [specEncode Spec.optionalTrailing x])
  | _ => none

def answer (words : List String) : List String :=
  let noModel := words.head? = some "s"
  match answers (if noModel then words.drop 1 else words) with
  | some (model, spec) => if noModel then spec () else model () ++ spec ()
  | none => ["BAD_REQUEST"]

public def main : IO Unit := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let line := String.ofList (line.toList.filter fun c => c ≠ '\n' ∧ c ≠ '\r')
    stdout.putStrLn ("\t".intercalate (answer (line.splitOn " ")))
    -- The Rust side waits for the answers before it writes more requests.
    stdout.flush
