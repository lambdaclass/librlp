"""Gives a definition to every function and type that Aeneas leaves external.

Usage: python3 complete_externals.py CODE_DIR

Aeneas writes `FunsExternal_Template.lean` and `TypesExternal_Template.lean`, with one `axiom` for
each function and type of `core` and `alloc` that its Lean library does not model. This script
writes `FunsExternal.lean` and `TypesExternal.lean`, where each one is a definition instead: one
from `TYPES` and `FUNS` below, most of which are in `Librlp/StdModel.lean`. It then removes the
templates.

The script fails if the templates do not hold exactly these axioms, with exactly these signatures:
a new one, or one that changed, has to be modelled by hand. So the model has no axiom of its own.
"""
import pathlib
import re
import sys

AXIOM = re.compile(r"^axiom\s+(\S+)(.*?)\n(?=\n|\Z)", re.S | re.M)

M = "Librlp.StdModel"

# name: (signature, definition)
TYPES = {
    "alloc.string.FromUtf8Error": (": Type", f"{M}.FromUtf8Error"),
    # `Arc<T>` only shares a value that nobody changes.
    "alloc.rcs.arc.Arc": ("(T : Type _) : Type", "T"),
    "ruint.Uint": ("(BITS : Std.Usize) (LIMBS : Std.Usize) : Type", f"{M}.Uint BITS LIMBS"),
    # `Ipv4Addr` and `Ipv6Addr` hold their octets, `[u8; 4]` and `[u8; 16]`.
    "core.net.ip_addr.Ipv4Addr": (": Type", "Array Std.U8 4#usize"),
    "core.net.ip_addr.Ipv6Addr": (": Type", "Array Std.U8 16#usize"),
    "arrayvec.arrayvec.ArrayVec": ("(T : Type _) (CAP : Std.Usize) : Type", f"{M}.ArrayVec T CAP"),
    # `CapacityError<T>` only holds the element that did not fit.
    "arrayvec.errors.CapacityError": ("(T : Type _) : Type", "T"),
    # `Bytes` and `BytesMut` are their bytes: how they share or own them is not modelled.
    "bytes.bytes.Bytes": (": Type", "alloc.vec.Vec Std.U8"),
    "bytes.bytes_mut.BytesMut": (": Type", "alloc.vec.Vec Std.U8"),
    # A `SmallVec` is its items: whether they are inline or on the heap is not modelled.
    "smallvec.SmallVec": ("(A : Type _) (Clause0_Item : Type _) : Type",
                          "alloc.vec.Vec Clause0_Item"),
}

FMT = "core.fmt.Formatter → Result ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter)"
# Aeneas does not model the text that is formatted, only that formatting does not fail.
FMT_BODY = "fun _ f => ok (.Ok (), f)"

FUNS = {
    "Shared0T.Insts.CoreFmtDisplay.fmt": (
        f"{{T : Type _}} (DisplayInst : core.fmt.Display T) : T → {FMT}", "DisplayInst.fmt"),
    "core.hint.must_use": ("{T : Type _} : T → Result T", "fun x => ok x"),
    "core.str.Str.as_bytes": (": Str → Result (Slice Std.U8)", "fun s => ok s"),
    "alloc.borrow.Cow.Insts.CoreConvertAsRef.as_ref": (
        "{T : Type _} {Clause0_Owned : Type _} (ToOwnedInst : alloc.borrow.ToOwned T "
        "Clause0_Owned) : alloc.borrow.Cow T Clause0_Owned → Result T",
        "fun c => match c with\n"
        "    | .Borrowed b => ok b\n"
        "    | .Owned o => ToOwnedInst.coreborrowBorrowInst.borrow o"),
    # In Aeneas a `Box<T>` is a `T`.
    "Box.Insts.CoreConvertAsRef.as_ref": ("{T : Type _} (A : Type _) : T → Result T",
                                          "fun x => ok x"),
    # The text is not modelled: `core.fmt.Arguments` holds nothing. Only error messages use this.
    "alloc.fmt.format": (": core.fmt.Arguments → Result String", 'fun _ => ok ""'),
    "alloc.vec.Vec.Insts.CoreBorrowBorrowSlice.borrow": (
        "{T : Type _} (A : Type _) : alloc.vec.Vec T → Result (Slice T)",
        "fun v => ok (alloc.vec.Vec.deref v)"),
    "Slice.Insts.AllocBorrowToOwnedVec.to_owned": (
        "{T : Type _} (corecloneCloneInst : core.clone.Clone T) : "
        "Slice T → Result (alloc.vec.Vec T)",
        "alloc.slice.Slice.to_vec corecloneCloneInst"),
    "alloc.string.String.Insts.CoreBorrowBorrowStr.borrow": (
        ": String → Result Str", f"{M}.string_as_bytes"),
    "Str.Insts.AllocBorrowToOwnedString.to_owned": (
        ": Str → Result String", f"{M}.string_of_str"),
    "alloc.string.String.Insts.CoreCmpPartialEqString.eq": (
        ": String → String → Result Bool", "fun a b => ok (a = b)"),
    "alloc.string.String.from_utf8": (
        ": alloc.vec.Vec Std.U8 → Result (core.result.Result String "
        "alloc.string.FromUtf8Error)", f"{M}.from_utf8"),
    "alloc.string.String.as_str": (": String → Result Str", f"{M}.string_as_bytes"),
    "alloc.string.String.as_bytes": (
        ": String → Result (Slice Std.U8)", f"{M}.string_as_bytes"),
    "alloc.string.String.into_boxed_str": (": String → Result Str", f"{M}.string_as_bytes"),
    "alloc.string.String.Insts.CoreCloneClone.clone": (
        ": String → Result String", "fun s => ok s"),
    "alloc.string.String.Insts.CoreFmtDisplay.fmt": (f": String → {FMT}", FMT_BODY),
    "alloc.string.String.Insts.CoreConvertFromShared0Str.from": (
        ": Str → Result String", f"{M}.string_of_str"),
    "alloc.rcs.arc.Arc.Insts.CoreConvertAsRef.as_ref": (
        "{T : Type _} (A : Type _) : alloc.rcs.arc.Arc T → Result T", "fun x => ok x"),
    # `reserve` only changes the capacity, which Aeneas does not model: there `with_capacity` is
    # `new`. That it does not fail is the assumption of the whole model, that allocating never
    # does.
    "alloc.vec.Vec.reserve": (
        "{T : Type _} (A : Type _) : "
        "alloc.vec.Vec T → Std.Usize → Result (alloc.vec.Vec T)", "fun v _ => ok v"),
    "alloc.vec.Vec.into_boxed_slice": (
        "{T : Type _} (A : Type _) : alloc.vec.Vec T → Result (Slice T)",
        "fun v => ok (alloc.vec.Vec.deref v)"),
    # The four items of `ruint` that librlp calls.
    "ruint.Uint.ZERO": (
        "(BITS : Std.Usize) (LIMBS : Std.Usize) : Result (ruint.Uint BITS LIMBS)",
        f"{M}.uint_zero BITS LIMBS"),
    "ruint.Uint.as_limbs": (
        "{BITS : Std.Usize} {LIMBS : Std.Usize} : "
        "ruint.Uint BITS LIMBS → Result (Array Std.U64 LIMBS)", f"{M}.uint_as_limbs"),
    "ruint.bits.Uint.byte_len": (
        "{BITS : Std.Usize} {LIMBS : Std.Usize} : ruint.Uint BITS LIMBS → Result Std.Usize",
        f"{M}.uint_byte_len"),
    "ruint.bytes.Uint.try_from_be_slice": (
        "(BITS : Std.Usize) (LIMBS : Std.Usize) : "
        "Slice Std.U8 → Result (Option (ruint.Uint BITS LIMBS))",
        f"{M}.uint_try_from_be_slice BITS LIMBS"),
    # `alloy-primitives`: `FixedBytes<N>` wraps `[u8; N]`, and `Address` and `Bloom` wrap a
    # `FixedBytes`. Charon translates the three types as the array, so these only pass it on.
    "alloy_primitives.bits.address.Address.Insts.CoreOpsDerefDerefFixedBytes20.deref": (
        ": alloy_primitives.bits.address.Address → "
        "Result (alloy_primitives.bits.fixed.FixedBytes 20#usize)", "fun a => ok a"),
    "alloy_primitives.bits.address.Address.new": (
        ": Array Std.U8 20#usize → Result alloy_primitives.bits.address.Address", "fun a => ok a"),
    "alloy_primitives.bits.bloom.Bloom.Insts.CoreOpsDerefDerefFixedBytes256.deref": (
        ": alloy_primitives.bits.bloom.Bloom → "
        "Result (alloy_primitives.bits.fixed.FixedBytes 256#usize)", "fun a => ok a"),
    "alloy_primitives.bits.bloom.Bloom.new": (
        ": Array Std.U8 256#usize → Result alloy_primitives.bits.bloom.Bloom", "fun a => ok a"),
    "alloy_primitives.bits.fixed.FixedBytes.new": (
        "{N : Std.Usize} : Array Std.U8 N → Result (alloy_primitives.bits.fixed.FixedBytes N)",
        "fun a => ok a"),
    "alloy_primitives.bits.fixed.FixedBytes.as_slice": (
        "{N : Std.Usize} : alloy_primitives.bits.fixed.FixedBytes N → Result (Slice Std.U8)",
        "fun a => ok (Array.to_slice a)"),
    "alloc.vec.Vec.clear": (
        "{T : Type _} (A : Type _) : alloc.vec.Vec T → Result (alloc.vec.Vec T)",
        "fun _ => ok (alloc.vec.Vec.new T)"),
    # `position` calls the predicate on each item in order, in `Librlp/StdModel.lean`.
    "core.iter.traits.iterator.Iterator.position.default": (
        "{Self : Type _} {P : Type _} {Clause0_Item : Type _} (IteratorInst : "
        "core.iter.traits.iterator.Iterator Self Clause0_Item) "
        "(opsfunctionFnMutPTupleClause0_ItemBoolInst : core.ops.function.FnMut P Clause0_Item "
        "Bool) : Self → P → Result ((Option Std.Usize) × Self)",
        f"{M}.iterator_position IteratorInst opsfunctionFnMutPTupleClause0_ItemBoolInst"),
    "core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.position": (
        "{T : Type _} {P : Type _} (opsfunctionFnMutPTupleSharedATBoolInst : "
        "core.ops.function.FnMut P T Bool) : core.slice.iter.Iter T → P → "
        "Result ((Option Std.Usize) × (core.slice.iter.Iter T))",
        f"{M}.slice_iter_position opsfunctionFnMutPTupleSharedATBoolInst"),
    "alloc.vec.Vec.as_slice": (
        "{T : Type _} (A : Type _) : alloc.vec.Vec T → Result (Slice T)",
        "fun v => ok (alloc.vec.Vec.deref v)"),
    # `std::net`: the octets are the value.
    "core.net.ip_addr.Ipv4Addr.octets": (
        ": core.net.ip_addr.Ipv4Addr → Result (Array Std.U8 4#usize)", "fun a => ok a"),
    "core.net.ip_addr.Ipv4Addr.Insts.CoreConvertFromArrayU84.from": (
        ": Array Std.U8 4#usize → Result core.net.ip_addr.Ipv4Addr", "fun a => ok a"),
    "core.net.ip_addr.Ipv6Addr.octets": (
        ": core.net.ip_addr.Ipv6Addr → Result (Array Std.U8 16#usize)", "fun a => ok a"),
    "core.net.ip_addr.Ipv6Addr.Insts.CoreConvertFromArrayU816.from": (
        ": Array Std.U8 16#usize → Result core.net.ip_addr.Ipv6Addr", "fun a => ok a"),
    # `arrayvec` (0.7.9), in `Librlp/StdModel.lean`.
    "arrayvec.arrayvec.ArrayVec.new": (
        "(T : Type _) (CAP : Std.Usize) : Result (arrayvec.arrayvec.ArrayVec T CAP)",
        f"{M}.arrayvec_new T CAP"),
    "arrayvec.arrayvec.ArrayVec.try_extend_from_slice": (
        "{T : Type _} {CAP : Std.Usize} (coremarkerCopyInst : core.marker.Copy T) : "
        "arrayvec.arrayvec.ArrayVec T CAP → Slice T → Result ((core.result.Result Unit "
        "(arrayvec.errors.CapacityError Unit)) × (arrayvec.arrayvec.ArrayVec T CAP))",
        f"{M}.arrayvec_try_extend_from_slice"),
    "arrayvec.arrayvec.ArrayVec.as_slice": (
        "{T : Type _} {CAP : Std.Usize} : arrayvec.arrayvec.ArrayVec T CAP → Result (Slice T)",
        f"fun v => ok ({M}.ArrayVec.items v)"),
    # `bytes`: `as_ref` gives the bytes, and `From` copies or takes them.
    "bytes.bytes.Bytes.Insts.CoreConvertAsRefSliceU8.as_ref": (
        ": bytes.bytes.Bytes → Result (Slice Std.U8)", "fun b => ok (alloc.vec.Vec.deref b)"),
    "bytes.bytes.Bytes.Insts.CoreConvertFromVecU8.from": (
        ": alloc.vec.Vec Std.U8 → Result bytes.bytes.Bytes", "fun v => ok v"),
    "bytes.bytes_mut.BytesMut.Insts.CoreConvertAsRefSliceU8.as_ref": (
        ": bytes.bytes_mut.BytesMut → Result (Slice Std.U8)",
        "fun b => ok (alloc.vec.Vec.deref b)"),
    "bytes.bytes_mut.BytesMut.Insts.CoreConvertFromSharedASliceU8.from": (
        ": Slice Std.U8 → Result bytes.bytes_mut.BytesMut", "fun s => ok ⟨s⟩"),
    # `U256` of `primitive-types` (0.13.1), in `Librlp/StdModel.lean`.
    "primitive_types.U256.to_big_endian": (
        ": primitive_types.U256 → Result (Array Std.U8 32#usize)", f"{M}.u256_to_big_endian"),
    "primitive_types.U256.zero": (
        ": Result primitive_types.U256", f"ok ({M}.limbsOf 4#usize 0)"),
    "primitive_types.U256.from_big_endian": (
        ": Slice Std.U8 → Result primitive_types.U256", f"{M}.u256_from_big_endian"),
    # `smallvec`: `as_slice` gives the items, and `from_slice` copies them.
    "smallvec.SmallVec.as_slice": (
        "{A : Type _} {Clause0_Item : Type _} (ArrayInst : smallvec.Array A Clause0_Item) : "
        "smallvec.SmallVec A Clause0_Item → Result (Slice Clause0_Item)",
        "fun v => ok (alloc.vec.Vec.deref v)"),
    "smallvec.SmallVec.from_slice": (
        "{A : Type _} {Clause0_Item : Type _} (ArrayInst : smallvec.Array A Clause0_Item) "
        "(coremarkerCopyInst : core.marker.Copy Clause0_Item) : "
        "Slice Clause0_Item → Result (smallvec.SmallVec A Clause0_Item)", "fun s => ok ⟨s⟩"),
}

# `ethereum-types` (0.15.1): `fixed-hash` (0.8.0) builds each hash type around `[u8; N]`, and Charon
# translates it as that array, so `from` and `as_bytes` only pass it on.
HASHES = {
    "ethbloom.Bloom": 256,
    "ethereum_types.hash.H32": 4,
    "ethereum_types.hash.H64": 8,
    "ethereum_types.hash.H264": 33,
    "ethereum_types.hash.H520": 65,
    "primitive_types.H128": 16,
    "primitive_types.H160": 20,
    "primitive_types.H256": 32,
    "primitive_types.H512": 64,
}
for _name, _size in HASHES.items():
    FUNS[f"{_name}.Insts.CoreConvertFromArrayU8{_size}.from"] = (
        f": Array Std.U8 {_size}#usize → Result {_name}", "fun a => ok a")
    FUNS[f"{_name}.as_bytes"] = (
        f": {_name} → Result (Slice Std.U8)", "fun a => ok (Array.to_slice a)")

TEMPLATE_LINE = re.compile(r"-- This is a template file: rename it to .* and fill the holes\.")
IMPORT = "public import Aeneas\n"


def normal(text):
    """The text with every run of spaces and line breaks as one space."""
    return " ".join(text.split())


def complete(src, models, alias=False):
    """The file with a definition from `models` for each axiom. With `alias`, each one is reducible,
    as Aeneas makes the type aliases that it translates."""
    if len(TEMPLATE_LINE.findall(src)) != 1 or src.count(IMPORT) != 1:
        sys.exit("the header of the template changed")
    if alias:
        src = src.replace("@[rust_type ", "@[reducible, rust_type ")
    src = TEMPLATE_LINE.sub("-- Completed by scripts/complete_externals.py.", src)
    src = src.replace(IMPORT, IMPORT + "public import Librlp.StdModel\n")
    seen = []

    def define(match):
        name, signature = match[1], match[2]
        if name not in models:
            sys.exit(f"no model for the external {name}")
        expected, body = models[name]
        if normal(signature) != normal(expected):
            sys.exit(f"the signature of {name} changed: {normal(signature)}")
        seen.append(name)
        return f"def {name}{signature.rstrip()} :=\n  {body}\n"

    src = AXIOM.sub(define, src)
    if missing := sorted(set(models) - set(seen)):
        sys.exit(f"the template no longer has: {', '.join(missing)}")
    if len(seen) != len(set(seen)) or re.search(r"\baxiom\b", src):
        sys.exit("the template has an axiom that this script did not define")
    return src


def main():
    code = pathlib.Path(sys.argv[1])
    for file, models in (("TypesExternal", TYPES), ("FunsExternal", FUNS)):
        template = code / f"{file}_Template.lean"
        text = complete(template.read_text(encoding="utf-8"), models, file == "TypesExternal")
        (code / f"{file}.lean").write_text(text, encoding="utf-8")
        template.unlink()
    print(f"complete_externals.py: {len(TYPES)} types and {len(FUNS)} functions defined")


if __name__ == "__main__":
    main()
