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
}

TEMPLATE_LINE = re.compile(r"-- This is a template file: rename it to .* and fill the holes\.")
IMPORT = "public import Aeneas\n"


def normal(text):
    """The text with every run of spaces and line breaks as one space."""
    return " ".join(text.split())


def complete(src, models):
    """The file with a definition from `models` for each axiom."""
    if len(TEMPLATE_LINE.findall(src)) != 1 or src.count(IMPORT) != 1:
        sys.exit("the header of the template changed")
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
        text = complete(template.read_text(encoding="utf-8"), models)
        (code / f"{file}.lean").write_text(text, encoding="utf-8")
        template.unlink()
    print(f"complete_externals.py: {len(TYPES)} types and {len(FUNS)} functions defined")


if __name__ == "__main__":
    main()
