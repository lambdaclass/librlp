"""Rewrites the three things in the generated Funs.lean that Lean does not accept.

Usage: python3 patch_funs.py Funs.lean   (rewrites the file in place)

**Names.** librlp has a module `buf`, and most encoders have a parameter `buf`. Inside those, Lean
reads `buf.RlpBuf.begin_list` as a field of the parameter. The script writes the full name,
`librlp.buf.RlpBuf.begin_list`, everywhere but where it is defined. A name that meant the
parameter would not type-check afterwards.

**Self-reference.** `encode_to_vec` of a tuple or of a derived struct calls
`encode_short_list(self, ..)`, which calls back `encode_to_slice` of the same implementation. In
Lean, the implementation `X` is a structure defined after its methods, so `X.encode_to_vec`
cannot name it. The script adds `X.pre`: `encode_to_slice` is the one of `X`, and every other field
fails. It passes `X.pre` to `encode_short_list` instead of `X`. Both go just before `X`, after every
method of `X`, since Aeneas can write `encode_to_slice` after `encode_to_vec`.

**Why the meaning is the same.** `encode_short_list` only reads `encode_to_slice` of the
implementation it gets. The theorems `*.encode_short_list_pre` in `Librlp/Proofs/Model.lean` prove,
for each `X`, that `encode_short_list` gives the same with `X.pre` as with `X` itself, as Aeneas
wrote it.

**Closure type.** `RlpBuf::list` takes a closure `FnOnce(&mut RlpBuf)`. Aeneas returns the
buffer that such a closure changes as a second component, and the body of `list` reads that pair,
but the signature gives the closure the output `Unit`. The script writes `Unit × RlpBuf`, the type
that the body uses.

The script fails if the set of implementations it rewrites is not exactly `EXPECTED`: a new one
needs its theorem.
"""
import re
import sys

TRAIT = "Insts.LibrlpEncodeRlpEncode"
EXPECTED = {f"{t}.{TRAIT}" for t in
            ["Pair", "TupleABC", "TupleABCD", "TupleABCDE", "verif_example.SimpleStruct",
             "verif_example.TxLike", "verif_example.OptionalTrailing"]}

# Every field of the trait, with the number of arguments it takes.
ARITY = {"ENCODED_LEN": 0, "encode": 2, "encoded_length": 1, "encode_to_vec": 2,
         "encode_to_slice": 2, "to_rlp": 1, "encode_into": 2}

BUF_NAME = re.compile(r"(?<![\w.«])buf\.(?=(?:RlpBuf|List|add_header_lens)\b)")
DEFINES = re.compile(r"(?:impl_)?def $|(?:impl_)?def\n  $")

IMPL = re.compile(r"@\[reducible\]\nimpl_def (?P<name>\S+)(?P<head>(?:(?!:=).)*?)"
                  r" := \{\n(?P<body>.*?)\n\}\n", re.S)


def full_names(src):
    """The file with `buf.` as `librlp.buf.`, but in the names being defined and in comments."""
    out, last = [], 0
    for match in BUF_NAME.finditer(src):
        start = match.start()
        out.append(src[last:start])
        out.append("buf." if DEFINES.search(src, max(0, start - 20), start) else "librlp.buf.")
        last = match.end()
    return "".join(out) + src[last:]


def fields(body):
    """The fields of an implementation: name -> value."""
    found = {}
    for line in body.split("\n"):
        if match := re.match(r"  (\w+) :=(.*)$", line):
            name = match[1]
            found[name] = match[2]
        else:
            assert line.startswith("    ") and found, f"unexpected line in an impl_def: {line!r}"
            found[name] += "\n" + line
    return found


def break_self_references(src):
    rewritten = set()
    impls = {m["name"]: m for m in IMPL.finditer(src)}
    for name, impl in impls.items():
        method = src.find(f"\ndef {name}.encode_to_vec\n")
        end = src.find("\n\n", method)
        call = re.compile(rf"encode\.encode_short_list\s+(\(?){re.escape(name)}(?![\w.])")
        if method < 0 or not call.search(src, method, end):
            continue
        values = fields(impl["body"])
        assert set(values) == set(ARITY), f"{name}: the fields of the trait changed"
        pre = [f"  {field} :=" + (values[field] if field == "encode_to_slice" else
                                  (" fun" + " _" * n + " =>" if n else "") + " fail .panic")
               for field, n in ARITY.items()]
        text = ("/-- The implementation below with only `encode_to_slice`, which is all that\n"
                "`encode_short_list` reads (see `scripts/patch_funs.py`). -/\n"
                f"@[reducible]\ndef {name}.pre{impl['head']} := {{\n" + "\n".join(pre) + "\n}\n\n")
        body, count = call.subn(rf"encode.encode_short_list \1{name}.pre", src[method:end])
        assert count == 1, f"{name}: encode_to_vec refers to itself {count} times"
        assert not re.search(rf"{re.escape(name)}(?![\w.])", body), f"{name}: another reference"
        doc = src.rindex("\n/--", 0, method) + 1
        moved = src[doc:method] + body + "\n\n"
        src = src[:doc] + src[end + 2:]
        # Only `X` itself calls this method, so it can move to just before `X`.
        uses = re.findall(rf"{re.escape(name)}\.encode_to_vec(?![\w.])", src)
        assert len(uses) == 1, f"{name}: encode_to_vec is called {len(uses)} times"
        at = src.index(f"@[reducible]\nimpl_def {name}")
        at = src.rindex("\n/--", 0, at) + 1
        src = src[:at] + text + moved + src[at:]
        rewritten.add(name)
    assert rewritten == EXPECTED, (
        f"rewritten but not expected: {sorted(rewritten - EXPECTED)}; "
        f"expected but not rewritten: {sorted(EXPECTED - rewritten)}")
    return src


CLOSURE = "core.ops.function.FnOnce T0 librlp.buf.RlpBuf Unit)"


def closure_output(src):
    """The file with the closure of `RlpBuf::list` returning the buffer it changes."""
    assert src.count(CLOSURE) == 1, f"{CLOSURE!r} occurs {src.count(CLOSURE)} times"
    return src.replace(CLOSURE, CLOSURE[:-5] + "(Unit × librlp.buf.RlpBuf))")


def main():
    path = sys.argv[1]
    with open(path, encoding="utf-8") as file:
        src = file.read()
    src = closure_output(break_self_references(full_names(src)))
    with open(path, "w", encoding="utf-8") as file:
        file.write(src)
    print(f"patch_funs.py: {len(EXPECTED)} implementations rewritten")


if __name__ == "__main__":
    main()
