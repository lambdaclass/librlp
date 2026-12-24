"""Checks which theorems are proved, and from which axioms.

    lake env lean Axioms.lean 2>&1 | python3 -I check_axioms.py Axioms.lean

fails unless Lean reported exactly the theorems that Axioms.lean lists, in that order and once each,
all of them from Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`) only: no
`sorryAx`, no `native_decide` and no axiom of the model.

    python3 -I check_axioms.py --inventory Librlp/Proofs Axioms.lean

fails unless Axioms.lean lists exactly the theorems that the files of `Librlp/Proofs` and of its
subfolders declare, so that none is left out, and unless those files are free of what `FORBIDDEN`
describes. `make proofs` also replays the compiled theorems with `leanchecker`, so a theorem that
skipped the kernel does not pass.

    python3 -I check_axioms.py --check-source Librlp/Spec.lean Librlp/StdModel.lean

fails unless these files, which hold definitions that the theorems use, are free of it too.

    python3 -I check_axioms.py --list Librlp/Proofs > Axioms.lean

writes that list. A theorem that disappears from it, or a new one, is then a change to review.

Axioms.lean may hold only blank lines, `import Librlp`, comments of one line (`/-! … -/`) and
`#print axioms` with one full name. Nothing in it can open a namespace, so a name stands for one
declaration.
"""
import collections
import pathlib
import re
import sys

STANDARD = {"propext", "Classical.choice", "Quot.sound"}
NAMESPACE = "Librlp.Proofs"

# A name may contain `'`, and the list may wrap over several lines.
REPORT = re.compile(
    r"^'(.+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]+)\])$", re.M)

NAME = r"([^\W\d][\w.']*)"
DIRECTIVE = re.compile("#print axioms " + NAME)
ALLOWED = re.compile(r"import Librlp|/-!(?:(?!-/).)*-/|")

# Each of these could hide a theorem from the inventory, or prove one without Lean's kernel: another
# way to state or to assume something, another namespace for one command, code that runs while Lean
# compiles, new syntax for a command, options other than these, and a number with a word stuck to
# it, which Lean reads as two tokens, as in `1theorem` and `1.e5sorry`. Only ASCII letters count:
# `²` is one for Python, but not for Lean.
FORBIDDEN = re.compile(
    r"\b(?:axiom|sorry\w*|admit|native_decide|private|lemma|unsafe|extern|implemented_by|opaque"
    r"|with_weak_namespace|example|macro_rules|syntax|command|elab\w*|by_elab|run_\w+"
    r"|(?:builtin_)?initialize|addDecl\w*|addAndCompile|ofReduceBool|ofReduceNat|trustCompiler)\b"
    r"|#(?!(?:usize|u8|u16|u32|u64|u128)\b|v\[)[a-z]\w*"
    r"|\bset_option\s+(?!(?:maxRecDepth|maxHeartbeats|warn\.classDefReducibility)\s|linter\.)\S+"
    r"|\b(?!(?:0x[\da-fA-F]+|\d+)\b)\d\w*|\b\d+\.[eE]\d+[A-Za-z_]\w*", re.A)
DECLARATION = re.compile(r"^(?:@\[[^\]]*\]\s*)*theorem\s+" + NAME + r"(?=[\s({\[:])", re.M)

# What is before the namespace of a file, inside it and after it.
FILE = re.compile(rf"(.*?)^namespace {re.escape(NAMESPACE)} *$(.*)"
                  rf"^end {re.escape(NAMESPACE)} *$(.*)", re.M | re.S)
# The first part is for what opens or closes a scope without a name. Lean looks for the name on the
# next lines too, so one of these words must follow, which cannot be a name, or nothing.
SCOPE = re.compile(
    r"^(section|mutual|end)\s+(?=(?:section|mutual|end|theorem|def|variable|unseal)\s|@\[|\Z)"
    r"|(?<!«)\b(?:namespace|end)\b(?!»)", re.M | re.A)


def directives(text):
    """The names that Axioms.lean lists, each with its line."""
    found = []
    for number, line in enumerate(text.split("\n"), 1):
        if match := DIRECTIVE.fullmatch(line):
            found.append((number, match[1]))
        elif not ALLOWED.fullmatch(line):
            sys.exit(f"line {number}: not allowed: {line}")
    return found


def check_reports(expected, output):
    """What is wrong with the output of Lean for these directives."""
    reports = REPORT.findall(output)
    names = [name for name, _ in reports]
    problems = [f"unexpected output: {line}"
                for line in REPORT.sub("", output).splitlines() if line.strip()]
    for name, axioms in reports:
        used = {axiom.strip() for axiom in axioms.split(",")} if axioms else set()
        if used - STANDARD:
            problems.append(f"non-standard axioms: {name}: {', '.join(sorted(used - STANDARD))}")
    if not expected:
        problems.append("no #print axioms directives found")
    if len(names) != len(expected):
        problems.append(f"expected {len(expected)} axiom reports, got {len(names)}")
    problems += compare([name for _, name in expected], names, "listed", "reported")
    for (number, name), got in zip(expected, names):
        if name != got:
            problems.append(f"first mismatch: line {number} lists {name}, got {got}")
            break
    return len(names), problems


def compare(expected, actual, where, what):
    """The names on one side only, and those that appear twice on either."""
    problems = [f"{where} but not {what}: {name}" for name in expected if name not in set(actual)]
    problems += [f"{what} but not {where}: {name}" for name in actual if name not in set(expected)]
    for names, side in ((expected, where), (actual, what)):
        problems += [f"{side} {count} times: {name}"
                     for name, count in collections.Counter(names).items() if count > 1]
    return problems


def strip_comments(text, path):
    """The text without its comments. Rejects a comment inside a comment, which Lean nests, and a
    string or an escaped name that could be read as the start or the end of a comment."""
    kept, position = [], 0
    for match in re.finditer(r'--[^\n]*|/-.*?-/|/-|«[^»\n]*»?|»|.?"[^"]*"?', text, re.S):
        if match[0][0] in "«»":
            # `«end»` is fine, but `«/-»` is a name too, and not a comment.
            if not re.fullmatch(r"«[A-Za-z_]\w*»", match[0], re.A):
                sys.exit(f"{path}: `{match[0]}` is not an escaped word")
            continue
        if '"' in match[0] and not match[0].startswith(("--", "/-")):
            # Only plain strings: no escapes, and none of `r"…"`, `r#"…"#`, `s!"…"` and `'"'`.
            if not re.fullmatch(r'[\s(\[]?"(?:(?!--|/-|-/)[^"\\\n])*"', match[0]):
                sys.exit(f"{path}: a string that this script does not read")
            continue
        if match.start() and not text[match.start() - 1].isspace():
            # In `x <--1` and `{x //-1 < x}` Lean reads a minus sign.
            sys.exit(f"{path}: a comment that does not follow a space")
        if match[0] == "/-":
            sys.exit(f"{path}: unterminated comment")
        if match[0] == "/--/":
            # For Lean `/--` starts a comment that this `/` does not end.
            sys.exit(f"{path}: `/--/` is not a whole comment")
        if match[0].startswith("/-") and "/-" in match[0][2:]:
            # Also in `/- /-/`, where the two share the `-`.
            sys.exit(f"{path}: nested comment")
        kept.append(text[position:match.start()])
        # The line breaks stay, so that the next line still starts one.
        kept.append("\n" * match[0].count("\n") or " ")
        position = match.end()
    return "".join(kept) + text[position:]


def source(path, name):
    """The text of a Lean file without its comments, if nothing in it is forbidden."""
    text = strip_comments(read(path), name)
    if match := FORBIDDEN.search(text):
        sys.exit(f"{name}: `{match[0]}` is not allowed")
    return text


def inside(text):
    """What the namespace of a file holds, or None if the file may open or close another one."""
    match = FILE.fullmatch(text)
    if not match or SCOPE.search(match[1]) or SCOPE.search(match[3]):
        return None
    depth = 0
    for word in SCOPE.findall(match[2]):
        depth += -1 if word == "end" else 1
        if not word or depth < 0:
            return None
    return match[2] if depth == 0 else None


def declared(folder):
    """The theorems of each file of a folder and its subfolders: path -> full names, in order."""
    found = {}
    for path in sorted(pathlib.Path(folder).rglob("*.lean")):
        name = path.relative_to(folder).as_posix()
        text = source(path, name)
        body = inside(text)
        if body is None:
            sys.exit(f"{name}: must hold one `namespace {NAMESPACE}`, and no other")
        # One outside the namespace is not read either: it has another name.
        theorems = DECLARATION.findall(body)
        if len(theorems) != text.count("theorem"):
            sys.exit(f"{name}: a theorem that this script does not read")
        found[name] = [f"{NAMESPACE}.{theorem}" for theorem in theorems]
    if not any(found.values()):
        sys.exit(f"no theorems in {folder}")
    return found


def read(path):
    # For Lean a lone `\r` does not end a line, so Python must not turn it into `\n`.
    with open(path, encoding="utf-8", newline="") as file:
        return file.read()


def finish(count, problems, passed):
    for problem in problems:
        print(problem)
    print(f"{count} theorems, {'CHECK FAILED' if problems else passed}")
    sys.exit(1 if problems else 0)


def main(arguments):
    match arguments:
        case ["--list", folder]:
            print("import Librlp\n\n/-! Every theorem of `Librlp/Proofs`, and the axioms that it "
                  "uses. Written by `check_axioms.py --list`. -/")
            for name, theorems in declared(folder).items():
                print(f"\n/-! ## `{name}` -/")
                for theorem in theorems:
                    print(f"#print axioms {theorem}")
        case ["--inventory", folder, axioms]:
            names = [name for theorems in declared(folder).values() for name in theorems]
            listed = [name for _, name in directives(read(axioms))]
            finish(len(names), compare(names, listed, "declared", "listed"), "all listed")
        case ["--check-source", _, *_]:
            for path in arguments[1:]:
                source(path, path)
            print(f"{len(arguments) - 1} files, nothing forbidden")
        case [axioms]:
            finish(*check_reports(directives(read(axioms)), sys.stdin.read()),
                   "only standard axioms")
        case _:
            sys.exit(__doc__)


if __name__ == "__main__":
    main(sys.argv[1:])
