"""Tests of check_axioms.py: what it accepts and what it rejects.

Usage: make test-scripts   (in verification/)

They need no Lean: the outputs below are the text that Lean 4.35 prints. Each test runs the script as
the Makefile does.
"""
import pathlib
import subprocess
import sys
import tempfile
import unittest

SCRIPT = pathlib.Path(__file__).resolve().parent / "check_axioms.py"


def report(name, *axioms):
    """What Lean prints for `#print axioms name`."""
    if not axioms:
        return f"'{name}' does not depend on any axioms\n"
    return f"'{name}' depends on axioms: [{', '.join(axioms)}]\n"


def proofs(body):
    """A file of `Librlp/Proofs`."""
    return f"module\nnamespace Librlp.Proofs\n{body}\nend Librlp.Proofs\n"


class Script(unittest.TestCase):
    def run_script(self, *arguments, files=None, output=""):
        """Runs the script in a folder with these files."""
        with tempfile.TemporaryDirectory() as folder:
            for name, text in (files or {}).items():
                path = pathlib.Path(folder, name)
                path.parent.mkdir(exist_ok=True)
                path.write_text(text, encoding="utf-8", newline="")
            return subprocess.run([sys.executable, "-I", "-B", SCRIPT, *arguments], cwd=folder,
                                  input=output, capture_output=True, text=True, encoding="utf-8")

    def check(self, result, messages):
        """The script must fail with these lines: a crash would also exit with 1."""
        self.assertEqual(result.returncode, 1, result.stdout)
        self.assertNotIn("Traceback", result.stderr)
        self.assertNotIn("only standard axioms", result.stdout)
        self.assertNotIn("all listed", result.stdout)
        lines = (result.stdout + result.stderr).splitlines()
        for message in messages:
            self.assertIn(message, lines)


class Reports(Script):
    def reports(self, source, output):
        return self.run_script("Axioms.lean", files={"Axioms.lean": source}, output=output)

    def accepts(self, source, output, theorems):
        result = self.reports(source, output)
        self.assertEqual(result.stdout, f"{theorems} theorems, only standard axioms\n")
        self.assertEqual((result.returncode, result.stderr), (0, ""))

    def rejects(self, source, output, *messages):
        self.check(self.reports(source, output), messages)

    def test_theorems(self):
        self.accepts("#print axioms A\n", report("A"), 1)
        source = "import Librlp\n\n/-! ## `B` -/\n#print axioms A.x\n#print axioms A.y'\n"
        self.accepts(source, report("A.x", "propext", "Classical.choice", "Quot.sound")
                     + report("A.y'", "propext"), 2)

    def test_wrapped_list(self):
        wrapped = "'A' depends on axioms: [propext,\n Classical.choice,\n Quot.sound"
        self.accepts("#print axioms A\n#print axioms B\n", wrapped + "]\n" + report("B"), 2)
        self.rejects("#print axioms A\n", wrapped + ",\n M.other]\n",
                     "non-standard axioms: A: M.other")

    def test_non_standard_axiom(self):
        for axiom in ("sorryAx", "Lean.ofReduceBool", "Lean.trustCompiler",
                      "A._native.native_decide.ax_1_1", "librlp.custom"):
            with self.subTest(axiom):
                self.rejects("#print axioms A\n#print axioms B\n",
                             report("A", "propext", axiom, "Quot.sound") + report("B"),
                             f"non-standard axioms: A: {axiom}", "2 theorems, CHECK FAILED")

    def test_unexpected_output(self):
        for line in ("Axioms.lean:2:14: error: Unknown constant `B`",
                     "Axioms.lean:3:8: warning: declaration uses `sorry`",
                     "'A' depends on axioms: []",
                     "'A' depends on axioms: [propext",
                     "'A' depends on something else"):
            with self.subTest(line):
                self.rejects("#print axioms A\n", report("A") + line + "\n",
                             f"unexpected output: {line}")

    def test_nothing_listed(self):
        self.rejects("", "", "no #print axioms directives found", "0 theorems, CHECK FAILED")
        self.rejects("import Librlp\n", report("A"), "no #print axioms directives found",
                     "reported but not listed: A")

    def test_missing(self):
        self.rejects("#print axioms A\n", "", "expected 1 axiom reports, got 0",
                     "listed but not reported: A")
        self.rejects("#print axioms A\n#print axioms B\n#print axioms C\n",
                     report("A") + report("C"), "expected 3 axiom reports, got 2",
                     "listed but not reported: B")

    def test_extra(self):
        self.rejects("#print axioms A\n", report("A") + report("B"),
                     "expected 1 axiom reports, got 2", "reported but not listed: B")

    def test_substituted(self):
        self.rejects("#print axioms N.spec\n", report("M.spec"), "listed but not reported: N.spec",
                     "reported but not listed: M.spec",
                     "first mismatch: line 1 lists N.spec, got M.spec")

    def test_duplicated(self):
        self.rejects("#print axioms A\n#print axioms B\n", report("A") + report("A"),
                     "listed but not reported: B", "reported 2 times: A")
        self.rejects("#print axioms A\n#print axioms A\n", report("A") + report("A"),
                     "listed 2 times: A", "reported 2 times: A")

    def test_order(self):
        self.rejects("#print axioms A\n#print axioms B\n", report("B") + report("A"),
                     "first mismatch: line 1 lists A, got B")

    def test_other_commands(self):
        # Anything that changes what a name means, or what Lean prints.
        for line in ("open N", "open N in", "namespace N", "end", "section", "import Other",
                     "import Librlp.Spec", "#eval 1", "axiom a : False", "theorem A : True := trivial",
                     "#print axioms", "#print axioms A B", "#print A", " #print axioms A",
                     "#print axioms A -- B", "-- a", "/- a -/", "/-! a", "a -/",
                     "/-! a -/ namespace N -/", "/-! a -/ open N", "#print axioms A\r"):
            with self.subTest(line):
                self.rejects(f"#print axioms A\n{line}\n", report("A"),
                             f"line 2: not allowed: {line}".rstrip("\r"))


class Inventory(Script):
    def inventory(self, files, listed):
        files = {f"Proofs/{name}": text for name, text in files.items()}
        files["Axioms.lean"] = "".join(f"#print axioms Librlp.Proofs.{name}\n" for name in listed)
        return self.run_script("--inventory", "Proofs", "Axioms.lean", files=files)

    def accepts(self, files, listed):
        result = self.inventory(files, listed)
        self.assertEqual(result.stdout, f"{len(listed)} theorems, all listed\n")
        self.assertEqual((result.returncode, result.stderr), (0, ""))

    def rejects(self, files, listed, *messages):
        self.check(self.inventory(files, listed), messages)

    def test_theorems(self):
        body = """\
/-- About `theorem fake : a`. -/
theorem one : a := b
@[step]
theorem N.two.spec (x : A) : a := b
@[simp] theorem three' {x : A} : a := b
-- theorem four : a
"""
        self.accepts({"A.lean": proofs(body)}, ["one", "N.two.spec", "three'"])
        self.accepts({"A.lean": proofs("theorem a : x := y"), "B.lean": proofs("def b := 1"),
                      "C.lean": proofs("theorem c : x := y")}, ["a", "c"])

    def test_missing_and_extra(self):
        files = {"A.lean": proofs("theorem a : x := y\ntheorem b : x := y")}
        self.rejects(files, ["a"], "declared but not listed: Librlp.Proofs.b",
                     "2 theorems, CHECK FAILED")
        self.rejects(files, ["a", "b", "c"], "listed but not declared: Librlp.Proofs.c")
        self.rejects(files, ["a", "b", "b"], "listed 2 times: Librlp.Proofs.b")

    def test_declared_twice(self):
        self.rejects({"A.lean": proofs("theorem a : x := y"), "B.lean": proofs("theorem a : x := y")},
                     ["a"], "declared 2 times: Librlp.Proofs.a")

    def test_forbidden_words(self):
        for line in ("axiom a : False", "theorem a : x := by sorry", "theorem a : x := by admit",
                     "theorem a : x := by native_decide", "private theorem a : x := y",
                     "lemma a : x := y", "example : x := y", "@[implemented_by f] def g := 1",
                     "unsafe def f := 1", "opaque f : Nat", "run_cmd f", "run_meta f", "run_elab f",
                     "elab_rules : tactic", "elab \"x\" : tactic => f", "initialize f",
                     "builtin_initialize f", "#eval f", "def f := Lean.addDecl; addDecl d",
                     "syntax \"x\" : tactic", "macro \"x\" : command => f", "macro_rules",
                     "set_option debug.skipKernelTC true", "set_option\n  debug.skipKernelTC true",
                     "set_option warn.sorry false in", "set_option autoImplicit true"):
            with self.subTest(line):
                result = self.inventory({"A.lean": proofs(line)}, ["a"])
                self.check(result, [])
                self.assertRegex(result.stderr, "^A.lean: `[^`]+` is not allowed$")
        # Options that only change limits and warnings, `x#y` and new tactics are fine.
        self.accepts({"A.lean": proofs("""\
set_option maxRecDepth 2048 in
set_option linter.unusedVariables false
macro "reduce" : tactic => `(tactic| simp)
theorem a : 1#usize = f (x "a b") := y""")}, ["a"])
        # The same words in a comment, or in a longer name, are fine.
        self.accepts({"A.lean": proofs("/- axiom, sorry -/\ntheorem no_sorry_here : x := y")},
                     ["no_sorry_here"])

    def test_namespaces(self):
        message = "A.lean: must hold one `namespace Librlp.Proofs`, and no other"
        for text in ("theorem a : x := y\n", proofs("namespace M\ntheorem a : x := y\nend M"),
                     "namespace Other\ntheorem a : x := y\nend Other\n"):
            with self.subTest(text):
                self.rejects({"A.lean": text}, ["a"], message)

    def test_theorem_that_is_not_read(self):
        for line in ("protected theorem a : x := y", "open M in theorem a : x := y",
                     "  theorem a : x := y"):
            with self.subTest(line):
                self.rejects({"A.lean": proofs(line)}, ["a"],
                             "A.lean: a theorem that this script does not read")

    def test_comments(self):
        self.rejects({"A.lean": proofs("/- a /- b -/ -/\ntheorem a : x := y")}, ["a"],
                     "A.lean: nested comment")
        self.rejects({"A.lean": proofs("theorem a : x := y\n/- b")}, ["a"],
                     "A.lean: unterminated comment")

    def test_strings(self):
        # Each could make the script skip a theorem that Lean reads, or read one that Lean skips.
        for line in ('def s := "/-"\ntheorem b : x := y\ndef t := "-/"', 'def s := "--"',
                     'def s := "\\""', """def c := '"'""", 'def s := r"\\"', 'def s := s!"{"a"}"',
                     'def s := r#"a"#', 'def s := "a', 'def s := "a\nb"'):
            with self.subTest(line):
                self.rejects({"A.lean": proofs(f"theorem a : x := y\n{line}")}, ["a"],
                             "A.lean: a string that this script does not read")
        self.accepts({"A.lean": proofs("""\
theorem a : f "b c" = g ("d") := y
/-- A `"` in a comment. -/
theorem e : x := y -- and "one" more: "
theorem f : x := y""")}, ["a", "e", "f"])

    def test_empty(self):
        self.rejects({"A.lean": proofs("def a := 1")}, [], "no theorems in Proofs")

    def test_list(self):
        files = {"Proofs/B.lean": proofs("theorem b : x := y\ntheorem a : x := y"),
                 "Proofs/A.lean": proofs("theorem c : x := y")}
        result = self.run_script("--list", "Proofs", files=files)
        self.assertEqual(result.returncode, 0, result.stderr)
        # What it writes is a valid list, and a complete one.
        files["Axioms.lean"] = result.stdout
        result = self.run_script("--inventory", "Proofs", "Axioms.lean", files=files)
        self.assertEqual(result.stdout, "3 theorems, all listed\n")
        names = [f"Librlp.Proofs.{name}" for name in "cba"]
        result = self.run_script("Axioms.lean", files=files, output="".join(map(report, names)))
        self.assertEqual(result.stdout, "3 theorems, only standard axioms\n")


if __name__ == "__main__":
    unittest.main()
