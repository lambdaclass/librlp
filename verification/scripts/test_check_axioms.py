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
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text(text, encoding="utf-8", newline="")
            return subprocess.run([sys.executable, "-I", "-B", SCRIPT, *arguments], cwd=folder,
                                  input=output, capture_output=True, text=True, encoding="utf-8")

    def check(self, result, messages):
        """The script must fail with these lines: a crash would also exit with 1."""
        self.assertEqual(result.returncode, 1, result.stdout)
        self.assertNotIn("Traceback", result.stderr)
        self.assertNotIn("only standard axioms", result.stdout)
        self.assertNotIn("all listed", result.stdout)
        self.assertNotIn("nothing forbidden", result.stdout)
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

    def test_subfolders(self):
        files = {"A.lean": proofs("theorem a : x := y"),
                 "Sub/X.lean": proofs("theorem b : x := y")}
        self.accepts(files, ["a", "b"])
        self.rejects(files, ["a"], "declared but not listed: Librlp.Proofs.b",
                     "2 theorems, CHECK FAILED")
        files["Sub/Deep/X.lean"] = proofs("theorem c : x := by sorry")
        self.rejects(files, ["a", "b", "c"], "Sub/Deep/X.lean: `sorry` is not allowed")

    def test_declared_twice(self):
        self.rejects({"A.lean": proofs("theorem a : x := y"), "B.lean": proofs("theorem a : x := y")},
                     ["a"], "declared 2 times: Librlp.Proofs.a")

    def test_forbidden_words(self):
        for line in ("axiom a : False", "theorem a : x := by sorry", "theorem a : x := by admit",
                     "theorem a : False := sorryAx _", "with_weak_namespace M\n  def a := 1",
                     "theorem a : x := by native_decide", "private theorem a : x := y",
                     "lemma a : x := y", "example : x := y", "@[implemented_by f] def g := 1",
                     "unsafe def f := 1", "opaque f : Nat", "run_cmd f", "run_meta f", "run_elab f",
                     "elab_rules : tactic", "elab \"x\" : tactic => f", "initialize f",
                     "builtin_initialize f", "#eval f", "def f := addDecl d",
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
set_option warn.classDefReducibility false
macro "reduce" : tactic => `(tactic| simp)
theorem a : 1#usize = f (x "a b") #v[0x80, 10] := y""")}, ["a"])
        # The same words in a comment, or in a longer name, are fine.
        self.accepts({"A.lean": proofs("/- axiom, sorry -/\ntheorem no_sorry_here : x := y")},
                     ["no_sorry_here"])

    def test_forbidden_after_a_dot(self):
        for name in ("Lean.addDecl", "Lean.Environment.addDeclCore", "Lean.addAndCompile",
                     "Lean.ofReduceBool", "Lean.ofReduceNat", "Lean.trustCompiler"):
            with self.subTest(name):
                self.rejects({"A.lean": proofs(f"theorem a : x := y\ndef f := {name} d")}, ["a"],
                             f"A.lean: `{name.rpartition('.')[2]}` is not allowed")

    def test_glued_to_a_number(self):
        # Lean 4.35 reads each of these as a number and then the word.
        for text in ("1.e5theorem", "1.e5sorry", "1e5theorem", "1theorem", "0x1theorem"):
            with self.subTest(text):
                line = f"theorem a : x := y\ndef c := f {text} b : x := y"
                self.rejects({"A.lean": proofs(line)}, ["a"], f"A.lean: `{text}` is not allowed")
        for text, found in (("1.5e5sorry", "5e5sorry"), ("1.e-5sorry", "5sorry"),
                            ("(1, 2).1theorem", "1theorem"), ("1#eval", "#eval"),
                            ("x²sorry", "sorry")):
            with self.subTest(text):
                self.rejects({"A.lean": proofs(f"theorem a : x := y\ndef c := {text} b")}, ["a"],
                             f"A.lean: `{found}` is not allowed")

    def test_namespaces(self):
        message = "A.lean: must hold one `namespace Librlp.Proofs`, and no other"
        for text in ("theorem a : x := y\n", proofs("namespace M\ntheorem a : x := y\nend M"),
                     "namespace Other\ntheorem a : x := y\nend Other\n",
                     # Lean looks for the name on the next lines, and for a command anywhere.
                     proofs("namespace\n  M\ntheorem a : x := y\nend\n  M"),
                     proofs("def b := 1 namespace M\ntheorem a : x := y"),
                     proofs("def b := x²namespace M\ntheorem a : x := y"),
                     proofs("namespace«M»\ntheorem a : x := y"),
                     # These close the namespace, or a part of it.
                     proofs("end\ntheorem a : x := y"),
                     proofs("def b := 1 end\ntheorem a : x := y"),
                     proofs("end Proofs\ntheorem a : x := y"),
                     proofs("section\nend\n/- b\n-/Proofs\ntheorem a : x := y"),
                     proofs("section\n  M\nend\n  Proofs.M\ntheorem a : x := y"),
                     proofs("section\n  def.M\nend\n  Proofs.def.M\ntheorem a : x := y"),
                     proofs("section\ntheorem a : x := y"),
                     proofs("end\nsection\ntheorem a : x := y"),
                     "namespace M\n" + proofs("theorem a : x := y"),
                     proofs("theorem a : x := y") + "end M\n"):
            with self.subTest(text):
                self.rejects({"A.lean": text}, ["a"], message)
        # An `end` alone is fine if it closes a `section` or a `mutual`.
        self.accepts({"A.lean": "@[expose] public section\n" + proofs("""\
section
variable (x : A)
theorem a : x := y
end -- of the section

/-- A comment. -/
theorem b : f «end» «namespace» := y
mutual
@[simp]
theorem c : x := y
end
mutual
def d := 1
end""")}, ["a", "b", "c"])

    def test_outside_the_namespace(self):
        # The name of the first theorem is `b`, and not `Librlp.Proofs.b`.
        for text in ("theorem b : x := y\n" + proofs("theorem a : x := y"),
                     proofs("theorem a : x := y") + "theorem b : x := y\n"):
            with self.subTest(text):
                self.rejects({"A.lean": text}, ["a", "b"],
                             "A.lean: a theorem that this script does not read")

    def test_theorem_that_is_not_read(self):
        for line in ("protected theorem a : x := y", "open M in theorem a : x := y",
                     "  theorem a : x := y", "def b := 'a'theorem a : x := y",
                     "def b := x²theorem a : x := y", "def b := 1.theorem a : x := y",
                     "theorem «to» : x := y", "theorem M.«to» : x := y"):
            with self.subTest(line):
                self.rejects({"A.lean": proofs(line)}, ["a"],
                             "A.lean: a theorem that this script does not read")

    def test_comments(self):
        self.rejects({"A.lean": proofs("/- a /- b -/ -/\ntheorem a : x := y")}, ["a"],
                     "A.lean: nested comment")
        # In these two Lean reads the theorem, and a script that ends the comment early does not.
        hidden = "theorem hidden : False := by sorry"
        self.rejects({"A.lean": proofs(f"theorem a : x := y\n/- /-/ -- -/ -/ {hidden}")}, ["a"],
                     "A.lean: nested comment")
        self.rejects({"A.lean": proofs(f"theorem a : x := y\n/--/ -- -/ {hidden}")}, ["a"],
                     "A.lean: `/--/` is not a whole comment")
        # `/-!/` does not end a comment either, and the script reads what follows.
        self.rejects({"A.lean": proofs(f"theorem a : x := y\n/-!/ -- -/ {hidden}")}, ["a"],
                     "A.lean: `sorry` is not allowed")
        self.rejects({"A.lean": proofs("theorem a : x := y\n/-!/ -- -/ theorem b : x := y")}, ["a"],
                     "A.lean: a theorem that this script does not read")
        self.rejects({"A.lean": proofs("theorem a : x := y\n/- b")}, ["a"],
                     "A.lean: unterminated comment")
        # Lean reads a minus sign in these, and then the theorem `b`.
        for line in ("def f := {x //-1 < x}\ntheorem b : x := y\n-- -/",
                     "def f := do let x <--1; x theorem b : x := y"):
            with self.subTest(line):
                self.rejects({"A.lean": proofs(f"theorem a : x := y\n{line}")}, ["a"],
                             "A.lean: a comment that does not follow a space")

    def test_escaped_names(self):
        # The first one hides the theorem `b` if the names are read as a comment.
        for line, name in (("def «/-» := 1\ntheorem b : x := y\ndef «-/» := 2", "«/-»"),
                           ("def «-/» := 1", "«-/»"), ("def «--» := 1", "«--»"),
                           ('def «"» := 1', '«"»'), ("def «a b» := 1", "«a b»"),
                           ("def «a.b» := 1", "«a.b»"), ("def «a", "«a"), ("def a» := 1", "»")):
            with self.subTest(line):
                self.rejects({"A.lean": proofs(f"theorem a : x := y\n{line}")}, ["a"],
                             f"A.lean: `{name}` is not an escaped word")
        # Words that Lean reserves, and names in comments and strings, are fine.
        self.accepts({"A.lean": proofs("""\
/-- About `«a b»`. -/
theorem a : f «end» { «to» := "«a b»" } := y -- «""")}, ["a"])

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
                 "Proofs/A.lean": proofs("theorem c : x := y"),
                 "Proofs/Sub/A.lean": proofs("theorem d : x := y")}
        result = self.run_script("--list", "Proofs", files=files)
        self.assertEqual(result.returncode, 0, result.stderr)
        # What it writes is a valid list, and a complete one.
        files["Axioms.lean"] = result.stdout
        result = self.run_script("--inventory", "Proofs", "Axioms.lean", files=files)
        self.assertEqual(result.stdout, "4 theorems, all listed\n")
        names = [f"Librlp.Proofs.{name}" for name in "cbad"]
        result = self.run_script("Axioms.lean", files=files, output="".join(map(report, names)))
        self.assertEqual(result.stdout, "4 theorems, only standard axioms\n")


class Source(Script):
    def source(self, **files):
        files = {f"{name}.lean": text for name, text in files.items()}
        return self.run_script("--check-source", *files, files=files)

    def test_accepted(self):
        # A theorem and any namespace are fine here, unlike in `Librlp/Proofs`.
        result = self.source(Spec="""\
module
set_option warn.classDefReducibility false
namespace Librlp.Spec
/-- Not an `axiom`. -/
def unit := via (fun _ => #v[]) (fun «to» => 0x80)
""", StdModel="namespace Librlp.StdModel\ntheorem a : x := y\n")
        self.assertEqual(result.stdout, "2 files, nothing forbidden\n")
        self.assertEqual((result.returncode, result.stderr), (0, ""))

    def test_rejected(self):
        for line, message in (
                ("theorem a : x := by sorry", "`sorry` is not allowed"),
                ("theorem a : False := sorryAx _", "`sorryAx` is not allowed"),
                ("theorem a : x := by admit", "`admit` is not allowed"),
                ("axiom a : False", "`axiom` is not allowed"),
                ("theorem a : x := by native_decide", "`native_decide` is not allowed"),
                ('@[extern "f"] def g := 1', "`extern` is not allowed"),
                ("def f := Lean.addDecl d", "`addDecl` is not allowed"),
                ("set_option debug.skipKernelTC true",
                 "`set_option debug.skipKernelTC` is not allowed"),
                ("set_option warn.sorry false", "`set_option warn.sorry` is not allowed"),
                ("def «/-» := 1", "`«/-»` is not an escaped word"),
                ("/- a", "unterminated comment")):
            with self.subTest(line):
                # In the second file, so that all of them are read.
                self.check(self.source(Spec="def a := 1\n", StdModel=f"{line}\n"),
                           [f"StdModel.lean: {message}"])


if __name__ == "__main__":
    unittest.main()
