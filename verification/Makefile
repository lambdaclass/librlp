# librlp (Rust) ≡ EthLib (Lean), via Charon + Aeneas.
#
#   make extract         regenerates the Aeneas model, lean/Librlp/Code/, from ../crates/librlp
#   make proofs          builds the proofs, checks them again with Lean's kernel, and checks the
#                        axioms of every theorem
#   make difftest        differential test: librlp, its Lean model and EthLib on the same inputs
#   make test-scripts    tests scripts/ (Python only, no Lean)
#   make clean           removes what the targets above build, but not the dependencies
#
# Tools: Charon and Aeneas at the commits in README.md, and Lean through elan.

CHARON ?= charon
AENEAS ?= aeneas

# How many `leanchecker` processes run at once. Each uses about 2.3 GiB for one module and keeps the
# memory of every module it is given, so `proofs` gives it one (`-n 1`). Two at once stay under
# about 5 GiB, which fits the 16 GiB CI runners.
LEANCHECKER_JOBS ?= 2

# The extraction is compiled for this target, whatever the host.
TARGET := x86_64-unknown-linux-gnu

CRATE := ../crates/librlp
LLBC  := $(abspath librlp.llbc)
CODE  := lean/Librlp/Code
PY    := python3 -I -B

# Not translated: `decode_list_with`, `RlpBuf::list` and `RlpRef::items`, which take a closure over a
# mutable borrow or collect borrowed items, and the `Debug` implementations.
CHARON_FLAGS := --preset=aeneas --dest-file=$(LLBC) \
  --exclude crate::decode::decode_list_with \
  --exclude 'crate::buf::_::list' \
  --exclude 'crate::lazy::_::items' \
  --exclude '{impl core::fmt::Debug for _}' \
  --exclude '{impl core::error::Error for _}'
CARGO_FLAGS := --no-default-features --features verif-example,ruint,alloy,std,bytes,ethereum-types,arrayvec,smallvec --target $(TARGET)

AENEAS_FLAGS := -backend lean -dest lean -split-files -loops-to-rec -all-computable \
  -subdir /Librlp/Code -namespace librlp -filter-trait-methods

.PHONY: extract proofs difftest test-scripts clean

# Always runs Charon again: the model depends on the sources, on the derive macro and on the tools.
extract:
	rm -f $(LLBC)
	cd $(CRATE) && $(CHARON) cargo $(CHARON_FLAGS) -- $(CARGO_FLAGS)
	$(AENEAS) $(AENEAS_FLAGS) $(LLBC)
	$(PY) scripts/complete_externals.py $(CODE)
	$(PY) scripts/patch_funs.py $(CODE)/Funs.lean
	rm -f $(LLBC)

# Fails if a theorem is missing from Axioms.lean, if the proofs or the hand-written definitions hold
# something that avoids the kernel, if the kernel rejects a compiled module, if Lean does not report
# exactly the theorems in Axioms.lean, or if any of them uses `sorry` or an axiom other than Lean's
# standard ones.
proofs:
	$(PY) scripts/check_axioms.py --inventory lean/Librlp/Proofs lean/Axioms.lean
	$(PY) scripts/check_axioms.py --check-source lean/Librlp/Spec.lean lean/Librlp/StdModel.lean
	cd lean && lake build
	cd lean && find Librlp -name '*.lean' | sort | sed 's/\.lean$$//; s|/|.|g' \
	  | xargs -P $(LEANCHECKER_JOBS) -n 1 lake env leanchecker
	cd lean && lake env lean Axioms.lean 2>&1 | $(PY) ../scripts/check_axioms.py Axioms.lean

difftest:
	cd lean && lake build difftest
	cd difftest && cargo test --release --locked -- --nocapture --test-threads 1

test-scripts:
	$(PY) -m unittest discover -s scripts -p 'test_*.py' -v

clean:
	rm -f $(LLBC)
	rm -rf lean/.lake/build difftest/target
