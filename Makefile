.PHONY: ci fmt clippy build test no-std miri package doc coverage audit bench bench-baseline bench-compare fuzz fuzz-quick help

ci: fmt clippy build test no-std package doc coverage audit ## Run the full CI pipeline locally

fmt: ## Check formatting
	cargo fmt --all -- --check

clippy: ## Run clippy with warnings as errors
	cargo clippy --workspace --all-targets -- -D warnings
	cargo clippy --workspace --all-targets --all-features -- -D warnings

build: ## Build all workspace targets
	cargo build --workspace --all-targets

test: ## Run tests with each feature set that CI uses
	cargo test --workspace
	cargo test -p librlp --no-default-features
	cargo test --workspace --all-features
	cargo test -p librlp --features alloy

no-std: ## Check each feature without std (requires the thumbv7m-none-eabi target)
	@for features in "" bytes alloy ethereum-types ruint arrayvec smallvec librlp-derive verif-example; do \
		echo "no_std, features: $${features:-none}"; \
		cargo check -p librlp --target thumbv7m-none-eabi --no-default-features --features "$$features" || exit 1; \
	done

miri: ## Run the tests under Miri, with 64-bit and 32-bit usize (requires nightly)
	cargo +nightly miri test -p librlp --all-features --lib --tests
	cargo +nightly miri test -p librlp --all-features --lib --tests --target i686-unknown-linux-gnu

package: ## Build the crates as crates.io would get them
	cargo package -p librlp-derive -p librlp

doc: ## Check documentation builds without warnings
	RUSTDOCFLAGS="-D warnings" cargo doc --workspace --no-deps

coverage: ## Generate code coverage report (requires cargo-llvm-cov)
	cargo llvm-cov --workspace --all-features --lcov --output-path lcov.info

audit: ## Audit dependencies for known vulnerabilities (requires cargo-audit)
	cargo audit

bench: ## Run criterion benchmarks
	cargo bench --workspace --bench encode --bench decode --bench comparison --bench encode_strategies

bench-baseline: ## Save benchmark baseline (usage: make bench-baseline BASELINE=main)
	cargo bench --workspace --bench encode --bench decode --bench comparison --bench encode_strategies -- --save-baseline $(BASELINE)

bench-compare: ## Compare against saved baseline (usage: make bench-compare BASELINE=main)
	cargo bench --workspace --bench encode --bench decode --bench comparison --bench encode_strategies -- --baseline $(BASELINE)

fuzz: ## Run all fuzz targets for 60s each (requires cargo-fuzz + nightly)
	cd fuzz && cargo +nightly fuzz run roundtrip -- -max_total_time=60
	cd fuzz && cargo +nightly fuzz run decode_arbitrary -- -max_total_time=60
	cd fuzz && cargo +nightly fuzz run differential -- -max_total_time=60
	cd fuzz && cargo +nightly fuzz run canonical -- -max_total_time=60
	cd fuzz && cargo +nightly fuzz run rlpref -- -max_total_time=60
	cd fuzz && cargo +nightly fuzz run cross_lib_roundtrip -- -max_total_time=60
	cd fuzz && cargo +nightly fuzz run struct_roundtrip -- -max_total_time=60

fuzz-quick: ## Quick fuzz smoke test (10s each)
	@for target in $$(cd fuzz && cargo +nightly fuzz list 2>/dev/null); do \
		echo "Fuzzing $$target for 10s..."; \
		(cd fuzz && cargo +nightly fuzz run $$target -- -max_total_time=10) || exit 1; \
	done

help: ## Show this help
	@grep -E '^[a-zA-Z_-]+:.*?## .*$$' $(MAKEFILE_LIST) | sort | awk 'BEGIN {FS = ":.*?## "}; {printf "\033[36m%-16s\033[0m %s\n", $$1, $$2}'
