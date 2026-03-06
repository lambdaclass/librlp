.PHONY: ci fmt clippy build test doc miri coverage audit bench bench-baseline bench-compare fuzz fuzz-quick help

ci: fmt clippy build test doc miri coverage audit ## Run the full CI pipeline locally

fmt: ## Check formatting
	cargo fmt --all -- --check

clippy: ## Run clippy with warnings as errors
	cargo clippy --workspace --all-targets -- -D warnings

build: ## Build all workspace targets
	cargo build --workspace --all-targets

test: ## Run tests with default features
	cargo test --workspace

doc: ## Check documentation builds without warnings
	RUSTDOCFLAGS="-D warnings" cargo doc --workspace --no-deps

miri: ## Run tests under Miri (requires nightly)
	cargo +nightly miri test --workspace

coverage: ## Generate code coverage report (requires cargo-llvm-cov)
	cargo llvm-cov --workspace --lcov --output-path lcov.info

audit: ## Audit dependencies for known vulnerabilities (requires cargo-audit)
	cargo audit

bench: ## Run criterion benchmarks
	cargo bench -p librlp --bench comparison --bench encode_strategies

bench-baseline: ## Save benchmark baseline (usage: make bench-baseline BASELINE=main)
	cargo bench -p librlp --bench comparison -- --save-baseline $(BASELINE)

bench-compare: ## Compare against saved baseline (usage: make bench-compare BASELINE=main)
	cargo bench -p librlp --bench comparison -- --baseline $(BASELINE)

fuzz: ## Run all fuzz targets for 60s each (requires cargo-fuzz + nightly)
	@for target in roundtrip decode_arbitrary differential canonical rlpref cross_lib_roundtrip struct_roundtrip; do \
		echo "=== Fuzzing $$target ==="; \
		(cd crates/librlp && cargo +nightly fuzz run $$target -- -max_total_time=60) || exit 1; \
	done

fuzz-quick: ## Quick fuzz smoke test (10s each)
	@for target in roundtrip decode_arbitrary differential canonical rlpref cross_lib_roundtrip struct_roundtrip; do \
		echo "Fuzzing $$target for 10s..."; \
		(cd crates/librlp && cargo +nightly fuzz run $$target -- -max_total_time=10) || exit 1; \
	done

help: ## Show this help
	@grep -E '^[a-zA-Z_-]+:.*?## .*$$' $(MAKEFILE_LIST) | sort | awk 'BEGIN {FS = ":.*?## "}; {printf "\033[36m%-16s\033[0m %s\n", $$1, $$2}'
