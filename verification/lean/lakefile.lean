import Lake
open Lake DSL

-- Aeneas' Lean library: the model of Rust (`Result`, `U64`, `Slice`, `Vec`, the `step` tactics).
-- Pinned to the Aeneas commit that generated the model in `Librlp/Code/`.
require aeneas from git "https://github.com/AeneasVerif/aeneas.git" @
  "5a1b6eb7abc81e3ec82724c23a4b027d5b7c0a91" / "backends/lean"

-- The specification: EthLib's RLP.
require EthLib from git "https://github.com/ethereum/EthLib.git" @
  "2c11494f57d605d7ddc25a3675cee10f4a921e63"

package «librlp-verification» where
  leanOptions := #[⟨`maxHeartbeats, (1000000 : Nat)⟩]

@[default_target]
lean_lib «Librlp» where
  roots := #[`Librlp]
  requiresModuleSystem := true

/-- Runs the Lean model of librlp and EthLib's specification on given inputs; used by the
differential test in `../difftest`. -/
lean_exe «difftest» where
  root := `DiffTest
