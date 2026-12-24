module
public import Librlp.Proofs.Defs
@[expose] public section

/-!
# The rewritten self-references mean the same

`encode_to_vec` of a tuple or a derived struct passes its own implementation `X` to
`encode_short_list`. Lean cannot name `X` there, so `scripts/patch_funs.py` passes `X.pre`, which
has the `encode_to_slice` of `X` and nothing else. These theorems say that `encode_short_list` does
the same with both.
-/

open Aeneas Aeneas.Std Result
open librlp

namespace Librlp.Proofs

/-- `encode_short_list` only reads `encode_to_slice` of the implementation it gets. -/
theorem encode_short_list_congr {T : Type} (i j : encode.RlpEncode T)
    (h : i.encode_to_slice = j.encode_to_slice) :
    encode.encode_short_list i = encode.encode_short_list j := by
  funext x len out
  unfold encode.encode_short_list
  rw [h]

variable {A B C D E : Type} (a : encode.RlpEncode A) (b : encode.RlpEncode B)
  (c : encode.RlpEncode C) (d : encode.RlpEncode D) (e : encode.RlpEncode E)

theorem Pair.encode_short_list_pre :
    encode.encode_short_list (Pair.Insts.LibrlpEncodeRlpEncode.pre a b) =
      encode.encode_short_list (Pair.Insts.LibrlpEncodeRlpEncode a b) :=
  encode_short_list_congr _ _ rfl

theorem TupleABC.encode_short_list_pre :
    encode.encode_short_list (TupleABC.Insts.LibrlpEncodeRlpEncode.pre a b c) =
      encode.encode_short_list (TupleABC.Insts.LibrlpEncodeRlpEncode a b c) :=
  encode_short_list_congr _ _ rfl

theorem TupleABCD.encode_short_list_pre :
    encode.encode_short_list (TupleABCD.Insts.LibrlpEncodeRlpEncode.pre a b c d) =
      encode.encode_short_list (TupleABCD.Insts.LibrlpEncodeRlpEncode a b c d) :=
  encode_short_list_congr _ _ rfl

theorem TupleABCDE.encode_short_list_pre :
    encode.encode_short_list (TupleABCDE.Insts.LibrlpEncodeRlpEncode.pre a b c d e) =
      encode.encode_short_list (TupleABCDE.Insts.LibrlpEncodeRlpEncode a b c d e) :=
  encode_short_list_congr _ _ rfl

theorem SimpleStruct.encode_short_list_pre :
    encode.encode_short_list verif_example.SimpleStruct.Insts.LibrlpEncodeRlpEncode.pre =
      encode.encode_short_list verif_example.SimpleStruct.Insts.LibrlpEncodeRlpEncode :=
  encode_short_list_congr _ _ rfl

theorem TxLike.encode_short_list_pre :
    encode.encode_short_list verif_example.TxLike.Insts.LibrlpEncodeRlpEncode.pre =
      encode.encode_short_list verif_example.TxLike.Insts.LibrlpEncodeRlpEncode :=
  encode_short_list_congr _ _ rfl

theorem OptionalTrailing.encode_short_list_pre :
    encode.encode_short_list verif_example.OptionalTrailing.Insts.LibrlpEncodeRlpEncode.pre =
      encode.encode_short_list verif_example.OptionalTrailing.Insts.LibrlpEncodeRlpEncode :=
  encode_short_list_congr _ _ rfl

end Librlp.Proofs
