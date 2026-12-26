module
public import Librlp.Proofs.RoundTrip
@[expose] public section

/-!
# The fixed-size byte strings of `alloy-primitives`

`Address`, `B256`, `B512` and `Bloom` hold 20, 32, 64 and 256 bytes. librlp writes each one as the
byte string of its bytes, as `[u8; N]` is written, and reads it back with the decoder of `[u8; N]`.
Charon translates the four types as `[u8; N]`, so their codec is the one of `[u8; N]`
(`Spec.array`), EthLib's codec of the byte strings of length `N`.
-/

open Aeneas Aeneas.Std Result
open EthLib.Serialization.Rlp
open librlp
open librlp.alloy_primitives.bits
open Librlp.StdModel (byte u8 byteArray)

namespace Librlp.Proofs

/-- A type of `N` bytes whose methods write the bytes as a slice encodes as `[u8; N]` does. -/
theorem fixedEncodes (N : Std.Usize) (inst : encode.RlpEncode (Std.Array Std.U8 N))
    (hlen : inst.ENCODED_LEN = ArrayU8N.Insts.LibrlpEncodeRlpEncode.ENCODED_LEN N)
    (h1 : ∀ x, inst.encoded_length x =
      SliceU8.Insts.LibrlpEncodeRlpEncode.encoded_length (Array.to_slice x))
    (h2 : ∀ x b, inst.encode x b = SliceU8.Insts.LibrlpEncodeRlpEncode.encode (Array.to_slice x) b)
    (h3 : ∀ x out, inst.encode_to_vec x out =
      SliceU8.Insts.LibrlpEncodeRlpEncode.encode_to_vec (Array.to_slice x) out)
    (h4 : ∀ x out, inst.encode_to_slice x out =
      SliceU8.Insts.LibrlpEncodeRlpEncode.encode_to_slice (Array.to_slice x) out)
    (h6 : ∀ x, inst.to_rlp x = encode.RlpEncode.to_rlp.default inst x)
    (h7 : ∀ x out, inst.encode_into x out = encode.RlpEncode.encode_into.default inst x out) :
    Encodes (Spec.array N) inst := by
  have hi : ∀ x : Std.Array Std.U8 N, (Spec.array N).toItem x = Spec.slice.toItem (Array.to_slice x) :=
    fun x => by
      show Item.bytes (byteArray x.val) = Item.bytes (byteArray (Array.to_slice x).val)
      rw [Array.val_to_slice]
  refine Encodes.of_provided ?_ ?_ ?_ ?_ ?_ h6 h7
  · intro x e hx he
    rw [h1]
    exact SliceU8.encodes.encoded_length _ e (by rw [← hi]; exact hx) he
  · intro x e hx he
    rw [hlen]
    exact (ArrayU8N.encodes N).encoded_len x e hx he
  · intro x e b hx hr
    rw [h2]
    exact SliceU8.encodes.encode _ e b (by rw [← hi]; exact hx) hr
  · intro x e out hx ho
    rw [h3]
    exact SliceU8.encodes.encode_to_vec _ e out (by rw [← hi]; exact hx) ho
  · intro x e out hx ho
    rw [h4]
    exact SliceU8.encodes.encode_to_slice _ e out (by rw [← hi]; exact hx) ho

/-- **`Address` encodes as EthLib's byte string of length 20.** -/
theorem AlloyAddress.encodes :
    Encodes (Spec.array 20#usize) address.Address.Insts.LibrlpEncodeRlpEncode :=
  fixedEncodes _ _ (by unfold address.Address.Insts.LibrlpEncodeRlpEncode.ENCODED_LEN; rfl)
    (fun _ => by simp [address.Address.Insts.LibrlpEncodeRlpEncode.encoded_length, _root_.alloy_primitives.bits.address.Address.Insts.CoreOpsDerefDerefFixedBytes20.deref, _root_.alloy_primitives.bits.fixed.FixedBytes.as_slice]) (fun _ _ => by simp [address.Address.Insts.LibrlpEncodeRlpEncode.encode, _root_.alloy_primitives.bits.address.Address.Insts.CoreOpsDerefDerefFixedBytes20.deref, _root_.alloy_primitives.bits.fixed.FixedBytes.as_slice])
    (fun _ _ => by simp [address.Address.Insts.LibrlpEncodeRlpEncode.encode_to_vec, _root_.alloy_primitives.bits.address.Address.Insts.CoreOpsDerefDerefFixedBytes20.deref, _root_.alloy_primitives.bits.fixed.FixedBytes.as_slice]) (fun _ _ => by simp [address.Address.Insts.LibrlpEncodeRlpEncode.encode_to_slice, _root_.alloy_primitives.bits.address.Address.Insts.CoreOpsDerefDerefFixedBytes20.deref, _root_.alloy_primitives.bits.fixed.FixedBytes.as_slice])
    (fun _ => rfl) (fun _ _ => rfl)

/-- **`Address` decodes as EthLib's byte string of length 20.** -/
theorem AlloyAddress.decodes :
    Decodes (Spec.array 20#usize) address.Address.Insts.LibrlpDecodeRlpDecode := by
  intro buf
  show address.Address.Insts.LibrlpDecodeRlpDecode.decode buf ⦃ _ ⦄
  unfold address.Address.Insts.LibrlpDecodeRlpDecode.decode
  step with ArrayU8N.decodes 20#usize buf as ⟨ r, rest, hr ⟩
  cases r with
  | Ok v =>
    simp [core.result.Result.Insts.CoreOpsTry.branch, _root_.alloy_primitives.bits.address.Address.new]
    exact hr
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    exact hr

/-- **`Address` round-trips.** -/
theorem AlloyAddress.roundtrip (x : Std.Array Std.U8 20#usize) :
    RoundTrips address.Address.Insts.LibrlpEncodeRlpEncode
      address.Address.Insts.LibrlpDecodeRlpDecode x :=
  Librlp.Proofs.roundtrip AlloyAddress.encodes AlloyAddress.decodes (ArrayU8N.fits x)
    (by unfold maxPayload; scalar_tac) ((array_lawful _ _ x).mpr rfl)

/-- **`Address` is canonical.** -/
theorem AlloyAddress.canonical :
    IsCanonical address.Address.Insts.LibrlpEncodeRlpEncode
      address.Address.Insts.LibrlpDecodeRlpDecode :=
  Librlp.Proofs.canonical AlloyAddress.encodes AlloyAddress.decodes (array_lawful _).canonical

/-- **`B256` encodes as EthLib's byte string of length 32.** -/
theorem AlloyB256.encodes :
    Encodes (Spec.array 32#usize) fixed.FixedBytes32.Insts.LibrlpEncodeRlpEncode :=
  fixedEncodes _ _ (by unfold fixed.FixedBytes32.Insts.LibrlpEncodeRlpEncode.ENCODED_LEN; rfl)
    (fun _ => by simp [fixed.FixedBytes32.Insts.LibrlpEncodeRlpEncode.encoded_length, _root_.alloy_primitives.bits.fixed.FixedBytes.as_slice]) (fun _ _ => by simp [fixed.FixedBytes32.Insts.LibrlpEncodeRlpEncode.encode, _root_.alloy_primitives.bits.fixed.FixedBytes.as_slice])
    (fun _ _ => by simp [fixed.FixedBytes32.Insts.LibrlpEncodeRlpEncode.encode_to_vec, _root_.alloy_primitives.bits.fixed.FixedBytes.as_slice]) (fun _ _ => by simp [fixed.FixedBytes32.Insts.LibrlpEncodeRlpEncode.encode_to_slice, _root_.alloy_primitives.bits.fixed.FixedBytes.as_slice])
    (fun _ => rfl) (fun _ _ => rfl)

/-- **`B256` decodes as EthLib's byte string of length 32.** -/
theorem AlloyB256.decodes :
    Decodes (Spec.array 32#usize) fixed.FixedBytes32.Insts.LibrlpDecodeRlpDecode := by
  intro buf
  show fixed.FixedBytes32.Insts.LibrlpDecodeRlpDecode.decode buf ⦃ _ ⦄
  unfold fixed.FixedBytes32.Insts.LibrlpDecodeRlpDecode.decode
  step with ArrayU8N.decodes 32#usize buf as ⟨ r, rest, hr ⟩
  cases r with
  | Ok v =>
    simp [core.result.Result.Insts.CoreOpsTry.branch, _root_.alloy_primitives.bits.fixed.FixedBytes.new]
    exact hr
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    exact hr

/-- **`B256` round-trips.** -/
theorem AlloyB256.roundtrip (x : Std.Array Std.U8 32#usize) :
    RoundTrips fixed.FixedBytes32.Insts.LibrlpEncodeRlpEncode
      fixed.FixedBytes32.Insts.LibrlpDecodeRlpDecode x :=
  Librlp.Proofs.roundtrip AlloyB256.encodes AlloyB256.decodes (ArrayU8N.fits x)
    (by unfold maxPayload; scalar_tac) ((array_lawful _ _ x).mpr rfl)

/-- **`B256` is canonical.** -/
theorem AlloyB256.canonical :
    IsCanonical fixed.FixedBytes32.Insts.LibrlpEncodeRlpEncode
      fixed.FixedBytes32.Insts.LibrlpDecodeRlpDecode :=
  Librlp.Proofs.canonical AlloyB256.encodes AlloyB256.decodes (array_lawful _).canonical

/-- **`B512` encodes as EthLib's byte string of length 64.** -/
theorem AlloyB512.encodes :
    Encodes (Spec.array 64#usize) fixed.FixedBytes64.Insts.LibrlpEncodeRlpEncode :=
  fixedEncodes _ _ (by unfold fixed.FixedBytes64.Insts.LibrlpEncodeRlpEncode.ENCODED_LEN; rfl)
    (fun _ => by simp [fixed.FixedBytes64.Insts.LibrlpEncodeRlpEncode.encoded_length, _root_.alloy_primitives.bits.fixed.FixedBytes.as_slice]) (fun _ _ => by simp [fixed.FixedBytes64.Insts.LibrlpEncodeRlpEncode.encode, _root_.alloy_primitives.bits.fixed.FixedBytes.as_slice])
    (fun _ _ => by simp [fixed.FixedBytes64.Insts.LibrlpEncodeRlpEncode.encode_to_vec, _root_.alloy_primitives.bits.fixed.FixedBytes.as_slice]) (fun _ _ => by simp [fixed.FixedBytes64.Insts.LibrlpEncodeRlpEncode.encode_to_slice, _root_.alloy_primitives.bits.fixed.FixedBytes.as_slice])
    (fun _ => rfl) (fun _ _ => rfl)

/-- **`B512` decodes as EthLib's byte string of length 64.** -/
theorem AlloyB512.decodes :
    Decodes (Spec.array 64#usize) fixed.FixedBytes64.Insts.LibrlpDecodeRlpDecode := by
  intro buf
  show fixed.FixedBytes64.Insts.LibrlpDecodeRlpDecode.decode buf ⦃ _ ⦄
  unfold fixed.FixedBytes64.Insts.LibrlpDecodeRlpDecode.decode
  step with ArrayU8N.decodes 64#usize buf as ⟨ r, rest, hr ⟩
  cases r with
  | Ok v =>
    simp [core.result.Result.Insts.CoreOpsTry.branch, _root_.alloy_primitives.bits.fixed.FixedBytes.new]
    exact hr
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    exact hr

/-- **`B512` round-trips.** -/
theorem AlloyB512.roundtrip (x : Std.Array Std.U8 64#usize) :
    RoundTrips fixed.FixedBytes64.Insts.LibrlpEncodeRlpEncode
      fixed.FixedBytes64.Insts.LibrlpDecodeRlpDecode x :=
  Librlp.Proofs.roundtrip AlloyB512.encodes AlloyB512.decodes (ArrayU8N.fits x)
    (by unfold maxPayload; scalar_tac) ((array_lawful _ _ x).mpr rfl)

/-- **`B512` is canonical.** -/
theorem AlloyB512.canonical :
    IsCanonical fixed.FixedBytes64.Insts.LibrlpEncodeRlpEncode
      fixed.FixedBytes64.Insts.LibrlpDecodeRlpDecode :=
  Librlp.Proofs.canonical AlloyB512.encodes AlloyB512.decodes (array_lawful _).canonical

/-- **`Bloom` encodes as EthLib's byte string of length 256.** -/
theorem AlloyBloom.encodes :
    Encodes (Spec.array 256#usize) bloom.Bloom.Insts.LibrlpEncodeRlpEncode :=
  fixedEncodes _ _ (by unfold bloom.Bloom.Insts.LibrlpEncodeRlpEncode.ENCODED_LEN; rfl)
    (fun _ => by simp [bloom.Bloom.Insts.LibrlpEncodeRlpEncode.encoded_length, _root_.alloy_primitives.bits.bloom.Bloom.Insts.CoreOpsDerefDerefFixedBytes256.deref, _root_.alloy_primitives.bits.fixed.FixedBytes.as_slice]) (fun _ _ => by simp [bloom.Bloom.Insts.LibrlpEncodeRlpEncode.encode, _root_.alloy_primitives.bits.bloom.Bloom.Insts.CoreOpsDerefDerefFixedBytes256.deref, _root_.alloy_primitives.bits.fixed.FixedBytes.as_slice])
    (fun _ _ => by simp [bloom.Bloom.Insts.LibrlpEncodeRlpEncode.encode_to_vec, _root_.alloy_primitives.bits.bloom.Bloom.Insts.CoreOpsDerefDerefFixedBytes256.deref, _root_.alloy_primitives.bits.fixed.FixedBytes.as_slice]) (fun _ _ => by simp [bloom.Bloom.Insts.LibrlpEncodeRlpEncode.encode_to_slice, _root_.alloy_primitives.bits.bloom.Bloom.Insts.CoreOpsDerefDerefFixedBytes256.deref, _root_.alloy_primitives.bits.fixed.FixedBytes.as_slice])
    (fun _ => rfl) (fun _ _ => rfl)

/-- **`Bloom` decodes as EthLib's byte string of length 256.** -/
theorem AlloyBloom.decodes :
    Decodes (Spec.array 256#usize) bloom.Bloom.Insts.LibrlpDecodeRlpDecode := by
  intro buf
  show bloom.Bloom.Insts.LibrlpDecodeRlpDecode.decode buf ⦃ _ ⦄
  unfold bloom.Bloom.Insts.LibrlpDecodeRlpDecode.decode
  step with ArrayU8N.decodes 256#usize buf as ⟨ r, rest, hr ⟩
  cases r with
  | Ok v =>
    simp [core.result.Result.Insts.CoreOpsTry.branch, _root_.alloy_primitives.bits.bloom.Bloom.new]
    exact hr
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    exact hr

/-- **`Bloom` round-trips.** -/
theorem AlloyBloom.roundtrip (x : Std.Array Std.U8 256#usize) :
    RoundTrips bloom.Bloom.Insts.LibrlpEncodeRlpEncode
      bloom.Bloom.Insts.LibrlpDecodeRlpDecode x :=
  Librlp.Proofs.roundtrip AlloyBloom.encodes AlloyBloom.decodes (ArrayU8N.fits x)
    (by unfold maxPayload; scalar_tac) ((array_lawful _ _ x).mpr rfl)

/-- **`Bloom` is canonical.** -/
theorem AlloyBloom.canonical :
    IsCanonical bloom.Bloom.Insts.LibrlpEncodeRlpEncode
      bloom.Bloom.Insts.LibrlpDecodeRlpDecode :=
  Librlp.Proofs.canonical AlloyBloom.encodes AlloyBloom.decodes (array_lawful _).canonical

end Librlp.Proofs
