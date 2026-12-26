module
public import Librlp.Proofs.Alloy
public import Librlp.Proofs.Ruint
@[expose] public section

/-!
# The codecs behind the features `std`, `bytes`, `ethereum-types`, `arrayvec` and `smallvec`

* `Ipv4Addr` and `Ipv6Addr` are written as their octets, as `[u8; 4]` and `[u8; 16]`. `IpAddr` is
  the octets of either, read back by the length of the byte string.
* The hash types of `ethereum-types` are `[u8; N]` in the model, and are written as such.
* `Bytes`, `BytesMut` and `SmallVec<A>` of bytes are any byte string, as `Vec<u8>`.
* `ArrayVec<u8, N>` is a byte string of at most `N` bytes. Its decoder panics if `N` is `2^32` or
  more on a 64-bit target, so its theorems assume that `N` is below.
* `U256` of `primitive-types` is written as EthLib's `U256`, the scalar of its value.
-/

open Aeneas Aeneas.Std Result
open EthLib.Serialization.Rlp
open librlp
open Librlp.StdModel (byte u8 byteArray)

namespace Librlp.Proofs

variable {T : Type}

/-! ## Helpers -/

/-- A type whose methods write the slice `s x`, with the codec of that slice. -/
theorem sliceEncodes {c : Codec T} (inst : encode.RlpEncode T) (s : T → Slice Std.U8)
    (hc : ∀ x, c.toItem x = Spec.slice.toItem (s x)) (hlen : inst.ENCODED_LEN = ok none)
    (h1 : ∀ x, inst.encoded_length x = SliceU8.Insts.LibrlpEncodeRlpEncode.encoded_length (s x))
    (h2 : ∀ x b, inst.encode x b = SliceU8.Insts.LibrlpEncodeRlpEncode.encode (s x) b)
    (h3 : ∀ x out, inst.encode_to_vec x out =
      SliceU8.Insts.LibrlpEncodeRlpEncode.encode_to_vec (s x) out)
    (h4 : ∀ x out, inst.encode_to_slice x out =
      SliceU8.Insts.LibrlpEncodeRlpEncode.encode_to_slice (s x) out)
    (h6 : ∀ x, inst.to_rlp x = encode.RlpEncode.to_rlp.default inst x)
    (h7 : ∀ x out, inst.encode_into x out = encode.RlpEncode.encode_into.default inst x out) :
    Encodes c inst := by
  refine Encodes.of_provided ?_ ?_ ?_ ?_ ?_ h6 h7
  · intro x e hx he
    rw [h1]
    exact SliceU8.encodes.encoded_length _ e (by rw [← hc]; exact hx) he
  · intro x e _ _
    rw [hlen, WP.spec_ok]
    intro n h
    cases h
  · intro x e b hx hr
    rw [h2]
    exact SliceU8.encodes.encode _ e b (by rw [← hc]; exact hx) hr
  · intro x e out hx ho
    rw [h3]
    exact SliceU8.encodes.encode_to_vec _ e out (by rw [← hc]; exact hx) ho
  · intro x e out hx ho
    rw [h4]
    exact SliceU8.encodes.encode_to_slice _ e out (by rw [← hc]; exact hx) ho

/-- An implementation that only writes `encode` and `encoded_length`, and keeps the provided
methods for the rest. -/
theorem Encodes.of_encode {c : Codec T} {inst : encode.RlpEncode T}
    (hlen : inst.ENCODED_LEN = ok none)
    (encoded_length : ∀ x e, Enc (c.toItem x) e → e.length ≤ Usize.max →
      inst.encoded_length x ⦃ n => n.val = e.length ⦄)
    (encode_buf : ∀ x e b, Enc (c.toItem x) e → Room b e.length →
      inst.encode x b ⦃ b' => Appends b b' e ⦄)
    (h3 : ∀ x out, inst.encode_to_vec x out = encode.RlpEncode.encode_to_vec.default inst x out)
    (h4 : ∀ x out, inst.encode_to_slice x out =
      encode.RlpEncode.encode_to_slice.default inst x out)
    (h6 : ∀ x, inst.to_rlp x = encode.RlpEncode.to_rlp.default inst x)
    (h7 : ∀ x out, inst.encode_into x out = encode.RlpEncode.encode_into.default inst x out) :
    Encodes c inst := by
  have hvec : ∀ x e (out : alloc.vec.Vec Std.U8), Enc (c.toItem x) e →
      out.val.length + e.length ≤ Usize.max →
      inst.encode_to_vec x out ⦃ out' => out'.val = out.val ++ e ⦄ := by
    intro x e out he ho
    rw [h3]
    exact encode_to_vec_default.spec _ x e out ho fun b hb => encode_buf x e b he hb
  refine Encodes.of_provided encoded_length ?_ encode_buf hvec ?_ h6 h7
  · intro x e _ _
    rw [hlen, WP.spec_ok]
    intro n h
    cases h
  · intro x e out he ho
    have hmax : out.val.length ≤ Usize.max := out.property
    rw [h4]
    refine encode_to_slice_default.spec _ x e out ho ?_
    rw [h6]
    refine to_rlp_default.spec _ x e (encoded_length x e he (by omega)) ?_
    simpa using hvec x e (alloc.vec.Vec.new Std.U8) he (by simp; omega)

/-- The item of a `Vec<u8>` is that of its bytes as a slice. -/
theorem vecU8_toItem (v : alloc.vec.Vec Std.U8) :
    Spec.vecU8.toItem v = Spec.slice.toItem (alloc.vec.Vec.deref v) := by
  show Item.bytes (byteArray v.slice.val) = Item.bytes (byteArray (alloc.vec.Vec.deref v).val)
  rw [deref_val]
  rfl

/-- A byte string holds the `Vec<u8>` of its bytes. -/
theorem vecU8_ofItem (d : Slice Std.U8) :
    Spec.vecU8.ofItem (.bytes (byteArray d.val)) = .ok ⟨d⟩ := by
  show (fun s => (⟨s⟩ : alloc.vec.Vec Std.U8)) <$>
    Spec.slice.ofItem (.bytes (byteArray d.val)) = _
  rw [slice_ofItem]
  rfl

/-! ## The hash types of `ethereum-types`

Each one is `[u8; N]` in the model, so its codec is `Spec.array N`.
-/

/-- **`H32` encodes as EthLib's byte string of length 4.** -/
theorem H32.encodes :
    Encodes (Spec.array 4#usize)
      ethereum_types.hash.H32.Insts.LibrlpEncodeRlpEncode :=
  fixedEncodes _ _
    (by unfold ethereum_types.hash.H32.Insts.LibrlpEncodeRlpEncode.ENCODED_LEN; rfl)
    (fun _ => by
      simp [ethereum_types.hash.H32.Insts.LibrlpEncodeRlpEncode.encoded_length,
        _root_.ethereum_types.hash.H32.as_bytes])
    (fun _ _ => by
      simp [ethereum_types.hash.H32.Insts.LibrlpEncodeRlpEncode.encode,
        _root_.ethereum_types.hash.H32.as_bytes])
    (fun _ _ => by
      simp [ethereum_types.hash.H32.Insts.LibrlpEncodeRlpEncode.encode_to_vec,
        _root_.ethereum_types.hash.H32.as_bytes])
    (fun _ _ => by
      simp [ethereum_types.hash.H32.Insts.LibrlpEncodeRlpEncode.encode_to_slice,
        _root_.ethereum_types.hash.H32.as_bytes])
    (fun _ => rfl) (fun _ _ => rfl)

/-- **`H32` decodes as EthLib's byte string of length 4.** -/
theorem H32.decodes :
    Decodes (Spec.array 4#usize)
      ethereum_types.hash.H32.Insts.LibrlpDecodeRlpDecode := by
  intro buf
  show ethereum_types.hash.H32.Insts.LibrlpDecodeRlpDecode.decode buf ⦃ _ ⦄
  unfold ethereum_types.hash.H32.Insts.LibrlpDecodeRlpDecode.decode
  step with ArrayU8N.decodes 4#usize buf as ⟨ r, rest, hr ⟩
  cases r with
  | Ok v =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      _root_.ethereum_types.hash.H32.Insts.CoreConvertFromArrayU84.from]
    exact hr
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    exact hr

/-- **`H32` round-trips.** -/
theorem H32.roundtrip (x : Std.Array Std.U8 4#usize) :
    RoundTrips ethereum_types.hash.H32.Insts.LibrlpEncodeRlpEncode
      ethereum_types.hash.H32.Insts.LibrlpDecodeRlpDecode x :=
  Librlp.Proofs.roundtrip H32.encodes H32.decodes (ArrayU8N.fits x)
    (by unfold maxPayload; scalar_tac) ((array_lawful _ _ x).mpr rfl)

/-- **`H32` is canonical.** -/
theorem H32.canonical :
    IsCanonical ethereum_types.hash.H32.Insts.LibrlpEncodeRlpEncode
      ethereum_types.hash.H32.Insts.LibrlpDecodeRlpDecode :=
  Librlp.Proofs.canonical H32.encodes H32.decodes (array_lawful _).canonical

/-- **`H64` encodes as EthLib's byte string of length 8.** -/
theorem H64.encodes :
    Encodes (Spec.array 8#usize)
      ethereum_types.hash.H64.Insts.LibrlpEncodeRlpEncode :=
  fixedEncodes _ _
    (by unfold ethereum_types.hash.H64.Insts.LibrlpEncodeRlpEncode.ENCODED_LEN; rfl)
    (fun _ => by
      simp [ethereum_types.hash.H64.Insts.LibrlpEncodeRlpEncode.encoded_length,
        _root_.ethereum_types.hash.H64.as_bytes])
    (fun _ _ => by
      simp [ethereum_types.hash.H64.Insts.LibrlpEncodeRlpEncode.encode,
        _root_.ethereum_types.hash.H64.as_bytes])
    (fun _ _ => by
      simp [ethereum_types.hash.H64.Insts.LibrlpEncodeRlpEncode.encode_to_vec,
        _root_.ethereum_types.hash.H64.as_bytes])
    (fun _ _ => by
      simp [ethereum_types.hash.H64.Insts.LibrlpEncodeRlpEncode.encode_to_slice,
        _root_.ethereum_types.hash.H64.as_bytes])
    (fun _ => rfl) (fun _ _ => rfl)

/-- **`H64` decodes as EthLib's byte string of length 8.** -/
theorem H64.decodes :
    Decodes (Spec.array 8#usize)
      ethereum_types.hash.H64.Insts.LibrlpDecodeRlpDecode := by
  intro buf
  show ethereum_types.hash.H64.Insts.LibrlpDecodeRlpDecode.decode buf ⦃ _ ⦄
  unfold ethereum_types.hash.H64.Insts.LibrlpDecodeRlpDecode.decode
  step with ArrayU8N.decodes 8#usize buf as ⟨ r, rest, hr ⟩
  cases r with
  | Ok v =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      _root_.ethereum_types.hash.H64.Insts.CoreConvertFromArrayU88.from]
    exact hr
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    exact hr

/-- **`H64` round-trips.** -/
theorem H64.roundtrip (x : Std.Array Std.U8 8#usize) :
    RoundTrips ethereum_types.hash.H64.Insts.LibrlpEncodeRlpEncode
      ethereum_types.hash.H64.Insts.LibrlpDecodeRlpDecode x :=
  Librlp.Proofs.roundtrip H64.encodes H64.decodes (ArrayU8N.fits x)
    (by unfold maxPayload; scalar_tac) ((array_lawful _ _ x).mpr rfl)

/-- **`H64` is canonical.** -/
theorem H64.canonical :
    IsCanonical ethereum_types.hash.H64.Insts.LibrlpEncodeRlpEncode
      ethereum_types.hash.H64.Insts.LibrlpDecodeRlpDecode :=
  Librlp.Proofs.canonical H64.encodes H64.decodes (array_lawful _).canonical

/-- **`H128` encodes as EthLib's byte string of length 16.** -/
theorem H128.encodes :
    Encodes (Spec.array 16#usize)
      primitive_types.H128.Insts.LibrlpEncodeRlpEncode :=
  fixedEncodes _ _
    (by unfold primitive_types.H128.Insts.LibrlpEncodeRlpEncode.ENCODED_LEN; rfl)
    (fun _ => by
      simp [primitive_types.H128.Insts.LibrlpEncodeRlpEncode.encoded_length,
        _root_.primitive_types.H128.as_bytes])
    (fun _ _ => by
      simp [primitive_types.H128.Insts.LibrlpEncodeRlpEncode.encode,
        _root_.primitive_types.H128.as_bytes])
    (fun _ _ => by
      simp [primitive_types.H128.Insts.LibrlpEncodeRlpEncode.encode_to_vec,
        _root_.primitive_types.H128.as_bytes])
    (fun _ _ => by
      simp [primitive_types.H128.Insts.LibrlpEncodeRlpEncode.encode_to_slice,
        _root_.primitive_types.H128.as_bytes])
    (fun _ => rfl) (fun _ _ => rfl)

/-- **`H128` decodes as EthLib's byte string of length 16.** -/
theorem H128.decodes :
    Decodes (Spec.array 16#usize)
      primitive_types.H128.Insts.LibrlpDecodeRlpDecode := by
  intro buf
  show primitive_types.H128.Insts.LibrlpDecodeRlpDecode.decode buf ⦃ _ ⦄
  unfold primitive_types.H128.Insts.LibrlpDecodeRlpDecode.decode
  step with ArrayU8N.decodes 16#usize buf as ⟨ r, rest, hr ⟩
  cases r with
  | Ok v =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      _root_.primitive_types.H128.Insts.CoreConvertFromArrayU816.from]
    exact hr
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    exact hr

/-- **`H128` round-trips.** -/
theorem H128.roundtrip (x : Std.Array Std.U8 16#usize) :
    RoundTrips primitive_types.H128.Insts.LibrlpEncodeRlpEncode
      primitive_types.H128.Insts.LibrlpDecodeRlpDecode x :=
  Librlp.Proofs.roundtrip H128.encodes H128.decodes (ArrayU8N.fits x)
    (by unfold maxPayload; scalar_tac) ((array_lawful _ _ x).mpr rfl)

/-- **`H128` is canonical.** -/
theorem H128.canonical :
    IsCanonical primitive_types.H128.Insts.LibrlpEncodeRlpEncode
      primitive_types.H128.Insts.LibrlpDecodeRlpDecode :=
  Librlp.Proofs.canonical H128.encodes H128.decodes (array_lawful _).canonical

/-- **`H160` encodes as EthLib's byte string of length 20.** -/
theorem H160.encodes :
    Encodes (Spec.array 20#usize)
      primitive_types.H160.Insts.LibrlpEncodeRlpEncode :=
  fixedEncodes _ _
    (by unfold primitive_types.H160.Insts.LibrlpEncodeRlpEncode.ENCODED_LEN; rfl)
    (fun _ => by
      simp [primitive_types.H160.Insts.LibrlpEncodeRlpEncode.encoded_length,
        _root_.primitive_types.H160.as_bytes])
    (fun _ _ => by
      simp [primitive_types.H160.Insts.LibrlpEncodeRlpEncode.encode,
        _root_.primitive_types.H160.as_bytes])
    (fun _ _ => by
      simp [primitive_types.H160.Insts.LibrlpEncodeRlpEncode.encode_to_vec,
        _root_.primitive_types.H160.as_bytes])
    (fun _ _ => by
      simp [primitive_types.H160.Insts.LibrlpEncodeRlpEncode.encode_to_slice,
        _root_.primitive_types.H160.as_bytes])
    (fun _ => rfl) (fun _ _ => rfl)

/-- **`H160` decodes as EthLib's byte string of length 20.** -/
theorem H160.decodes :
    Decodes (Spec.array 20#usize)
      primitive_types.H160.Insts.LibrlpDecodeRlpDecode := by
  intro buf
  show primitive_types.H160.Insts.LibrlpDecodeRlpDecode.decode buf ⦃ _ ⦄
  unfold primitive_types.H160.Insts.LibrlpDecodeRlpDecode.decode
  step with ArrayU8N.decodes 20#usize buf as ⟨ r, rest, hr ⟩
  cases r with
  | Ok v =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      _root_.primitive_types.H160.Insts.CoreConvertFromArrayU820.from]
    exact hr
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    exact hr

/-- **`H160` round-trips.** -/
theorem H160.roundtrip (x : Std.Array Std.U8 20#usize) :
    RoundTrips primitive_types.H160.Insts.LibrlpEncodeRlpEncode
      primitive_types.H160.Insts.LibrlpDecodeRlpDecode x :=
  Librlp.Proofs.roundtrip H160.encodes H160.decodes (ArrayU8N.fits x)
    (by unfold maxPayload; scalar_tac) ((array_lawful _ _ x).mpr rfl)

/-- **`H160` is canonical.** -/
theorem H160.canonical :
    IsCanonical primitive_types.H160.Insts.LibrlpEncodeRlpEncode
      primitive_types.H160.Insts.LibrlpDecodeRlpDecode :=
  Librlp.Proofs.canonical H160.encodes H160.decodes (array_lawful _).canonical

/-- **`H256` encodes as EthLib's byte string of length 32.** -/
theorem H256.encodes :
    Encodes (Spec.array 32#usize)
      primitive_types.H256.Insts.LibrlpEncodeRlpEncode :=
  fixedEncodes _ _
    (by unfold primitive_types.H256.Insts.LibrlpEncodeRlpEncode.ENCODED_LEN; rfl)
    (fun _ => by
      simp [primitive_types.H256.Insts.LibrlpEncodeRlpEncode.encoded_length,
        _root_.primitive_types.H256.as_bytes])
    (fun _ _ => by
      simp [primitive_types.H256.Insts.LibrlpEncodeRlpEncode.encode,
        _root_.primitive_types.H256.as_bytes])
    (fun _ _ => by
      simp [primitive_types.H256.Insts.LibrlpEncodeRlpEncode.encode_to_vec,
        _root_.primitive_types.H256.as_bytes])
    (fun _ _ => by
      simp [primitive_types.H256.Insts.LibrlpEncodeRlpEncode.encode_to_slice,
        _root_.primitive_types.H256.as_bytes])
    (fun _ => rfl) (fun _ _ => rfl)

/-- **`H256` decodes as EthLib's byte string of length 32.** -/
theorem H256.decodes :
    Decodes (Spec.array 32#usize)
      primitive_types.H256.Insts.LibrlpDecodeRlpDecode := by
  intro buf
  show primitive_types.H256.Insts.LibrlpDecodeRlpDecode.decode buf ⦃ _ ⦄
  unfold primitive_types.H256.Insts.LibrlpDecodeRlpDecode.decode
  step with ArrayU8N.decodes 32#usize buf as ⟨ r, rest, hr ⟩
  cases r with
  | Ok v =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      _root_.primitive_types.H256.Insts.CoreConvertFromArrayU832.from]
    exact hr
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    exact hr

/-- **`H256` round-trips.** -/
theorem H256.roundtrip (x : Std.Array Std.U8 32#usize) :
    RoundTrips primitive_types.H256.Insts.LibrlpEncodeRlpEncode
      primitive_types.H256.Insts.LibrlpDecodeRlpDecode x :=
  Librlp.Proofs.roundtrip H256.encodes H256.decodes (ArrayU8N.fits x)
    (by unfold maxPayload; scalar_tac) ((array_lawful _ _ x).mpr rfl)

/-- **`H256` is canonical.** -/
theorem H256.canonical :
    IsCanonical primitive_types.H256.Insts.LibrlpEncodeRlpEncode
      primitive_types.H256.Insts.LibrlpDecodeRlpDecode :=
  Librlp.Proofs.canonical H256.encodes H256.decodes (array_lawful _).canonical

/-- **`H264` encodes as EthLib's byte string of length 33.** -/
theorem H264.encodes :
    Encodes (Spec.array 33#usize)
      ethereum_types.hash.H264.Insts.LibrlpEncodeRlpEncode :=
  fixedEncodes _ _
    (by unfold ethereum_types.hash.H264.Insts.LibrlpEncodeRlpEncode.ENCODED_LEN; rfl)
    (fun _ => by
      simp [ethereum_types.hash.H264.Insts.LibrlpEncodeRlpEncode.encoded_length,
        _root_.ethereum_types.hash.H264.as_bytes])
    (fun _ _ => by
      simp [ethereum_types.hash.H264.Insts.LibrlpEncodeRlpEncode.encode,
        _root_.ethereum_types.hash.H264.as_bytes])
    (fun _ _ => by
      simp [ethereum_types.hash.H264.Insts.LibrlpEncodeRlpEncode.encode_to_vec,
        _root_.ethereum_types.hash.H264.as_bytes])
    (fun _ _ => by
      simp [ethereum_types.hash.H264.Insts.LibrlpEncodeRlpEncode.encode_to_slice,
        _root_.ethereum_types.hash.H264.as_bytes])
    (fun _ => rfl) (fun _ _ => rfl)

/-- **`H264` decodes as EthLib's byte string of length 33.** -/
theorem H264.decodes :
    Decodes (Spec.array 33#usize)
      ethereum_types.hash.H264.Insts.LibrlpDecodeRlpDecode := by
  intro buf
  show ethereum_types.hash.H264.Insts.LibrlpDecodeRlpDecode.decode buf ⦃ _ ⦄
  unfold ethereum_types.hash.H264.Insts.LibrlpDecodeRlpDecode.decode
  step with ArrayU8N.decodes 33#usize buf as ⟨ r, rest, hr ⟩
  cases r with
  | Ok v =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      _root_.ethereum_types.hash.H264.Insts.CoreConvertFromArrayU833.from]
    exact hr
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    exact hr

/-- **`H264` round-trips.** -/
theorem H264.roundtrip (x : Std.Array Std.U8 33#usize) :
    RoundTrips ethereum_types.hash.H264.Insts.LibrlpEncodeRlpEncode
      ethereum_types.hash.H264.Insts.LibrlpDecodeRlpDecode x :=
  Librlp.Proofs.roundtrip H264.encodes H264.decodes (ArrayU8N.fits x)
    (by unfold maxPayload; scalar_tac) ((array_lawful _ _ x).mpr rfl)

/-- **`H264` is canonical.** -/
theorem H264.canonical :
    IsCanonical ethereum_types.hash.H264.Insts.LibrlpEncodeRlpEncode
      ethereum_types.hash.H264.Insts.LibrlpDecodeRlpDecode :=
  Librlp.Proofs.canonical H264.encodes H264.decodes (array_lawful _).canonical

/-- **`H512` encodes as EthLib's byte string of length 64.** -/
theorem H512.encodes :
    Encodes (Spec.array 64#usize)
      primitive_types.H512.Insts.LibrlpEncodeRlpEncode :=
  fixedEncodes _ _
    (by unfold primitive_types.H512.Insts.LibrlpEncodeRlpEncode.ENCODED_LEN; rfl)
    (fun _ => by
      simp [primitive_types.H512.Insts.LibrlpEncodeRlpEncode.encoded_length,
        _root_.primitive_types.H512.as_bytes])
    (fun _ _ => by
      simp [primitive_types.H512.Insts.LibrlpEncodeRlpEncode.encode,
        _root_.primitive_types.H512.as_bytes])
    (fun _ _ => by
      simp [primitive_types.H512.Insts.LibrlpEncodeRlpEncode.encode_to_vec,
        _root_.primitive_types.H512.as_bytes])
    (fun _ _ => by
      simp [primitive_types.H512.Insts.LibrlpEncodeRlpEncode.encode_to_slice,
        _root_.primitive_types.H512.as_bytes])
    (fun _ => rfl) (fun _ _ => rfl)

/-- **`H512` decodes as EthLib's byte string of length 64.** -/
theorem H512.decodes :
    Decodes (Spec.array 64#usize)
      primitive_types.H512.Insts.LibrlpDecodeRlpDecode := by
  intro buf
  show primitive_types.H512.Insts.LibrlpDecodeRlpDecode.decode buf ⦃ _ ⦄
  unfold primitive_types.H512.Insts.LibrlpDecodeRlpDecode.decode
  step with ArrayU8N.decodes 64#usize buf as ⟨ r, rest, hr ⟩
  cases r with
  | Ok v =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      _root_.primitive_types.H512.Insts.CoreConvertFromArrayU864.from]
    exact hr
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    exact hr

/-- **`H512` round-trips.** -/
theorem H512.roundtrip (x : Std.Array Std.U8 64#usize) :
    RoundTrips primitive_types.H512.Insts.LibrlpEncodeRlpEncode
      primitive_types.H512.Insts.LibrlpDecodeRlpDecode x :=
  Librlp.Proofs.roundtrip H512.encodes H512.decodes (ArrayU8N.fits x)
    (by unfold maxPayload; scalar_tac) ((array_lawful _ _ x).mpr rfl)

/-- **`H512` is canonical.** -/
theorem H512.canonical :
    IsCanonical primitive_types.H512.Insts.LibrlpEncodeRlpEncode
      primitive_types.H512.Insts.LibrlpDecodeRlpDecode :=
  Librlp.Proofs.canonical H512.encodes H512.decodes (array_lawful _).canonical

/-- **`H520` encodes as EthLib's byte string of length 65.** -/
theorem H520.encodes :
    Encodes (Spec.array 65#usize)
      ethereum_types.hash.H520.Insts.LibrlpEncodeRlpEncode :=
  fixedEncodes _ _
    (by unfold ethereum_types.hash.H520.Insts.LibrlpEncodeRlpEncode.ENCODED_LEN; rfl)
    (fun _ => by
      simp [ethereum_types.hash.H520.Insts.LibrlpEncodeRlpEncode.encoded_length,
        _root_.ethereum_types.hash.H520.as_bytes])
    (fun _ _ => by
      simp [ethereum_types.hash.H520.Insts.LibrlpEncodeRlpEncode.encode,
        _root_.ethereum_types.hash.H520.as_bytes])
    (fun _ _ => by
      simp [ethereum_types.hash.H520.Insts.LibrlpEncodeRlpEncode.encode_to_vec,
        _root_.ethereum_types.hash.H520.as_bytes])
    (fun _ _ => by
      simp [ethereum_types.hash.H520.Insts.LibrlpEncodeRlpEncode.encode_to_slice,
        _root_.ethereum_types.hash.H520.as_bytes])
    (fun _ => rfl) (fun _ _ => rfl)

/-- **`H520` decodes as EthLib's byte string of length 65.** -/
theorem H520.decodes :
    Decodes (Spec.array 65#usize)
      ethereum_types.hash.H520.Insts.LibrlpDecodeRlpDecode := by
  intro buf
  show ethereum_types.hash.H520.Insts.LibrlpDecodeRlpDecode.decode buf ⦃ _ ⦄
  unfold ethereum_types.hash.H520.Insts.LibrlpDecodeRlpDecode.decode
  step with ArrayU8N.decodes 65#usize buf as ⟨ r, rest, hr ⟩
  cases r with
  | Ok v =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      _root_.ethereum_types.hash.H520.Insts.CoreConvertFromArrayU865.from]
    exact hr
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    exact hr

/-- **`H520` round-trips.** -/
theorem H520.roundtrip (x : Std.Array Std.U8 65#usize) :
    RoundTrips ethereum_types.hash.H520.Insts.LibrlpEncodeRlpEncode
      ethereum_types.hash.H520.Insts.LibrlpDecodeRlpDecode x :=
  Librlp.Proofs.roundtrip H520.encodes H520.decodes (ArrayU8N.fits x)
    (by unfold maxPayload; scalar_tac) ((array_lawful _ _ x).mpr rfl)

/-- **`H520` is canonical.** -/
theorem H520.canonical :
    IsCanonical ethereum_types.hash.H520.Insts.LibrlpEncodeRlpEncode
      ethereum_types.hash.H520.Insts.LibrlpDecodeRlpDecode :=
  Librlp.Proofs.canonical H520.encodes H520.decodes (array_lawful _).canonical

/-- **`Bloom` encodes as EthLib's byte string of length 256.** -/
theorem EthBloom.encodes :
    Encodes (Spec.array 256#usize)
      ethbloom.Bloom.Insts.LibrlpEncodeRlpEncode :=
  fixedEncodes _ _
    (by unfold ethbloom.Bloom.Insts.LibrlpEncodeRlpEncode.ENCODED_LEN; rfl)
    (fun _ => by
      simp [ethbloom.Bloom.Insts.LibrlpEncodeRlpEncode.encoded_length,
        _root_.ethbloom.Bloom.as_bytes])
    (fun _ _ => by
      simp [ethbloom.Bloom.Insts.LibrlpEncodeRlpEncode.encode,
        _root_.ethbloom.Bloom.as_bytes])
    (fun _ _ => by
      simp [ethbloom.Bloom.Insts.LibrlpEncodeRlpEncode.encode_to_vec,
        _root_.ethbloom.Bloom.as_bytes])
    (fun _ _ => by
      simp [ethbloom.Bloom.Insts.LibrlpEncodeRlpEncode.encode_to_slice,
        _root_.ethbloom.Bloom.as_bytes])
    (fun _ => rfl) (fun _ _ => rfl)

/-- **`Bloom` decodes as EthLib's byte string of length 256.** -/
theorem EthBloom.decodes :
    Decodes (Spec.array 256#usize)
      ethbloom.Bloom.Insts.LibrlpDecodeRlpDecode := by
  intro buf
  show ethbloom.Bloom.Insts.LibrlpDecodeRlpDecode.decode buf ⦃ _ ⦄
  unfold ethbloom.Bloom.Insts.LibrlpDecodeRlpDecode.decode
  step with ArrayU8N.decodes 256#usize buf as ⟨ r, rest, hr ⟩
  cases r with
  | Ok v =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      _root_.ethbloom.Bloom.Insts.CoreConvertFromArrayU8256.from]
    exact hr
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    exact hr

/-- **`Bloom` round-trips.** -/
theorem EthBloom.roundtrip (x : Std.Array Std.U8 256#usize) :
    RoundTrips ethbloom.Bloom.Insts.LibrlpEncodeRlpEncode
      ethbloom.Bloom.Insts.LibrlpDecodeRlpDecode x :=
  Librlp.Proofs.roundtrip EthBloom.encodes EthBloom.decodes (ArrayU8N.fits x)
    (by unfold maxPayload; scalar_tac) ((array_lawful _ _ x).mpr rfl)

/-- **`Bloom` is canonical.** -/
theorem EthBloom.canonical :
    IsCanonical ethbloom.Bloom.Insts.LibrlpEncodeRlpEncode
      ethbloom.Bloom.Insts.LibrlpDecodeRlpDecode :=
  Librlp.Proofs.canonical EthBloom.encodes EthBloom.decodes (array_lawful _).canonical

/-! ## `Bytes`, `BytesMut` and `SmallVec<A>` of bytes -/

/-- **`Bytes` encodes as an EthLib byte string.** -/
theorem Bytes.encodes : Encodes Spec.bytesBytes bytes.bytes.Bytes.Insts.LibrlpEncodeRlpEncode :=
  sliceEncodes _ alloc.vec.Vec.deref vecU8_toItem (by simp [encode.RlpEncode.ENCODED_LEN.default])
    (fun _ => by
      simp [bytes.bytes.Bytes.Insts.LibrlpEncodeRlpEncode.encoded_length,
        _root_.bytes.bytes.Bytes.Insts.CoreConvertAsRefSliceU8.as_ref])
    (fun _ _ => by
      simp [bytes.bytes.Bytes.Insts.LibrlpEncodeRlpEncode.encode,
        _root_.bytes.bytes.Bytes.Insts.CoreConvertAsRefSliceU8.as_ref])
    (fun _ _ => by
      simp [bytes.bytes.Bytes.Insts.LibrlpEncodeRlpEncode.encode_to_vec,
        _root_.bytes.bytes.Bytes.Insts.CoreConvertAsRefSliceU8.as_ref])
    (fun _ _ => by
      simp [bytes.bytes.Bytes.Insts.LibrlpEncodeRlpEncode.encode_to_slice,
        _root_.bytes.bytes.Bytes.Insts.CoreConvertAsRefSliceU8.as_ref])
    (fun _ => rfl) (fun _ _ => rfl)

/-- **`Bytes` decodes as an EthLib byte string.** -/
theorem Bytes.decodes : Decodes Spec.bytesBytes bytes.bytes.Bytes.Insts.LibrlpDecodeRlpDecode := by
  intro buf
  show bytes.bytes.Bytes.Insts.LibrlpDecodeRlpDecode.decode buf ⦃ _ ⦄
  unfold bytes.bytes.Bytes.Insts.LibrlpDecodeRlpDecode.decode
  step with VecU8.decodes buf as ⟨ r, rest, hr ⟩
  cases r with
  | Ok v =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,
      _root_.bytes.bytes.Bytes.Insts.CoreConvertFromVecU8.from, bind_ok, WP.spec_ok]
    exact hr
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    exact hr

/-- **`Bytes` round-trips**, up to 1 GiB. -/
theorem Bytes.roundtrip (x : bytes.bytes.Bytes) (h : x.val.length + 9 ≤ maxPayload) :
    RoundTrips bytes.bytes.Bytes.Insts.LibrlpEncodeRlpEncode
      bytes.bytes.Bytes.Insts.LibrlpDecodeRlpDecode x :=
  Librlp.Proofs.roundtrip Bytes.encodes Bytes.decodes (VecU8.fits x) h ((vecU8_lawful _ x).mpr rfl)

/-- **`Bytes` is canonical.** -/
theorem Bytes.canonical :
    IsCanonical bytes.bytes.Bytes.Insts.LibrlpEncodeRlpEncode
      bytes.bytes.Bytes.Insts.LibrlpDecodeRlpDecode :=
  Librlp.Proofs.canonical Bytes.encodes Bytes.decodes vecU8_lawful.canonical

/-- **`BytesMut` encodes as an EthLib byte string.** -/
theorem BytesMut.encodes :
    Encodes Spec.bytesMut bytes.bytes_mut.BytesMut.Insts.LibrlpEncodeRlpEncode :=
  sliceEncodes _ alloc.vec.Vec.deref vecU8_toItem (by simp [encode.RlpEncode.ENCODED_LEN.default])
    (fun _ => by
      simp [bytes.bytes_mut.BytesMut.Insts.LibrlpEncodeRlpEncode.encoded_length,
        _root_.bytes.bytes_mut.BytesMut.Insts.CoreConvertAsRefSliceU8.as_ref])
    (fun _ _ => by
      simp [bytes.bytes_mut.BytesMut.Insts.LibrlpEncodeRlpEncode.encode,
        _root_.bytes.bytes_mut.BytesMut.Insts.CoreConvertAsRefSliceU8.as_ref])
    (fun _ _ => by
      simp [bytes.bytes_mut.BytesMut.Insts.LibrlpEncodeRlpEncode.encode_to_vec,
        _root_.bytes.bytes_mut.BytesMut.Insts.CoreConvertAsRefSliceU8.as_ref])
    (fun _ _ => by
      simp [bytes.bytes_mut.BytesMut.Insts.LibrlpEncodeRlpEncode.encode_to_slice,
        _root_.bytes.bytes_mut.BytesMut.Insts.CoreConvertAsRefSliceU8.as_ref])
    (fun _ => rfl) (fun _ _ => rfl)

/-- A `Vec` is the `Vec` of its bytes as a slice. -/
theorem vec_deref_eq (v : alloc.vec.Vec Std.U8) :
    (⟨alloc.vec.Vec.deref v⟩ : alloc.vec.Vec Std.U8) = v :=
  (alloc.vec.Vec.eq_iff _ _).mpr (deref_val v)

/-- **`BytesMut` decodes as an EthLib byte string.** -/
theorem BytesMut.decodes :
    Decodes Spec.bytesMut bytes.bytes_mut.BytesMut.Insts.LibrlpDecodeRlpDecode := by
  intro buf
  show bytes.bytes_mut.BytesMut.Insts.LibrlpDecodeRlpDecode.decode buf ⦃ _ ⦄
  unfold bytes.bytes_mut.BytesMut.Insts.LibrlpDecodeRlpDecode.decode
  step with VecU8.decodes buf as ⟨ r, rest, hr ⟩
  cases r with
  | Ok v =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, _root_.alloc.vec.Vec.as_slice,
      _root_.bytes.bytes_mut.BytesMut.Insts.CoreConvertFromSharedASliceU8.from, vec_deref_eq,
      bind_ok, WP.spec_ok]
    exact hr
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    exact hr

/-- **`BytesMut` round-trips**, up to 1 GiB. -/
theorem BytesMut.roundtrip (x : bytes.bytes_mut.BytesMut) (h : x.val.length + 9 ≤ maxPayload) :
    RoundTrips bytes.bytes_mut.BytesMut.Insts.LibrlpEncodeRlpEncode
      bytes.bytes_mut.BytesMut.Insts.LibrlpDecodeRlpDecode x :=
  Librlp.Proofs.roundtrip BytesMut.encodes BytesMut.decodes (VecU8.fits x) h
    ((vecU8_lawful _ x).mpr rfl)

/-- **`BytesMut` is canonical.** -/
theorem BytesMut.canonical :
    IsCanonical bytes.bytes_mut.BytesMut.Insts.LibrlpEncodeRlpEncode
      bytes.bytes_mut.BytesMut.Insts.LibrlpDecodeRlpDecode :=
  Librlp.Proofs.canonical BytesMut.encodes BytesMut.decodes vecU8_lawful.canonical

/-- **`SmallVec<A>` of bytes encodes as an EthLib byte string**, whatever its inline capacity. -/
theorem SmallVecU8.encodes {A : Type} (arr : smallvec.Array A Std.U8) :
    Encodes (Spec.smallVec A) (smallvec.SmallVecAU8.Insts.LibrlpEncodeRlpEncode arr) :=
  sliceEncodes _ alloc.vec.Vec.deref vecU8_toItem (by simp [encode.RlpEncode.ENCODED_LEN.default])
    (fun _ => by
      simp [smallvec.SmallVecAU8.Insts.LibrlpEncodeRlpEncode.encoded_length,
        _root_.smallvec.SmallVec.as_slice])
    (fun _ _ => by
      simp [smallvec.SmallVecAU8.Insts.LibrlpEncodeRlpEncode.encode,
        _root_.smallvec.SmallVec.as_slice])
    (fun _ _ => by
      simp [smallvec.SmallVecAU8.Insts.LibrlpEncodeRlpEncode.encode_to_vec,
        _root_.smallvec.SmallVec.as_slice])
    (fun _ _ => by
      simp [smallvec.SmallVecAU8.Insts.LibrlpEncodeRlpEncode.encode_to_slice,
        _root_.smallvec.SmallVec.as_slice])
    (fun _ => rfl) (fun _ _ => rfl)

/-- **`SmallVec<A>` of bytes decodes as an EthLib byte string**, whatever its inline capacity. -/
theorem SmallVecU8.decodes {A : Type} (arr : smallvec.Array A Std.U8) :
    Decodes (Spec.smallVec A) (smallvec.SmallVecAU8.Insts.LibrlpDecodeRlpDecode arr) := by
  intro buf
  show smallvec.SmallVecAU8.Insts.LibrlpDecodeRlpDecode.decode arr buf ⦃ _ ⦄
  unfold smallvec.SmallVecAU8.Insts.LibrlpDecodeRlpDecode.decode
  have hlist : ∀ xs v, (Spec.smallVec A).ofItem (.list xs) ≠ .ok v := by
    intro xs v h
    cases h
  step as ⟨ r, rest, hr ⟩
  cases r with
  | Err e =>
    reduce_try
    exact DecodePost.of_string_err hr hlist
  | Ok d =>
    reduce_try
    simp only [_root_.smallvec.SmallVec.from_slice, bind_ok, WP.spec_ok, WP.uncurry'_pair]
    refine DecodePost.of_string hr fun w => ?_
    show Spec.vecU8.ofItem _ = _ ↔ _
    rw [vecU8_ofItem]
    constructor <;> intro h <;> cases h <;> rfl

/-- **`SmallVec<A>` of bytes round-trips**, up to 1 GiB. -/
theorem SmallVecU8.roundtrip {A : Type} (arr : smallvec.Array A Std.U8)
    (x : smallvec.SmallVec A Std.U8) (h : x.val.length + 9 ≤ maxPayload) :
    RoundTrips (smallvec.SmallVecAU8.Insts.LibrlpEncodeRlpEncode arr)
      (smallvec.SmallVecAU8.Insts.LibrlpDecodeRlpDecode arr) x :=
  Librlp.Proofs.roundtrip (SmallVecU8.encodes arr) (SmallVecU8.decodes arr) (VecU8.fits x) h
    ((vecU8_lawful _ x).mpr rfl)

/-- **`SmallVec<A>` of bytes is canonical.** -/
theorem SmallVecU8.canonical {A : Type} (arr : smallvec.Array A Std.U8) :
    IsCanonical (smallvec.SmallVecAU8.Insts.LibrlpEncodeRlpEncode arr)
      (smallvec.SmallVecAU8.Insts.LibrlpDecodeRlpDecode arr) :=
  Librlp.Proofs.canonical (SmallVecU8.encodes arr) (SmallVecU8.decodes arr) vecU8_lawful.canonical

/-! ## `ArrayVec<u8, N>` -/

/-- Two `ArrayVec`s with the same items are equal. -/
theorem arrayVec_ext {N : Std.Usize} {a b : StdModel.ArrayVec Std.U8 N}
    (h : a.items.val = b.items.val) : a = b := by
  obtain ⟨sa, ha⟩ := a
  obtain ⟨sb, hb⟩ := b
  have : sa = sb := (Slice.eq_iff _ _).mpr h
  subst this
  rfl

/-- An item holds an `ArrayVec<u8, N>` exactly when it is the item of that `ArrayVec`. -/
theorem arrayVec_lawful (N : Std.Usize) : Lawful (Spec.arrayVec N) := by
  intro item x
  cases item with
  | list xs => constructor <;> intro h <;> cases h
  | bytes data =>
    constructor
    · intro h
      unfold Spec.arrayVec at h
      simp only [Item.toByteString, Bind.bind, Except.bind] at h
      split at h
      · cases h
        show Item.bytes (byteArray (Slice.from _ _).val) = _
        rw [Slice.from_val, ← eq_byteArray]
      · cases h
    · intro h
      cases h
      have hle : (byteArray (StdModel.ArrayVec.items x).val).size ≤ N.val := by
        rw [byteArray_size]
        exact x.len_le
      unfold Spec.arrayVec
      simp only [Item.toByteString, Bind.bind, Except.bind, hle, ↓reduceDIte]
      congr 1
      apply arrayVec_ext
      rw [Slice.from_val, byteArray_toList, map_u8_byte]

/-- **`ArrayVec<u8, N>` encodes as an EthLib byte string.** -/
theorem ArrayVecU8.encodes (N : Std.Usize) :
    Encodes (Spec.arrayVec N) (arrayvec.arrayvec.ArrayVecU8N.Insts.LibrlpEncodeRlpEncode N) :=
  sliceEncodes _ StdModel.ArrayVec.items (fun _ => rfl)
    (by simp [encode.RlpEncode.ENCODED_LEN.default])
    (fun _ => by
      simp [arrayvec.arrayvec.ArrayVecU8N.Insts.LibrlpEncodeRlpEncode.encoded_length,
        _root_.arrayvec.arrayvec.ArrayVec.as_slice])
    (fun _ _ => by
      simp [arrayvec.arrayvec.ArrayVecU8N.Insts.LibrlpEncodeRlpEncode.encode,
        _root_.arrayvec.arrayvec.ArrayVec.as_slice])
    (fun _ _ => by
      simp [arrayvec.arrayvec.ArrayVecU8N.Insts.LibrlpEncodeRlpEncode.encode_to_vec,
        _root_.arrayvec.arrayvec.ArrayVec.as_slice])
    (fun _ _ => by
      simp [arrayvec.arrayvec.ArrayVecU8N.Insts.LibrlpEncodeRlpEncode.encode_to_slice,
        _root_.arrayvec.arrayvec.ArrayVec.as_slice])
    (fun _ => rfl) (fun _ _ => rfl)

/-- **`ArrayVec<u8, N>` decodes as an EthLib byte string of at most `N` bytes**, for a capacity
below `2^32`: `ArrayVec::new` panics above it on a 64-bit target. -/
theorem ArrayVecU8.decodes (N : Std.Usize) (hN : N.val < 2 ^ 32) :
    Decodes (Spec.arrayVec N) (arrayvec.arrayvec.ArrayVecU8N.Insts.LibrlpDecodeRlpDecode N) := by
  intro buf
  show arrayvec.arrayvec.ArrayVecU8N.Insts.LibrlpDecodeRlpDecode.decode N buf ⦃ _ ⦄
  unfold arrayvec.arrayvec.ArrayVecU8N.Insts.LibrlpDecodeRlpDecode.decode
  have hlist : ∀ xs v, (Spec.arrayVec N).ofItem (.list xs) ≠ .ok v := by
    intro xs v h
    cases h
  have hof : ∀ (d : List Std.U8) (v : StdModel.ArrayVec Std.U8 N),
      (Spec.arrayVec N).ofItem (.bytes (byteArray d)) = .ok v ↔ v.items.val = d := by
    intro d v
    refine (arrayVec_lawful N _ v).trans ?_
    show Item.bytes (byteArray v.items.val) = .bytes (byteArray d) ↔ _
    rw [Item.bytes.injEq]
    exact ⟨byteArray_inj, fun h => by rw [h]⟩
  step as ⟨ r, rest, hr ⟩
  cases r with
  | Err e =>
    reduce_try
    exact DecodePost.of_string_err hr hlist
  | Ok d =>
    reduce_try
    have hdl := Slice.len_val d
    by_cases h1 : d.len > N
    · simp only [h1, ↓reduceIte]
      obtain ⟨a, ha⟩ := new_display_ok Usize.Insts.CoreFmtDisplay d.len
      obtain ⟨a1, ha1⟩ := new_display_ok Usize.Insts.CoreFmtDisplay N
      simp only [ha, ha1, bind_ok]
      obtain ⟨a2, ha2⟩ :=
        arguments_new_ok (Array.make 47#usize _ _) (Array.make 2#usize [a, a1] _)
      rw [ha2]
      simp only [bind_ok]
      obtain ⟨s, hs⟩ := format_ok a2
      simp only [hs, core.hint.must_use, bind_ok, WP.spec_ok, WP.uncurry'_pair]
      refine decode_of_string_bad hr fun v hv => ?_
      have hv' := (hof _ _).mp hv
      have := v.len_le
      have h1' : d.len.val > N.val := h1
      rw [hdl, Slice.length, ← hv'] at h1'
      omega
    · simp only [h1, ↓reduceIte]
      have hle : d.val.length ≤ N.val := by
        have : ¬ d.len.val > N.val := h1
        rw [hdl, Slice.length] at this
        omega
      have hnew : ¬ (32 < System.Platform.numBits ∧ 2 ^ 32 ≤ N.val) := by omega
      simp only [_root_.arrayvec.arrayvec.ArrayVec.new, StdModel.arrayvec_new, hnew, ↓reduceIte,
        bind_ok]
      have htry : _root_.arrayvec.arrayvec.ArrayVec.try_extend_from_slice core.marker.CopyU8
          (⟨Slice.from [] (by simp), by simp⟩ : StdModel.ArrayVec Std.U8 N) d
          ⦃ r a => r = .Ok () ∧ a.items.val = d.val ⦄ := by
        have hfit : ¬ N.val - (Slice.from ([] : List Std.U8) (by simp)).val.length
            < d.val.length := by
          simp only [Slice.from_val, List.length_nil]
          omega
        simp only [_root_.arrayvec.arrayvec.ArrayVec.try_extend_from_slice,
          StdModel.arrayvec_try_extend_from_slice, hfit, ↓reduceDIte, WP.spec_ok]
        simp [Slice.from_val]
      step with htry as ⟨ r1, arr1, hr1, harr ⟩
      subst hr1
      simp only [core.result.Result.map_err, bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
        WP.spec_ok, WP.uncurry'_pair]
      exact decode_of_string hr ((hof _ _).mpr harr)

/-- **`ArrayVec<u8, N>` round-trips**, up to 1 GiB, for a capacity below `2^32`. -/
theorem ArrayVecU8.roundtrip (N : Std.Usize) (hN : N.val < 2 ^ 32)
    (x : arrayvec.arrayvec.ArrayVec Std.U8 N) (h : x.items.val.length + 9 ≤ maxPayload) :
    RoundTrips (arrayvec.arrayvec.ArrayVecU8N.Insts.LibrlpEncodeRlpEncode N)
      (arrayvec.arrayvec.ArrayVecU8N.Insts.LibrlpDecodeRlpDecode N) x :=
  Librlp.Proofs.roundtrip (ArrayVecU8.encodes N) (ArrayVecU8.decodes N hN)
    (fits_bytes x.items.val rfl (Nat.lt_of_le_of_lt x.items.property usize_max_lt)) h
    ((arrayVec_lawful N _ x).mpr rfl)

/-- **`ArrayVec<u8, N>` is canonical**, for a capacity below `2^32`. -/
theorem ArrayVecU8.canonical (N : Std.Usize) (hN : N.val < 2 ^ 32) :
    IsCanonical (arrayvec.arrayvec.ArrayVecU8N.Insts.LibrlpEncodeRlpEncode N)
      (arrayvec.arrayvec.ArrayVecU8N.Insts.LibrlpDecodeRlpDecode N) :=
  Librlp.Proofs.canonical (ArrayVecU8.encodes N) (ArrayVecU8.decodes N hN)
    (arrayVec_lawful N).canonical

/-! ## `Ipv4Addr`, `Ipv6Addr` and `IpAddr` -/

/-- **`Ipv4Addr` encodes as EthLib's byte string of length 4.** -/
theorem Ipv4Addr.encodes :
    Encodes Spec.ipv4 core.net.ip_addr.Ipv4Addr.Insts.LibrlpEncodeRlpEncode :=
  Encodes.of_encode (by simp [encode.RlpEncode.ENCODED_LEN.default])
    (fun x e he hl => by
      show core.net.ip_addr.Ipv4Addr.Insts.LibrlpEncodeRlpEncode.encoded_length x ⦃ _ ⦄
      simp only [core.net.ip_addr.Ipv4Addr.Insts.LibrlpEncodeRlpEncode.encoded_length,
        _root_.core.net.ip_addr.Ipv4Addr.octets, bind_ok]
      exact (ArrayU8N.encodes 4#usize).encoded_length x e he hl)
    (fun x e b he hb => by
      show core.net.ip_addr.Ipv4Addr.Insts.LibrlpEncodeRlpEncode.encode x b ⦃ _ ⦄
      simp only [core.net.ip_addr.Ipv4Addr.Insts.LibrlpEncodeRlpEncode.encode,
        _root_.core.net.ip_addr.Ipv4Addr.octets, bind_ok]
      exact (ArrayU8N.encodes 4#usize).encode x e b he hb)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)

/-- **`Ipv4Addr` decodes as EthLib's byte string of length 4.** -/
theorem Ipv4Addr.decodes :
    Decodes Spec.ipv4 core.net.ip_addr.Ipv4Addr.Insts.LibrlpDecodeRlpDecode := by
  intro buf
  show core.net.ip_addr.Ipv4Addr.Insts.LibrlpDecodeRlpDecode.decode buf ⦃ _ ⦄
  unfold core.net.ip_addr.Ipv4Addr.Insts.LibrlpDecodeRlpDecode.decode
  step with ArrayU8N.decodes 4#usize buf as ⟨ r, rest, hr ⟩
  cases r with
  | Ok v =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      _root_.core.net.ip_addr.Ipv4Addr.Insts.CoreConvertFromArrayU84.from]
    exact hr
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    exact hr

/-- **`Ipv4Addr` round-trips.** -/
theorem Ipv4Addr.roundtrip (x : core.net.ip_addr.Ipv4Addr) :
    RoundTrips core.net.ip_addr.Ipv4Addr.Insts.LibrlpEncodeRlpEncode
      core.net.ip_addr.Ipv4Addr.Insts.LibrlpDecodeRlpDecode x :=
  Librlp.Proofs.roundtrip Ipv4Addr.encodes Ipv4Addr.decodes (ArrayU8N.fits x)
    (by unfold maxPayload; scalar_tac) ((array_lawful _ _ x).mpr rfl)

/-- **`Ipv4Addr` is canonical.** -/
theorem Ipv4Addr.canonical :
    IsCanonical core.net.ip_addr.Ipv4Addr.Insts.LibrlpEncodeRlpEncode
      core.net.ip_addr.Ipv4Addr.Insts.LibrlpDecodeRlpDecode :=
  Librlp.Proofs.canonical Ipv4Addr.encodes Ipv4Addr.decodes (array_lawful _).canonical

/-- **`Ipv6Addr` encodes as EthLib's byte string of length 16.** -/
theorem Ipv6Addr.encodes :
    Encodes Spec.ipv6 core.net.ip_addr.Ipv6Addr.Insts.LibrlpEncodeRlpEncode :=
  Encodes.of_encode (by simp [encode.RlpEncode.ENCODED_LEN.default])
    (fun x e he hl => by
      show core.net.ip_addr.Ipv6Addr.Insts.LibrlpEncodeRlpEncode.encoded_length x ⦃ _ ⦄
      simp only [core.net.ip_addr.Ipv6Addr.Insts.LibrlpEncodeRlpEncode.encoded_length,
        _root_.core.net.ip_addr.Ipv6Addr.octets, bind_ok]
      exact (ArrayU8N.encodes 16#usize).encoded_length x e he hl)
    (fun x e b he hb => by
      show core.net.ip_addr.Ipv6Addr.Insts.LibrlpEncodeRlpEncode.encode x b ⦃ _ ⦄
      simp only [core.net.ip_addr.Ipv6Addr.Insts.LibrlpEncodeRlpEncode.encode,
        _root_.core.net.ip_addr.Ipv6Addr.octets, bind_ok]
      exact (ArrayU8N.encodes 16#usize).encode x e b he hb)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)

/-- **`Ipv6Addr` decodes as EthLib's byte string of length 16.** -/
theorem Ipv6Addr.decodes :
    Decodes Spec.ipv6 core.net.ip_addr.Ipv6Addr.Insts.LibrlpDecodeRlpDecode := by
  intro buf
  show core.net.ip_addr.Ipv6Addr.Insts.LibrlpDecodeRlpDecode.decode buf ⦃ _ ⦄
  unfold core.net.ip_addr.Ipv6Addr.Insts.LibrlpDecodeRlpDecode.decode
  step with ArrayU8N.decodes 16#usize buf as ⟨ r, rest, hr ⟩
  cases r with
  | Ok v =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      _root_.core.net.ip_addr.Ipv6Addr.Insts.CoreConvertFromArrayU816.from]
    exact hr
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    exact hr

/-- **`Ipv6Addr` round-trips.** -/
theorem Ipv6Addr.roundtrip (x : core.net.ip_addr.Ipv6Addr) :
    RoundTrips core.net.ip_addr.Ipv6Addr.Insts.LibrlpEncodeRlpEncode
      core.net.ip_addr.Ipv6Addr.Insts.LibrlpDecodeRlpDecode x :=
  Librlp.Proofs.roundtrip Ipv6Addr.encodes Ipv6Addr.decodes (ArrayU8N.fits x)
    (by unfold maxPayload; scalar_tac) ((array_lawful _ _ x).mpr rfl)

/-- **`Ipv6Addr` is canonical.** -/
theorem Ipv6Addr.canonical :
    IsCanonical core.net.ip_addr.Ipv6Addr.Insts.LibrlpEncodeRlpEncode
      core.net.ip_addr.Ipv6Addr.Insts.LibrlpDecodeRlpDecode :=
  Librlp.Proofs.canonical Ipv6Addr.encodes Ipv6Addr.decodes (array_lawful _).canonical

/-- **`IpAddr` encodes as the octets of its address.** -/
theorem IpAddr.encodes : Encodes Spec.ipAddr core.net.ip_addr.IpAddr.Insts.LibrlpEncodeRlpEncode :=
  Encodes.of_encode (by simp [encode.RlpEncode.ENCODED_LEN.default])
    (fun x e he hl => by
      cases x with
      | V4 a => exact Ipv4Addr.encodes.encoded_length a e he hl
      | V6 a => exact Ipv6Addr.encodes.encoded_length a e he hl)
    (fun x e b he hb => by
      cases x with
      | V4 a => exact Ipv4Addr.encodes.encode a e b he hb
      | V6 a => exact Ipv6Addr.encodes.encode a e b he hb)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)

/-- The `IpAddr` of a byte string, by its length. -/
theorem ipAddr_ofItem_bytes (d : List Std.U8) :
    Spec.ipAddr.ofItem (.bytes (byteArray d)) =
      if d.length = 4 then .V4 <$> (Spec.array 4#usize).ofItem (.bytes (byteArray d))
      else if d.length = 16 then .V6 <$> (Spec.array 16#usize).ofItem (.bytes (byteArray d))
      else .error (.wrongLength 16 d.length) := by
  unfold Spec.ipAddr
  simp only [Item.toByteString, Bind.bind, Except.bind, byteArray_size]
  rfl

/-- A list holds no `IpAddr`. -/
theorem ipAddr_list (xs : List Item) (v : core.net.ip_addr.IpAddr) :
    Spec.ipAddr.ofItem (.list xs) ≠ .ok v := by
  intro h
  cases h

/-- A map by an injective function hits `f a` exactly at `a`. -/
theorem map_eq_ok_iff {α β : Type} {f : α → β} (hf : Function.Injective f)
    (m : Except RlpError α) (a : α) : f <$> m = .ok (f a) ↔ m = .ok a := by
  cases m with
  | error e => constructor <;> intro h <;> cases h
  | ok b =>
    constructor
    · intro h
      have h' : f b = f a := Except.ok.inj h
      rw [hf h']
    · intro h
      cases h
      rfl

/-- An item that holds an `IpAddr` is a byte string of 4 or 16 bytes, so its header says so. -/
theorem ipAddr_item {x : Item} {e : List Std.U8} {v : core.net.ip_addr.IpAddr} (t : List Std.U8)
    (hx : Enc x e) (hv : Spec.ipAddr.ofItem x = .ok v) :
    ∃ d, x = .bytes (byteArray d) ∧ (d.length = 4 ∨ d.length = 16) ∧
      headL (e ++ t) = .ok (false, (hdr .bytes d.length).length, d.length) := by
  rcases hx.cases with ⟨d, rfl, -, rfl⟩ | ⟨xs, p, rfl, -⟩
  · rw [ipAddr_ofItem_bytes] at hv
    have h416 : d.length = 4 ∨ d.length = 16 := by
      split_ifs at hv with h4 h16
      · exact .inl h4
      · exact .inr h16
    refine ⟨d, rfl, h416, headL_strEnc (isLow_of_length_ne (by omega)) ?_ t⟩
    unfold maxPayload
    omega
  · exact absurd hv (ipAddr_list _ _)

/-- An item holds an `IpAddr` exactly when it is the item of that address. -/
theorem ipAddr_lawful : Lawful Spec.ipAddr := by
  intro item v
  cases item with
  | list xs =>
    constructor
    · intro h
      exact absurd h (ipAddr_list _ _)
    · intro h
      cases v <;> cases h
  | bytes data =>
    rw [eq_byteArray data, ipAddr_ofItem_bytes]
    cases v with
    | V4 a =>
      have ha : a.val.length = 4 := a.property
      show _ ↔ Item.bytes (byteArray a.val) = _
      rw [Item.bytes.injEq]
      split_ifs with h4 h16
      · rw [map_eq_ok_iff (fun _ _ h => by cases h; rfl), array_lawful]
        exact ⟨Item.bytes.inj, congrArg Item.bytes⟩
      · constructor
        · intro h
          simp only [Functor.map, Except.map] at h
          split at h <;> cases h
        · intro h
          rw [← byteArray_inj h] at h4
          exact absurd ha h4
      · constructor
        · intro h
          cases h
        · intro h
          rw [← byteArray_inj h] at h4
          exact absurd ha h4
    | V6 a =>
      have ha : a.val.length = 16 := a.property
      show _ ↔ Item.bytes (byteArray a.val) = _
      rw [Item.bytes.injEq]
      split_ifs with h4 h16
      · constructor
        · intro h
          simp only [Functor.map, Except.map] at h
          split at h <;> cases h
        · intro h
          rw [← byteArray_inj h] at h4
          omega
      · rw [map_eq_ok_iff (fun _ _ h => by cases h; rfl), array_lawful]
        exact ⟨Item.bytes.inj, congrArg Item.bytes⟩
      · constructor
        · intro h
          cases h
        · intro h
          rw [← byteArray_inj h] at h16
          exact absurd ha h16

/-- **`IpAddr` decodes as a byte string of 4 or 16 bytes**, read back by its length. -/
theorem IpAddr.decodes :
    Decodes Spec.ipAddr core.net.ip_addr.IpAddr.Insts.LibrlpDecodeRlpDecode := by
  intro buf
  show core.net.ip_addr.IpAddr.Insts.LibrlpDecodeRlpDecode.decode buf ⦃ _ ⦄
  unfold core.net.ip_addr.IpAddr.Insts.LibrlpDecodeRlpDecode.decode
  step as ⟨ r, rest0, hr ⟩
  unfold HeadPost at hr
  match hh : headL buf.val with
  | .error e =>
    rw [hh] at hr
    obtain ⟨rfl, -⟩ := hr
    reduce_try
    intro x e' t v hx ht _ hv
    obtain ⟨d, -, -, hd⟩ := ipAddr_item t hx hv
    rw [← ht, hh] at hd
    cases hd
  | .ok (list, k, len) =>
    rw [hh] at hr
    obtain ⟨h, rfl, hlist, hlen, -⟩ := hr
    reduce_try
    cases list with
    | true =>
      simp only [hlist, ↓reduceIte, WP.spec_ok]
      intro x e' t v hx ht _ hv
      obtain ⟨d, -, -, hd⟩ := ipAddr_item t hx hv
      rw [← ht, hh] at hd
      simp at hd
    | false =>
      simp only [hlist, Bool.false_eq_true, ↓reduceIte]
      -- Every item that holds an address has a payload of the length of its header.
      have hlen' : ∀ x e' t v, Enc x e' → buf.val = e' ++ t → Spec.ipAddr.ofItem x = .ok v →
          ∃ d, x = .bytes (byteArray d) ∧ d.length = len := by
        intro x e' t v hx ht hv
        obtain ⟨d, hd, -, hd'⟩ := ipAddr_item t hx hv
        rw [← ht, hh] at hd'
        simp only [Except.ok.injEq, Prod.mk.injEq] at hd'
        exact ⟨d, hd, hd'.2.2.symm⟩
      split
      · rename_i h4
        rw [hlen] at h4
        step with ArrayU8N.decodes 4#usize buf as ⟨ r1, rest1, hr1 ⟩
        cases r1 with
        | Ok a =>
          reduce_try
          simp only [_root_.core.net.ip_addr.Ipv4Addr.Insts.CoreConvertFromArrayU84.from, bind_ok,
            WP.spec_ok]
          obtain ⟨x, e', hx, hl, hle, hof⟩ := hr1
          refine ⟨x, e', hx, hl, hle, ?_⟩
          have hx' := (array_lawful _ x a).mp hof
          subst hx'
          have ha : a.val.length = 4 := a.property
          show Spec.ipAddr.ofItem (.bytes (byteArray a.val)) = _
          simp only [ipAddr_ofItem_bytes, ha, ↓reduceIte]
          rw [show Item.bytes (byteArray a.val) = (Spec.array 4#usize).toItem a from rfl, hof]
          rfl
        | Err e2 =>
          reduce_try
          intro x e' t v hx ht hle hv
          obtain ⟨d, rfl, hd⟩ := hlen' x e' t v hx ht hv
          simp only [ipAddr_ofItem_bytes, hd.trans h4, ↓reduceIte] at hv
          match hq : (Spec.array 4#usize).ofItem (.bytes (byteArray d)) with
          | .ok a => exact hr1 _ e' t a hx ht hle hq
          | .error _ =>
            rw [hq] at hv
            cases hv
      · rename_i h16
        rw [hlen] at h16
        step with ArrayU8N.decodes 16#usize buf as ⟨ r1, rest1, hr1 ⟩
        cases r1 with
        | Ok a =>
          reduce_try
          simp only [_root_.core.net.ip_addr.Ipv6Addr.Insts.CoreConvertFromArrayU816.from, bind_ok,
            WP.spec_ok]
          obtain ⟨x, e', hx, hl, hle, hof⟩ := hr1
          refine ⟨x, e', hx, hl, hle, ?_⟩
          have hx' := (array_lawful _ x a).mp hof
          subst hx'
          have ha : a.val.length = 16 := a.property
          show Spec.ipAddr.ofItem (.bytes (byteArray a.val)) = _
          simp only [ipAddr_ofItem_bytes, ha, show ¬ (16 = 4) by decide, ↓reduceIte]
          rw [show Item.bytes (byteArray a.val) = (Spec.array 16#usize).toItem a from rfl, hof]
          rfl
        | Err e2 =>
          reduce_try
          intro x e' t v hx ht hle hv
          obtain ⟨d, rfl, hd⟩ := hlen' x e' t v hx ht hv
          simp only [ipAddr_ofItem_bytes, hd.trans h16, ↓reduceIte] at hv
          match hq : (Spec.array 16#usize).ofItem (.bytes (byteArray d)) with
          | .ok a => exact hr1 _ e' t a hx ht hle hq
          | .error _ =>
            rw [hq] at hv
            cases hv
      · rename_i h4 h16
        rw [hlen] at h4 h16
        simp only [alloc.string.String.Insts.CoreConvertFromShared0Str.from, string_of_toStr,
          bind_ok, WP.spec_ok]
        intro x e' t v hx ht _ hv
        obtain ⟨d, rfl, hd⟩ := hlen' x e' t v hx ht hv
        have hd4 : ¬ d.length = 4 := fun h => h4 (hd.symm.trans h)
        have hd16 : ¬ d.length = 16 := fun h => h16 (hd.symm.trans h)
        simp only [ipAddr_ofItem_bytes, hd4, hd16, ↓reduceIte] at hv
        cases hv

/-- **`IpAddr` round-trips.** -/
theorem IpAddr.roundtrip (x : core.net.ip_addr.IpAddr) :
    RoundTrips core.net.ip_addr.IpAddr.Insts.LibrlpEncodeRlpEncode
      core.net.ip_addr.IpAddr.Insts.LibrlpDecodeRlpDecode x := by
  have hof := (ipAddr_lawful _ x).mpr rfl
  cases x with
  | V4 a =>
    have ha : a.val.length = 4 := a.property
    exact Librlp.Proofs.roundtrip IpAddr.encodes IpAddr.decodes
      (fits_bytes (c := Spec.ipAddr) (x := .V4 a) a.val rfl (by omega))
      (by unfold maxPayload; omega) hof
  | V6 a =>
    have ha : a.val.length = 16 := a.property
    exact Librlp.Proofs.roundtrip IpAddr.encodes IpAddr.decodes
      (fits_bytes (c := Spec.ipAddr) (x := .V6 a) a.val rfl (by omega))
      (by unfold maxPayload; omega) hof

/-- **`IpAddr` is canonical.** -/
theorem IpAddr.canonical :
    IsCanonical core.net.ip_addr.IpAddr.Insts.LibrlpEncodeRlpEncode
      core.net.ip_addr.IpAddr.Insts.LibrlpDecodeRlpDecode :=
  Librlp.Proofs.canonical IpAddr.encodes IpAddr.decodes ipAddr_lawful.canonical

/-! ## `U256` of `primitive-types` -/

/-- The loop of `position` in `trim_leading_zeros`, from index `i`: it stops at `m`, the first byte
that is not zero, or at the end. -/
theorem trim_position (s : Slice Std.U8) (m : Nat) (hm : m ≤ s.val.length)
    (hz : ∀ j (h : j < m), s.val[j]'(by omega) = 0#u8)
    (hnz : ∀ h : m < s.val.length, s.val[m] ≠ 0#u8) (d : Nat) :
    ∀ i, m - i = d → i ≤ m → ∃ o it, StdModel.slice_iter_position_from
      types.trim_leading_zeros.closure.Insts.CoreOpsFunctionFnMutTupleShared1U8Bool
        ⟨s, i⟩ () i = ok (o, it) ∧ (core.option.Option.unwrap_or o s.len).val = m := by
  induction d with
  | zero =>
    intro i hd hi
    have : i = m := by omega
    subst this
    rw [StdModel.slice_iter_position_from]
    by_cases h : i < s.val.length
    · have hne : (s.val[i] != 0#u8) = true := by simpa using hnz h
      simp only [h, ↓reduceDIte,
        types.trim_leading_zeros.closure.Insts.CoreOpsFunctionFnMutTupleShared1U8Bool.call_mut,
        bind_ok, hne]
      refine ⟨_, _, rfl, ?_⟩
      show (BitVec.ofNat System.Platform.numBits i).toNat = i
      have := s.property
      rw [BitVec.toNat_ofNat]
      apply Nat.mod_eq_of_lt
      have : Usize.max < 2 ^ System.Platform.numBits := by rw [← usize_size]; scalar_tac
      omega
    · simp only [h, ↓reduceDIte]
      refine ⟨_, _, rfl, ?_⟩
      show s.len.val = i
      rw [Slice.len_val, Slice.length]
      omega
  | succ d ih =>
    intro i hd hi
    have hil : i < s.val.length := by omega
    rw [StdModel.slice_iter_position_from]
    have hzero : (s.val[i] != 0#u8) = false := by simp [hz i (by omega)]
    simp only [hil, ↓reduceDIte,
      types.trim_leading_zeros.closure.Insts.CoreOpsFunctionFnMutTupleShared1U8Bool.call_mut,
      bind_ok, hzero]
    exact ih (i + 1) (by omega) (by omega)

/-- **`trim_leading_zeros` drops the zeros in front**, up to `m`, the first byte that is not
zero. -/
theorem trim_leading_zeros.spec (s : Slice Std.U8) (m : Nat) (hm : m ≤ s.val.length)
    (hz : ∀ j (h : j < m), s.val[j]'(by omega) = 0#u8)
    (hnz : ∀ h : m < s.val.length, s.val[m] ≠ 0#u8) :
    types.trim_leading_zeros s ⦃ t => t.val = s.val.drop m ⦄ := by
  unfold types.trim_leading_zeros
  obtain ⟨o, it, hp, ho⟩ := trim_position s m hm hz hnz m 0 (by omega) (by omega)
  have hp' : _root_.core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.position
      types.trim_leading_zeros.closure.Insts.CoreOpsFunctionFnMutTupleShared1U8Bool ⟨s, 0⟩ ()
      ⦃ o _ => (core.option.Option.unwrap_or o s.len).val = m ⦄ := by
    simp only [_root_.core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.position,
      StdModel.slice_iter_position, hp, WP.spec_ok, WP.uncurry'_pair]
    exact ho
  simp only [core.slice.Slice.iter, bind_ok]
  step with hp' as ⟨ o', it', ho' ⟩
  simp only [lift, bind_ok]
  unfold core.slice.index.SliceIndexRangeFromUsizeSlice.index
  have : (core.option.Option.unwrap_or o' s.len).val ≤ s.length := by
    rw [ho', Slice.length]
    exact hm
  simp only [this, ↓reduceIte, WP.spec_ok]
  simp [Slice.drop, ho']

/-- The bytes of `beBytes` are the digits of `beDigits`. -/
theorem beBytes_eq (k n : Nat) : StdModel.beBytes k n = beDigits k n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [StdModel.beBytes, beDigits, ih]
    rfl

/-- The value of a `U256`, below `2^256`. -/
theorem u256_lt (x : primitive_types.U256) : StdModel.limbsValue x.val < 2 ^ 256 := by
  have h := limbsValue_lt x.val
  rwa [show x.val.length = 4 from x.property] at h

/-- The digits of a `U256`, as a slice. -/
def u256Digits (x : primitive_types.U256) : Slice Std.U8 :=
  Slice.from (digits (StdModel.limbsValue x.val)) (by
    have h := digits_length_le_bits (u256_lt x)
    have : 32 ≤ Usize.max := by scalar_tac
    omega)

/-- The 32 bytes of a number below `2^256`, trimmed, are its digits. -/
theorem trim_beBytes (n : Nat) (hn : n < 2 ^ 256) (h : (StdModel.beBytes 32 n).length = 32) :
    types.trim_leading_zeros (Std.Array.to_slice (Std.Array.make 32#usize
      (StdModel.beBytes 32 n) h)) ⦃ t => t.val = digits n ⦄ := by
  obtain ⟨k, hk⟩ : ∃ k, (digits n).length = k := ⟨_, rfl⟩
  have hk32 : k ≤ 32 := by
    have := digits_length_le_bits hn
    omega
  have hv : (Std.Array.to_slice (Std.Array.make 32#usize (StdModel.beBytes 32 n) h)).val =
      beDigits 32 n := by
    rw [Array.val_to_slice, Array.make_val, beBytes_eq]
  have hlen : (beDigits 32 n).length = 32 := beDigits_length _ _
  have hlt : n < 256 ^ k := by
    by_cases h0 : n = 0
    · rw [h0]
      positivity
    · rw [← hk]
      exact (hasDigits_digits h0).2.2
  have hspec := trim_leading_zeros.spec _ (32 - k) (by rw [hv, hlen]; omega)
    (fun j hj => by
      simp only [hv]
      rw [beDigits_getElem 32 n j (by omega)]
      have : n / 256 ^ (32 - 1 - j) = 0 := by
        apply Nat.div_eq_of_lt
        exact Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (by omega))
      rw [this]
      rfl)
    (fun h => by
      simp only [hv]
      rw [hv, hlen] at h
      rw [beDigits_getElem 32 n (32 - k) h]
      have h0 : n ≠ 0 := fun h0 => by
        rw [h0, digits_zero] at hk
        simp at hk
        omega
      obtain ⟨h1, hlo, hhi⟩ := hasDigits_digits h0
      rw [hk] at h1 hlo
      rw [show 32 - 1 - (32 - k) = k - 1 by omega]
      intro hq
      have hq' : (ofNat8 (n / 256 ^ (k - 1))).val = 0 := by rw [hq]; rfl
      rw [ofNat8_val] at hq'
      have hlt' : n / 256 ^ (k - 1) < 256 := by
        rw [Nat.div_lt_iff_lt_mul (by positivity), ← Nat.pow_succ']
        rwa [show (k - 1).succ = k by omega]
      have hpos : 1 ≤ n / 256 ^ (k - 1) := by
        rw [Nat.le_div_iff_mul_le (by positivity)]
        simpa using hlo
      rw [Nat.mod_eq_of_lt hlt'] at hq'
      omega)
  refine WP.spec_mono hspec fun t ht => ?_
  rw [ht, hv]
  by_cases h0 : n = 0
  · have : k = 0 := by rw [← hk, h0, digits_zero]; rfl
    rw [this, h0, digits_zero]
    exact List.drop_of_length_le (by simp)
  · rw [← hk]
    exact (hasDigits_digits h0).drop_beDigits (by omega)

/-- The 32 bytes of a `U256`, trimmed, are its digits. -/
theorem u256_trim (x : primitive_types.U256) :
    types.trim_leading_zeros
        (Std.Array.to_slice (Std.Array.make 32#usize
          (StdModel.beBytes 32 (StdModel.limbsValue x.val)) (StdModel.beBytes_length _ _))) =
      ok (u256Digits x) := by
  obtain ⟨t, ht, htv⟩ :=
    eq_ok_of_spec (trim_beBytes _ (u256_lt x) (StdModel.beBytes_length _ _))
  rw [ht]
  congr 1
  apply (Slice.eq_iff _ _).mpr
  rw [htv, u256Digits, Slice.from_val]

/-- The item of a `U256` is the byte string of its digits. -/
theorem u256_toItem (x : primitive_types.U256) :
    Spec.u256.toItem x = Spec.slice.toItem (u256Digits x) := by
  show Item.scalar (BitVec.ofNat 256 (StdModel.limbsValue x.val)).toNat =
    Item.bytes (byteArray (u256Digits x).val)
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u256_lt x), u256Digits, Slice.from_val,
    byteArray_digits]
  rfl

/-- **`U256` encodes as EthLib's `U256`**, the scalar of its value. -/
theorem PrimitiveU256.encodes :
    Encodes Spec.u256 primitive_types.U256.Insts.LibrlpEncodeRlpEncode :=
  sliceEncodes _ u256Digits u256_toItem (by simp [encode.RlpEncode.ENCODED_LEN.default])
    (fun x => by
      simp [primitive_types.U256.Insts.LibrlpEncodeRlpEncode.encoded_length,
        _root_.primitive_types.U256.to_big_endian, StdModel.u256_to_big_endian, lift, u256_trim])
    (fun x _ => by
      simp [primitive_types.U256.Insts.LibrlpEncodeRlpEncode.encode,
        _root_.primitive_types.U256.to_big_endian, StdModel.u256_to_big_endian, lift, u256_trim])
    (fun x _ => by
      simp [primitive_types.U256.Insts.LibrlpEncodeRlpEncode.encode_to_vec,
        _root_.primitive_types.U256.to_big_endian, StdModel.u256_to_big_endian, lift, u256_trim])
    (fun x _ => by
      simp [primitive_types.U256.Insts.LibrlpEncodeRlpEncode.encode_to_slice,
        _root_.primitive_types.U256.to_big_endian, StdModel.u256_to_big_endian, lift, u256_trim])
    (fun _ => rfl) (fun _ _ => rfl)

/-- The `U256` that the spec reads from a byte string: its value, if it has no leading zero and at
most 32 bytes. -/
theorem u256_ofItem_bytes (d : List Std.U8) (v : primitive_types.U256) :
    Spec.u256.ofItem (.bytes (byteArray d)) = .ok v ↔
      (∀ b ∈ d.head?, b.val ≠ 0) ∧ d.length ≤ 32 ∧
        v = StdModel.limbsOf 4#usize (beValue 0 d) := by
  have hU : (Codec.ofItem (Item.bytes (byteArray d)) : Except RlpError EthLib.Base.U256) =
      (do let n ← (Item.bytes (byteArray d)).toScalarBelow 256; pure (BitVec.ofNat 256 n)) := rfl
  show (fun w => StdModel.limbsOf 4#usize w.toNat) <$>
    (Codec.ofItem (Item.bytes (byteArray d)) : Except RlpError EthLib.Base.U256) = _ ↔ _
  rw [hU]
  cases ht : (Item.bytes (byteArray d)).toScalarBelow 256 with
  | error e =>
    constructor
    · intro h
      cases h
    · rintro ⟨h1, h2, -⟩
      have hlt : beValue 0 d < 2 ^ 256 := by
        have := beValue_lt d
        have : 256 ^ d.length ≤ 2 ^ 256 := by
          rw [show (2 : Nat) ^ 256 = 256 ^ 32 by norm_num]
          exact Nat.pow_le_pow_right (by omega) h2
        omega
      have := (uint_below_iff 256 d (beValue 0 d)).mpr ⟨h1, h2, rfl, hlt⟩
      rw [ht] at this
      cases this
  | ok n =>
    obtain ⟨h1, h2, h3, h4⟩ := (uint_below_iff 256 d n).mp ht
    subst h3
    have hv : (BitVec.ofNat 256 (beValue 0 d)).toNat = beValue 0 d := by
      rw [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt h4
    constructor
    · intro h
      refine ⟨h1, h2, ?_⟩
      have h' := Except.ok.inj h
      rw [← h']
      beta_reduce
      rw [hv]
    · rintro ⟨-, -, rfl⟩
      show Except.ok (StdModel.limbsOf 4#usize (BitVec.ofNat 256 (beValue 0 d)).toNat) = _
      rw [hv]

/-- **`U256` decodes as EthLib's `U256`**, a scalar of at most 32 bytes. -/
theorem PrimitiveU256.decodes :
    Decodes Spec.u256 primitive_types.U256.Insts.LibrlpDecodeRlpDecode := by
  intro buf
  show primitive_types.U256.Insts.LibrlpDecodeRlpDecode.decode buf ⦃ _ ⦄
  unfold primitive_types.U256.Insts.LibrlpDecodeRlpDecode.decode
  have hlist : ∀ xs v, Spec.u256.ofItem (.list xs) ≠ .ok v := by
    intro xs v h
    cases h
  step as ⟨ r, rest, hr ⟩
  cases r with
  | Err e =>
    reduce_try
    exact DecodePost.of_string_err hr hlist
  | Ok d =>
    reduce_try
    have hdone : ∀ r : core.result.Result primitive_types.U256 error.RlpError,
        (∀ v, Spec.u256.ofItem (.bytes (byteArray d.val)) = .ok v ↔ r = .Ok v) →
        DecodePost Spec.u256 buf.val r rest.val := fun r h => DecodePost.of_string hr h
    step as ⟨ b, hb ⟩
    rcases hs : d.val with _ | ⟨c, tl⟩
    · have : b = true := by rw [hb]; simp [Slice.length, hs]
      simp only [this, ↓reduceIte, _root_.primitive_types.U256.zero, bind_ok, WP.spec_ok,
        WP.uncurry'_pair]
      refine hdone _ fun v => ?_
      rw [hs, u256_ofItem_bytes]
      constructor
      · rintro ⟨-, -, rfl⟩
        rfl
      · intro h
        cases h
        exact ⟨by simp, by simp, rfl⟩
    · have : ¬ b = true := by rw [hb]; simp [Slice.length, hs]
      simp only [this, Bool.false_eq_true, ↓reduceIte]
      step as ⟨ i, hi ⟩
      have hic : i = c := by simp [hi, hs]
      subst hic
      have hlen : d.len.val = (i :: tl).length := by rw [Slice.len_val, Slice.length, hs]
      by_cases h0 : i = 0#u8
      · simp only [h0, ↓reduceIte, WP.spec_ok, WP.uncurry'_pair]
        refine hdone _ fun v => ?_
        rw [hs, u256_ofItem_bytes]
        constructor
        · rintro ⟨h1, -⟩
          exact absurd (h1 i (by simp)) (by simp [h0])
        · intro h
          cases h
      have h0' : ¬ i.val = 0 := by scalar_tac
      simp only [h0, ↓reduceIte]
      by_cases hbig : d.len > 32#usize
      · simp only [hbig, ↓reduceIte, WP.spec_ok, WP.uncurry'_pair]
        refine hdone _ fun v => ?_
        rw [hs, u256_ofItem_bytes]
        constructor
        · rintro ⟨-, h2, -⟩
          have : ¬ (i :: tl).length ≤ 32 := by scalar_tac
          exact absurd h2 this
        · intro h
          cases h
      · have hle : d.val.length ≤ 32 := by rw [hs]; scalar_tac
        have hnk : ¬ 32 < d.val.length := by omega
        simp only [hbig, ↓reduceIte, _root_.primitive_types.U256.from_big_endian,
          StdModel.u256_from_big_endian, hnk, bind_ok, WP.spec_ok, WP.uncurry'_pair]
        refine hdone _ fun v => ?_
        rw [u256_ofItem_bytes]
        have hhead : ∀ b ∈ d.val.head?, b.val ≠ 0 := by rw [hs]; simpa using h0'
        constructor
        · rintro ⟨-, -, rfl⟩
          rfl
        · intro h
          cases h
          exact ⟨hhead, hle, rfl⟩

/-- An item holds a `U256` exactly when it is the item of that `U256`. -/
theorem u256_lawful : Lawful Spec.u256 :=
  via_lawful (inferInstanceAs (LawfulCodec EthLib.Base.U256))
    (fun x => by
      apply Std.Array.ext
      rw [StdModel.limbsOf, Std.Array.make_val, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (u256_lt x)]
      have h := limbsList_limbsValue x.val
      rwa [show x.val.length = 4 from x.property] at h)
    (fun w => by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, StdModel.limbsOf, Std.Array.make_val,
        StdModel.limbsValue_limbsList]
      have h4 : (4#usize : Std.Usize).val = 4 := rfl
      rw [h4, Nat.mod_eq_of_lt w.isLt]
      exact Nat.mod_eq_of_lt w.isLt)

/-- **`U256` round-trips.** -/
theorem PrimitiveU256.roundtrip (x : primitive_types.U256) :
    RoundTrips primitive_types.U256.Insts.LibrlpEncodeRlpEncode
      primitive_types.U256.Insts.LibrlpDecodeRlpDecode x := by
  have hd := digits_length_le_bits (u256_lt x)
  exact Librlp.Proofs.roundtrip PrimitiveU256.encodes PrimitiveU256.decodes
    (fits_bytes (c := Spec.u256) (digits (StdModel.limbsValue x.val))
      (by
        rw [u256_toItem]
        show Item.bytes (byteArray (u256Digits x).val) = _
        rw [u256Digits, Slice.from_val]) (by omega))
    (by unfold maxPayload; omega) ((u256_lawful _ x).mpr rfl)

/-- **`U256` is canonical.** -/
theorem PrimitiveU256.canonical :
    IsCanonical primitive_types.U256.Insts.LibrlpEncodeRlpEncode
      primitive_types.U256.Insts.LibrlpDecodeRlpDecode :=
  Librlp.Proofs.canonical PrimitiveU256.encodes PrimitiveU256.decodes u256_lawful.canonical

end Librlp.Proofs
