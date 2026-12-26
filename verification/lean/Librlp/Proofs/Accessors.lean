module
public import Librlp.Proofs.Lazy
@[expose] public section

/-!
# The rest of `RlpBuf` and `RlpRef`

`RlpBuf::with_capacity`, `default`, `len`, `is_empty` and `list`, and the accessors of `RlpRef`.
An `RlpRef` that `new` gives is `Framed`: its raw bytes are a header of its kind and its payload.
So `is_list`, `is_bytes`, `payload` and `iter` read the kind and the payload of that item.
-/

open Aeneas Aeneas.Std Result
open EthLib.Serialization.Rlp
open librlp

namespace Librlp.Proofs

/-! ## `RlpBuf` -/

/-- `with_capacity` gives an empty buffer. The model has no capacity, so any is the same. -/
theorem with_capacity.spec (capacity : Std.Usize) :
    buf.RlpBuf.with_capacity capacity ⦃ b => IsNew b ⦄ := by
  unfold buf.RlpBuf.with_capacity
  simp [IsNew, alloc.vec.Vec.with_capacity]

/-- `default` gives an empty buffer. -/
theorem default.spec : buf.RlpBuf.Insts.CoreDefaultDefault.default ⦃ b => IsNew b ⦄ := by
  unfold buf.RlpBuf.Insts.CoreDefaultDefault.default
  exact new.spec

/-- After `e` is written to a new buffer, `e` is the payload and the headers of the lists. -/
theorem written_length {b b' : buf.RlpBuf} {e : List Std.U8} (hn : IsNew b) (h : Appends b b' e) :
    e.length = b'.data.val.length + headerLens b'.lists.val := by
  obtain ⟨d, ls, _, hl, _, hw, hseg⟩ := h
  rw [hn.1] at hw hseg
  rw [hn.2.1, List.nil_append] at hl
  have := seg_length b'.data.val hw (Nat.le_refl _)
  rw [hseg] at this
  rw [this, hl]
  simp

/-- `len` is the number of bytes of the payload, which has no header of a list. -/
theorem len.spec (b : buf.RlpBuf) : buf.RlpBuf.len b ⦃ n => n.val = b.data.val.length ⦄ := by
  simp only [buf.RlpBuf.len, WP.spec_ok]
  exact alloc.vec.Vec.len_val _

/-- After `e` is written to a new buffer, `len` is the length of `e` without the headers of the
lists. -/
theorem len_written (b b' : buf.RlpBuf) (e : List Std.U8) (hn : IsNew b) (h : Appends b b' e) :
    buf.RlpBuf.len b' ⦃ n => n.val + headerLens b'.lists.val = e.length ⦄ := by
  rw [written_length hn h]
  simp only [buf.RlpBuf.len, WP.spec_ok]
  rw [alloc.vec.Vec.len_val]

/-- `is_empty` says whether the payload has no byte. -/
theorem is_empty.spec (b : buf.RlpBuf) :
    buf.RlpBuf.is_empty b ⦃ r => (r = true ↔ b.data.val = []) ⦄ := by
  unfold buf.RlpBuf.is_empty alloc.vec.Vec.is_empty
  simp

/-- After `e` is written to a new buffer, `is_empty` says whether `e` is only headers of lists. -/
theorem is_empty_written (b b' : buf.RlpBuf) (e : List Std.U8) (hn : IsNew b)
    (h : Appends b b' e) :
    buf.RlpBuf.is_empty b' ⦃ r => (r = true ↔ e.length = headerLens b'.lists.val) ⦄ := by
  rw [written_length hn h]
  unfold buf.RlpBuf.is_empty alloc.vec.Vec.is_empty
  simp only [WP.spec_ok, decide_eq_true_eq]
  show b'.data.val.length = 0 ↔ _
  omega

/-- **`list` writes what the closure writes, with the header of a list in front.** The closure
starts inside the list that `list` opens, with the room that `begin_list` leaves. -/
theorem list.spec {F : Type} (inst : core.ops.function.FnOnce F buf.RlpBuf (Unit × buf.RlpBuf))
    (f : F) (b : buf.RlpBuf) (p : List Std.U8) (hroom : Room b 1) (hp : p.length ≤ Usize.max)
    (hf : ∀ b1, Opened b b1 → (∀ n, Room b (1 + n) → Room b1 n) →
      inst.call_once f b1 ⦃ r => Appends b1 r.2 p ⦄) :
    buf.RlpBuf.list inst b f ⦃ b' => Appends b b' (hdr .list p.length ++ p) ⦄ := by
  unfold buf.RlpBuf.list
  step with begin_list.spec b hroom as ⟨ b1, ho, hr ⟩
  step with hf b1 ho hr as ⟨ r, hr1 ⟩
  exact end_list.spec b b1 _ p ho hr1 hp

/-! ## `RlpRef` -/

/-- `is_list` is the kind of the item. -/
theorem ref_is_list.spec (r : lazy.RlpRef) : lazy.RlpRef.is_list r = ok r.list := by
  rfl

/-- `is_bytes` is the other kind. -/
theorem ref_is_bytes.spec (r : lazy.RlpRef) : lazy.RlpRef.is_bytes r = ok (!r.list) := by
  unfold lazy.RlpRef.is_bytes
  cases r.list <;> rfl

/-- `payload` is the payload of the item. -/
theorem ref_payload.spec (r : lazy.RlpRef) : lazy.RlpRef.impl.payload r = ok r.payload := by
  rfl

/-- `iter` walks the payload of a list, and gives an error for a byte string. -/
theorem ref_iter.spec (r : lazy.RlpRef) :
    lazy.RlpRef.iter r =
      ok (if r.list then .Ok { remaining := r.payload } else .Err .UnexpectedString) := by
  unfold lazy.RlpRef.iter
  cases r.list <;> rfl

end Librlp.Proofs
