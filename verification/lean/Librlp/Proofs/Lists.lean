module
public import Librlp.Proofs.Lawful
public import Librlp.Proofs.Defs
@[expose] public section

/-!
# Lists of any length

`encode_list` writes a slice of items to a buffer, `encode_list_to_rlp` computes the length first
and then writes them, and `decode_list` reads items until the payload ends. All three agree with
EthLib's codec of `List α`, for any type of items.
-/

open Aeneas Aeneas.Std Result
open EthLib.Serialization.Rlp
open librlp
open Librlp.StdModel (byte u8 byteArray)

set_option maxRecDepth 2048

namespace Librlp.Proofs

variable {T : Type} {c : Codec T}

/-- The items of a slice of values. -/
def itemsOf (c : Codec T) (l : List T) : List Item := l.map c.toItem

theorem itemsOf_drop {l : List T} {i : Nat} (h : i < l.length) :
    itemsOf c (l.drop i) = c.toItem l[i] :: itemsOf c (l.drop (i + 1)) := by
  rw [List.drop_eq_getElem_cons h]
  rfl

/-! ## Encoding -/

theorem encode_list_loop.spec {inst : encode.RlpEncode T} (h : Encodes c inst) (s : Slice T)
    (n : Nat) (b : buf.RlpBuf) (i : Std.Usize) (p : List Std.U8) (hn : s.val.length - i.val ≤ n)
    (hp : EncAll (itemsOf c (s.val.drop i.val)) p) (hr : Room b p.length) :
    encode.encode_list_loop inst s b i ⦃ b' => Appends b b' p ⦄ := by
  induction n generalizing b i p with
  | zero =>
    have hge : s.val.length ≤ i.val := by omega
    have hlt : ¬ i < s.len := by scalar_tac
    rw [encode.encode_list_loop]
    simp only [hlt, ↓reduceIte, WP.spec_ok]
    rw [List.drop_of_length_le hge] at hp
    obtain rfl := encAll_nil_iff.mp hp
    exact Appends.refl b
  | succ n ih =>
    rw [encode.encode_list_loop]
    by_cases hlt : i < s.len
    · have hlt' : i.val < s.val.length := by scalar_tac
      simp only [hlt, ↓reduceIte]
      rw [itemsOf_drop hlt'] at hp
      obtain ⟨e, q, he, hq, rfl⟩ := hp.cons_inv
      rw [List.length_append] at hr
      step as ⟨ x, hx ⟩
      rw [← hx] at he
      step with h.encode x e b he (hr.mono (by omega)) as ⟨ b1, hb1 ⟩
      step as ⟨ i1, hi1 ⟩
      rw [← hi1] at hq
      step with ih b1 i1 q (by omega) hq (hb1.room hr) as ⟨ b2, hb2 ⟩
      exact hb1.trans hb2
    · have hge : s.val.length ≤ i.val := by scalar_tac
      simp only [hlt, ↓reduceIte, WP.spec_ok]
      rw [List.drop_of_length_le hge] at hp
      obtain rfl := encAll_nil_iff.mp hp
      exact Appends.refl b

/-- **`encode_list` writes the EthLib list of the items.** -/
theorem encode_list.spec {inst : encode.RlpEncode T} (h : Encodes c inst) (s : Slice T)
    (b : buf.RlpBuf) (e : List Std.U8) (he : Enc (.list (itemsOf c s.val)) e)
    (hr : Room b e.length) :
    encode.encode_list inst s b ⦃ b' => Appends b b' e ⦄ := by
  obtain ⟨p, hp, -, rfl⟩ := he.list_inv
  have hh := hdr_length_pos .list p.length
  rw [List.length_append] at hr
  have hmax : b.data.val.length + b.lists.val.length +
    ((hdr .list p.length).length + p.length) ≤ Usize.max := hr
  unfold encode.encode_list
  step with begin_list.spec b (hr.mono (by omega)) as ⟨ b1, hopen, hroom ⟩
  step with encode_list_loop.spec h s _ b1 0#usize p (Nat.le_refl _) hp
    (hroom _ (hr.mono (by omega))) as ⟨ b2, hb2 ⟩
  exact end_list.spec b b1 b2 p hopen hb2 (by omega)

theorem to_rlp_loop0.spec {inst : encode.RlpEncode T} (h : Encodes c inst) (s : Slice T)
    (n : Nat) (acc i : Std.Usize) (p : List Std.U8) (hn : s.val.length - i.val ≤ n)
    (hp : EncAll (itemsOf c (s.val.drop i.val)) p) (hr : acc.val + p.length ≤ Usize.max) :
    encode.encode_list_to_rlp_loop0 inst s acc i ⦃ r => r.val = acc.val + p.length ⦄ := by
  induction n generalizing acc i p with
  | zero =>
    have hge : s.val.length ≤ i.val := by omega
    have hlt : ¬ i < s.len := by scalar_tac
    rw [encode.encode_list_to_rlp_loop0]
    simp only [hlt, ↓reduceIte, WP.spec_ok]
    rw [List.drop_of_length_le hge] at hp
    obtain rfl := encAll_nil_iff.mp hp
    rfl
  | succ n ih =>
    rw [encode.encode_list_to_rlp_loop0]
    by_cases hlt : i < s.len
    · have hlt' : i.val < s.val.length := by scalar_tac
      simp only [hlt, ↓reduceIte]
      rw [itemsOf_drop hlt'] at hp
      obtain ⟨e, q, he, hq, rfl⟩ := hp.cons_inv
      rw [List.length_append] at hr ⊢
      step as ⟨ x, hx ⟩
      rw [← hx] at he
      step with h.encoded_length x e he (by omega) as ⟨ k, hk ⟩
      step as ⟨ acc1, hacc ⟩
      step as ⟨ i1, hi1 ⟩
      rw [← hi1] at hq
      step with ih acc1 i1 q (by omega) hq (by omega) as ⟨ r, hr1 ⟩
      omega
    · have hge : s.val.length ≤ i.val := by scalar_tac
      simp only [hlt, ↓reduceIte, WP.spec_ok]
      rw [List.drop_of_length_le hge] at hp
      obtain rfl := encAll_nil_iff.mp hp
      rfl

theorem to_rlp_loop1.spec {inst : encode.RlpEncode T} (h : Encodes c inst) (s : Slice T)
    (n : Nat) (out : alloc.vec.Vec Std.U8) (i : Std.Usize) (p : List Std.U8)
    (hn : s.val.length - i.val ≤ n) (hp : EncAll (itemsOf c (s.val.drop i.val)) p)
    (hr : out.val.length + p.length ≤ Usize.max) :
    encode.encode_list_to_rlp_loop1 inst s out i ⦃ out' => out'.val = out.val ++ p ⦄ := by
  induction n generalizing out i p with
  | zero =>
    have hge : s.val.length ≤ i.val := by omega
    have hlt : ¬ i < s.len := by scalar_tac
    rw [encode.encode_list_to_rlp_loop1]
    simp only [hlt, ↓reduceIte, WP.spec_ok]
    rw [List.drop_of_length_le hge] at hp
    obtain rfl := encAll_nil_iff.mp hp
    exact (List.append_nil _).symm
  | succ n ih =>
    rw [encode.encode_list_to_rlp_loop1]
    by_cases hlt : i < s.len
    · have hlt' : i.val < s.val.length := by scalar_tac
      simp only [hlt, ↓reduceIte]
      rw [itemsOf_drop hlt'] at hp
      obtain ⟨e, q, he, hq, rfl⟩ := hp.cons_inv
      rw [List.length_append] at hr
      step as ⟨ x, hx ⟩
      rw [← hx] at he
      step with h.encode_to_vec x e out he (by omega) as ⟨ out1, hout1 ⟩
      have hl1 : out1.val.length = out.val.length + e.length := by
        rw [hout1, List.length_append]
      step as ⟨ i1, hi1 ⟩
      rw [← hi1] at hq
      step with ih out1 i1 q (by omega) hq (by omega) as ⟨ out2, hout2 ⟩
      rw [hout2, hout1, List.append_assoc]
    · have hge : s.val.length ≤ i.val := by scalar_tac
      simp only [hlt, ↓reduceIte, WP.spec_ok]
      rw [List.drop_of_length_le hge] at hp
      obtain rfl := encAll_nil_iff.mp hp
      exact (List.append_nil _).symm

/-- **`encode_list_to_rlp` returns the EthLib list of the items.** -/
theorem encode_list_to_rlp.spec {inst : encode.RlpEncode T} (h : Encodes c inst) (s : Slice T)
    (e : List Std.U8) (he : Enc (.list (itemsOf c s.val)) e) (hl : e.length ≤ Usize.max) :
    encode.encode_list_to_rlp inst s ⦃ v => v.val = e ⦄ := by
  obtain ⟨p, hp, -, rfl⟩ := he.list_inv
  rw [List.length_append] at hl
  have hz : (0#usize).val = 0 := rfl
  unfold encode.encode_list_to_rlp
  step with to_rlp_loop0.spec h s _ 0#usize 0#usize p (Nat.le_refl _) hp (by omega)
    as ⟨ len, hlen ⟩
  have hlen' : len.val = p.length := by omega
  step with list_header_len.spec .list len as ⟨ k, hk ⟩
  rw [hlen'] at hk
  step as ⟨ total, htotal ⟩
  have h0 : (alloc.vec.Vec.with_capacity Std.U8 total).val = [] := by
    simp [alloc.vec.Vec.with_capacity]
  step with write_list_header.spec len (alloc.vec.Vec.with_capacity Std.U8 total) (by
    show (alloc.vec.Vec.with_capacity Std.U8 total).val.length + _ ≤ _
    rw [h0, hlen', List.length_nil]; omega) as ⟨ out, hout ⟩
  rw [h0, List.nil_append, hlen'] at hout
  have hol := congrArg List.length hout
  step with to_rlp_loop1.spec h s _ out 0#usize p (Nat.le_refl _) hp (by omega) as ⟨ out1, hout1 ⟩
  have hol1 := congrArg List.length hout1
  rw [List.length_append] at hol1
  have hvl : (alloc.vec.Vec.len out1).val = out1.val.length := alloc.vec.Vec.len_val out1
  step with check_list_end.spec (alloc.vec.Vec.len out1) total (UScalar.eq_of_val_eq (by omega))
  rw [hout1, hout]

/-! ## Decoding -/

/-- The items `xs` hold the values `ys`, one each. -/
def Hold (c : Codec T) : List Item → List T → Prop :=
  List.Forall₂ fun x y => c.ofItem x = .ok y

theorem mapM_ofItem_iff (xs : List Item) (ys : List T) :
    xs.mapM c.ofItem = .ok ys ↔ Hold c xs ys := by
  induction xs generalizing ys with
  | nil =>
    constructor
    · intro h; cases h; exact .nil
    · intro h; cases h; rfl
  | cons x xs ih =>
    rw [List.mapM_cons]
    cases hx : c.ofItem x with
    | error e =>
      constructor
      · intro h; cases h
      · intro h
        cases h with
        | cons h1 _ => rw [hx] at h1; cases h1
    | ok y =>
      cases hxs : xs.mapM c.ofItem with
      | error e =>
        constructor
        · intro h; cases h
        · intro h
          cases h with
          | cons _ h2 => rw [(ih _).mpr h2] at hxs; cases hxs
      | ok zs =>
        constructor
        · intro h
          cases h
          exact .cons hx ((ih _).mp hxs)
        · intro h
          cases h with
          | cons h1 h2 =>
            rw [hx] at h1
            cases h1
            rw [(ih _).mpr h2] at hxs
            cases hxs
            rfl

/-- `Vec<T>` is read from a list whose items all hold a value. -/
theorem list_reads (c : Codec T) :
    ReadsList (Spec.list c) (fun xs v => Hold c xs v.val) := by
  refine ⟨fun d v h => (by cases h), fun xs v => ?_⟩
  show (xs.mapM c.ofItem >>= fun ys => if h : ys.length ≤ Usize.max
    then Except.ok (alloc.vec.Vec.from ys h)
    else .error (RlpError.payloadTooLong ys.length)) = .ok v ↔ Hold c xs v.val
  rw [← mapM_ofItem_iff]
  cases hm : xs.mapM c.ofItem with
  | error e => constructor <;> intro h <;> cases h
  | ok ys =>
    simp only [Bind.bind, Except.bind, Except.ok.injEq]
    constructor
    · intro h
      split at h
      · cases h; rw [alloc.vec.Vec.from_val]
      · cases h
    · rintro rfl
      rw [dite_eq_left v.property, alloc.vec.Vec.val_from]

theorem decode_items_loop.spec {inst : decode.RlpDecode T} (h : Decodes c inst) (n : Nat)
    (p : Slice Std.U8) (acc : alloc.vec.Vec T) (hn : p.val.length ≤ n)
    (hp : acc.val.length + p.val.length ≤ maxPayload) :
    decode.decode_items_loop inst p acc ⦃ r =>
      ListPost (fun xs v => ∃ ys, Hold c xs ys ∧ v.val = acc.val ++ ys) p.val r ⦄ := by
  have hmax := maxPayload_le_usize
  -- The end of the payload.
  have hend : p.val = [] → decode.decode_items_loop inst p acc ⦃ r =>
      ListPost (fun xs v => ∃ ys, Hold c xs ys ∧ v.val = acc.val ++ ys) p.val r ⦄ := by
    intro h0
    rw [decode.decode_items_loop]
    step as ⟨ b, hb ⟩
    have : b = true := by rw [hb]; simp [Slice.length, h0]
    simp only [this, ↓reduceIte, WP.spec_ok]
    exact ⟨[], h0 ▸ encAll_nil, [], .nil, (List.append_nil _).symm⟩
  induction n generalizing p acc with
  | zero => exact hend (List.length_eq_zero_iff.mp (by omega))
  | succ n ih =>
    by_cases h0 : p.val = []
    · exact hend h0
    rw [decode.decode_items_loop]
    step as ⟨ b, hb ⟩
    have : ¬ b = true := by rw [hb]; simpa [Slice.length] using h0
    simp only [this, Bool.false_eq_true, ↓reduceIte]
    step with h p as ⟨ r, rest, hr ⟩
    cases r with
    | Err e =>
      reduce_try
      rintro xs v hxs ⟨ys, hh, -⟩
      cases hh with
      | nil => exact h0 (encAll_nil_iff.mp hxs)
      | cons h1 h2 =>
        obtain ⟨l, m, hl, -, hpe⟩ := hxs.cons_inv
        have hsz := hl.payloadSize_le
        have hpl := congrArg List.length hpe
        rw [List.length_append] at hpl
        exact hr _ l m _ hl hpe (by omega) h1
    | Ok y =>
      reduce_try
      obtain ⟨x, e, hx, hl, -, hy⟩ := hr
      have hpl := congrArg List.length hl
      rw [List.length_append] at hpl
      have he := hx.length_pos
      step as ⟨ acc1, hacc ⟩
      have hal := congrArg List.length hacc
      rw [List.length_append, List.length_singleton] at hal
      step with ih rest acc1 (by omega) (by omega) (fun h1 => by
        rw [decode.decode_items_loop]
        step as ⟨ b, hb ⟩
        have : b = true := by rw [hb]; simp [Slice.length, h1]
        simp only [this, ↓reduceIte, WP.spec_ok]
        exact ⟨[], h1 ▸ encAll_nil, [], .nil, (List.append_nil _).symm⟩) as ⟨ r, hr ⟩
      cases r with
      | Ok v =>
        obtain ⟨xs, hxs, ys, hh, hv⟩ := hr
        refine ⟨x :: xs, hl ▸ encAll_cons hx hxs, y :: ys, .cons hy hh, ?_⟩
        rw [hv, hacc, List.append_assoc]
        rfl
      | Err e' =>
        rintro xs v hxs ⟨ys, hh, hv⟩
        cases hh with
        | nil => exact h0 (encAll_nil_iff.mp hxs)
        | cons h1 h2 =>
          obtain ⟨l, m, hl', hm, hpe⟩ := hxs.cons_inv
          obtain ⟨rfl, -, rfl⟩ := hx.prefix hl' (hl.symm.trans hpe)
          rw [hy] at h1
          cases h1
          refine hr _ v hm ⟨_, h2, ?_⟩
          rw [hv, hacc, List.append_assoc]
          rfl

/-- **`decode_list` decodes as EthLib's codec of a list.** -/
theorem decode_list.decodes {inst : decode.RlpDecode T} (h : Decodes c inst) :
    Decodes (Spec.list c) { decode := decode.decode_list inst } := by
  intro buf
  show decode.decode_list inst buf ⦃ _ ⦄
  unfold decode.decode_list
  step as ⟨ r, rest, hr ⟩
  cases r with
  | Err e => reduce_try; exact DecodePost.of_list_err (list_reads c) hr
  | Ok p =>
    reduce_try
    unfold decode.decode_items
    step with decode_items_loop.spec h _ p (alloc.vec.Vec.new T) (Nat.le_refl _) (by
      simpa using hr.2) as ⟨ r1, hr1 ⟩
    refine DecodePost.of_list (list_reads c) hr ?_
    cases r1 with
    | Ok v =>
      obtain ⟨xs, hxs, ys, hh, hv⟩ := hr1
      exact ⟨xs, hxs, by show Hold c xs v.val; rw [hv]; simpa using hh⟩
    | Err e =>
      intro xs v hxs hh
      exact hr1 xs v hxs ⟨v.val, hh, by simp⟩

end Librlp.Proofs
