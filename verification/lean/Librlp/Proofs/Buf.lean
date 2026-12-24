module
public import Librlp.Proofs.Payload
import all Aeneas.Std.Primitives
import all Aeneas.Data.Coinductive.ITree
@[expose] public section

/-!
# `RlpBuf`

An `RlpBuf` holds the bytes of every byte string written so far, and a table of the lists: where
each one starts and how long its payload is. `finish` puts the header of each list where it starts.

`seg` is that output, for the part of the data between two positions. `Appends b b' e` says that
between `b` and `b'` the bytes `e` were written, whatever `b` already held: the lists that are open
stay open, and `e` is what `finish` will put there. It composes (`Appends.trans`), and a list around
`e` is `e` after its header (`end_list.spec`). So the theorems about each type speak of `Appends`,
and `finish.spec` turns it into the output.
-/

open Aeneas Aeneas.Std Result
open EthLib.Serialization.Rlp
open librlp
open Librlp.StdModel (byte u8 byteArray)

set_option maxRecDepth 2048

namespace Librlp.Proofs

/-! ## The output of a part of the data -/

/-- The data from `pos` to `stop`, with the header of each list where the list starts. -/
def seg (data : List Std.U8) (stop : Nat) : Nat → List buf.List → List Std.U8
  | pos, [] => (data.take stop).drop pos
  | pos, l :: ls =>
    (data.take l.offset.val).drop pos ++ hdr .list l.payload_size.val ++
      seg data stop l.offset.val ls

/-- The lists start in order, between `lo` and `hi`. -/
def Within (hi : Nat) : Nat → List buf.List → Prop
  | lo, [] => lo ≤ hi
  | lo, l :: ls => lo ≤ l.offset.val ∧ Within hi l.offset.val ls

/-- The bytes that the headers of some lists take. -/
def headerLens : List buf.List → Nat
  | [] => 0
  | l :: ls => (hdr .list l.payload_size.val).length + headerLens ls

theorem Within.le {hi lo : Nat} {ls : List buf.List} (h : Within hi lo ls) : lo ≤ hi := by
  induction ls generalizing lo with
  | nil => exact h
  | cons l ls ih => exact Nat.le_trans h.1 (ih h.2)

theorem Within.append {lo mid hi : Nat} {ls ls' : List buf.List} (h : Within mid lo ls)
    (h' : Within hi mid ls') : Within hi lo (ls ++ ls') := by
  induction ls generalizing lo with
  | nil =>
    cases ls' with
    | nil => exact Nat.le_trans h h'
    | cons l ls' => exact ⟨Nat.le_trans h h'.1, h'.2⟩
  | cons l ls ih => exact ⟨h.1, ih h.2⟩

theorem take_drop_split (data : List Std.U8) {lo mid hi : Nat} (h1 : lo ≤ mid) (h2 : mid ≤ hi) :
    (data.take hi).drop lo = (data.take mid).drop lo ++ (data.take hi).drop mid := by
  have h : data.take mid = (data.take hi).take mid := by rw [List.take_take, Nat.min_eq_left h2]
  rw [h]
  generalize data.take hi = l
  apply List.ext_getElem?
  intro i
  by_cases hi : i < (List.drop lo (List.take mid l)).length
  · rw [List.getElem?_append_left hi]
    rw [List.length_drop, List.length_take] at hi
    rw [List.getElem?_drop, List.getElem?_drop, List.getElem?_take_of_lt (by omega)]
  · rw [List.getElem?_append_right (by omega)]
    rw [List.length_drop, List.length_take] at hi ⊢
    rw [List.getElem?_drop, List.getElem?_drop]
    by_cases hm : mid ≤ l.length
    · congr 1; omega
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

/-- The lists of the first part, then those of the second one. -/
theorem seg_append (data : List Std.U8) {lo mid hi : Nat} {ls ls' : List buf.List}
    (h : Within mid lo ls) (h' : Within hi mid ls') :
    seg data hi lo (ls ++ ls') = seg data mid lo ls ++ seg data hi mid ls' := by
  induction ls generalizing lo with
  | nil =>
    cases ls' with
    | nil => exact take_drop_split data h h'
    | cons l ls' =>
      simp only [List.nil_append, seg]
      rw [take_drop_split data h h'.1]
      simp [List.append_assoc]
  | cons l ls ih =>
    simp only [List.cons_append, seg]
    rw [ih h.2]
    simp [List.append_assoc]

/-- Data written later does not change a part. -/
theorem seg_data_append (data more : List Std.U8) {lo hi : Nat} {ls : List buf.List}
    (h : Within hi lo ls) (hhi : hi ≤ data.length) :
    seg (data ++ more) hi lo ls = seg data hi lo ls := by
  induction ls generalizing lo with
  | nil => simp only [seg]; rw [List.take_append_of_le_length hhi]
  | cons l ls ih =>
    have := h.2.le
    simp only [seg]
    rw [ih h.2, List.take_append_of_le_length (by omega)]

theorem seg_length (data : List Std.U8) {lo hi : Nat} {ls : List buf.List} (h : Within hi lo ls)
    (hhi : hi ≤ data.length) : (seg data hi lo ls).length = (hi - lo) + headerLens ls := by
  induction ls generalizing lo with
  | nil => simp [seg, headerLens, List.length_take, Nat.min_eq_left hhi]
  | cons l ls ih =>
    have h1 := h.1
    have h2 := h.2.le
    simp only [seg, headerLens, List.length_append, List.length_drop, List.length_take, ih h.2]
    rw [Nat.min_eq_left (by omega)]
    omega

theorem length_le_headerLens (ls : List buf.List) : ls.length ≤ headerLens ls := by
  induction ls with
  | nil => simp [headerLens]
  | cons l ls ih =>
    have := hdr_length_pos .list l.payload_size.val
    simp only [headerLens, List.length_cons]
    omega

theorem headerLens_append (ls ls' : List buf.List) :
    headerLens (ls ++ ls') = headerLens ls + headerLens ls' := by
  induction ls with
  | nil => simp [headerLens]
  | cons l ls ih => simp only [List.cons_append, headerLens, ih]; omega

/-! ## Writing -/

/-- Between `b` and `b'`, the bytes `e` were written. -/
def Appends (b b' : buf.RlpBuf) (e : List Std.U8) : Prop :=
  ∃ d ls, b'.data.val = b.data.val ++ d ∧ b'.lists.val = b.lists.val ++ ls ∧ b'.open = b.open ∧
    Within b'.data.val.length b.data.val.length ls ∧
    seg b'.data.val b'.data.val.length b.data.val.length ls = e

/-- There is room in `b` for `n` more bytes: neither the data nor the table of the lists, which has
at most one entry for each byte of the output, gets longer than a `Vec` can be. -/
def Room (b : buf.RlpBuf) (n : Nat) : Prop :=
  b.data.val.length + b.lists.val.length + n ≤ Usize.max

theorem Appends.refl (b : buf.RlpBuf) : Appends b b [] :=
  ⟨[], [], by simp, by simp, rfl, Nat.le_refl _, by simp [seg]⟩

theorem Appends.trans {b b' b'' : buf.RlpBuf} {e e' : List Std.U8} (h : Appends b b' e)
    (h' : Appends b' b'' e') : Appends b b'' (e ++ e') := by
  obtain ⟨d, ls, hd, hl, ho, hw, rfl⟩ := h
  obtain ⟨d', ls', hd', hl', ho', hw', rfl⟩ := h'
  refine ⟨d ++ d', ls ++ ls', by rw [hd', hd, List.append_assoc], by rw [hl', hl,
    List.append_assoc],
    ho'.trans ho, hw.append hw', ?_⟩
  rw [seg_append _ hw hw', hd', seg_data_append _ _ hw (Nat.le_refl _)]

/-- Writing `e` takes at most `e.length` of the room. -/
theorem Appends.size {b b' : buf.RlpBuf} {e : List Std.U8} (h : Appends b b' e) :
    b'.data.val.length + b'.lists.val.length ≤
      b.data.val.length + b.lists.val.length + e.length := by
  obtain ⟨d, ls, hd, hl, -, hw, rfl⟩ := h
  have := seg_length b'.data.val hw (Nat.le_refl _)
  have := length_le_headerLens ls
  have := hw.le
  have := congrArg List.length hl
  rw [List.length_append] at this
  omega

theorem Appends.room {b b' : buf.RlpBuf} {e : List Std.U8} {n : Nat} (h : Appends b b' e)
    (hr : Room b (e.length + n)) : Room b' n := by
  have := h.size
  unfold Room at *
  omega

theorem Room.mono {b : buf.RlpBuf} {m n : Nat} (h : Room b n) (hm : m ≤ n) : Room b m := by
  unfold Room at *
  omega

/-- Writing bytes to the payload. -/
theorem appends_data (b : buf.RlpBuf) (v : alloc.vec.Vec Std.U8) (d : List Std.U8)
    (h : v.val = b.data.val ++ d) : Appends b { b with data := v } d := by
  refine ⟨d, [], h, by simp, rfl, ?_, ?_⟩
  · simp only [Within, h, List.length_append]
    omega
  · simp only [seg, h, List.take_length, List.drop_left']

/-- `put_bytes` writes the bytes. -/
@[step]
theorem put_bytes.spec (b : buf.RlpBuf) (s : Slice Std.U8) (h : Room b s.length) :
    buf.RlpBuf.put_bytes b s ⦃ b' => Appends b b' s.val ⦄ := by
  unfold buf.RlpBuf.put_bytes
  unfold Room at h
  step as ⟨ v, hv ⟩
  exact appends_data b v _ hv

/-- `put_u8` writes the byte. -/
@[step]
theorem put_u8.spec (b : buf.RlpBuf) (x : Std.U8) (h : Room b 1) :
    buf.RlpBuf.put_u8 b x ⦃ b' => Appends b b' [x] ⦄ := by
  unfold buf.RlpBuf.put_u8
  unfold Room at h
  step as ⟨ v, hv ⟩
  exact appends_data b v _ hv

/-- An `RlpBuf` to which nothing was written. -/
def IsNew (b : buf.RlpBuf) : Prop := b.data.val = [] ∧ b.lists.val = [] ∧ b.open = none

@[step]
theorem new.spec : buf.RlpBuf.new ⦃ b => IsNew b ⦄ := by
  unfold buf.RlpBuf.new buf.RlpBuf.with_capacity
  simp [IsNew, alloc.vec.Vec.with_capacity]

theorem IsNew.room {b : buf.RlpBuf} (h : IsNew b) {n : Nat} (hn : n ≤ Usize.max) : Room b n := by
  unfold Room
  rw [h.1, h.2.1]
  simpa using hn

/-- The state inside a list that was just opened in `b`. -/
def Opened (b b' : buf.RlpBuf) : Prop :=
  b'.data = b.data ∧
    (∃ l : buf.List, l.offset.val = b.data.val.length ∧ l.parent = b.open ∧
      b'.lists.val = b.lists.val ++ [l]) ∧
    ∃ i : Std.Usize, b'.open = some i ∧ i.val = b.lists.val.length

/-- `begin_list` opens a list. -/
@[step]
theorem begin_list.spec (b : buf.RlpBuf) (h : Room b 1) :
    buf.RlpBuf.begin_list b ⦃ b' => Opened b b' ∧ ∀ n, Room b (1 + n) → Room b' n ⦄ := by
  unfold buf.RlpBuf.begin_list
  unfold Room at h
  step as ⟨ v, hv ⟩
  refine ⟨⟨rfl, ⟨_, ?_, rfl, hv⟩, _, rfl, ?_⟩, ?_⟩
  · exact alloc.vec.Vec.len_val _
  · exact alloc.vec.Vec.len_val _
  · intro n hn
    unfold Room at *
    simp only [hv, List.length_append, List.length_singleton]
    omega

/-- The loop of `add_header_lens` adds the headers of the lists from `i` on. -/
theorem add_header_lens_loop.spec (ls : Slice buf.List) (total i : Std.Usize)
    (h : total.val + headerLens (ls.val.drop i.val) ≤ Usize.max) :
    buf.add_header_lens_loop ls total i ⦃ r =>
      r.val = total.val + headerLens (ls.val.drop i.val) ⦄ := by
  rw [buf.add_header_lens_loop]
  by_cases hlt : i < ls.len
  · have hlt' : i.val < ls.val.length := by scalar_tac
    simp only [hlt, ↓reduceIte]
    rw [List.drop_eq_getElem_cons hlt', headerLens] at h ⊢
    step as ⟨ l, hl ⟩
    step with list_header_len.spec .list l.payload_size as ⟨ i2, hi2 ⟩
    have hl' : l = ls.val[i.val] := hl
    rw [← hl', ← hi2] at h ⊢
    step as ⟨ total1, ht ⟩
    step as ⟨ i3, hi3 ⟩
    rw [← hi3] at h ⊢
    step with add_header_lens_loop.spec ls total1 i3 (by omega) as ⟨ r, hr ⟩
    omega
  · have : ls.val.length ≤ i.val := by scalar_tac
    simp only [hlt, ↓reduceIte, WP.spec_ok]
    rw [List.drop_of_length_le this]
    simp [headerLens]
termination_by ls.val.length - i.val
decreasing_by scalar_decr_tac

/-- `end_list` closes the list: the bytes written since `begin_list` get the header of a list. -/
theorem end_list.spec (b b1 b2 : buf.RlpBuf) (p : List Std.U8) (ho : Opened b b1)
    (h : Appends b1 b2 p) (hp : p.length ≤ Usize.max) :
    buf.RlpBuf.end_list b2 ⦃ b3 => Appends b b3 (hdr .list p.length ++ p) ⦄ := by
  obtain ⟨hdata, ⟨l0, hoff, hpar, hlists⟩, i0, hopen, hi0⟩ := ho
  obtain ⟨d, ls, hd, hl, ho2, hw, hseg⟩ := h
  rw [hdata] at hd hw hseg
  rw [hlists] at hl
  rw [hopen] at ho2
  -- The payload is the data since `begin_list` and the headers of the lists in it.
  have hlen := seg_length b2.data.val hw (Nat.le_refl _)
  rw [hseg] at hlen
  have hle := hw.le
  have hll := length_le_headerLens ls
  have hlist : i0.val < b2.lists.val.length := by
    rw [hl, hi0]; simp only [List.length_append, List.length_singleton]; omega
  have hget : b2.lists.val[i0.val] = l0 := by
    simp only [hl, hi0]
    rw [List.getElem_append_left (by simp), List.getElem_append_right (Nat.le_refl _)]
    simp
  unfold buf.RlpBuf.end_list
  rw [ho2]
  simp only [core.option.Option.expect, Result.ofOption, bind_ok,
    alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_mut_slice_index]
  step as ⟨ l, hl1 ⟩
  have hl1' : l = l0 := by rw [hl1]; exact hget
  subst hl1'
  step as ⟨ i1, hi1 ⟩
  step as ⟨ i2, hi2 ⟩
  step as ⟨ s, hs, _ ⟩
  have hs' : s.val = ls := by
    rw [hs, hl, hi2, hi0]
    exact List.drop_left' (by simp)
  have hi1' : i1.val + headerLens ls = p.length := by
    rw [hlen, hi1, hoff, alloc.vec.Vec.len_val]
  unfold buf.add_header_lens
  step with add_header_lens_loop.spec s i1 0#usize (by
    show _ + headerLens (s.val.drop 0) ≤ _
    rw [hs', List.drop_zero, hi1']; exact hp) as ⟨ size, hsize ⟩
  have hsize' : size.val = p.length := by
    rw [hsize, ← hi1']
    show _ + headerLens (s.val.drop 0) = _
    rw [hs', List.drop_zero]
  step as ⟨ l1, back, hl1, hback ⟩
  have hl1' : l1 = l := by rw [hl1]; exact hget
  subst hl1'
  subst hback
  generalize hl' : ({ offset := l1.offset, payload_size := size, parent := l1.parent } :
    buf.List) = l'
  have hv : (b2.lists.set i0 l').val = b.lists.val ++ (l' :: ls) := by
    rw [alloc.vec.Vec.set_val_eq, hl, hi0, List.append_assoc]
    rw [List.set_append_right _ _ (Nat.le_refl _), Nat.sub_self]
    rfl
  step as ⟨ l2, hl2 ⟩
  have hl2' : l2 = l' := by
    rw [hl2]
    simp only [hv, hi0]
    rw [List.getElem_append_right (Nat.le_refl _)]
    simp
  refine ⟨d, l' :: ls, hd, hv, ?_, ⟨?_, ?_⟩, ?_⟩
  · show l2.parent = _
    rw [hl2', ← hl']; exact hpar
  · rw [← hl']; exact Nat.le_of_eq hoff.symm
  · rw [← hl']; show Within _ l1.offset.val _; rw [hoff]; exact hw
  · simp only [seg]
    rw [← hl']
    show _ ++ hdr .list size.val ++ seg _ _ l1.offset.val _ = _
    rw [hoff, hseg, hsize', List.drop_of_length_le (by rw [List.length_take]; omega),
      List.nil_append]

/-- `end_list` panics if no list is open. -/
theorem end_list_none (b : buf.RlpBuf) (h : b.open = none) :
    buf.RlpBuf.end_list b = fail .panic := by
  unfold buf.RlpBuf.end_list
  rw [h]
  simp only [core.option.Option.expect, Result.ofOption, bind_fail]

/-! ## The output -/

section
unseal Result

theorem bind_div {α β : Type} (k : α → Result β) : Std.bind (.div : Result α) k = .div :=
  Aeneas.Data.Coinductive.itree_div_bind k

end

/-- A run that returns ran its first part to the end. -/
theorem of_bind_eq_ok {α β : Type} {m : Result α} {k : α → Result β} {v : β}
    (h : Std.bind m k = ok v) : ∃ x, m = ok x ∧ k x = ok v := by
  cases m with
  | ret x => exact ⟨x, rfl, by simpa using h⟩
  | vis i k' =>
    cases i with
    | fail e =>
      have : (Result.vis (.fail e) k' : Result α) = .fail e := by
        rw [Result.fail_eq_vis]
        congr 1
        funext x
        exact x.elim
      rw [this, bind_fail] at h
      simp at h
  | div =>
    rw [bind_div] at h
    simp at h

/-- The loop of `finish` writes the data and the headers of the lists from `i` on. -/
theorem finish_loop.spec (data : alloc.vec.Vec Std.U8) (v : alloc.vec.Vec buf.List) (n : Nat)
    (out : alloc.vec.Vec Std.U8) (pos i : Std.Usize) (hi : i.val ≤ v.val.length)
    (hn : v.val.length - i.val ≤ n)
    (hw : Within data.val.length pos.val (v.val.drop i.val))
    (h : out.val.length + (seg data.val data.val.length pos.val (v.val.drop i.val)).length
      ≤ Usize.max) :
    buf.RlpBuf.finish_loop data v out pos i ⦃ out' pos' =>
      pos'.val ≤ data.val.length ∧ out'.val ++ data.val.drop pos'.val =
        out.val ++ seg data.val data.val.length pos.val (v.val.drop i.val) ⦄ := by
  induction n generalizing out pos i with
  | zero =>
    have hge : v.val.length ≤ i.val := by omega
    have hlt : ¬ i < v.len := by scalar_tac
    rw [buf.RlpBuf.finish_loop]
    simp only [hlt, ↓reduceIte, WP.spec_ok, WP.uncurry'_pair]
    rw [List.drop_of_length_le hge] at hw ⊢
    exact ⟨hw, by simp [seg]⟩
  | succ n ih =>
  rw [buf.RlpBuf.finish_loop]
  by_cases hlt : i < v.len
  · have hlt' : i.val < v.val.length := by scalar_tac
    simp only [hlt, ↓reduceIte, alloc.vec.Vec.index_slice_index]
    rw [List.drop_eq_getElem_cons hlt'] at hw h ⊢
    simp only [seg, List.length_append] at h ⊢
    obtain ⟨hw1, hw2⟩ := hw
    step as ⟨ l, hl ⟩
    have hl' : v.val[i.val] = l := by rw [hl]
    rw [hl'] at hw1 hw2 h ⊢
    have hle := hw2.le
    step as ⟨ s, hs, _ ⟩
    have hs' : s.val = (data.val.take l.offset.val).drop pos.val := by rw [hs, slice_eq]
    have hslen : s.length = ((data.val.take l.offset.val).drop pos.val).length :=
      congrArg List.length hs'
    step as ⟨ out2, hout2 ⟩
    have hout2' : out2.val.length = out.val.length +
        ((data.val.take l.offset.val).drop pos.val).length := by
      rw [hout2, List.length_append, hs']
    step as ⟨ out3, hout3 ⟩
    have hout3' : out3.val.length = out2.val.length + (hdr .list l.payload_size.val).length := by
      rw [hout3, List.length_append]
    step as ⟨ i2, hi2 ⟩
    rw [← hi2] at hw2 h ⊢
    step with ih out3 l.offset i2 (by omega) (by omega) hw2 (by omega)
      as ⟨ out', pos', hpos', hout' ⟩
    refine ⟨hpos', ?_⟩
    rw [hout', hout3, hout2, hs']
    simp only [List.append_assoc]
  · have : v.val.length ≤ i.val := by scalar_tac
    simp only [hlt, ↓reduceIte, WP.spec_ok, WP.uncurry'_pair]
    rw [List.drop_of_length_le this] at hw ⊢
    exact ⟨hw, by simp [seg]⟩

/-- **`finish` gives the bytes that were written.** All lists must be closed. -/
theorem finish.spec (b b' : buf.RlpBuf) (e : List Std.U8) (hn : IsNew b) (h : Appends b b' e)
    (he : e.length ≤ Usize.max) : buf.RlpBuf.finish b' ⦃ v => v.val = e ⦄ := by
  obtain ⟨hdata, hlists, hopen⟩ := hn
  obtain ⟨d, ls, hd, hl, ho, hw, hseg⟩ := h
  rw [hdata, List.nil_append] at hd
  rw [hlists, List.nil_append] at hl
  rw [hopen] at ho
  rw [hdata, List.length_nil] at hw hseg
  have hlen := seg_length b'.data.val hw (Nat.le_refl _)
  rw [hseg, Nat.sub_zero] at hlen
  unfold buf.RlpBuf.finish
  simp only [ho, core.option.Option.is_none, Option.isNone_none, ↓reduceIte]
  step as ⟨ b1, hb1 ⟩
  by_cases h0 : b1 = true
  · rw [h0] at hb1
    have : ls = [] := by
      have : b'.lists.length = 0 := by simpa using hb1
      rw [← hl]
      exact List.length_eq_zero_iff.mp this
    subst this
    simp only [h0, ↓reduceIte, WP.spec_ok]
    rw [← hseg]
    simp [seg]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    unfold buf.add_header_lens
    have hdl : b'.lists.deref.val = ls := by rw [deref_val, hl]
    step with add_header_lens_loop.spec b'.lists.deref b'.data.len 0#usize (by
      rw [hdl]
      show _ + headerLens (ls.drop 0) ≤ _
      rw [List.drop_zero, alloc.vec.Vec.len_val]
      show b'.data.val.length + _ ≤ _
      omega) as ⟨ total, _ ⟩
    have hz : b'.lists.val.drop (0#usize).val = ls := by rw [hl]; rfl
    have hcap : (alloc.vec.Vec.with_capacity Std.U8 total).val = [] := by
      simp [alloc.vec.Vec.with_capacity]
    step with finish_loop.spec b'.data b'.lists _ (alloc.vec.Vec.with_capacity Std.U8 total) 0#usize
      0#usize (Nat.zero_le _) (Nat.le_refl _) (by rw [hz]; exact hw) (by
        rw [hz, hcap]
        show 0 + (seg _ _ 0 ls).length ≤ _
        rw [hseg]; omega) as ⟨ out, pos, hpos, hout ⟩
    simp only [List.drop_zero, hl, hcap, List.nil_append] at hout
    have hout' : out.val ++ b'.data.val.drop pos.val = e := by rw [hout, hseg]
    step as ⟨ s, hs, _ ⟩
    have hle : out.val.length + s.val.length = e.length := by
      rw [← hout', List.length_append, hs]
    step as ⟨ v, hv ⟩
    rw [hv, hs, hout']

/-- `finish` never returns if a list is open. -/
theorem finish_open (b : buf.RlpBuf) (h : b.open ≠ none) (v : alloc.vec.Vec Std.U8) :
    buf.RlpBuf.finish b ≠ ok v := by
  unfold buf.RlpBuf.finish
  cases ho : b.open with
  | none => exact absurd ho h
  | some i =>
    simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
    intro hv
    obtain ⟨_, _, hv⟩ := of_bind_eq_ok hv
    obtain ⟨_, _, hv⟩ := of_bind_eq_ok hv
    obtain ⟨_, _, hv⟩ := of_bind_eq_ok hv
    simp at hv

end Librlp.Proofs
