/-
Numbers stored as arrays of limbs (`bigint_base_t`), and the memory lemmas the proofs about the
library's array loops share. No function of the library is named here.
-/
import Gen.Bigint
import CxxTactic

open Cxx CxxStd

namespace Limbs

open Cxx.Limbs

/-- The width of a limb (`bigint_base_t`) in the checked configuration: 64 for limb64 and 32 for
limb32. -/
abbrev W : Nat := CppType.yabil.bigint.bigint_base_t.width

theorem W_pos : 0 < W := by decide

/-- A count below `2^60` passes the `max_size()` check of a vector of elements of at most 8 bytes
(`wp_vector_checkMaxSize`, `wp_vector_checkResize`, `wp_vector_checkReserve`). -/
theorem max_size_ok {size : Nat} {n : BitVec 64} (h : n.toNat < 2 ^ 60) (hs : 0 < size ∧ size ≤ 8 := by decide) :
    n.toNat ≤ (2 ^ (64 - 1) - 1) / size := by
  have : (2 ^ (64 - 1) - 1) / 8 ≤ (2 ^ (64 - 1) - 1) / size := Nat.div_le_div_left hs.2 hs.1
  have h8 : (2 ^ (64 - 1) - 1) / 8 = 2 ^ 60 - 1 := by decide
  cxx_omega

/-! ## One limb -/

theorem two_le_pow {w : Nat} (hw : 0 < w) : 2 ≤ 2 ^ w := by
  have := Nat.pow_le_pow_right (by decide : 0 < 2) hw
  simpa using this

/-! ## Lists of limbs -/

theorem value_take_succ_of_le (l : List (BitVec W)) (i : Nat) (hi : l.length ≤ i) :
    value (l.take (i + 1)) = value (l.take i) := by
  rw [List.take_of_length_le hi, List.take_of_length_le (Nat.le_succ_of_le hi)]

/-- The limb the second operand contributes at index `i`: `b[i]` below its length, else 0. -/
def limbAt (l : List (BitVec W)) (i : Nat) : BitVec W := l.getD i 0

theorem value_take_succ_limbAt (l : List (BitVec W)) (i : Nat) :
    value (l.take (i + 1)) = value (l.take i) + 2 ^ (W * i) * (limbAt l i).toNat := by
  by_cases hi : i < l.length
  · rw [value_take_succ l i hi]; simp [limbAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  · rw [value_take_succ_of_le l i (by cxx_omega)]; simp [limbAt, List.getD_eq_getElem?_getD, List.getElem?_eq_none_iff.mpr (by cxx_omega : l.length ≤ i)]

/-! ## Memory -/

/-- `p` points to an array holding `l` when `l` is not empty: the data pointer of a span or a
vector, which may be null (or anything) when it is empty. As in `CxxStd.spanAt`. -/
def elemsAt (m : Mem) (p : Ptr) (l : List (BitVec W)) : Prop := 0 < l.length → arrayAt m p l

/-- The objects `p` and `q` point into are different, when both exist. -/
def Apart (p q : Ptr) : Prop := ∀ b, p.block = some b → q.block ≠ some b

theorem elemsAt.write_other_block {m m' : Mem} {p : Ptr} {l : List (BitVec W)} (h : elemsAt m p l)
    (b : Nat) (q : List Nat) (x : Val) (hw : m.write (.loc b q) x = some m')
    (hb : 0 < l.length → p.block ≠ some b) : elemsAt m' p l :=
  fun hl => arrayAt_write_other_block (h hl) b q x hw (hb hl)

theorem elemsAt.deallocate {m : Mem} {p : Ptr} {l : List (BitVec W)} (h : elemsAt m p l)
    (b : Nat) (hb : 0 < l.length → p.block ≠ some b) : elemsAt (m.deallocate b) p l :=
  fun hl => arrayAt_deallocate (h hl) b (hb hl)

theorem elemsAt.block_ne_next {m : Mem} {p : Ptr} {l : List (BitVec W)} (h : elemsAt m p l)
    (hwf : m.wf) : 0 < l.length → p.block ≠ some m.next := by
  intro hl e
  have := arrayAt_blk_lt (h hl) hwf m.next e
  cxx_omega

theorem value_eq_take_last (l : List (BitVec W)) (n : Nat) (h : l.length = n + 1) :
    value l = value (l.take n) + 2 ^ (W * n) * (l[n]' (by cxx_omega)).toNat := by
  rw [← value_take_succ l n (by cxx_omega), List.take_of_length_le (by cxx_omega)]

/-- The value of the counter `i`, a local variable in block `b`. -/
def cnt (m : Mem) (b : Nat) : Nat :=
  match m.read (.loc b []) with
  | some (.bv _ x) => x.toNat
  | _ => 0

theorem cnt_eq {m : Mem} {b : Nat} {i : BitVec 64} (h : m.read (.loc b []) = some (.bv 64 i)) :
    cnt m b = i.toNat := by
  simp [cnt, h]

/-! ## The array loops -/

/-- A block number for a pointer whose block, if any, is at least `lo`: the block `rk` of a result array in fresh
storage, which `add_arrays_correct` and `sub_arrays_correct` name. -/
theorem exists_block_ge {d : Ptr} {lo : Nat} (h : ∀ b, d.block = some b → lo ≤ b) :
    ∃ db, (∀ b, d.block = some b → b = db) ∧ lo ≤ db := by
  cases hd : d.block with
  | none => exact ⟨lo, by simp, Nat.le_refl _⟩
  | some b => exact ⟨b, by simp, h b hd⟩

/-- The memory effects of one iteration of the loops: `r[i] = d`, then `++i` on the counter in
block `ib`. Both writes succeed and change only `r`'s block `rk` and the counter's, the array of
`rk` keeps the length it has in `m0`, and the operands `a` and `b` are unchanged. -/
theorem iteration_mem {m : Mem} (hwf : m.wf) {ib : Nat} {i : BitVec 64} (hi : m.read (.loc ib []) = some (.bv 64 i))
    {a b r : Ptr} {rk : Nat} (hrk : ∀ b, r.block = some b → b = rk) {m0 : Mem}
    (hl : ∀ es, m0.val rk = some (.array es) → ∃ es', m.val rk = some (.array es') ∧ es'.length = es.length)
    {la lb out : List (BitVec W)} (ha : elemsAt m a la) (hb : elemsAt m b lb)
    (hr : arrayAt m r out) (hko : i.toNat < out.length) (hra : 0 < la.length → Apart r a)
    (hrb : 0 < lb.length → Apart r b) (hia : 0 < la.length → a.block ≠ some ib)
    (hib : 0 < lb.length → b.block ≠ some ib) (hir : r.block ≠ some ib) (d : BitVec W) :
    ∃ m2, m.write (r.offset i.toNat) (.bv W d) = some m2 ∧ m2.read (.loc ib []) = some (.bv 64 i) ∧
      ∃ m3, m2.write (.loc ib []) (.bv 64 (i + 1#64)) = some m3 ∧
        m3.read (.loc ib []) = some (.bv 64 (i + 1#64)) ∧
        elemsAt m3 a la ∧ elemsAt m3 b lb ∧ elemsAt m3 r (out.set i.toNat d) ∧
        KeepsExcept (fun b => b = rk ∨ b = ib) m m3 ∧
        ∀ es, m0.val rk = some (.array es) → ∃ es', m3.val rk = some (.array es') ∧ es'.length = es.length := by
  obtain ⟨m2, hw2⟩ := arrayAt_write_exists hr _ hko (Storable.toVal d)
  have hr2 := arrayAt_write hr _ hko d hw2
  obtain ⟨rb, pre, j, es0, rfl, -⟩ := hr
  have hw2' := hw2
  rw [Ptr.offset_elem] at hw2'
  have hrbk : rb = rk := hrk rb rfl
  have ha2 := ha.write_other_block rb _ _ hw2' (fun hl => hra hl rb rfl)
  have hb2 := hb.write_other_block rb _ _ hw2' (fun hl => hrb hl rb rfl)
  have hrbib : rb ≠ ib := fun e => hir (by rw [e]; rfl)
  have hi2 : m2.read (.loc ib []) = some (.bv 64 i) := by
    rw [Mem.read_write_other m m2 rb _ _ ib [] hw2' (Or.inl hrbib), hi]
  obtain ⟨m3, hw3⟩ := Mem.write_exists m2 ib [] (.bv 64 (i + 1#64)) _ hi2
  refine ⟨m2, hw2, hi2, m3, hw3, Mem.read_write_same _ _ _ _ _ hw3,
    ha2.write_other_block ib [] _ hw3 hia, hb2.write_other_block ib [] _ hw3 hib,
    fun _ => arrayAt_write_other_block hr2 ib [] _ hw3 hir, by cxx_kept, fun es hes => ?_⟩
  obtain ⟨e1, h1, l1⟩ := hl es hes
  subst hrbk
  obtain ⟨e2, h2, l2⟩ := Mem.write_array_length _ _ _ _ _ (by simp) hw2' e1 h1
  exact ⟨e2, by rw [Mem.val_write_other _ _ _ _ _ _ hw3 (Ne.symm hrbib), h2], l2.trans l1⟩

/-! ## Loops that write a result vector -/

/-- A store into element `k` of the result vector, through its data pointer `d`: the vector holds
the list with element `k` replaced, and the memory changes only in `d`'s block. -/
theorem store_result {m m' : Mem} {rb : Nat} {rp : List Nat} {d : Ptr} {R : List (BitVec W)} {k : Nat}
    {x : BitVec W} (hv : vectorAt 64 m (.loc rb rp) (R.map Storable.toVal)) (hd : vectorData m (.loc rb rp) d)
    (hdrb : d.block ≠ some rb) (hk : k < R.length) (hw : m.write (d.offset k) (Storable.toVal x) = some m') :
    vectorAt 64 m' (.loc rb rp) ((R.set k x).map Storable.toVal) ∧ vectorData m' (.loc rb rp) d ∧
      ∃ b q, d.offset k = .loc b q ∧ d.block = some b := by
  have hA := vectorAt_arrayAt hv hd (by cxx_omega)
  have hA' := arrayAt_write hA k hk x hw
  obtain ⟨b, q, hq, hb⟩ := arrayAt_loc hA (k : Int)
  rw [hq] at hw
  have hbrb : b ≠ rb := fun e => hdrb (hb.trans (by rw [e]))
  have hpb : ∀ b', (Ptr.loc rb rp).block = some b' → m'.val b' = m.val b' := fun b' hb' => by
    simp [Ptr.block] at hb'; subst hb'
    exact Mem.val_write_other _ _ _ _ _ _ hw hbrb
  refine ⟨vectorAt_of_storage (xs := R.set k x) hv hpb (by simp) (fun d' hd' => ?_), vectorData_frame hd hpb,
    b, q, hq, hb⟩
  rw [vectorData_unique hd' hd]
  refine ⟨fun _ => hA', fun b' es hb' hv0 => ?_⟩
  rw [hb] at hb'; simp at hb'; subst hb'
  obtain ⟨b0, pre, i0, es0, hd0, _⟩ := hA
  subst hd0
  rw [Ptr.offset_elem] at hq
  simp only [Ptr.loc.injEq] at hq
  obtain ⟨rfl, rfl⟩ := hq
  exact Mem.write_array_length _ _ _ _ _ (by simp) hw _ hv0

/-- A write that the generated code makes, into a location that holds a value. -/
theorem exists_write {m : Mem} {b : Nat} {p : List Nat} {x old : Val} {P : Mem → Prop}
    (h : m.read (.loc b p) = some old) (k : ∀ m', m.write (.loc b p) x = some m' → P m') :
    ∃ m', m.write (.loc b p) x = some m' ∧ P m' := by
  obtain ⟨m', hw⟩ := Mem.write_exists m b p x old h
  exact ⟨m', hw, k m' hw⟩

/-- A write into the whole of a block just allocated. -/
theorem exists_write_fresh {M : Mem} {v x : Val} {P : Mem → Prop}
    (k : ∀ m', (M.allocate v).write (.loc M.next []) x = some m' → P m') :
    ∃ m', (M.allocate v).write (.loc M.next []) x = some m' ∧ P m' :=
  exists_write (by simp [Mem.read_loc, Mem.val_allocate]; rfl) k

/-- `vector()` in a block just allocated, by `wp_vector_ctor`: the block reads as a vector without storage, and no
other block changes. -/
theorem wp_vector_ctor_fresh {M : Mem} {v : Val} (hwf : M.wf) (Q : Unit → Mem → Prop) (E : Exn → Mem → Prop)
    (hq : ∀ m', m'.read (.loc M.next []) = some (.struct [.ptr .null, .bv 64 0, .bv 64 0]) → m'.wf →
      m'.next = M.next + 1 → (∀ b, b < M.next → m'.val b = M.val b) → Q () m') :
    wp (vector.ctor 64 (.loc M.next [])) Q E (M.allocate v) :=
  wp_vector_ctor (old := v) (by simp [Mem.read_loc, Mem.val_allocate]) Q E (fun m' hv hd hc =>
    hq m' (read_of_vectorAt_nil hv hd) (hc.wf (Mem.wf_allocate hwf v)) (by rw [hc.next_eq]; simp) (fun b hb => by
      rw [hc.val b (by simp [Ptr.block]; omega)]; simp [Mem.val_allocate, show b ≠ M.next by omega]))

/-- A vector that reads `{null, 0, 0}` has no storage. -/
theorem vectorData_of_empty {m : Mem} {p : Ptr} (h : m.read p = some (.struct [.ptr .null, .bv 64 0, .bv 64 0]))
    {d : Ptr} (hd : vectorData m p d) : d = .null := by
  unfold vectorData at hd
  rw [Mem.read_field _ _ _ 0 h] at hd
  simpa using hd.symm

/-- `v.resize(n)` to at least the vector's length: the grown case of `wp_vector_resize_grow` and the
unchanged one of `wp_vector_resize_shrink`, with the frame facts of the former. -/
theorem wp_vector_resize_ge {w : Nat} {m : Mem} {p : Ptr} {l : List Val} (impl : StdImpl) (blank zero : Val)
    (h : vectorAt w m p l) (hwf : m.wf) (n : BitVec w) (hn : l.length ≤ n.toNat) (hgrow : 2 * n.toNat + 1 < 2 ^ w)
    (Q : Unit → Mem → Prop) (E : Exn → Mem → Prop)
    (hq : ∀ m', vectorAt w m' p (l ++ List.replicate (n.toNat - l.length) zero) → m'.wf → m.next ≤ m'.next →
      (∀ b, b < m.next → p.block ≠ some b → (∀ d, vectorData m p d → d.block ≠ some b) → m'.val b = m.val b) →
      (∀ d b, vectorData m' p d → d.block = some b → b < m.next → vectorData m p d) →
      (∀ pb pp, p = .loc pb pp → ∀ q, PathDisjoint pp q → m'.read (.loc pb q) = m.read (.loc pb q)) →
      Q () m') :
    wp (vector.resize w impl blank zero p n) Q E m := by
  rcases Nat.lt_or_eq_of_le hn with hlt | heq
  · exact wp_vector_resize_grow impl blank zero h hwf n hlt hgrow Q E fun m' a hk c d =>
      hq m' a hk.wf hk.next_le (fun b hb h1 h2 => hk.val b hb ⟨h1, h2⟩) c d
  · refine wp_vector_resize_shrink impl blank zero h hwf n (by cxx_omega) Q E
      (fun m' hv hk hvd hn' hpath => hq m' ?_ hk.wf hk.next_le (fun b hb h1 h2 => hk.val b hb ⟨h1, h2⟩) ?_ hpath)
    · rw [← heq, List.take_length] at hv; rw [← heq, Nat.sub_self, List.replicate_zero, List.append_nil]; exact hv
    · intro d b hd _ _
      obtain ⟨d0, hd0⟩ := vectorAt_data h
      rw [vectorData_unique hd (hvd d0 hd0)]; exact hd0

end Limbs
