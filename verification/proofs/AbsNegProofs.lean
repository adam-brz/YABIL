/-
Proofs about the span constructor `BigInt(const std::span<const bigint_base_t> &, Sign)`, `BigInt::abs()`
(libs/bigint/src/BigInt.cpp) and the unary `BigInt::operator-()` (libs/bigint/src/BigIntArithmeticOperators.cpp), for
64- and 32-bit limbs. The constructor finds the last non-zero limb with `find_if` over reverse iterators, inserts the
limbs up to it into the empty vector, then calls `set_sign`; `-x` copies `x` and flips the sign with `set_sign`.
-/
import Gen.Bigint
import CxxTactic
import CtorProofs
import SignParityProofs

open Cxx CxxStd
namespace AbsNegProofs
open BigIntBasics CtorProofs Limbs SignParityProofs

/-- The first `k` elements of an array view are an array view. -/
theorem arrayAt_take {α : Type} [Storable α] {m : Mem} {p : Ptr} {l : List α} (h : arrayAt m p l) (k : Nat) :
    arrayAt m p (l.take k) := by
  obtain ⟨b, pre, i, es, rfl, hr, hlen, hes⟩ := h
  refine ⟨b, pre, i, es, rfl, hr, by simp; cxx_omega, fun j hj => ?_⟩
  simp only [List.length_take] at hj
  simp only [List.getElem_take]
  exact hes j (by cxx_omega)

/-- `reverse_iterator(it)` built in a cell `c`, then its `base()`: `it`, with only the cell changed. -/
theorem ri_ctor_base {M : Mem} {c : Nat} (hwf : M.wf) (hc0 : (M.val c).isSome = true) (it : Ptr)
    (Q : Ptr → Mem → Prop) (E : Exn → Mem → Prop)
    (hQ : ∀ M', M'.wf → M'.next = M.next → (∀ b, b ≠ c → M'.val b = M.val b) →
      M'.read (.loc c []) = some (.struct [.ptr it]) → Q it M') :
    wp (reverse_iterator.ctor (.loc c []) it) (fun _ m => wp (reverse_iterator.base (.loc c [])) Q E m) E M := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hc0
  have hc : M.read (.loc c []) = some v := by rw [Mem.read_loc, hv]; rfl
  obtain ⟨M', hw⟩ := Mem.write_exists M c [] (.struct [.ptr it]) v hc
  have hr := Mem.read_write_same _ _ _ _ _ hw
  simp only [reverse_iterator.ctor, reverse_iterator.base, wp_storeVal, wp_load]
  refine ⟨M', hw, .ptr it, by rw [Mem.read_field _ _ _ 0 hr]; rfl, it, rfl, ?_⟩
  exact hQ M' (Mem.wf_write hwf hw) (Mem.write_next _ _ _ _ hw)
    (fun b hb => Mem.val_write_other _ _ _ _ _ _ hw (Ne.symm hb)) hr

/-- The limbs up to the last non-zero one: the same value, and normalized. -/
theorem take_last_nonzero (xs : List (BitVec W)) (k : Nat) (hkl : k ≤ xs.length)
    (hP : ∀ hk : 0 < k, (xs[k - 1]'(by cxx_omega) != 0) = true)
    (hnot : ∀ j (hj : j < xs.length), k ≤ j → (xs[j] != 0) = false) :
    value (xs.take k) = value xs ∧ Normalized (xs.take k) := by
  constructor
  · have h := value_append (xs.take k) (xs.drop k)
    rw [List.take_append_drop] at h
    have h0 : value (xs.drop k) = 0 := value_eq_zero_of_all_zero _ (fun x hx => by
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
      have := hnot (k + j) (by simp at hj; cxx_omega) (by cxx_omega)
      simp only [List.getElem_drop]
      simpa using this)
    rw [h, h0]; simp
  · unfold Normalized
    by_cases hk : k = 0
    · subst hk; simp
    · have hne : xs.take k ≠ [] := by
        intro h; have := congrArg List.length h; rw [List.length_take, List.length_nil] at this; cxx_omega
      rw [List.getLast?_eq_some_getLast hne, List.getLast_eq_getElem]
      have hP' := hP (by cxx_omega)
      simp only [List.length_take, List.getElem_take, ne_eq, Option.some.injEq]
      have hmin : min k xs.length - 1 = k - 1 := by cxx_omega
      simp only [hmin]
      intro h
      simp [h] at hP'

/-- **`BigInt(const std::span<const bigint_base_t> &raw_data, Sign sign)`**, constructing in the live object `this`
(the span object and its elements outside `this`'s block, fewer than `2^63` limbs): the canonical `BigInt` of `sign`
applied to the value of the limbs. -/
theorem ctor_span_correct (tb : Nat) (tp : List Nat) (sp da : Ptr) (xs : List (BitVec W)) (s : BitVec 8)
    (hs : s = 0 ∨ s = 1) (m : Mem) (hwf : m.wf) (hsp : spanAt 64 m sp da xs) (hxl : xs.length < 2 ^ 63)
    (hspb : sp.block ≠ some tb) (hdab : 0 < xs.length → da.block ≠ some tb)
    (v0 v1 : Val) (hthis : m.read (.loc tb tp) = some (.struct [v0, v1])) :
    wpOk (Cpp.yabil.bigint.BigInt.«ctor(const std::span<const bigint_base_t> &, Sign)» (.loc tb tp) sp s)
      (fun _ m' => CtorPost m tb tp (signed s (value xs)) m') m := by
  cxx_vcgen [Cpp.yabil.bigint.BigInt.«ctor(const std::span<const bigint_base_t> &, Sign)», vector.ctor]
  simp only [Ptr.field_loc]
  obtain ⟨m1, m2, hw1, hw2⟩ := ctor_writes 0 hthis
  obtain ⟨hwf2, hn2, htb, he, hs2, hf2⟩ := ctor_init hwf hthis hw1 hw2
  have hp2 := ctor_init_paths hw1 hw2
  refine ⟨m1, hw1, m2, hw2, ?_⟩
  -- Four cells: the reverse iterators `__t1`, `__t2`, then `__t5` and the lambda `__t8` (allocated after the span reads).
  have hspb' : ∀ b, sp.block = some b → b ≠ tb := fun b hb e => hspb (e ▸ hb)
  have hdab' : 0 < xs.length → ∀ b, da.block = some b → b ≠ tb := fun hpos b hb e => hdab hpos (e ▸ hb)
  have hsp2 : spanAt 64 m2 sp da xs :=
    spanAt_congr hsp (fun b hb => hf2 b (hspb' b hb)) (fun hpos b hb => hf2 b (hdab' hpos b hb))
  have hspl : ∀ b, sp.block = some b → b < m.next := fun b hb => by
    cases sp with
    | null => simp [Ptr.block] at hb
    | loc pb pp => simp [Ptr.block] at hb; subst hb; exact Mem.blk_lt_of_read hwf hsp.1
  have hdal : 0 < xs.length → ∀ b, da.block = some b → b < m.next := fun hpos b hb =>
    arrayAt_blk_lt (hsp.2.2 hpos) hwf b hb
  have hspA : ∀ M : Mem, (∀ b, b < m.next → M.val b = m2.val b) → spanAt 64 M sp da xs := fun M hM =>
    spanAt_congr hsp2 (fun b hb => hM b (hspl b hb)) (fun hpos b hb => hM b (hdal hpos b hb))
  have hA : ∀ (M : Mem) (v : Val) b, b < M.next → (M.allocate v).val b = M.val b := fun M v b hb => by
    simp [Mem.val_allocate, show b ≠ M.next by cxx_omega]
  -- The cells `c1 = m.next` (`__t1`) and `c1 + 1` (`__t2`).
  have hA2f : ∀ v1 v2 : Val, ∀ b, b < m.next → ((m2.allocate v1).allocate v2).val b = m2.val b := fun v1 v2 b hb => by
    rw [hA _ _ _ (by simp; cxx_omega), hA _ _ _ (by cxx_omega)]
  rw [wp_span_end (hspA _ (hA2f _ _))]
  refine ri_ctor_base (by cxx_wf) (by simp [Mem.val_allocate]) _ _ _ (fun W1 hwfW1 hnW1 hfW1 hrW1 => ?_)
  simp only [Mem.allocate_next] at hnW1
  have hW1f : ∀ v : Val, ∀ b, b < m.next → (W1.allocate v).val b = m2.val b := fun v b hb => by
    rw [hA _ _ _ (by cxx_omega), hfW1 b (by simp; cxx_omega), hA2f _ _ b hb]
  rw [wp_span_begin (hspA _ (hW1f _))]
  refine ri_ctor_base (by cxx_wf) (by simp [Mem.val_allocate]) _ _ _ (fun W2 hwfW2 hnW2 hfW2 hrW2 => ?_)
  simp only [Mem.allocate_next] at hnW2
  have hW2f : ∀ v : Val, ∀ b, b < m.next → (W2.allocate v).val b = m2.val b := fun v b hb => by
    rw [hA _ _ _ (by cxx_omega), hfW2 b (by cxx_omega), hW1f _ b hb]
  have harr : ∀ v : Val, 0 < xs.length → arrayAt (W2.allocate v) da xs := fun v hpos =>
    arrayAt_congr (hsp2.2.2 hpos) (fun b hb => hW2f v b (hdal hpos b hb))
  refine wp_find_if_rev (fun x : BitVec W => x != 0) _ da xs _ (harr _) (fun k hk => ?_) _ _ (fun k hkl hP hnot => ?_)
  · cxx_unfold
    rw [wpOk, wp_bind, wp_load_arrayAt (harr _ (by cxx_omega)) k hk]
    simp [wp_pure]
  have hc1v : ∀ v : Val, ((W2.allocate v).val m2.next).isSome = true := fun v => by
    rw [hA _ _ _ (by cxx_omega), hfW2 _ (by cxx_omega), hA _ _ _ (by cxx_omega), hfW1 _ (by simp), hA _ _ _ (by simp)]
    simp [Mem.val_allocate]
  refine ri_ctor_base (by cxx_wf) (hc1v _) _ _ _ (fun W3 hwfW3 hnW3 hfW3 hrW3 => ?_)
  simp only [Mem.allocate_next] at hnW1 hnW2 hnW3 ⊢
  have hv3_1 : W3.val m2.next = some (.struct [.ptr (da.offset k)]) := val_of_read_nil hrW3
  have hv3_2 : W3.val (m2.next + 1) = some (.struct [.ptr (da.offset xs.length)]) := by
    rw [hfW3 _ (by cxx_omega), hA _ _ _ (by cxx_omega), hfW2 _ (by cxx_omega), hA _ _ _ (by cxx_omega)]
    exact val_of_read_nil hrW1
  have hv3_3 : W3.val (m2.next + 1 + 1) = some (.struct [.ptr da]) := by
    rw [hfW3 _ (by cxx_omega), hA _ _ _ (by cxx_omega)]
    rw [hnW1] at hrW2; exact val_of_read_nil hrW2
  have hv3_4 : (W3.val (m2.next + 1 + 1 + 1)).isSome = true := by
    rw [hfW3 _ (by cxx_omega), ← hnW1, ← hnW2]; simp [Mem.val_allocate]
  rw [hnW3, hnW2, hnW1]
  refine ⟨by simp [Mem.val_allocate, Mem.val_deallocate, hv3_1]; split <;> rfl,
    by simp [Mem.val_allocate, Mem.val_deallocate]; split <;> first | rfl | exact hv3_4,
    by simp [Mem.val_allocate, Mem.val_deallocate, hv3_3]; split <;> rfl,
    by simp [Mem.val_allocate, Mem.val_deallocate, hv3_2]; split <;> rfl, ?_⟩
  -- After the frees: below `m.next` as after the member initialisers, and the cell `lastNonZeroDigitIt` at `W3.next`.
  have hDf : ∀ b, b < m.next → (((((W3.allocate (Storable.toVal (da.offset k))).deallocate m2.next).deallocate
      (m2.next + 1 + 1 + 1)).deallocate (m2.next + 1 + 1)).deallocate (m2.next + 1)).val b = m2.val b := fun b hb => by
    simp only [Mem.val_deallocate, show b ≠ m2.next by cxx_omega, show b ≠ m2.next + 1 by cxx_omega,
      show b ≠ m2.next + 1 + 1 by cxx_omega, show b ≠ m2.next + 1 + 1 + 1 by cxx_omega, ite_false]
    rw [hA _ _ _ (by cxx_omega), hfW3 _ (by cxx_omega), hW2f _ b hb]
  have heD : ((((((W3.allocate (Storable.toVal (da.offset k))).deallocate m2.next).deallocate
      (m2.next + 1 + 1 + 1)).deallocate (m2.next + 1 + 1)).deallocate (m2.next + 1))).read (.loc tb (tp ++ [0])) =
      some (.struct [.ptr .null, .bv 64 0, .bv 64 0]) := by
    rw [Mem.read_of_val_eq (hDf tb htb)]; exact he
  have hDc : ((((((W3.allocate (Storable.toVal (da.offset k))).deallocate m2.next).deallocate
      (m2.next + 1 + 1 + 1)).deallocate (m2.next + 1 + 1)).deallocate (m2.next + 1))).val (m2.next + 1 + 1 + 1 + 1) =
      some (Storable.toVal (da.offset k)) := by
    simp [Mem.val_deallocate, Mem.val_allocate, hnW3, hnW2, hnW1]
  have hDn : ((((((W3.allocate (Storable.toVal (da.offset k))).deallocate m2.next).deallocate
      (m2.next + 1 + 1 + 1)).deallocate (m2.next + 1 + 1)).deallocate (m2.next + 1))).next = m2.next + 1 + 1 + 1 + 1 + 1 := by
    simp [hnW3, hnW2, hnW1]
  have hDwf : ((((((W3.allocate (Storable.toVal (da.offset k))).deallocate m2.next).deallocate
      (m2.next + 1 + 1 + 1)).deallocate (m2.next + 1 + 1)).deallocate (m2.next + 1))).wf := by
    have h := Mem.wf_allocate hwfW3 (Storable.toVal (da.offset k))
    refine Mem.wf_deallocate (Mem.wf_deallocate (Mem.wf_deallocate (Mem.wf_deallocate h ?_) ?_) ?_) ?_ <;>
      simp [hnW3, hnW2, hnW1] <;> cxx_omega
  generalize ((((((W3.allocate (Storable.toVal (da.offset k))).deallocate m2.next).deallocate
      (m2.next + 1 + 1 + 1)).deallocate (m2.next + 1 + 1)).deallocate (m2.next + 1))) = D at hDf heD hDc hDn hDwf ⊢
  refine wp_vector_begin (vectorAt_empty_of_read heD) _ _ (fun d hd => ?_)
  have hdn := vectorData_of_empty heD hd
  subst hdn
  refine ⟨Storable.toVal Ptr.null, by simp [Mem.read_loc, Mem.val_allocate], Ptr.null, Storable.ofVal_toVal _, ?_⟩
  have hEf : ∀ b, b < m.next → (D.allocate (Storable.toVal Ptr.null)).val b = m2.val b := fun b hb => by
    rw [hA _ _ _ (by cxx_omega), hDf b hb]
  rw [wp_span_begin (hspA _ hEf)]
  refine ⟨Storable.toVal (da.offset k), by rw [Mem.read_loc, hA _ _ _ (by cxx_omega), hDc]; rfl, da.offset k,
    Storable.ofVal_toVal _, ?_⟩
  have heE : (D.allocate (Storable.toVal Ptr.null)).read (.loc tb (tp ++ [0])) =
      some (.struct [.ptr .null, .bv 64 0, .bv 64 0]) := by
    rw [Mem.read_of_val_eq (hEf tb htb)]; exact he
  have hvE := vectorAt_empty_of_read heE
  have hkl' : (xs.take k).length = k := by simp; cxx_omega
  have harr' : 0 < xs.length → arrayAt (D.allocate (Storable.toVal Ptr.null)) da xs := fun hpos =>
    arrayAt_congr (hsp2.2.2 hpos) (fun b hb => hEf b (hdal hpos b hb))
  have hdE : vectorData (D.allocate (Storable.toVal Ptr.null)) (.loc tb (tp ++ [0])) .null := by
    unfold vectorData; rw [Mem.read_field _ _ _ 0 heE]; rfl
  refine wp_vector_insert_range (xs := xs.take k) CxxTarget.stdImpl Val.indeterminate hvE (Mem.wf_allocate hDwf _)
    hdE (i := 0) (by simp) (by rfl)
    (fun x h => by cases h) (fun hpos => arrayAt_take (harr' (by rw [hkl'] at hpos; cxx_omega)) k) (by rw [hkl']) (fun b hb => by simp [Ptr.block] at hb)
    (fun c _ hc => by
      simp only [CxxTarget.stdImpl, CxxStd.libcxx, CxxStd.libstdcxxOf, List.length_nil] at hc ⊢; rw [hkl'] at hc ⊢; cxx_omega) _ _ (fun M4 d4 hv4 hd4 hkM4 hold4 hpath4 => ?_)
  have hwf4 := hkM4.wf
  have hn4 := hkM4.next_le
  have hfr4 := hkM4.val₂
  simp only [List.take_nil, List.drop_nil, List.nil_append, List.append_nil, Mem.allocate_next] at hv4 hn4 hfr4 hold4
  have hdis : PathDisjoint (tp ++ [0]) (tp ++ [1]) := PathDisjoint.append_singleton (by decide)
  have hnull : ∀ b, b < D.next + 1 → (∀ d, vectorData (D.allocate (Storable.toVal Ptr.null)) (.loc tb (tp ++ [0])) d →
      d.block ≠ some b) := fun b _ d hd e => by rw [vectorData_unique hd hdE] at e; simp [Ptr.block] at e
  have hM4 : ∀ b, b < D.next + 1 → b ≠ tb → M4.val b = (D.allocate (Storable.toVal Ptr.null)).val b := fun b hb hne =>
    hfr4 b hb (by simp [Ptr.block]; cxx_omega) (hnull b hb)
  have hd4f : ∀ b, d4.block = some b → D.next + 1 ≤ b := fun b hb => by
    refine Nat.le_of_not_lt (fun hlt => ?_)
    have := hold4 d4 b hd4 hb hlt
    rw [vectorData_unique this hdE] at hb; simp [Ptr.block] at hb
  have hF5 : ∀ b, b ≠ D.next → (M4.deallocate D.next).val b = M4.val b := fun b hb => by simp [Mem.val_deallocate, hb]
  refine ⟨by rw [hM4 _ (by cxx_omega) (by cxx_omega)]; simp [Mem.val_allocate], ?_⟩
  have hbig : bigIntAt (M4.deallocate D.next) tb tp (xs.take k) 0 := by
    refine ⟨vectorAt_congr hv4 hd4 (fun b hb => hF5 b (by simp [Ptr.block] at hb; cxx_omega))
      (fun b hb => hF5 b (by have := hd4f b hb; cxx_omega)), ?_⟩
    rw [Mem.read_of_val_eq (hF5 tb (by cxx_omega)), hpath4 tb (tp ++ [0]) rfl (tp ++ [1]) hdis,
      Mem.read_of_val_eq (hEf tb htb)]
    exact hs2
  obtain ⟨hvt, hnt⟩ := take_last_nonzero xs k hkl hP hnot
  have hd4' : vectorData (M4.deallocate D.next) (.loc tb (tp ++ [0])) d4 :=
    vectorData_frame hd4 (fun b hb => by simp [Ptr.block] at hb; subst hb; exact hF5 _ (by cxx_omega))
  refine set_sign_correct tb tp (xs.take k) 0 _ hbig ⟨hnt, fun _ => rfl, Or.inl rfl⟩
    (Mem.wf_deallocate hwf4 (by cxx_omega)) s hs _ _ (fun M5 hb5 hw5 hv5 hwf5 hn5 hf5 hd5 hp5 => ?_)
  have hcell : M5.val (m2.next + 1 + 1 + 1 + 1) = some (Storable.toVal (da.offset k)) := by
    rw [hf5 _ (by cxx_omega), hF5 _ (by cxx_omega), hM4 _ (by cxx_omega) (by cxx_omega), hA _ _ _ (by cxx_omega), hDc]
  have hF6 : ∀ b, b ≠ m2.next + 1 + 1 + 1 + 1 → (M5.deallocate (m2.next + 1 + 1 + 1 + 1)).val b = M5.val b :=
    fun b hb => by simp [Mem.val_deallocate, hb]
  have hd5' := hd5 d4 hd4'
  refine ⟨by rw [hcell]; rfl, xs.take k, _, bigIntAt_congr hb5 (hF6 tb (by cxx_omega)) (fun d hd b hb => by
      rw [vectorData_unique hd hd5'] at hb; exact hF6 b (by have := hd4f b hb; cxx_omega)),
    hw5, by rw [hv5, hvt], Mem.wf_deallocate hwf5 (by rw [hn5]; simp; cxx_omega), by simp [hn5]; cxx_omega, fun b hb hne => ?_,
    fun d hd b hb => ?_, fun q hq => ?_⟩
  · rw [hF6 b (by cxx_omega), hf5 b hne, hF5 b (by cxx_omega), hM4 b (by cxx_omega) hne, hEf b hb, hf2 b hne]
  · have hd6 : vectorData M5 (.loc tb (tp ++ [0])) d :=
      vectorData_frame hd (fun b' hb' => by simp [Ptr.block] at hb'; subst hb'; exact (hF6 _ (by cxx_omega)).symm)
    rw [vectorData_unique hd6 hd5'] at hb
    have := hd4f b hb; cxx_omega
  · rw [Mem.read_of_val_eq (hF6 tb (by cxx_omega)), hp5 q hq, Mem.read_of_val_eq (hF5 tb (by cxx_omega)),
      hpath4 tb (tp ++ [0]) rfl q (hq.append_left 0), Mem.read_of_val_eq (hEf tb htb), hp2 q hq]

/-- **`BigInt::abs()`**, built in the return slot `ret` (outside `this`'s block and storage): the canonical `BigInt` of
`|x|` (`value xs`), through a span over `this`'s limbs and the span constructor. -/
theorem abs_correct (tb : Nat) (tp : List Nat) (xs : List (BitVec W)) (sx : BitVec 8) (m : Mem) (hwf : m.wf)
    (hx : bigIntAt m tb tp xs sx) (hxl : xs.length < 2 ^ 63) (rb : Nat) (rp : List Nat) (v0 v1 : Val)
    (hret : m.read (.loc rb rp) = some (.struct [v0, v1]))
    (hrs : ∀ d, vectorData m (.loc tb (tp ++ [0])) d → d.block ≠ some rb) :
    wpOk (Cpp.yabil.bigint.BigInt.abs (.loc tb tp) (.loc rb rp)) (fun _ m' => CtorPost m rb rp (value xs) m') m := by
  unfold Cpp.yabil.bigint.BigInt.abs
  simp only [wp_bind, wp_alloc, Ptr.field_loc, wp_pure, wp_free_loc]
  obtain ⟨dx, hdx⟩ := vectorAt_data hx.1
  have hdxl := vectorData_blk_lt hx.1 hdx hwf
  have hrb : rb < m.next := Mem.blk_lt_of_read hwf hret
  have htb : tb < m.next := Mem.blk_lt_of_read hwf hx.2
  have hA : ∀ (v : Val) b, b < m.next → (m.allocate v).val b = m.val b := fun v b hb => by
    simp [Mem.val_allocate, show b ≠ m.next by cxx_omega]
  refine wp_span_ctor_vector m.next [] _ xs _ (vectorAt_frame hx.1 hwf (hA _)) _
    (by simp [Mem.read_loc, Mem.val_allocate]; rfl) (fun d hd e => ?_) _ _ (fun M1 d hsp hd hcM1 => ?_)
  · have hd' : vectorData m (.loc tb (tp ++ [0])) d :=
      vectorData_frame hd (fun b hb => by simp [Ptr.block] at hb; subst hb; exact (hA _ _ (by cxx_omega)).symm)
    rw [vectorData_unique hd' hdx] at e; have := hdxl _ e; cxx_omega
  have hf1 := hcM1.val_ne
  have hwf1 := hcM1.wf (Mem.wf_allocate hwf _)
  have hn1 := hcM1.next_eq
  simp only [Mem.allocate_next] at hn1
  have hd' : vectorData m (.loc tb (tp ++ [0])) d :=
    vectorData_frame hd (fun b hb => by simp [Ptr.block] at hb; subst hb; exact (hA _ _ (by cxx_omega)).symm)
  have hdl : ∀ b, d.block = some b → b < m.next := fun b hb => by rw [vectorData_unique hd' hdx] at hb; exact hdxl b hb
  have hret1 : M1.read (.loc rb rp) = some (.struct [v0, v1]) := by
    rw [Mem.read_of_val_eq (hf1 rb (by cxx_omega)), Mem.read_of_val_eq (hA _ rb hrb)]; exact hret
  refine wp_consequence (fun _ M2 h2 => ?_) (fun _ _ h => h)
    (ctor_span_correct rb rp (.loc m.next []) d xs 0 (Or.inl rfl) M1 hwf1 hsp hxl (by simp [Ptr.block]; cxx_omega)
      (fun _ e => hrs d hd' e) v0 v1 hret1)
  obtain ⟨zs, sz, hz, hwz, hvz, hwf2, hn2, hfr2, hfrs2, hp2⟩ := h2
  rw [hn1] at hn2 hfr2 hfrs2
  have hF : ∀ b, b ≠ m.next → (M2.deallocate m.next).val b = M2.val b := fun b hb => by
    simp [Mem.val_deallocate, hb]
  refine ⟨by rw [hfr2 _ (by cxx_omega) (by cxx_omega)]; exact Mem.val_isSome_of_read hsp.1, zs, sz, ?_, hwz,
    by rw [hvz]; simp [signed], Mem.wf_deallocate hwf2 (by cxx_omega), by simp; cxx_omega, fun b hb hne => ?_,
    fun d' hd2 b hb => ?_, fun q hq => by
      rw [Mem.read_of_val_eq (hF rb (by cxx_omega)), hp2 q hq, Mem.read_of_val_eq (hf1 rb (by cxx_omega)),
        Mem.read_of_val_eq (hA _ rb hrb)]⟩
  · obtain ⟨dz, hdz⟩ := vectorAt_data hz.1
    exact bigIntAt_congr hz (hF rb (by cxx_omega)) (fun d0 hd0 b hb => by
      rw [vectorData_unique hd0 hdz] at hb; exact hF b (by have := hfrs2 dz hdz b hb; cxx_omega))
  · rw [hF b (by cxx_omega), hfr2 b (by cxx_omega) hne, hf1 b (by cxx_omega), hA _ b hb]
  · obtain ⟨dz, hdz⟩ := vectorAt_data hz.1
    have hd3 : vectorData M2 (.loc rb (rp ++ [0])) d' :=
      vectorData_frame hd2 (fun b' hb' => by simp [Ptr.block] at hb'; subst hb'; exact (hF _ (by cxx_omega)).symm)
    rw [vectorData_unique hd3 hdz] at hb
    have := hfrs2 dz hdz b hb; cxx_omega

/-- **`BigInt::operator-() const`**, built in the return slot `ret` (outside `this`'s block and storage): for a
canonical `x`, the canonical `BigInt` of `-x`, by the copy constructor and `set_sign`. -/
theorem neg_correct (tb : Nat) (tp : List Nat) (xs : List (BitVec W)) (sx : BitVec 8) (m : Mem) (hwf : m.wf)
    (hx : bigIntAt m tb tp xs sx) (hwx : WellFormed xs sx) (rb : Nat) (rp : List Nat) (v0 v1 : Val)
    (hret : m.read (.loc rb rp) = some (.struct [v0, v1])) (hrt : rb ≠ tb)
    (hrs : ∀ d, vectorData m (.loc tb (tp ++ [0])) d → d.block ≠ some rb) :
    wpOk (Cpp.yabil.bigint.BigInt.«operator-() const» (.loc tb tp) (.loc rb rp))
      (fun _ m' => CtorPost m rb rp (-(toInt xs sx)) m') m := by
  unfold Cpp.yabil.bigint.BigInt.«operator-() const»
  simp only [wp_bind, Ptr.field_loc, wp_load, wp_pure]
  refine wp_consequence (fun _ M1 h1 => ?_) (fun _ _ h => h)
    (ctor_copy_paths rb rp tb tp xs sx m hwf hx v0 v1 hret hrt hrs)
  obtain ⟨hz1, hwf1, hn1, hfr1, hfrs1, hp1⟩ := h1
  have htb : tb < m.next := Mem.blk_lt_of_read hwf hx.2
  have hs1 : M1.read (.loc tb (tp ++ [1])) = some (.bv 8 sx) := by
    rw [Mem.read_of_val_eq (hfr1 tb htb (Ne.symm hrt))]; exact hx.2
  have hns : (if (sx == 0#8) = true then 1#8 else 0#8) = 0 ∨ (if (sx == 0#8) = true then 1#8 else 0#8) = 1 := by
    split <;> simp
  refine ⟨_, hs1, sx, Storable.ofVal_toVal _, set_sign_correct rb rp xs sx M1 hz1 hwx hwf1 _ hns _ _
    (fun M2 hb2 hw2 hv2 hwf2 hn2 hf2 hd2 hp2 => ?_)⟩
  refine ⟨xs, _, hb2, hw2, ?_, hwf2, by cxx_omega, fun b hb hne => by rw [hf2 b hne, hfr1 b hb hne], fun d hd b hb => ?_,
    fun q hq => by rw [hp2 q hq, hp1 q hq]⟩
  · rw [hv2]
    rcases hwx.2.2 with rfl | rfl <;> simp [toInt]
  · obtain ⟨d1, hd1⟩ := vectorAt_data hz1.1
    rw [vectorData_unique hd (hd2 d1 hd1)] at hb
    exact hfrs1 d1 hd1 b hb

end AbsNegProofs
