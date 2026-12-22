/-
Proofs about Karatsuba's multiplication (libs/bigint/src/arithmetic/Mul.cpp) and the iterator
helpers it calls (libs/utils/include/<lib>/utils/IterUtils.h), for 64- and 32-bit limbs.
-/
import Gen.Bigint
import CxxTactic
import MulProofs
import ShiftProofs

open Cxx CxxStd

namespace KaratsubaProofs

open BigIntBasics Limbs MulProofs OperatorPlusProofs ShiftProofs

/-- `utils::safe_advance(begin, k, a)` on a non-empty span `a`: `begin + min(k, size)`. Its four
temporary cells are freed again, and the memory is kept (`Keeps`). -/
theorem safe_advance_correct (a da : Ptr) (xs : List (BitVec W)) (m : Mem) (hwf : m.wf)
    (ha : spanAt 64 m a da xs) (hn : 0 < xs.length) (hxl63 : xs.length < 2 ^ 63) (k : BitVec 64) (hk : k.toNat < 2 ^ 63)
    (Q : Ptr → Mem → Prop) (E : Exn → Mem → Prop)
    (hq : ∀ m', m'.next = m.next + 4 → Keeps m m' → Q (da.offset (min k.toNat xs.length : Nat)) m') :
    wp (cxx_fn% yabil.utils.safe_advance "span"
      da k a) Q E m := by
  cxx_unfold
  cxx_vcgen
  have hA : ∀ (v : Val) (M : Mem) b, b < M.next → (M.allocate v).val b = M.val b := by
    intro v M b hb; simp [Mem.val_allocate, show b ≠ M.next by cxx_omega]
  have hrd : ∀ (v : Val) (M : Mem), (M.allocate v).read (.loc M.next []) = some v := by
    intro v M; simp [Mem.read_loc, Mem.val_allocate]
  have hro : ∀ (v : Val) (M : Mem) b, b < M.next → (M.allocate v).read (.loc b []) = M.read (.loc b []) := by
    intro v M b hb; exact Mem.read_of_val_eq (hA v M b hb)
  have hxl := ha.2.1
  have hAx := ha.2.2 hn
  generalize hM2 : (m.allocate (Storable.toVal da)).allocate (Storable.toVal k) = M2
  have hM2n : M2.next = m.next + 2 := by rw [← hM2]; simp
  have hM2f : ∀ b, b < m.next → M2.val b = m.val b := fun b hb => by
    rw [← hM2, hA _ _ _ (by simp; cxx_omega), hA _ _ _ hb]
  have hM2wf : M2.wf := by rw [← hM2]; exact Mem.wf_allocate (Mem.wf_allocate hwf _) _
  have hM2b0 : M2.read (.loc m.next []) = some (Storable.toVal da) := by
    rw [← hM2, hro _ _ _ (by simp), hrd]
  have hM2b1 : M2.read (.loc (m.next + 1) []) = some (Storable.toVal k) := by
    rw [← hM2]; exact hrd _ _
  refine ⟨_, hM2b0, da, Storable.ofVal_toVal _, ?_⟩
  rw [wp_span_begin (spanAt_frame ha hwf hM2f)]
  refine ⟨_, hM2b0, da, Storable.ofVal_toVal _, ?_⟩
  rw [wp_ptrDiff_self]
  refine ⟨by decide, _, by rw [hro _ _ _ (by cxx_omega), hM2b0], da, Storable.ofVal_toVal _, ?_⟩
  generalize hM3 : M2.allocate (Storable.toVal (-BitVec.ofInt 64 0)) = M3
  have hM3n : M3.next = m.next + 3 := by rw [← hM3]; simp [hM2n]
  have hM3f : ∀ b, b < m.next → M3.val b = m.val b := fun b hb => by
    rw [← hM3, hA _ _ _ (by cxx_omega), hM2f b hb]
  have hM3b1 : M3.read (.loc (m.next + 1) []) = some (Storable.toVal k) := by
    rw [← hM3, hro _ _ _ (by cxx_omega), hM2b1]
  have hM3b2 : M3.read (.loc M2.next []) = some (Storable.toVal (-BitVec.ofInt 64 0)) := by
    rw [← hM3]; exact hrd _ _
  have hsa3 := spanAt_frame ha hwf hM3f
  rw [wp_span_end hsa3]
  rw [wp_ptrDiff_offset_base (fun _ => hsa3.2.2 hn) xs.length (Nat.le_refl _)]
  generalize hM4 : M3.allocate (Storable.toVal (BitVec.ofInt 64 (xs.length : Int))) = M4
  have hM4n : M4.next = m.next + 4 := by rw [← hM4]; simp [hM3n]
  have hM4f : ∀ b, b < m.next → M4.val b = m.val b := fun b hb => by
    rw [← hM4, hA _ _ _ (by cxx_omega), hM3f b hb]
  have hM4wf : M4.wf := by
    rw [← hM4, ← hM3]; exact Mem.wf_allocate (Mem.wf_allocate hM2wf _) _
  have r1 : M4.read (.loc (m.allocate (Storable.toVal da)).next []) = some (.bv 64 k) := by
    rw [← hM4, hro _ _ _ (by simp; cxx_omega)]; simp only [Mem.allocate_next]; rw [hM3b1]; rfl
  have r2 : M4.read (.loc M2.next []) = some (.bv 64 (-BitVec.ofInt 64 0)) := by
    rw [← hM4, hro _ _ _ (by cxx_omega), hM3b2]; rfl
  have r3 : M4.read (.loc M3.next []) = some (.bv 64 (BitVec.ofInt 64 (xs.length : Int))) := by
    rw [← hM4]; exact hrd _ _
  rw [wp_clamp_lessS r1 r2 r3]
  have hkI : k.toInt = (k.toNat : Int) := BitVec.toInt_eq_toNat_of_lt (by cxx_omega)
  have hnI : (BitVec.ofInt 64 (xs.length : Int)).toInt = (xs.length : Int) := by
    rw [BitVec.ofInt_natCast, BitVec.toInt_eq_toNat_of_lt (by rw [toNat_ofNat_lt (by cxx_omega)]; cxx_omega),
      toNat_ofNat_lt (by cxx_omega)]
  have h0I : (-BitVec.ofInt 64 0).toInt = 0 := by decide
  refine ⟨by rw [h0I, hnI]; cxx_omega, ?_⟩
  rw [hkI, h0I, hnI]
  have hdA : arrayAt M4 da xs := (spanAt_frame ha hwf hM4f).2.2 hn
  simp only [show ¬((k.toNat : Int) < 0) by cxx_omega, ite_false]
  -- The chosen cell holds `min k size`.
  have hsel : ∃ c v, M4.read c = some (.bv 64 v) ∧ v.toNat = min k.toNat xs.length ∧
      (if (xs.length : Int) < k.toNat then Ptr.loc M3.next []
        else Ptr.loc (m.allocate (Storable.toVal da)).next []) = c := by
    by_cases hlt : (xs.length : Int) < k.toNat
    · refine ⟨_, _, r3, ?_, by simp [hlt]⟩
      rw [BitVec.ofInt_natCast, toNat_ofNat_lt (by cxx_omega)]; cxx_omega
    · exact ⟨_, _, r1, by cxx_omega, by simp [hlt]⟩
  obtain ⟨c, v, hc, hv, hce⟩ := hsel
  rw [hce]
  refine ⟨_, hc, v, by simp, ?_⟩
  have hvI : v.toInt = ((min k.toNat xs.length : Nat) : Int) := by
    rw [BitVec.toInt_eq_toNat_of_lt (by cxx_omega), hv]
  rw [hvI, wp_ptrAdd_nat_arrayAt hdA _ (by cxx_omega)]
  -- The four cells are freed.
  have hsome : ∀ b, m.next ≤ b → b < m.next + 4 → (M4.val b).isSome = true := by
    intro b h1 h2
    rw [← hM4, ← hM3, ← hM2]
    simp only [Mem.val_allocate, Mem.allocate_next]
    repeat' split
    all_goals first | rfl | cxx_omega
  simp only [Mem.val_deallocate, hM3n, hM2n, Mem.allocate_next]
  refine ⟨hsome _ (by cxx_omega) (by cxx_omega), ?_, ?_, ?_, ?_⟩
  · simp only [show ¬(m.next + 2 = m.next + 3) by cxx_omega, ite_false]; exact hsome _ (by cxx_omega) (by cxx_omega)
  · simp only [show ¬(m.next + 1 = m.next + 2) by cxx_omega, show ¬(m.next + 1 = m.next + 3) by cxx_omega, ite_false]
    exact hsome _ (by cxx_omega) (by cxx_omega)
  · simp only [show ¬(m.next = m.next + 1) by cxx_omega, show ¬(m.next = m.next + 2) by cxx_omega,
      show ¬(m.next = m.next + 3) by cxx_omega, ite_false]
    exact hsome _ (by cxx_omega) (by cxx_omega)
  · have K4 : Keeps m M4 := by rw [← hM4, ← hM3, ← hM2]; cxx_kept
    exact hq _ (by simp [hM4n]) (by cxx_kept)

/-- `utils::make_span(da + i, da + j)` for `i ≤ j ≤ size`: the span of the elements `i` to `j`
(the empty span, with a null pointer, when `i = j`). Its two cells are freed again, and the memory is kept but for
`ret`'s block (`KeepsExcept`). -/
theorem make_span_correct {f : Ptr → Ptr → Ptr → CxxM Unit}
    (da : Ptr) (xs : List (BitVec W)) (m : Mem) (hwf : m.wf) (hA : arrayAt m da xs)
    (i j : Nat) (hij : i ≤ j) (hj : j ≤ xs.length) (hxl : xs.length < 2 ^ 63) (rb : Nat) (rp : List Nat)
    (old : Val) (hold : m.read (.loc rb rp) = some old) (hsep : da.block ≠ some rb)
    (Q : Unit → Mem → Prop) (E : Exn → Mem → Prop)
    (hq : ∀ m', spanAt 64 m' (.loc rb rp) (if i = j then .null else da.offset (i : Int)) ((xs.drop i).take (j - i)) →
      m'.next = m.next + 2 → KeepsExcept (· = rb) m m' → Q () m')
    (hf : f = (cxx_fn% yabil.utils.make_span in Cpp.yabil.bigint.arithmetic.mul_unsigned_karatsuba) := by rfl) :
    wp (f (da.offset (i : Int)) (da.offset (j : Int)) (.loc rb rp)) Q E m := by
  subst hf
  cxx_unfold
  cxx_vcgen
  have hA0 : ∀ (v : Val) (M : Mem) b, b < M.next → (M.allocate v).val b = M.val b := by
    intro v M b hb; simp [Mem.val_allocate, show b ≠ M.next by cxx_omega]
  have hrb : rb < m.next := Mem.blk_lt_of_read hwf hold
  obtain ⟨db, pre, k0, es, hde, -⟩ := id hA
  have hblk : ∀ t : Nat, (da.offset (t : Int)).block = da.block := by
    intro t; rw [hde, Ptr.offset_elem]; rfl
  generalize hM2 : (m.allocate (Storable.toVal (da.offset (i : Int)))).allocate (Storable.toVal (da.offset (j : Int))) = M2
  have hM2n : M2.next = m.next + 2 := by rw [← hM2]; simp
  have hM2f : ∀ b, b < m.next → M2.val b = m.val b := fun b hb => by
    rw [← hM2, hA0 _ _ _ (by simp; cxx_omega), hA0 _ _ _ hb]
  have hM2wf : M2.wf := by rw [← hM2]; exact Mem.wf_allocate (Mem.wf_allocate hwf _) _
  have KM2 : Keeps m M2 := by rw [← hM2]; cxx_kept
  have r0 : M2.read (.loc m.next []) = some (Storable.toVal (da.offset (i : Int))) := by
    rw [← hM2, Mem.read_of_val_eq (hA0 _ _ _ (by simp))]; simp [Mem.read_loc, Mem.val_allocate]
  have r1 : M2.read (.loc (m.allocate (Storable.toVal (da.offset (i : Int)))).next []) =
      some (Storable.toVal (da.offset (j : Int))) := by
    rw [← hM2]; simp [Mem.read_loc, Mem.val_allocate]
  have hA2 : arrayAt M2 da xs := by
    rw [← hM2]; exact arrayAt_allocate (arrayAt_allocate hA hwf _) (Mem.wf_allocate hwf _) _
  refine ⟨_, r0, _, Storable.ofVal_toVal _, _, r1, _, Storable.ofVal_toVal _, ?_⟩
  rw [wp_ptrDiff_offset_arrayAt hA2 j i hj (by cxx_omega)]
  have hd : BitVec.ofInt 64 ((j : Int) - i) = BitVec.ofNat 64 (j - i) := by
    rw [show ((j : Int) - i) = ((j - i : Nat) : Int) by cxx_omega, BitVec.ofInt_natCast]
  have hdn : (BitVec.ofNat 64 (j - i)).toNat = j - i := toNat_ofNat_lt (by cxx_omega)
  rw [hd]
  have hold2 : M2.read (.loc rb rp) = some old := by rw [Mem.read_of_val_eq (hM2f rb hrb)]; exact hold
  have hsome : ∀ M : Mem, (∀ b, b ≠ rb → M.val b = M2.val b) →
      (M.val (m.allocate (Storable.toVal (da.offset (i : Int)))).next).isSome = true ∧
      ((M.deallocate (m.allocate (Storable.toVal (da.offset (i : Int)))).next).val m.next).isSome = true := by
    intro M hM
    simp only [Mem.allocate_next, Mem.val_deallocate, show ¬(m.next = m.next + 1) by cxx_omega, ite_false]
    rw [hM _ (by cxx_omega), hM _ (by cxx_omega), ← hM2]
    simp [Mem.val_allocate]
  have hfin : ∀ M : Mem, M.next = M2.next →
      ((M.deallocate (m.allocate (Storable.toVal (da.offset (i : Int)))).next).deallocate m.next).next = m.next + 2 :=
    fun M hMn => by simp [hMn, hM2n]
  have hdb : ∀ b, da.block = some b → b < m.next := arrayAt_blk_lt hA hwf
  have hkeep : ∀ (M : Mem) (d : Ptr) (l : List (BitVec W)), spanAt 64 M (.loc rb rp) d l →
      (0 < l.length → ∀ b, d.block = some b → b < m.next) →
      spanAt 64 ((M.deallocate (m.allocate (Storable.toVal (da.offset (i : Int)))).next).deallocate m.next)
        (.loc rb rp) d l := by
    intro M d l hs hd
    refine spanAt_congr hs (fun b hb => ?_) (fun hp b hb => ?_)
    · simp only [Ptr.block, Option.some.injEq] at hb; subst hb
      simp only [Mem.allocate_next, Mem.val_deallocate, show ¬(rb = m.next) by cxx_omega,
        show ¬(rb = m.next + 1) by cxx_omega, ite_false]
    · have := hd hp b hb
      simp only [Mem.allocate_next, Mem.val_deallocate, show ¬(b = m.next) by cxx_omega,
        show ¬(b = m.next + 1) by cxx_omega, ite_false]
  refine ⟨fun h0 => ?_, fun h0 => ?_⟩
  · -- `i = j`: the empty span.
    have hij' : i = j := by
      have := congrArg BitVec.toNat (beq_iff_eq.mp h0); rw [hdn] at this; simp at this; cxx_omega
    subst hij'
    refine wp_span_ctor (α := BitVec W) rb rp M2 old hold2 _ _ (fun m' hs hc => ?_)
    have hf := hc.val_ne
    have hwf' := hc.wf hM2wf
    have hn' := hc.next_eq
    obtain ⟨hs1, hs2⟩ := hsome m' hf
    refine ⟨hs1, hs2, hq _ ?_ (hfin m' hn') (by cxx_kept)⟩
    simp only [if_true, Nat.sub_self, List.take_zero]
    exact hkeep m' _ _ hs (fun h => by simp at h)
  · -- `i < j`: the span of `j - i` elements from `da + i`.
    have hij' : i ≠ j := fun e => h0 (by subst e; simp)
    refine ⟨_, r0, _, Storable.ofVal_toVal _, ?_⟩
    have hAi := arrayAt_drop hA2 i (by cxx_omega)
    refine wp_span_ctor_ptr_count rb rp _ _ _ M2 hAi (by rw [hdn]; simp; cxx_omega) old hold2
      (by rw [hblk]; exact hsep) _ _ (fun m' hs hc => ?_)
    have hf := hc.val_ne
    have hwf' := hc.wf hM2wf
    have hn' := hc.next_eq
    obtain ⟨hs1, hs2⟩ := hsome m' hf
    refine ⟨hs1, hs2, hq _ ?_ (hfin m' hn') (by cxx_kept)⟩
    rw [if_neg hij', ← hdn]
    exact hkeep m' _ _ hs (fun _ b hb => by rw [hblk] at hb; exact hdb b hb)

/-- The low half of Karatsuba's split: `make_span(a.begin(), safe_advance(a.begin(), k, a))` into the
live span object `(rb, [])` holds the first `k` elements of the non-empty span `a`. -/
theorem low_half_correct (a da : Ptr) (xs : List (BitVec W)) (m : Mem) (hwf : m.wf) (ha : spanAt 64 m a da xs)
    (hn : 0 < xs.length) (hxl : xs.length < 2 ^ 63) (k : BitVec 64) (hk : k.toNat < 2 ^ 63) (rb : Nat)
    (old : Val) (hold : m.read (.loc rb []) = some old) (hsep : da.block ≠ some rb) (hsa : a.block ≠ some rb)
    (Q : Unit → Mem → Prop) (E : Exn → Mem → Prop)
    (hq : ∀ m', (∃ d, spanAt 64 m' (.loc rb []) d (xs.take k.toNat)) → m'.next = m.next + 6 →
      KeepsExcept (· = rb) m m' → Q () m') :
    wp (span.begin_ 64 a) (fun p1 m1 => wp (span.begin_ 64 a) (fun p2 m2 =>
      wp (cxx_fn% yabil.utils.safe_advance "span" p2 k a) (fun p3 m3 =>
        wp ((cxx_fn% yabil.utils.make_span in Cpp.yabil.bigint.arithmetic.mul_unsigned_karatsuba) p1 p3
          (.loc rb [])) Q E m3) E m2) E m1) E m := by
  rw [wp_span_begin ha, wp_span_begin ha]
  refine safe_advance_correct a da xs m hwf ha hn hxl k hk _ _ (fun m1 hn1 hk1 => ?_)
  have hwf1 := hk1.wf
  have hf1 := hk1.val
  have hA1 : arrayAt m1 da xs := (spanAt_frame ha hwf hf1).2.2 hn
  have hrb : rb < m.next := Mem.blk_lt_of_read hwf hold
  have hold1 : m1.read (.loc rb []) = some old := by rw [Mem.read_of_val_eq (hf1 rb hrb)]; exact hold
  have h0 := make_span_correct da xs m1 hwf1 hA1 0 (min k.toNat xs.length) (Nat.zero_le _) (Nat.min_le_right _ _)
    hxl rb [] old hold1 hsep Q E (fun m' hs hn' hk' => hq m' ⟨_, by
      have e : (xs.drop 0).take (min k.toNat xs.length - 0) = xs.take k.toNat := by
        rw [List.drop_zero, Nat.sub_zero]
        rcases Nat.le_total k.toNat xs.length with h | h
        · rw [Nat.min_eq_left h]
        · rw [Nat.min_eq_right h, List.take_of_length_le (Nat.le_refl _), List.take_of_length_le h]
      rw [e] at hs; exact hs⟩ (by cxx_omega) (by cxx_kept))
  rw [show ((0 : Nat) : Int) = 0 from rfl, Ptr.offset_zero] at h0
  exact h0

/-- The high half: `make_span(safe_advance(a.begin(), k, a), a.end())` holds the elements of `a` from `k` on. -/
theorem high_half_correct (a da : Ptr) (xs : List (BitVec W)) (m : Mem) (hwf : m.wf) (ha : spanAt 64 m a da xs)
    (hn : 0 < xs.length) (hxl : xs.length < 2 ^ 63) (k : BitVec 64) (hk : k.toNat < 2 ^ 63) (rb : Nat)
    (old : Val) (hold : m.read (.loc rb []) = some old) (hsep : da.block ≠ some rb) (hsa : a.block ≠ some rb)
    (Q : Unit → Mem → Prop) (E : Exn → Mem → Prop)
    (hq : ∀ m', (∃ d, spanAt 64 m' (.loc rb []) d (xs.drop k.toNat)) → m'.next = m.next + 6 →
      KeepsExcept (· = rb) m m' → Q () m') :
    wp (span.begin_ 64 a) (fun p1 m1 =>
      wp (cxx_fn% yabil.utils.safe_advance "span" p1 k a) (fun p2 m2 => wp (span.end_ 64 a) (fun p3 m3 =>
        wp ((cxx_fn% yabil.utils.make_span in Cpp.yabil.bigint.arithmetic.mul_unsigned_karatsuba) p2 p3
          (.loc rb [])) Q E m3) E m2) E m1) E m := by
  rw [wp_span_begin ha]
  refine safe_advance_correct a da xs m hwf ha hn hxl k hk _ _ (fun m1 hn1 hk1 => ?_)
  have hwf1 := hk1.wf
  have hf1 := hk1.val
  have hs1 := spanAt_frame ha hwf hf1
  rw [wp_span_end hs1]
  have hA1 : arrayAt m1 da xs := hs1.2.2 hn
  have hrb : rb < m.next := Mem.blk_lt_of_read hwf hold
  have hold1 : m1.read (.loc rb []) = some old := by rw [Mem.read_of_val_eq (hf1 rb hrb)]; exact hold
  have h0 := make_span_correct da xs m1 hwf1 hA1 (min k.toNat xs.length) xs.length (Nat.min_le_right _ _)
    (Nat.le_refl _) hxl rb [] old hold1 hsep Q E (fun m' hs hn' hk' => hq m' ⟨_, by
      have e : (xs.drop (min k.toNat xs.length)).take (xs.length - min k.toNat xs.length) = xs.drop k.toNat := by
        rw [List.take_of_length_le (by simp)]
        rcases Nat.le_total k.toNat xs.length with h | h
        · rw [Nat.min_eq_left h]
        · rw [Nat.min_eq_right h, List.drop_of_length_le (Nat.le_refl _), List.drop_of_length_le h]
      rw [e] at hs; exact hs⟩ (by cxx_omega) (by cxx_kept))
  exact h0

theorem value_take_drop (l : List (BitVec W)) (k : Nat) :
    value l = value (l.take k) + 2 ^ (W * k) * value (l.drop k) := by
  rcases Nat.le_total k l.length with h | h
  · have e := value_append (l.take k) (l.drop k)
    rw [List.take_append_drop, List.length_take, Nat.min_eq_left h] at e
    exact e
  · rw [List.take_of_length_le h, List.drop_of_length_le h]; simp [value]

theorem length_le_of_le_mul (zs xs ys : List (BitVec W)) (hn : Normalized zs) (h : value zs ≤ value xs * value ys) :
    zs.length ≤ xs.length + ys.length := by
  refine length_le_of_value_lt_pow zs hn _ (Nat.lt_of_le_of_lt h ?_)
  rw [Nat.mul_add, Nat.pow_add]
  exact Nat.mul_lt_mul'' (value_lt xs) (value_lt ys)

/-- The data of a vector that existed in `M0`, in a later memory `M` that keeps `M0`'s blocks, is in an old block. -/
theorem data_lt_of_keeps {M0 M : Mem} {p d : Ptr} {l : List Val} (K : Keeps M0 M) (hwf0 : M0.wf)
    (h : vectorAt 64 M0 p l) (hd : vectorData M p d) : ∀ b, d.block = some b → b < M0.next := by
  obtain ⟨pb, pp, rfl, hpb⟩ := vectorAt_blk_lt h hwf0
  have hd0 : vectorData M0 (.loc pb pp) d := vectorData_frame hd (fun b hb => by
    simp [Ptr.block] at hb; subst hb; exact (K.val _ hpb).symm)
  exact vectorData_blk_lt h hd0 hwf0

theorem karatsuba_bounds (L1 H1 L2 H2 B : Nat) (hB : 1 ≤ B) :
    L1 * L2 ≤ (L1 + B * H1) * (L2 + B * H2) ∧ H1 * H2 * (B * B) ≤ (L1 + B * H1) * (L2 + B * H2) ∧
    (L1 + H1) * (L2 + H2) ≤ (L1 + B * H1) * (L2 + B * H2) ∧
    H1 * H2 + L1 * L2 ≤ (L1 + H1) * (L2 + H2) ∧
    ((L1 + H1) * (L2 + H2) - H1 * H2 - L1 * L2) * B + H1 * H2 * (B * B) + L1 * L2 = (L1 + B * H1) * (L2 + B * H2) ∧
    ((L1 + H1) * (L2 + H2) - H1 * H2 - L1 * L2) * B + H1 * H2 * (B * B) ≤ (L1 + B * H1) * (L2 + B * H2) := by
  have e1 : (L1 + B * H1) * (L2 + B * H2) = L1 * L2 + B * (L1 * H2) + B * (H1 * L2) + H1 * H2 * (B * B) := by grind
  have e2 : (L1 + H1) * (L2 + H2) = L1 * L2 + L1 * H2 + H1 * L2 + H1 * H2 := by grind
  have i1 : L1 * H2 ≤ B * (L1 * H2) := Nat.le_mul_of_pos_left _ hB
  have i2 : H1 * L2 ≤ B * (H1 * L2) := Nat.le_mul_of_pos_left _ hB
  have i3 : H1 * H2 ≤ H1 * H2 * (B * B) := Nat.le_mul_of_pos_right _ (Nat.mul_pos hB hB)
  have e3 : (L1 * H2 + H1 * L2) * B = B * (L1 * H2) + B * (H1 * L2) := by grind
  refine ⟨by cxx_omega, by cxx_omega, by cxx_omega, by cxx_omega, ?_, ?_⟩
  · rw [e2, show L1 * L2 + L1 * H2 + H1 * L2 + H1 * H2 - H1 * H2 - L1 * L2 = L1 * H2 + H1 * L2 by cxx_omega, e3]; cxx_omega
  · rw [e2, show L1 * L2 + L1 * H2 + H1 * L2 + H1 * H2 - H1 * H2 - L1 * L2 = L1 * H2 + H1 * L2 by cxx_omega, e3]; cxx_omega

/-- A vector's storage is an array, so it is not in a block holding a struct. -/
theorem data_ne_struct {M : Mem} {p d : Ptr} {l : List Val} {r : Nat} {fs : List Val} (h : vectorAt 64 M p l)
    (hd : vectorData M p d) (hr : M.val r = some (.struct fs)) : d.block ≠ some r := by
  obtain ⟨d', c, hrd, -, -, hs⟩ := h
  have : d' = d := by unfold vectorData at hd; rw [Mem.read_field M p _ 0 hrd] at hd; simpa using hd
  subst this
  rcases hs with ⟨-, rfl⟩ | ⟨b, rfl, -, hb⟩
  · simp [Ptr.block]
  · intro e; simp [Ptr.block] at e; subst e; rw [hr] at hb; simp at hb

/-- A `BigInt` survives a call that changes, among the old blocks, only the struct-holding slot `r`. -/
theorem bigIntAt_keep_slot {M M' : Mem} {zb r : Nat} {zs : List (BitVec W)} {s : BitVec 8} {fs : List Val}
    (h : bigIntAt M zb [] zs s) (hwf : M.wf) (hf : ∀ b, b < M.next → b ≠ r → M'.val b = M.val b) (hz : zb ≠ r)
    (hr : M.val r = some (.struct fs)) : bigIntAt M' zb [] zs s := by
  have hzb : zb < M.next := Mem.blk_lt_of_read hwf h.2
  refine bigIntAt_congr h (hf _ hzb hz) (fun d hd b hb => hf b (vectorData_blk_lt h.1 hd hwf b hb) ?_)
  intro e; subst e; exact data_ne_struct h.1 hd hr hb

/-- What survives a call that changes, among the old blocks, only the struct-holding slot `r`: the
`BigInt`s and the reads of whole blocks other than `r`. -/
theorem slot_keep {M M' : Mem} {r : Nat} {fs : List Val} (hwf : M.wf)
    (hf : ∀ b, b < M.next → b ≠ r → M'.val b = M.val b) (hr : M.val r = some (.struct fs)) :
    (∀ (zb : Nat) (zs : List (BitVec W)) (s : BitVec 8), bigIntAt M zb [] zs s → zb ≠ r → bigIntAt M' zb [] zs s) ∧
    (∀ q v, M.read (.loc q []) = some v → q ≠ r → M'.read (.loc q []) = some v) ∧
    (∀ (zb : Nat) (d : Ptr), zb < M.next → zb ≠ r → vectorData M (.loc zb ([] ++ [0])) d →
      vectorData M' (.loc zb ([] ++ [0])) d) :=
  ⟨fun _ _ _ h hz => bigIntAt_keep_slot h hwf hf hz hr,
   fun q v h hq => by rw [Mem.read_of_val_eq (hf q (Mem.blk_lt_of_read hwf h) hq)]; exact h,
   fun zb d hzb hz hd => vectorData_frame hd (fun b hb => by simp [Ptr.block] at hb; subst hb; exact hf _ hzb hz)⟩

/-- One destructor of the clean-up: `~BigInt()` of the object at `(zb, [])` and the free of its block, in a
memory `M` that has the blocks of `Mref` below `Mref.next` outside the freed ones `D`. Afterwards the freed
blocks are also `zb` and the blocks of the object's storage, which are in `[lo, hi)`, and the memory is kept but for
them (`KeepsExcept`). -/
theorem bigint_dtor_free {Mref M : Mem} {D : Nat → Prop} (hwfr : Mref.wf) (hwf : M.wf)
    (hinv : ∀ b, b < Mref.next → ¬ D b → M.val b = Mref.val b) {zb : Nat} {zs : List (BitVec W)} {s : BitVec 8}
    {dz : Ptr} {lo hi : Nat} (h : bigIntAt Mref zb [] zs s) (hdz : vectorData Mref (.loc zb ([] ++ [0])) dz)
    (hint : ∀ b, dz.block = some b → lo ≤ b ∧ b < hi) (hhi : hi ≤ Mref.next) (hz : ¬ D zb)
    (hzi : ¬ (lo ≤ zb ∧ zb < hi)) (hlo : ∀ b, lo ≤ b → b < hi → ¬ D b) (K : Mem → Prop) (E : Exn → Mem → Prop)
    (hK : ∀ M', M'.next = M.next →
      (∀ b, b < Mref.next → ¬ (D b ∨ b = zb ∨ (lo ≤ b ∧ b < hi)) → M'.val b = Mref.val b) →
      KeepsExcept (fun b => b = zb ∨ (lo ≤ b ∧ b < hi)) M M' → K M') :
    wp (Cpp.yabil.bigint.BigInt.dtor (.loc zb [])) (fun _ m' => (m'.val zb).isSome = true ∧ K (m'.deallocate zb)) E M := by
  have hzr : zb < Mref.next := Mem.blk_lt_of_read hwfr h.2
  have hdb : ∀ b, dz.block = some b → M.val b = Mref.val b := fun b hb => by
    have := hint b hb; exact hinv b (by cxx_omega) (hlo b this.1 this.2)
  have hM : bigIntAt M zb [] zs s := bigIntAt_congr h (hinv zb hzr hz) (fun d hd b hb => by
    rw [vectorData_unique hd hdz] at hb; exact hdb b hb)
  have hdzM : vectorData M (.loc zb ([] ++ [0])) dz := vectorData_frame hdz (fun b hb => by
    simp [Ptr.block] at hb; subst hb; exact hinv _ hzr hz)
  have hzb : zb < M.next := Mem.blk_lt_of_read hwf hM.2
  cxx_vcgen [Cpp.yabil.bigint.BigInt.dtor]
  simp only [Ptr.field_loc]
  apply wp_vector_dtor hwf hM.1
  intro M1 hkM1 hn1 _
  have hf1 := hkM1.val_of_next_eq hwf hn1
  have hwf1 := hkM1.wf
  have hu1 := hkM1.untouched
  have hf1' : ∀ b, ¬ (lo ≤ b ∧ b < hi) → M1.val b = M.val b := fun b hb => hf1 b (fun d hd e => by
    rw [vectorData_unique hd hdzM] at e; exact hb (hint b e))
  refine ⟨by rw [hf1' zb hzi]; exact Mem.val_isSome_of_read hM.2, hK _ (by simp; cxx_omega) (fun b hbr hb => ?_)
    (by cxx_kept)⟩
  simp only [not_or] at hb
  simp only [Mem.val_deallocate, hb.2.1, ite_false]
  rw [hf1' b hb.2.2, hinv b hbr hb.1]

/-- The same for `~vector()` of the vector at `(vb, [])`. -/
theorem vector_dtor_free {Mref M : Mem} {D : Nat → Prop} (hwfr : Mref.wf) (hwf : M.wf)
    (hinv : ∀ b, b < Mref.next → ¬ D b → M.val b = Mref.val b) {vb : Nat} {l : List Val} {dz : Ptr}
    {lo hi : Nat} (h : vectorAt 64 Mref (.loc vb []) l) (hdz : vectorData Mref (.loc vb []) dz)
    (hint : ∀ b, dz.block = some b → lo ≤ b ∧ b < hi) (hhi : hi ≤ Mref.next) (hz : ¬ D vb)
    (hzi : ¬ (lo ≤ vb ∧ vb < hi)) (hlo : ∀ b, lo ≤ b → b < hi → ¬ D b) (K : Mem → Prop) (E : Exn → Mem → Prop)
    (hK : ∀ M', M'.next = M.next →
      (∀ b, b < Mref.next → ¬ (D b ∨ b = vb ∨ (lo ≤ b ∧ b < hi)) → M'.val b = Mref.val b) →
      KeepsExcept (fun b => b = vb ∨ (lo ≤ b ∧ b < hi)) M M' → K M') :
    wp (vector.dtor 64 (.loc vb [])) (fun _ m' => (m'.val vb).isSome = true ∧ K (m'.deallocate vb)) E M := by
  have hvr : vb < Mref.next := by obtain ⟨_, _, he, h⟩ := vectorAt_blk_lt h hwfr; simp at he; cxx_omega
  have hdb : ∀ b, dz.block = some b → M.val b = Mref.val b := fun b hb => by
    have := hint b hb; exact hinv b (by cxx_omega) (hlo b this.1 this.2)
  have hdzM : vectorData M (.loc vb []) dz := vectorData_frame hdz (fun b hb => by
    simp [Ptr.block] at hb; subst hb; exact hinv _ hvr hz)
  have hM : vectorAt 64 M (.loc vb []) l := vectorAt_congr h hdz (fun b hb => by
    simp [Ptr.block] at hb; subst hb; exact hinv _ hvr hz) hdb
  have hzb : vb < M.next := by obtain ⟨_, _, he, h⟩ := vectorAt_blk_lt hM hwf; simp at he; cxx_omega
  apply wp_vector_dtor hwf hM
  intro M1 hkM1 hn1 _
  have hf1 := hkM1.val_of_next_eq hwf hn1
  have hwf1 := hkM1.wf
  have hu1 := hkM1.untouched
  have hf1' : ∀ b, ¬ (lo ≤ b ∧ b < hi) → M1.val b = M.val b := fun b hb => hf1 b (fun d hd e => by
    rw [vectorData_unique hd hdzM] at e; exact hb (hint b e))
  refine ⟨by rw [hf1' vb hzi]; exact Mem.val_isSome_of_read hM.choose_spec.choose_spec.1,
    hK _ (by simp; cxx_omega) (fun b hbr hb => ?_) (by cxx_kept)⟩
  simp only [not_or] at hb
  simp only [Mem.val_deallocate, hb.2.1, ite_false]
  rw [hf1' b hb.2.2, hinv b hbr hb.1]

theorem vd_keeps {M M' : Mem} {b : Nat} {p : List Nat} {d : Ptr} (hd : vectorData M (.loc b p) d)
    (h : M'.val b = M.val b) : vectorData M' (.loc b p) d :=
  vectorData_frame hd (fun b' hb => by simp [Ptr.block] at hb; subst hb; exact h)

theorem data_interval {M : Mem} {p d : Ptr} {l : List Val} {lo : Nat} (hwf : M.wf) (h : vectorAt 64 M p l)
    (hd : vectorData M p d) (hlo : ∀ b, d.block = some b → lo ≤ b) : ∀ b, d.block = some b → lo ≤ b ∧ b < M.next :=
  fun b hb => ⟨hlo b hb, vectorData_blk_lt h hd hwf b hb⟩

theorem val_struct_of_read {M : Mem} {b : Nat} {v : Val} {fs : List Val} (h : M.read (.loc b []) = some v)
    (hv : v = .struct fs) : M.val b = some (.struct fs) := by rw [← hv]; exact val_of_read_nil h

/-- What `mul_unsigned_karatsuba(a, b)` returns in `ret = (rb, rp)`, for spans holding `xs` and `ys`: the product, in
fresh storage; the memory is kept but for `ret`'s block, and the rest of that block (the paths disjoint from `rp`)
reads the same. -/
def KPost (xs ys : List (BitVec W)) (rb : Nat) (rp : List Nat) (m : Mem) (_ : Unit) (m' : Mem) : Prop :=
  ∃ zs : List (BitVec W), vectorAt 64 m' (.loc rb rp) (zs.map Storable.toVal) ∧
    zs.length ≤ xs.length + ys.length ∧ value zs = value xs * value ys ∧ KeepsExcept (· = rb) m m' ∧
    (∀ d, vectorData m' (.loc rb rp) d → ∀ b', d.block = some b' → m.next ≤ b') ∧
    (∀ q, PathDisjoint rp q → m'.read (.loc rb q) = m.read (.loc rb q))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
/-- **`mul_unsigned_karatsuba`**, by strong induction on the longer length `n` (the threshold, `karatsuba_threshold`
raised to at least 4, is 64, so the calls on the halves and on `lh1`, `lh2` are on shorter spans).
The result in `ret` holds the product, normalized after the recursive branch (`zs.length ≤` the sum of
the lengths), with fresh storage; the memory is kept but for `ret`'s block (`KeepsExcept`). -/
theorem mul_unsigned_karatsuba_correct (n : Nat) (hn : n < 2 ^ 56)
    (a b da db : Ptr) (xs ys : List (BitVec W)) (rb : Nat) (rp : List Nat) (m : Mem) (hwf : m.wf)
    (ha : spanAt 64 m a da xs) (hb : spanAt 64 m b db ys) (hmax : max xs.length ys.length ≤ n) (old : Val)
    (hret : m.read (.loc rb rp) = some old) (hsa : a.block ≠ some rb) (hsb : b.block ≠ some rb)
    (hsda : 0 < xs.length → da.block ≠ some rb) (hsdb : 0 < ys.length → db.block ≠ some rb) :
    wpOk (Cpp.yabil.bigint.arithmetic.mul_unsigned_karatsuba a b (.loc rb rp)) (KPost xs ys rb rp m) m := by
  induction n using Nat.strongRecOn generalizing a b da db xs ys rb rp m old with
  | _ n ih =>
  rw [Cpp.yabil.bigint.arithmetic.mul_unsigned_karatsuba]
  cxx_vcgen [Cpp.yabil.utils.«GlobalInstance<yabil::bigint::BigIntConfig<true>>».«instance»]
  have hxl := ha.2.1
  have hyl := hb.2.1
  -- The base case: `mul_unsigned_basecase`.
  have hbase : wp (Cpp.yabil.bigint.arithmetic.mul_unsigned_basecase a b (.loc rb rp)) (fun _ m' => KPost xs ys rb rp m () m')
      (fun _ _ => False) m :=
    wp_consequence (fun _ m' h => by
        obtain ⟨zs, hv, hl, hval, hk', hd', hp'⟩ := h
        exact ⟨zs, hv, by cxx_omega, hval, hk', hd', hp'⟩) (fun _ _ h => h)
      (mul_unsigned_basecase_correct a b da db xs ys rb rp m hwf ha hb old hret (by cxx_omega) hsa hsb hsda hsdb)
  rw [wp_span_size ha]
  refine ⟨?_, fun _ => hbase⟩
  intro hxk
  rw [wp_span_size hb]
  refine ⟨fun _ => hbase, fun hyk => ?_⟩
  have hxk' : 64 ≤ xs.length := by
    simp [BitVec.ult, toNat_ofNat_lt hxl] at hxk; cxx_omega
  have hyk' : 64 ≤ ys.length := by
    simp [BitVec.ult, toNat_ofNat_lt hyl] at hyk; cxx_omega
  clear hxk hyk hbase
  have hA : ∀ (v : Val) (M : Mem) b, b < M.next → (M.allocate v).val b = M.val b := by
    intro v M b hb; simp [Mem.val_allocate, show b ≠ M.next by cxx_omega]
  have hrd : ∀ (v : Val) (M : Mem), (M.allocate v).read (.loc M.next []) = some v := by
    intro v M; simp [Mem.read_loc, Mem.val_allocate]
  have hro : ∀ (v : Val) (M : Mem) b p, b < M.next → (M.allocate v).read (.loc b p) = M.read (.loc b p) := by
    intro v M b p hb; exact Mem.read_of_val_eq (hA v M b hb)
  rw [wp_span_size ha, wp_span_size (spanAt_frame hb hwf (hA _ _))]
  generalize hM1 : m.allocate (Storable.toVal (BitVec.ofNat 64 xs.length)) = M1
  generalize hM2 : M1.allocate (Storable.toVal (BitVec.ofNat 64 ys.length)) = M2
  have hM1n : M1.next = m.next + 1 := by rw [← hM1]; simp
  have hM2n : M2.next = m.next + 2 := by rw [← hM2, Mem.allocate_next, hM1n]
  have hM2f : ∀ b, b < m.next → M2.val b = m.val b := fun b hb => by
    rw [← hM2, hA _ _ _ (by cxx_omega), ← hM1, hA _ _ _ hb]
  have hM2wf : M2.wf := by rw [← hM2, ← hM1]; exact Mem.wf_allocate (Mem.wf_allocate hwf _) _
  have r0 : M2.read (.loc m.next []) = some (.bv 64 (BitVec.ofNat 64 xs.length)) := by
    rw [← hM2, hro _ _ _ _ (by cxx_omega), ← hM1, hrd]; rfl
  have r1 : M2.read (.loc M1.next []) = some (.bv 64 (BitVec.ofNat 64 ys.length)) := by
    rw [← hM2, hrd]; rfl
  rw [wp_max_lessU r0 r1]
  -- `m2 = max(|a|, |b|) / 2`: the length of the low halves.
  have hxl56 : xs.length < 2 ^ 56 := by cxx_omega
  have hyl56 : ys.length < 2 ^ 56 := by cxx_omega
  have hrmax : M2.read (if (BitVec.ofNat 64 xs.length).toNat < (BitVec.ofNat 64 ys.length).toNat then Ptr.loc M1.next []
      else Ptr.loc m.next []) = some (.bv 64 (BitVec.ofNat 64 (max xs.length ys.length))) := by
    rw [toNat_ofNat_lt hxl, toNat_ofNat_lt hyl]
    by_cases h : xs.length < ys.length
    · rw [if_pos h, r1, Nat.max_eq_right (by cxx_omega)]
    · rw [if_neg h, r0, Nat.max_eq_left (by cxx_omega)]
  refine ⟨_, hrmax, _, rfl, by decide, by rw [← hM2]; simp [Mem.val_allocate], ?_, ?_⟩
  · simp [Mem.val_deallocate, hM1n, ← hM2, ← hM1, Mem.val_allocate]
  generalize hk : BitVec.ofNat 64 (max xs.length ys.length) / 2#64 = k
  have hkn : k.toNat = max xs.length ys.length / 2 := by
    rw [← hk, BitVec.toNat_udiv, toNat_ofNat_lt (by cxx_omega)]; rfl
  generalize hM3 : (M2.deallocate M1.next).deallocate m.next = M3
  have hM3n : M3.next = m.next + 2 := by rw [← hM3]; simp [hM2n]
  have hM3f : ∀ b, b < m.next → M3.val b = m.val b := fun b hb => by
    rw [← hM3]; simp [Mem.val_deallocate, show b ≠ m.next by cxx_omega, show b ≠ M1.next by cxx_omega, hM2f b hb]
  have hM3wf : M3.wf := by rw [← hM3]; exact Mem.wf_deallocate (Mem.wf_deallocate hM2wf (by cxx_omega)) (by simp; cxx_omega)
  have KM3 : Keeps m M3 := by rw [← hM3, ← hM2, ← hM1]; cxx_kept
  have hxn : 0 < xs.length := by cxx_omega
  have hyn : 0 < ys.length := by cxx_omega
  have hab : ∀ b', a.block = some b' → b' < m.next := spanAt_blk_lt ha hwf
  have hbb : ∀ b', b.block = some b' → b' < m.next := spanAt_blk_lt hb hwf
  have hdab : ∀ b', da.block = some b' → b' < m.next := arrayAt_blk_lt (ha.2.2 hxn) hwf
  have hdbb : ∀ b', db.block = some b' → b' < m.next := arrayAt_blk_lt (hb.2.2 hyn) hwf
  -- The four halves, in the span objects `low1`, `high1`, `low2`, `high2` (blocks `m.next + 2`, `+ 9`, `+ 16`, `+ 23`).
  have hspan : ∀ (M : Mem) (p dp : Ptr) (l : List (BitVec W)), spanAt 64 m p dp l → (∀ b, p.block = some b → b < m.next) →
      (∀ b, dp.block = some b → b < m.next) → (∀ b, b < m.next → M.val b = m.val b) → spanAt 64 M p dp l :=
    fun M p dp l h hp hd hf => spanAt_congr h (fun b hb => hf b (hp b hb)) (fun _ b hb => hf b (hd b hb))
  refine low_half_correct a da xs _ (Mem.wf_allocate hM3wf _)
    (hspan _ a da xs ha hab hdab (fun b hb => by rw [hA _ _ _ (by cxx_omega), hM3f b hb])) hxn (by cxx_omega) k (by cxx_omega)
    M3.next _ (hrd _ _) (fun e => by have := hdab _ e; cxx_omega) (fun e => by have := hab _ e; cxx_omega) _ _
    (fun mL1 hL1 hnL1 hkL1 => ?_)
  have hwfL1 := hkL1.wf
  have hfL1 := hkL1.val
  obtain ⟨dL1, hL1⟩ := hL1
  simp only [Mem.allocate_next, hM3n] at hnL1
  have hfL1' : ∀ b, b < m.next → mL1.val b = m.val b := fun b hb => by
    rw [hfL1 b (by simp; cxx_omega) (by cxx_omega), hA _ _ _ (by cxx_omega), hM3f b hb]
  refine high_half_correct a da xs _ (Mem.wf_allocate hwfL1 _)
    (hspan _ a da xs ha hab hdab (fun b hb => by rw [hA _ _ _ (by cxx_omega), hfL1' b hb])) hxn (by cxx_omega) k (by cxx_omega)
    mL1.next _ (hrd _ _) (fun e => by have := hdab _ e; cxx_omega) (fun e => by have := hab _ e; cxx_omega) _ _
    (fun mH1 hH1 hnH1 hkH1 => ?_)
  have hwfH1 := hkH1.wf
  have hfH1 := hkH1.val
  obtain ⟨dH1, hH1⟩ := hH1
  simp only [Mem.allocate_next, hnL1] at hnH1
  have hfH1' : ∀ b, b < mL1.next → mH1.val b = mL1.val b := fun b hb => by
    rw [hfH1 b (by simp; cxx_omega) (by cxx_omega), hA _ _ _ hb]
  refine low_half_correct b db ys _ (Mem.wf_allocate hwfH1 _)
    (hspan _ b db ys hb hbb hdbb (fun b hb => by rw [hA _ _ _ (by cxx_omega), hfH1' b (by cxx_omega), hfL1' b hb])) hyn
    (by cxx_omega) k (by cxx_omega) mH1.next _ (hrd _ _) (fun e => by have := hdbb _ e; cxx_omega)
    (fun e => by have := hbb _ e; cxx_omega) _ _ (fun mL2 hL2 hnL2 hkL2 => ?_)
  have hwfL2 := hkL2.wf
  have hfL2 := hkL2.val
  obtain ⟨dL2, hL2⟩ := hL2
  simp only [Mem.allocate_next, hnH1] at hnL2
  have hfL2' : ∀ b, b < mH1.next → mL2.val b = mH1.val b := fun b hb => by
    rw [hfL2 b (by simp; cxx_omega) (by cxx_omega), hA _ _ _ hb]
  refine high_half_correct b db ys _ (Mem.wf_allocate hwfL2 _)
    (hspan _ b db ys hb hbb hdbb (fun b hb => by
      rw [hA _ _ _ (by cxx_omega), hfL2' b (by cxx_omega), hfH1' b (by cxx_omega), hfL1' b hb])) hyn
    (by cxx_omega) k (by cxx_omega) mL2.next _ (hrd _ _) (fun e => by have := hdbb _ e; cxx_omega)
    (fun e => by have := hbb _ e; cxx_omega) _ _ (fun mH2 hH2 hnH2 hkH2 => ?_)
  have hwfH2 := hkH2.wf
  have hfH2 := hkH2.val
  obtain ⟨dH2, hH2⟩ := hH2
  simp only [Mem.allocate_next, hnL2] at hnH2
  have hfH2' : ∀ b, b < mL2.next → mH2.val b = mL2.val b := fun b hb => by
    rw [hfH2 b (by simp; cxx_omega) (by cxx_omega), hA _ _ _ hb]
  have KL2 : Keeps mL2 mH2 := by cxx_kept
  have KH1 : Keeps mH1 mH2 := by cxx_kept
  have KL1 : Keeps mL1 mH2 := by cxx_kept
  have K0 : Keeps m mH2 := by cxx_kept
  have hL1s := spanAt_frame hL1 hwfL1 KL1.val
  have hH1s := spanAt_frame hH1 hwfH1 KH1.val
  have hL2s := spanAt_frame hL2 hwfL2 KL2.val
  -- The blocks of the halves' elements are the caller's.
  have hdL1 : 0 < (xs.take k.toNat).length → ∀ b, dL1.block = some b → b < mL1.next :=
    fun h => arrayAt_blk_lt (hL1.2.2 h) hwfL1
  have hdH1 : 0 < (xs.drop k.toNat).length → ∀ b, dH1.block = some b → b < mH1.next :=
    fun h => arrayAt_blk_lt (hH1.2.2 h) hwfH1
  have hdL2 : 0 < (ys.take k.toNat).length → ∀ b, dL2.block = some b → b < mL2.next :=
    fun h => arrayAt_blk_lt (hL2.2.2 h) hwfL2
  have hdH2 : 0 < (ys.drop k.toNat).length → ∀ b, dH2.block = some b → b < mH2.next :=
    fun h => arrayAt_blk_lt (hH2.2.2 h) hwfH2
  -- `lh1 = add_unsigned(low1, high1)` in block `mH2.next`.
  refine wp_consequence (fun _ mA1 h => ?_) (fun _ _ h => h.elim)
    (add_unsigned_correct _ _ dL1 dH1 _ _ mH2.next [] _ (Mem.wf_allocate hwfH2 _)
      (by cxx_kept) (by cxx_kept) _
      (hrd _ _) (by simp; cxx_omega) (by simp; cxx_omega) (by simp [Ptr.block]; cxx_omega) (by simp [Ptr.block]; cxx_omega)
      (fun h e => by have := hdL1 h _ e; cxx_omega) (fun h e => by have := hdH1 h _ e; cxx_omega))
  obtain ⟨zs1, hv1, hz1l, hz1v, hkA1, hfrA1⟩ := h
  have hwfA1 := hkA1.wf
  have hnA1 := hkA1.next_le
  have KA1 : Keeps mH2 mA1 := by cxx_kept
  simp only [Mem.allocate_next] at hnA1
  -- `lh2 = add_unsigned(low2, high2)` in block `mA1.next`.
  refine wp_consequence (fun _ mA2 h => ?_) (fun _ _ h => h.elim)
    (add_unsigned_correct _ _ dL2 dH2 _ _ mA1.next [] _ (Mem.wf_allocate hwfA1 _)
      (by cxx_kept)
      (by cxx_kept) _
      (hrd _ _) (by simp; cxx_omega) (by simp; cxx_omega) (by simp [Ptr.block]; cxx_omega) (by simp [Ptr.block]; cxx_omega)
      (fun h e => by have := hdL2 h _ e; cxx_omega) (fun h e => by have := hdH2 h _ e; cxx_omega))
  obtain ⟨zs2, hv2, hz2l, hz2v, hkA2, hfrA2⟩ := h
  have hwfA2 := hkA2.wf
  have hnA2 := hkA2.next_le
  have KA2 : Keeps mA1 mA2 := by cxx_kept
  simp only [Mem.allocate_next] at hnA2
  have KHA : Keeps mH2 mA2 := by cxx_kept
  -- The lengths of the halves.
  have hlx : (xs.take k.toNat).length ≤ k.toNat := by simp; cxx_omega
  have hly : (ys.take k.toNat).length ≤ k.toNat := by simp; cxx_omega
  have hhx : (xs.drop k.toNat).length = xs.length - k.toNat := by simp
  have hhy : (ys.drop k.toNat).length = ys.length - k.toNat := by simp
  have hNn : max xs.length ys.length ≤ n := hmax
  have hk4 : 4 ≤ max xs.length ys.length := by cxx_omega
  -- A recursive call into the temporary vector `(t, [])`, moved into the `BigInt` at `(z, [])`, both live
  -- objects of the memory `M` the call starts from.
  have hprod : ∀ (M : Mem) (z t : Nat) (V : Val) (sa sb dsa dsb : Ptr) (us vs : List (BitVec W)), M.wf →
      M.read (.loc z []) = some CppClass.yabil.bigint.BigInt.indeterminate → M.read (.loc t []) = some V → z ≠ t →
      spanAt 64 M sa dsa us → spanAt 64 M sb dsb vs → max us.length vs.length < n →
      sa.block ≠ some t → sb.block ≠ some t → (0 < us.length → dsa.block ≠ some t) →
      (0 < vs.length → dsb.block ≠ some t) →
      ∀ (Q : Unit → Mem → Prop) (E E' E'' : Exn → Mem → Prop),
      (∀ M', (∃ zs, bigIntAt M' z [] zs 0 ∧ Normalized zs ∧ value zs = value us * value vs ∧
          ∀ d, vectorData M' (.loc z ([] ++ [0])) d → ∀ b', d.block = some b' → M.next ≤ b') →
        M'.read (.loc t []) = some (.struct [.ptr .null, .bv 64 0, .bv 64 0]) →
        KeepsExcept (fun b => b = z ∨ b = t) M M' → Q () M') →
      wp (Cpp.yabil.bigint.arithmetic.mul_unsigned_karatsuba sa sb (.loc t []))
        (fun _ m1 => wp (Cpp.yabil.bigint.BigInt.«ctor(std::vector<bigint_base_t> &&, Sign)» (.loc z []) (.loc t []) 0#8)
          (fun _ m2 => wp (vector.dtor 64 (.loc t [])) Q E'' m2) E' m1) E M := by
    intro M z t V sa sb dsa dsb us vs hwfM hz ht hzt hsa' hsb' hlt hsat hsbt hdsat hdsbt Q E E' E'' hq
    have hzb := Mem.blk_lt_of_read hwfM hz
    have htb := Mem.blk_lt_of_read hwfM ht
    refine wp_consequence (fun _ m1 h => ?_) (fun _ _ h => h.elim)
      (ih _ hlt (by cxx_omega) sa sb dsa dsb us vs t [] M hwfM hsa' hsb' (Nat.le_refl _) V ht hsat hsbt hdsat hdsbt)
    obtain ⟨zs0, hv1, -, hz0v, hk1, hfr1, -⟩ := h
    have hwf1 := hk1.wf
    have hf1 := hk1.val
    have hthis : m1.read (.loc z []) = some CppClass.yabil.bigint.BigInt.indeterminate := by
      rw [Mem.read_of_val_eq (hf1 _ hzb hzt)]; exact hz
    refine wp_consequence (fun _ m2 h => ?_) (fun _ _ h => h.elim)
      (ctor_vector_sign_correct z [] t [] zs0 0 m1 hwf1 _ _ hthis hv1 hzt
        (fun d hd e => by have := hfr1 d hd _ e; cxx_omega))
    obtain ⟨zs, hvz, hsz, hzv, hnz, hraw, hk2', hvd2⟩ := h
    have hwf2 := hk2'.wf
    have hk2 : KeepsExcept (fun b => b = z ∨ b = t) M m2 := (hk1.mono fun _ _ h => Or.inr h).trans hk2' fun b hb h => by
      rcases h with e | e | ⟨d, hd, e⟩
      · exact Or.inl e
      · exact Or.inr (by simp [Ptr.block] at e; exact e.symm)
      · have := hfr1 d hd _ e; cxx_omega
    apply wp_vector_dtor hwf2 (vectorAt_empty_of_read hraw)
    intro m3 hkm3 hnm3 _
    have hf3 := hkm3.val_of_next_eq hwf2 hnm3
    have hm3 : ∀ b, m3.val b = m2.val b := fun b => hf3 b (fun d hd => by
      unfold vectorData at hd; rw [Mem.read_field m2 _ _ 0 hraw] at hd
      simp at hd; subst hd; simp [Ptr.block])
    obtain ⟨d0, hd0⟩ := vectorAt_data hv1
    refine hq m3 ⟨zs, ⟨vectorAt_frame hvz hwf2 (fun b _ => hm3 b), by
        rw [Mem.read_of_val_eq (hm3 _), hsz]; simp⟩, hnz, by rw [hzv, hz0v], fun d hd b' hb' => ?_⟩
      (by rw [Mem.read_of_val_eq (hm3 _), hraw])
      (by cxx_kept)
    have hd2 : vectorData m2 (.loc z ([] ++ [0])) d := vectorData_frame hd (fun b _ => (hm3 b).symm)
    rw [vectorData_unique hd2 (hvd2 d0 hd0)] at hb'
    exact hfr1 d0 hd0 b' hb'
  -- `z0 = BigInt(mul_unsigned_karatsuba(low1, low2))`.
  have KmA2 : Keeps m mA2 := by cxx_kept
  have hTwo : ∀ (M : Mem) (Z V : Val), M.wf → Keeps M ((M.allocate Z).allocate V) ∧
      ((M.allocate Z).allocate V).read (.loc M.next []) = some Z ∧
      ((M.allocate Z).allocate V).read (.loc (M.next + 1) []) = some V :=
    fun M Z V h => ⟨by cxx_kept,
      by rw [hro _ _ _ _ (by simp), hrd],
      by rw [show M.next + 1 = (M.allocate Z).next by simp]; exact hrd _ _⟩
  simp only [Mem.allocate_next]
  obtain ⟨KZ0, hz0r, ht38r⟩ := hTwo mA2 CppClass.yabil.bigint.BigInt.indeterminate _ hwfA2
  refine hprod _ mA2.next (mA2.next + 1) _ _ _ dL1 dL2 _ _ KZ0.wf
    hz0r ht38r (by cxx_omega)
    (by cxx_kept) (by cxx_kept)
    (by cxx_omega) (by simp [Ptr.block]; cxx_omega) (by simp [Ptr.block]; cxx_omega)
    (fun h e => by have := hdL1 h _ e; cxx_omega) (fun h e => by have := hdL2 h _ e; cxx_omega) _ _ _ _
    (fun mZ0 hz0 hraw0 hkZ0 => ?_)
  have hwfZ0 := hkZ0.wf
  have hnZ0 := hkZ0.next_le
  simp only [Mem.allocate_next] at hnZ0
  obtain ⟨Z0, hbz0, hnz0, hZ0v, hfrz0⟩ := hz0
  refine ⟨Mem.val_isSome_of_read hraw0, ?_⟩
  have KD0 : Keeps mA2 (mZ0.deallocate (mA2.next + 1)) := by cxx_kept
  -- `z0` in the memory after `__t38` is freed.
  have hbz0D : bigIntAt (mZ0.deallocate (mA2.next + 1)) mA2.next [] Z0 0 := by
    obtain ⟨d, hd⟩ := vectorAt_data hbz0.1
    have hdb := hfrz0 d hd
    simp only [Mem.allocate_next] at hdb
    have hvb : ∀ b, b ≠ mA2.next + 1 → (mZ0.deallocate (mA2.next + 1)).val b = mZ0.val b := fun b hb => by
      simp [Mem.val_deallocate, hb]
    refine ⟨vectorAt_congr hbz0.1 hd (fun b hb => hvb b (by simp [Ptr.block] at hb; cxx_omega))
      (fun b hb => hvb b (by have := hdb b hb; cxx_omega)), ?_⟩
    rw [Mem.read_of_val_eq (hvb _ (by cxx_omega))]; exact hbz0.2
  generalize hD0 : mZ0.deallocate (mA2.next + 1) = D0 at KD0 hbz0D
  have hwfD0 := KD0.wf
  have hnD0 : D0.next = mZ0.next := by rw [← hD0]; simp
  have hThree : ∀ (M : Mem) (Z V S : Val), M.wf → Keeps M (((M.allocate Z).allocate V).allocate S) ∧
      (((M.allocate Z).allocate V).allocate S).read (.loc M.next []) = some Z ∧
      (((M.allocate Z).allocate V).allocate S).read (.loc (M.next + 1) []) = some V ∧
      (((M.allocate Z).allocate V).allocate S).read (.loc (M.next + 1 + 1) []) = some S :=
    fun M Z V S h => ⟨by cxx_kept,
      by rw [hro _ _ _ _ (by simp; cxx_omega), (hTwo M Z V h).2.1],
      by rw [hro _ _ _ _ (by simp), (hTwo M Z V h).2.2],
      by rw [show M.next + 1 + 1 = ((M.allocate Z).allocate V).next by simp]; exact hrd _ _⟩
  -- `z1 = BigInt(mul_unsigned_karatsuba(lh1, lh2))`, through the spans `__t41` and `__t43` of `lh1` and `lh2`.
  have KA1D : Keeps mA1 D0 := by cxx_kept
  refine wp_span_ctor_vector (D0.next + 1 + 1) [] (.loc mH2.next []) zs1 _
    (by cxx_kept) _ (hThree D0 _ _ _ hwfD0).2.2.2
    (fun d hd e => by
      have := data_lt_of_keeps (by cxx_kept) hwfA1 hv1 hd _ e
      have := KD0.next_le; cxx_omega) _ _ (fun mS1 dS1 hS1 hdS1 hcmS1 => ?_)
  have hfS1 := hcmS1.val_ne
  have hwfS1 := hcmS1.wf (hThree D0 _ _ _ hwfD0).1.wf
  have hnS1 := hcmS1.next_eq
  simp only [Mem.allocate_next] at hnS1
  have KS1 : Keeps D0 mS1 := by cxx_kept
  have KA2S1 : Keeps mA2 mS1 := by cxx_kept
  refine wp_span_ctor_vector mS1.next [] (.loc mA1.next []) zs2 _
    (by cxx_kept) _ (hrd _ _)
    (fun d hd e => by
      have := data_lt_of_keeps (by cxx_kept) hwfA2 hv2 hd _ e
      have := KD0.next_le; cxx_omega) _ _ (fun mS2 dS2 hS2 hdS2 hcmS2 => ?_)
  have hfS2 := hcmS2.val_ne
  have hwfS2 := hcmS2.wf (Mem.wf_allocate hwfS1 _)
  have hnS2 := hcmS2.next_eq
  simp only [Mem.allocate_next] at hnS2
  have KS2 : Keeps mS1 mS2 := by cxx_kept
  have hzS2 : mS2.read (.loc D0.next []) = some CppClass.yabil.bigint.BigInt.indeterminate := by
    rw [Mem.read_of_val_eq (hfS2 _ (by cxx_omega)), Mem.read_of_val_eq (Mem.val_allocate_ne (by cxx_omega)),
      Mem.read_of_val_eq (hfS1 _ (by cxx_omega))]
    exact (hThree D0 _ _ _ hwfD0).2.1
  obtain ⟨V40, htS2⟩ : ∃ V, mS2.read (.loc (D0.next + 1) []) = some V := ⟨_, by
    rw [Mem.read_of_val_eq (hfS2 _ (by cxx_omega)), Mem.read_of_val_eq (Mem.val_allocate_ne (by cxx_omega)),
      Mem.read_of_val_eq (hfS1 _ (by cxx_omega))]
    exact (hThree D0 _ _ _ hwfD0).2.2.1⟩
  have hlh : max zs1.length zs2.length < n := by
    rw [hz1l, hz2l]; simp only [List.length_take, List.length_drop]; cxx_omega
  refine hprod mS2 D0.next (D0.next + 1) _ _ _ dS1 dS2 zs1 zs2 hwfS2
    hzS2 htS2 (by cxx_omega)
    (spanAt_frame hS1 hwfS1 KS2.val) hS2 hlh (by simp [Ptr.block]) (by simp [Ptr.block]; cxx_omega)
    (fun _ e => by
      have := data_lt_of_keeps (by cxx_kept) hwfA1 hv1 hdS1 _ e
      have := KD0.next_le; cxx_omega)
    (fun _ e => by
      have := data_lt_of_keeps (by cxx_kept) hwfA2 hv2 hdS2 _ e
      have := KD0.next_le; cxx_omega) _ _ _ _ (fun mZ1 hz1 hraw1 hkZ1 => ?_)
  have hwfZ1 := hkZ1.wf
  have hnZ1 := hkZ1.next_le
  obtain ⟨Z1, hbz1, hnz1, hZ1v, hfrz1⟩ := hz1
  have hvS1 : mZ1.val mS1.next = mS2.val mS1.next := hkZ1.val _ (by cxx_omega) (by cxx_omega)
  have hvS0 : mZ1.val (D0.next + 1 + 1) = mS2.val (D0.next + 1 + 1) := hkZ1.val _ (by cxx_omega) (by cxx_omega)
  refine ⟨Mem.val_isSome_of_read hraw1, ?_, ?_, ?_⟩
  · simp only [Mem.val_deallocate, show mS1.next ≠ D0.next + 1 by cxx_omega, ite_false, hvS1]
    exact Mem.val_isSome_of_read hS2.1
  · simp only [Mem.val_deallocate, show D0.next + 1 + 1 ≠ D0.next + 1 by cxx_omega,
      show D0.next + 1 + 1 ≠ mS1.next by cxx_omega, ite_false, hvS0]
    exact Mem.val_isSome_of_read (spanAt_frame hS1 hwfS1 KS2.val).1
  have hfD1 : ∀ b, b ≠ D0.next + 1 → b ≠ mS1.next → b ≠ D0.next + 1 + 1 →
      (((mZ1.deallocate (D0.next + 1)).deallocate mS1.next).deallocate (D0.next + 1 + 1)).val b = mZ1.val b :=
    fun b h1 h2 h3 => by simp [Mem.val_deallocate, h1, h2, h3]
  have KD01 : Keeps D0 (((mZ1.deallocate (D0.next + 1)).deallocate mS1.next).deallocate (D0.next + 1 + 1)) := by
    cxx_kept
  have hbz1D : bigIntAt (((mZ1.deallocate (D0.next + 1)).deallocate mS1.next).deallocate (D0.next + 1 + 1)) D0.next [] Z1 0 :=
    bigIntAt_congr hbz1 (hfD1 _ (by cxx_omega) (by cxx_omega) (by cxx_omega))
      (fun d hd b hb => hfD1 b (by have := hfrz1 d hd b hb; cxx_omega) (by have := hfrz1 d hd b hb; cxx_omega)
        (by have := hfrz1 d hd b hb; cxx_omega))
  have hfrz1D : ∀ d, vectorData mZ1 (.loc D0.next ([] ++ [0])) d → ∀ b, d.block = some b → mS2.next ≤ b := hfrz1
  generalize hD1 : ((mZ1.deallocate (D0.next + 1)).deallocate mS1.next).deallocate (D0.next + 1 + 1) = D1 at KD01 hbz1D
  have hwfD1 := KD01.wf
  have hnD1 : D1.next = mZ1.next := by rw [← hD1]; simp
  -- `z2 = BigInt(mul_unsigned_karatsuba(high1, high2))`.
  have KHD1 : Keeps mH2 D1 := by cxx_kept
  obtain ⟨KZ2, hz2r, ht45r⟩ := hTwo D1 CppClass.yabil.bigint.BigInt.indeterminate _ hwfD1
  try simp only [Mem.allocate_next]
  refine hprod _ D1.next (D1.next + 1) _ _ _ dH1 dH2 _ _ KZ2.wf
    hz2r ht45r (by cxx_omega)
    (by cxx_kept) (by cxx_kept)
    (by simp only [List.length_drop]; cxx_omega) (by simp [Ptr.block]; cxx_omega) (by simp [Ptr.block]; cxx_omega)
    (fun h e => by have := hdH1 h _ e; cxx_omega) (fun h e => by have := hdH2 h _ e; cxx_omega) _ _ _ _
    (fun mZ2 hz2 hraw2 hkZ2 => ?_)
  have hwfZ2 := hkZ2.wf
  have hnZ2 := hkZ2.next_le
  simp only [Mem.allocate_next] at hnZ2
  obtain ⟨Z2, hbz2, hnz2, hZ2v, hfrz2⟩ := hz2
  refine ⟨Mem.val_isSome_of_read hraw2, ?_⟩
  have KD12 : Keeps D1 (mZ2.deallocate (D1.next + 1)) := by cxx_kept
  have hbz2D : bigIntAt (mZ2.deallocate (D1.next + 1)) D1.next [] Z2 0 := by
    refine bigIntAt_congr hbz2 (by simp [Mem.val_deallocate]) (fun d hd b hb => ?_)
    have := hfrz2 d hd b hb; simp only [Mem.allocate_next] at this
    simp [Mem.val_deallocate, show b ≠ D1.next + 1 by cxx_omega]
  generalize hD2 : mZ2.deallocate (D1.next + 1) = D2 at KD12 hbz2D
  have hwfD2 := KD12.wf
  have hnD2 : D2.next = mZ2.next := by rw [← hD2]; simp
  -- The three products in `D2`.
  have KD02 : Keeps D0 D2 := by cxx_kept
  have hz0D2 : bigIntAt D2 mA2.next [] Z0 0 := by
    obtain ⟨d, hd⟩ := vectorAt_data hbz0D.1
    exact bigIntAt_congr hbz0D (KD02.val _ (by cxx_omega)) (fun d' hd' b hb =>
      KD02.val b (vectorData_blk_lt hbz0D.1 hd' hwfD0 b hb))
  have hz1D2 : bigIntAt D2 D0.next [] Z1 0 := bigIntAt_congr hbz1D (KD12.val _ (by cxx_omega)) (fun d' hd' b hb =>
      KD12.val b (vectorData_blk_lt hbz1D.1 hd' hwfD1 b hb))
  have KmD2 : Keeps m D2 := by cxx_kept
  -- The values.
  have hB : 1 ≤ 2 ^ (W * k.toNat) := Nat.one_le_two_pow
  obtain ⟨bz0, bz2, bz1, bz12, hid, bt47⟩ := karatsuba_bounds (value (xs.take k.toNat)) (value (xs.drop k.toNat))
    (value (ys.take k.toNat)) (value (ys.drop k.toNat)) (2 ^ (W * k.toNat)) hB
  rw [← value_take_drop xs k.toNat, ← value_take_drop ys k.toNat] at bz0 bz2 bz1 hid bt47
  rw [hz1v, hz2v] at hZ1v
  generalize value (List.take k.toNat xs) = L1 at hZ0v hZ1v hZ2v bz0 bz2 bz1 bz12 hid bt47
  generalize value (List.drop k.toNat xs) = H1 at hZ0v hZ1v hZ2v bz0 bz2 bz1 bz12 hid bt47
  generalize value (List.take k.toNat ys) = L2 at hZ0v hZ1v hZ2v bz0 bz2 bz1 bz12 hid bt47
  generalize value (List.drop k.toNat ys) = H2 at hZ0v hZ1v hZ2v bz0 bz2 bz1 bz12 hid bt47
  have hPl : value xs * value ys < 2 ^ (W * (xs.length + ys.length)) := by
    rw [Nat.mul_add, Nat.pow_add]; exact Nat.mul_lt_mul'' (value_lt xs) (value_lt ys)
  -- Lengths of normalized values at most `value xs * value ys`.
  have hlenP : ∀ zs : List (BitVec W), Normalized zs → value zs ≤ value xs * value ys → zs.length ≤ xs.length + ys.length :=
    fun zs hn h => length_le_of_le_mul zs xs ys hn h
  -- The shifts by `m2` limbs: `shift_val = m2 * digit_bit_size`.
  have hsv : ∀ K : BitVec 64, K.toNat = W → (k * K).toNat = W * k.toNat ∧ (k * K * 2#64).toNat = 2 * (W * k.toNat) := by
    intro K hK
    have hW64 : W ≤ 64 := by decide
    have h0 : k.toNat * W ≤ k.toNat * 64 := Nat.mul_le_mul_left _ hW64
    have h1 : k.toNat * W < 2 ^ 64 := by cxx_omega
    have e1 : (k * K).toNat = W * k.toNat := by rw [BitVec.toNat_mul, hK, Nat.mod_eq_of_lt h1, Nat.mul_comm]
    refine ⟨e1, ?_⟩
    rw [BitVec.toNat_mul, e1, show (2#64).toNat = 2 from rfl, Nat.mod_eq_of_lt (by rw [Nat.mul_comm W]; cxx_omega)]
    cxx_omega
  have hdivW : 2 * (W * k.toNat) / W = 2 * k.toNat := by
    rw [show 2 * (W * k.toNat) = W * (2 * k.toNat) by rw [← Nat.mul_assoc, Nat.mul_comm 2 W, Nat.mul_assoc],
      Nat.mul_div_cancel_left _ W_pos]
  have hdivW1 : W * k.toNat / W = k.toNat := Nat.mul_div_cancel_left _ W_pos
  -- `__t48 = z2 << (2 * shift_val)`, in block `D2.next + 2`.
  obtain ⟨K3, hrR, hr47, hr48⟩ := hThree D2 CppClass.yabil.bigint.BigInt.indeterminate
    CppClass.yabil.bigint.BigInt.indeterminate CppClass.yabil.bigint.BigInt.indeterminate hwfD2
  have hstruct : ∀ (M : Mem) b, M.read (.loc b []) = some CppClass.yabil.bigint.BigInt.indeterminate →
      ∃ fs, M.val b = some (.struct fs) := fun M b h => ⟨_, val_struct_of_read h rfl⟩
  have hZ2l : Z2.length ≤ xs.length + ys.length := hlenP Z2 hnz2 (by rw [hZ2v]; exact Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.mul_pos hB hB)) bz2)
  refine wp_consequence (fun _ m48 h => ?_) (fun _ _ h => h.elim)
    (shl_correct D1.next [] (D2.next + 1 + 1) [] Z2 0 _ _ K3.wf
      (bigIntAt_congr hbz2D (K3.val _ (by cxx_omega)) (fun d hd b hb => K3.val b (vectorData_blk_lt hbz2D.1 hd hwfD2 b hb)))
      (Or.inl rfl) (by rw [(hsv _ (by decide)).2, hdivW]; cxx_omega) _ _ hr48
      (by cxx_omega) (fun d hd e => by
        have := vectorData_blk_lt hbz2D.1 (vectorData_frame hd (fun b hb => by
          simp [Ptr.block] at hb; subst hb; exact (K3.val _ (by cxx_omega)).symm)) hwfD2 _ e
        cxx_omega))
  obtain ⟨T48, s48, hb48, hw48, hv48, hz2m48, hk48, hd48, -⟩ := h
  have hwf48 := hk48.wf
  have hn48 := hk48.next_le
  have hf48 := hk48.val
  have K48 : Keeps D2 m48 := by cxx_kept
  have hE0n : (((D2.allocate CppClass.yabil.bigint.BigInt.indeterminate).allocate
      CppClass.yabil.bigint.BigInt.indeterminate).allocate CppClass.yabil.bigint.BigInt.indeterminate).next = D2.next + 3 := by
    simp
  rw [hE0n] at hn48 hf48
  obtain ⟨S48b, S48r, S48d⟩ := slot_keep K3.wf hf48 (hstruct _ _ hr48).choose_spec
  have hz0E := bigIntAt_frame hz0D2 hwfD2 K3.val
  have hz1E := bigIntAt_frame hz1D2 hwfD2 K3.val
  have hs48 : s48 = 0 := sign_zero_of_nonneg _ _ hw48 (by rw [hv48, toInt_zero]; exact_mod_cast Nat.zero_le (value Z2 * 2 ^ _))
  subst hs48
  have hBB : 2 ^ (2 * (W * k.toNat)) = 2 ^ (W * k.toNat) * 2 ^ (W * k.toNat) := by rw [Nat.two_mul, Nat.pow_add]
  have v48 : value T48 = H1 * H2 * (2 ^ (W * k.toNat) * 2 ^ (W * k.toNat)) := by
    rw [(hsv _ (by decide)).2, toInt_zero, toInt_zero, hZ2v] at hv48
    rw [← hBB]; exact_mod_cast hv48
  generalize hBdef : 2 ^ (W * k.toNat) = B at hB hBB bz2 bt47 hid v48
  have hsepS : ∀ (M : Mem) (zb r : Nat) (zs : List (BitVec W)) (s : BitVec 8), bigIntAt M zb [] zs s →
      M.read (.loc r []) = some CppClass.yabil.bigint.BigInt.indeterminate →
      ∀ d, vectorData M (.loc zb ([] ++ [0])) d → d.block ≠ some r :=
    fun M zb r zs s h hr d hd => data_ne_struct h.1 hd (val_struct_of_read hr rfl)
  have hz0m := S48b _ _ _ hz0E (by cxx_omega)
  have hz1m := S48b _ _ _ hz1E (by cxx_omega)
  have hrRm := S48r _ _ hrR (by cxx_omega)
  have hr47m := S48r _ _ hr47 (by cxx_omega)
  have hZ0l : Z0.length ≤ xs.length + ys.length := hlenP Z0 hnz0 (by rw [hZ0v]; exact bz0)
  have hZ1l : Z1.length ≤ xs.length + ys.length := hlenP Z1 hnz1 (by rw [hZ1v]; exact bz1)
  -- `__t52 = z1 - z2`, `__t51 = __t52 - z0`, `__t50 = __t51 << shift_val` (blocks `m48.next + 2`, `+ 1`, `+ 0`).
  obtain ⟨K4, hr50, hr51, hr52⟩ := hThree m48 CppClass.yabil.bigint.BigInt.indeterminate
    CppClass.yabil.bigint.BigInt.indeterminate CppClass.yabil.bigint.BigInt.indeterminate hwf48
  have hE1n : (((m48.allocate CppClass.yabil.bigint.BigInt.indeterminate).allocate
      CppClass.yabil.bigint.BigInt.indeterminate).allocate CppClass.yabil.bigint.BigInt.indeterminate).next = m48.next + 3 := by
    simp
  refine wp_consequence (fun _ m52 h => ?_) (fun _ _ h => h.elim)
    (operator_minus_correct D0.next [] D1.next [] (m48.next + 1 + 1) [] Z1 Z2 0 0 _ K4.wf
      (bigIntAt_frame hz1m hwf48 K4.val) (bigIntAt_frame hz2m48 hwf48 K4.val) hnz1 hnz2 (Or.inl rfl) (Or.inl rfl)
      (by cxx_omega) (by cxx_omega) _ _ hr52 (by cxx_omega) (by cxx_omega) (.inl (by cxx_omega)) (hsepS _ _ _ _ _ (bigIntAt_frame hz1m hwf48 K4.val) hr52)
      (hsepS _ _ _ _ _ (bigIntAt_frame hz2m48 hwf48 K4.val) hr52))
  obtain ⟨T52, s52, hb52, hw52, hv52, hz1at52, hz2at52, hk52, hd52, -⟩ := h
  have hwf52 := hk52.wf
  have hn52 := hk52.next_le
  have hf52 := hk52.val
  have K52 : Keeps D2 m52 := by cxx_kept
  rw [hE1n] at hn52 hf52
  have hs52 : s52 = 0 := sign_zero_of_nonneg _ _ hw52 (by rw [hv52, toInt_zero, toInt_zero, hZ1v, hZ2v]; cxx_omega)
  subst hs52
  have v52 : value T52 = value Z1 - value Z2 := by rw [toInt_zero, toInt_zero, toInt_zero] at hv52; cxx_omega
  obtain ⟨S52b, S52r, S52d⟩ := slot_keep K4.wf hf52 (val_struct_of_read hr52 rfl)
  have hz0n := S52b _ _ _ (bigIntAt_frame hz0m hwf48 K4.val) (by cxx_omega)
  have hr51n := S52r _ _ hr51 (by cxx_omega)
  have hT52l : T52.length ≤ xs.length + ys.length := hlenP T52 hw52.1 (by rw [v52, hZ1v]; cxx_omega)
  refine wp_consequence (fun _ m51 h => ?_) (fun _ _ h => h.elim)
    (operator_minus_correct (m48.next + 1 + 1) [] mA2.next [] (m48.next + 1) [] T52 Z0 0 0 _ hwf52
      hb52 hz0n hw52.1 hnz0 (Or.inl rfl) (Or.inl rfl)
      (by cxx_omega) (by cxx_omega) _ _ hr51n (by cxx_omega) (by cxx_omega) (.inl (by cxx_omega)) (hsepS _ _ _ _ _ hb52 hr51n) (hsepS _ _ _ _ _ hz0n hr51n))
  obtain ⟨T51, s51, hb51, hw51, hv51, h52at51, -, hk51, hd51, -⟩ := h
  have hwf51 := hk51.wf
  have hn51 := hk51.next_le
  have hf51 := hk51.val
  have K51 : Keeps D2 m51 := by cxx_kept
  have hs51 : s51 = 0 := sign_zero_of_nonneg _ _ hw51 (by
    rw [hv51, toInt_zero, toInt_zero, v52, hZ1v, hZ2v, hZ0v]; cxx_omega)
  subst hs51
  have v51 : value T51 = value T52 - value Z0 := by rw [toInt_zero, toInt_zero, toInt_zero] at hv51; cxx_omega
  have hval51 : value T51 = (L1 + H1) * (L2 + H2) - H1 * H2 - L1 * L2 := by rw [v51, v52, hZ1v, hZ2v, hZ0v]
  obtain ⟨S51b, S51r, S51d⟩ := slot_keep hwf52 hf51 (val_struct_of_read hr51n rfl)
  have hr50n := S51r _ _ (S52r _ _ hr50 (by cxx_omega)) (by cxx_omega)
  have hT51l : T51.length ≤ xs.length + ys.length := hlenP T51 hw51.1 (by
    rw [hval51]; exact Nat.le_trans (Nat.le_mul_of_pos_right _ hB) (Nat.le_trans (Nat.le_add_right _ _) bt47))
  refine wp_consequence (fun _ m50 h => ?_) (fun _ _ h => h.elim)
    (shl_correct (m48.next + 1) [] m48.next [] T51 0 _ _ hwf51 hb51 (Or.inl rfl)
      (by rw [(hsv _ (by decide)).1, hdivW1]; cxx_omega) _ _ hr50n (by cxx_omega)
      (hsepS _ _ _ _ _ hb51 hr50n))
  obtain ⟨T50, s50, hb50, hw50, hv50, h51at50, hk50, hd50, -⟩ := h
  have hwf50 := hk50.wf
  have hn50 := hk50.next_le
  have hf50 := hk50.val
  have K50 : Keeps D2 m50 := by cxx_kept
  have hs50 : s50 = 0 := sign_zero_of_nonneg _ _ hw50 (by
    rw [hv50, toInt_zero]; exact_mod_cast Nat.zero_le (value T51 * 2 ^ _))
  subst hs50
  have v50 : value T50 = value T51 * B := by
    rw [(hsv _ (by decide)).1, toInt_zero, toInt_zero] at hv50; rw [← hBdef]; exact_mod_cast hv50
  obtain ⟨S50b, S50r, S50d⟩ := slot_keep hwf51 hf50 (val_struct_of_read hr50n rfl)
  -- `__t47 = __t48 + __t50`, `result = __t47 + z0`.
  have h48n := S50b _ _ _ (S51b _ _ _ (S52b _ _ _ (bigIntAt_frame hb48 hwf48 K4.val) (by cxx_omega)) (by cxx_omega)) (by cxx_omega)
  have hr47n := S50r _ _ (S51r _ _ (S52r _ _ (K4.read hwf48 hr47m) (by cxx_omega)) (by cxx_omega)) (by cxx_omega)
  have hrRn := S50r _ _ (S51r _ _ (S52r _ _ (K4.read hwf48 hrRm) (by cxx_omega)) (by cxx_omega)) (by cxx_omega)
  have hz0n2 := S50b _ _ _ (S51b _ _ _ hz0n (by cxx_omega)) (by cxx_omega)
  have hT48l : T48.length ≤ xs.length + ys.length := hlenP T48 hw48.1 (by rw [v48]; exact bz2)
  have hT50l : T50.length ≤ xs.length + ys.length := hlenP T50 hw50.1 (by
    rw [v50, hval51]; exact Nat.le_trans (Nat.le_add_right _ _) bt47)
  refine wp_consequence (fun _ m47 h => ?_) (fun _ _ h => h.elim)
    (operator_plus_correct (D2.next + 1 + 1) [] m48.next [] (D2.next + 1) [] T48 T50 0 0 _ hwf50
      h48n hb50 hw48.1 hw50.1 (Or.inl rfl) (Or.inl rfl)
      (by cxx_omega) (by cxx_omega) _ _ hr47n (by cxx_omega) (by cxx_omega) (.inl (by cxx_omega)) (hsepS _ _ _ _ _ h48n hr47n) (hsepS _ _ _ _ _ hb50 hr47n))
  obtain ⟨T47, s47, hb47, hw47, hv47, h48at47, h50at47, hk47, hd47, -⟩ := h
  have hwf47 := hk47.wf
  have hn47 := hk47.next_le
  have hf47 := hk47.val
  have K47 : Keeps D2 m47 := by cxx_kept
  have hs47 : s47 = 0 := sign_zero_of_nonneg _ _ hw47 (by rw [hv47, toInt_zero, toInt_zero]; cxx_omega)
  subst hs47
  have v47 : value T47 = value T48 + value T50 := by rw [toInt_zero, toInt_zero, toInt_zero] at hv47; cxx_omega
  obtain ⟨S47b, S47r, S47d⟩ := slot_keep hwf50 hf47 (val_struct_of_read hr47n rfl)
  have hrRn2 := S47r _ _ hrRn (by cxx_omega)
  have hz0n3 := S47b _ _ _ hz0n2 (by cxx_omega)
  have hT47l : T47.length ≤ xs.length + ys.length := hlenP T47 hw47.1 (by rw [v47, v48, v50, hval51]; cxx_omega)
  refine wp_consequence (fun _ mR h => ?_) (fun _ _ h => h.elim)
    (operator_plus_correct (D2.next + 1) [] mA2.next [] D2.next [] T47 Z0 0 0 _ hwf47
      hb47 hz0n3 hw47.1 hnz0 (Or.inl rfl) (Or.inl rfl)
      (by cxx_omega) (by cxx_omega) _ _ hrRn2 (by cxx_omega) (by cxx_omega) (.inl (by cxx_omega)) (hsepS _ _ _ _ _ hb47 hrRn2) (hsepS _ _ _ _ _ hz0n3 hrRn2))
  obtain ⟨TR, sR, hbR, hwR, hvR, h47R, hz0R, hkR, hdR, -⟩ := h
  have hwfR := hkR.wf
  have hnR := hkR.next_le
  have hfR := hkR.val
  have hsR : sR = 0 := sign_zero_of_nonneg _ _ hwR (by rw [hvR, toInt_zero, toInt_zero]; cxx_omega)
  subst hsR
  have vR : value TR = value xs * value ys := by
    rw [toInt_zero, toInt_zero, toInt_zero] at hvR
    have : value T47 + value Z0 = value xs * value ys := by rw [v47, v48, v50, hval51, hZ0v]; cxx_omega
    cxx_omega
  -- The objects in `mR`, with their storage and the interval of blocks it is in.
  obtain ⟨SRb, SRr, SRd⟩ := slot_keep hwf47 hfR (val_struct_of_read hrRn2 rfl)
  have KDR : Keeps D2 mR := by cxx_kept
  have KmR : Keeps m mR := by cxx_kept
  have hR48 := SRb _ _ _ h48at47 (by cxx_omega)
  have hR50 := SRb _ _ _ h50at47 (by cxx_omega)
  have hR51 := SRb _ _ _ (S47b _ _ _ h51at50 (by cxx_omega)) (by cxx_omega)
  have hR52 := SRb _ _ _ (S47b _ _ _ (S50b _ _ _ h52at51 (by cxx_omega)) (by cxx_omega)) (by cxx_omega)
  have hRz1 := bigIntAt_frame hz1D2 hwfD2 KDR.val
  have hRz2 := bigIntAt_frame hbz2D hwfD2 KDR.val
  have KA1R : Keeps mA1 mR := by cxx_kept
  have KA2R : Keeps mA2 mR := by cxx_kept
  have hRl1 := vectorAt_frame hv1 hwfA1 KA1R.val
  have hRl2 := vectorAt_frame hv2 hwfA2 KA2R.val
  have ht48 : D2.next + 1 + 1 < m48.next := Mem.blk_lt_of_read hwf48 hb48.2
  have ht52 : m48.next + 1 + 1 < m52.next := Mem.blk_lt_of_read hwf52 hb52.2
  have ht51 : m48.next + 1 < m51.next := Mem.blk_lt_of_read hwf51 hb51.2
  have ht50 : m48.next < m50.next := Mem.blk_lt_of_read hwf50 hb50.2
  have ht47 : D2.next + 1 < m47.next := Mem.blk_lt_of_read hwf47 hb47.2
  obtain ⟨dR, hdRv⟩ := vectorAt_data hbR.1
  have iR := data_interval hwfR hbR.1 hdRv (hdR dR hdRv)
  obtain ⟨d47, hd47v⟩ := vectorAt_data hb47.1
  have i47 := data_interval hwf47 hb47.1 hd47v (hd47 d47 hd47v)
  have hd47R := SRd _ _ ht47 (by cxx_omega) hd47v
  obtain ⟨d48, hd48v⟩ := vectorAt_data hb48.1
  have i48 := data_interval hwf48 hb48.1 hd48v (hd48 d48 hd48v)
  simp only [Mem.allocate_next] at i48
  have hd48R := SRd _ _ (by cxx_omega) (by cxx_omega) (S47d _ _ (by cxx_omega) (by cxx_omega) (S50d _ _ (by cxx_omega) (by cxx_omega)
    (S51d _ _ (by cxx_omega) (by cxx_omega) (S52d _ _ (by cxx_omega) (by cxx_omega) (vd_keeps hd48v (K4.val _ ht48))))))
  obtain ⟨d50, hd50v⟩ := vectorAt_data hb50.1
  have i50 := data_interval hwf50 hb50.1 hd50v (hd50 d50 hd50v)
  have hd50R := SRd _ _ (by cxx_omega) (by cxx_omega) (S47d _ _ ht50 (by cxx_omega) hd50v)
  obtain ⟨d51, hd51v⟩ := vectorAt_data hb51.1
  have i51 := data_interval hwf51 hb51.1 hd51v (hd51 d51 hd51v)
  have hd51R := SRd _ _ (by cxx_omega) (by cxx_omega) (S47d _ _ (by cxx_omega) (by cxx_omega) (S50d _ _ ht51 (by cxx_omega) hd51v))
  obtain ⟨d52, hd52v⟩ := vectorAt_data hb52.1
  have i52 := data_interval hwf52 hb52.1 hd52v (hd52 d52 hd52v)
  rw [hE1n] at i52
  have hd52R := SRd _ _ (by cxx_omega) (by cxx_omega) (S47d _ _ (by cxx_omega) (by cxx_omega) (S50d _ _ (by cxx_omega) (by cxx_omega)
    (S51d _ _ ht52 (by cxx_omega) hd52v)))
  obtain ⟨dz0, hdz0v⟩ := vectorAt_data hbz0.1
  have iz0 := data_interval hwfZ0 hbz0.1 hdz0v (hfrz0 dz0 hdz0v)
  simp only [Mem.allocate_next] at iz0
  have hdz0R : vectorData mR (.loc mA2.next ([] ++ [0])) dz0 :=
    vd_keeps (vd_keeps (vd_keeps hdz0v (by rw [← hD0]; simp [Mem.val_deallocate])) (KD02.val _ (by cxx_omega)))
      (KDR.val _ (by cxx_omega))
  obtain ⟨dz1, hdz1v⟩ := vectorAt_data hbz1.1
  have iz1 := data_interval hwfZ1 hbz1.1 hdz1v (hfrz1D dz1 hdz1v)
  have hdz1R : vectorData mR (.loc D0.next ([] ++ [0])) dz1 :=
    vd_keeps (vd_keeps (vd_keeps hdz1v (by rw [← hD1]; simp [Mem.val_deallocate]; cxx_omega)) (KD12.val _ (by cxx_omega)))
      (KDR.val _ (by cxx_omega))
  obtain ⟨dz2, hdz2v⟩ := vectorAt_data hbz2.1
  have iz2 := data_interval hwfZ2 hbz2.1 hdz2v (hfrz2 dz2 hdz2v)
  simp only [Mem.allocate_next] at iz2
  have hdz2R : vectorData mR (.loc D1.next ([] ++ [0])) dz2 :=
    vd_keeps (vd_keeps hdz2v (by rw [← hD2]; simp [Mem.val_deallocate])) (KDR.val _ (by cxx_omega))
  obtain ⟨dl1, hdl1v⟩ := vectorAt_data hv1
  have il1 := data_interval hwfA1 hv1 hdl1v (hfrA1 dl1 hdl1v)
  simp only [Mem.allocate_next] at il1
  have hdl1R : vectorData mR (.loc mH2.next []) dl1 :=
    vd_keeps hdl1v (KA1R.val _ (by cxx_omega))
  obtain ⟨dl2, hdl2v⟩ := vectorAt_data hv2
  have il2 := data_interval hwfA2 hv2 hdl2v (hfrA2 dl2 hdl2v)
  simp only [Mem.allocate_next] at il2
  have hdl2R : vectorData mR (.loc mA1.next []) dl2 :=
    vd_keeps hdl2v (KA2R.val _ (by cxx_omega))
  have KL1R : Keeps mL1 mR := by cxx_kept
  have hsL1 : (mR.val M3.next).isSome = true := Mem.val_isSome_of_read (KL1R.read hwfL1 hL1.1)
  have hsH1 : (mR.val mL1.next).isSome = true :=
    Mem.val_isSome_of_read ((show Keeps mH1 mR by cxx_kept).read hwfH1 hH1.1)
  have hsL2 : (mR.val mH1.next).isSome = true :=
    Mem.val_isSome_of_read ((show Keeps mL2 mR by cxx_kept).read hwfL2 hL2.1)
  have hsH2 : (mR.val mL2.next).isSome = true :=
    Mem.val_isSome_of_read ((show Keeps mH2 mR by cxx_kept).read hwfH2 hH2.1)
  have hretR := KmR.read hwf hret
  -- The destructors of the temporaries `__t47`, `__t50`, `__t51`, `__t52`, `__t48`.
  -- No block is freed yet (`b < 0`: a predicate `cxx_omega` reads; it does not take `False`).
  refine bigint_dtor_free (D := fun b => b < 0) hwfR hwfR (fun _ _ _ => rfl) h47R hd47R i47 (by cxx_omega) (by cxx_omega)
    (by cxx_omega) (fun _ _ _ => by cxx_omega) _ _ (fun M1 hnM1 hinv1 hkM1 => ?_)
  refine bigint_dtor_free hwfR hkM1.wf hinv1 hR50 hd50R i50 (by cxx_omega) (by cxx_omega)
    (by cxx_omega) (fun _ _ _ => by cxx_omega) _ _ (fun M2 hnM2 hinv2 hkM2 => ?_)
  refine bigint_dtor_free hwfR hkM2.wf hinv2 hR51 hd51R i51 (by cxx_omega) (by cxx_omega)
    (by cxx_omega) (fun _ _ _ => by cxx_omega) _ _ (fun M3' hnM3 hinv3 hkM3 => ?_)
  refine bigint_dtor_free hwfR hkM3.wf hinv3 hR52 hd52R i52 (by cxx_omega) (by cxx_omega)
    (by cxx_omega) (fun _ _ _ => by cxx_omega) _ _ (fun M4 hnM4 hinv4 hkM4 => ?_)
  refine bigint_dtor_free hwfR hkM4.wf hinv4 hR48 hd48R i48 (by cxx_omega) (by cxx_omega)
    (by cxx_omega) (fun _ _ _ => by cxx_omega) _ _ (fun M5 hnM5 hinv5 hkM5 => ?_)
  -- `return result.raw_data();`: the copy into the return slot.
  have hnM5' : M5.next = mR.next := by cxx_omega
  have hrbm : rb < m.next := Mem.blk_lt_of_read hwf hret
  have hmD2 := KmD2.next_le
  rw [Cpp.yabil.bigint.BigInt.raw_data, wp_pure]
  simp only [Ptr.field_loc]
  have hR5 : bigIntAt M5 D2.next [] TR 0 := bigIntAt_congr hbR (hinv5 _ (by cxx_omega) (by cxx_omega)) (fun d hd b hb => by
    rw [vectorData_unique hd hdRv] at hb; have := iR b hb; exact hinv5 b (by cxx_omega) (by cxx_omega))
  refine wp_vector_ctor_copy 64 _ rb rp _ _ M5 hkM5.wf hR5.1 old
    (by rw [Mem.read_of_val_eq (hinv5 rb (by cxx_omega) (by cxx_omega))]; exact hretR) _ _
    (fun MC hvC hkMC hfrC _ hpC => ?_)
  have hwfC := hkMC.wf
  have hnC := hkMC.next_le
  have hfC := hkMC.val
  have huC := hkMC.untouched
  -- The `finally` blocks: the destructors of `result`, `z2`, `z1`, `z0`, `lh2`, `lh1`, then the four spans.
  have hinvC : ∀ b, b < mR.next → ¬ (b = rb ∨ (D2.next + 1 ≤ b ∧ b < m47.next)) → MC.val b = mR.val b :=
    fun b hb hD => by rw [hfC b (by cxx_omega) (by cxx_omega), hinv5 b hb (by cxx_omega)]
  have iz1' : ∀ b, dz1.block = some b → mS2.next ≤ b ∧ b < D1.next := fun b hb => by
    have := iz1 b hb; cxx_omega
  refine bigint_dtor_free hwfR hwfC hinvC hbR hdRv iR (by cxx_omega) (by cxx_omega)
    (by cxx_omega) (fun _ _ _ => by cxx_omega) _ _ (fun N1 hnN1 hinvN1 hkN1 => ?_)
  refine bigint_dtor_free hwfR hkN1.wf hinvN1 hRz2 hdz2R iz2 (by cxx_omega) (by cxx_omega)
    (by cxx_omega) (fun _ _ _ => by cxx_omega) _ _ (fun N2 hnN2 hinvN2 hkN2 => ?_)
  refine bigint_dtor_free hwfR hkN2.wf hinvN2 hRz1 hdz1R iz1' (by cxx_omega) (by cxx_omega)
    (by cxx_omega) (fun _ _ _ => by cxx_omega) _ _ (fun N3 hnN3 hinvN3 hkN3 => ?_)
  refine bigint_dtor_free hwfR hkN3.wf hinvN3 hz0R hdz0R iz0 (by cxx_omega) (by cxx_omega)
    (by cxx_omega) (fun _ _ _ => by cxx_omega) _ _ (fun N4 hnN4 hinvN4 hkN4 => ?_)
  refine vector_dtor_free hwfR hkN4.wf hinvN4 hRl2 hdl2R il2 (by cxx_omega) (by cxx_omega)
    (by cxx_omega) (fun _ _ _ => by cxx_omega) _ _ (fun N5 hnN5 hinvN5 hkN5 => ?_)
  refine vector_dtor_free hwfR hkN5.wf hinvN5 hRl1 hdl1R il1 (by cxx_omega) (by cxx_omega)
    (by cxx_omega) (fun _ _ _ => by cxx_omega)
    (fun M => (M.val mL2.next).isSome = true ∧ ((M.deallocate mL2.next).val mH1.next).isSome = true ∧
      (((M.deallocate mL2.next).deallocate mH1.next).val mL1.next).isSome = true ∧
      ((((M.deallocate mL2.next).deallocate mH1.next).deallocate mL1.next).val M3.next).isSome = true ∧
      KPost xs ys rb rp m () ((((M.deallocate mL2.next).deallocate mH1.next).deallocate mL1.next).deallocate M3.next))
    _ (fun N6 hnN6 hinvN6 hkN6 => ?_)
  have hv6 : ∀ b, b < mR.next → b ≠ rb → b < mH2.next → (b < m.next ∨ M3.next ≤ b) → N6.val b = mR.val b :=
    fun b h1 h2 h3 h4 => hinvN6 b h1 (by cxx_omega)
  have hsp : ∀ b, b ≠ mL2.next → b ≠ mH1.next → b ≠ mL1.next → b ≠ M3.next →
      ((((N6.deallocate mL2.next).deallocate mH1.next).deallocate mL1.next).deallocate M3.next).val b = N6.val b :=
    fun b h1 h2 h3 h4 => by simp [Mem.val_deallocate, h1, h2, h3, h4]
  refine ⟨by rw [hv6 _ (by cxx_omega) (by cxx_omega) (by cxx_omega) (by cxx_omega)]; exact hsH2, ?_, ?_, ?_, ?_⟩
  · simp only [Mem.val_deallocate, show mH1.next ≠ mL2.next by cxx_omega, ite_false]
    rw [hv6 _ (by cxx_omega) (by cxx_omega) (by cxx_omega) (by cxx_omega)]; exact hsL2
  · simp only [Mem.val_deallocate, show mL1.next ≠ mL2.next by cxx_omega, show mL1.next ≠ mH1.next by cxx_omega, ite_false]
    rw [hv6 _ (by cxx_omega) (by cxx_omega) (by cxx_omega) (by cxx_omega)]; exact hsH1
  · simp only [Mem.val_deallocate, show M3.next ≠ mL2.next by cxx_omega, show M3.next ≠ mH1.next by cxx_omega,
      show M3.next ≠ mL1.next by cxx_omega, ite_false]
    rw [hv6 _ (by cxx_omega) (by cxx_omega) (by cxx_omega) (by cxx_omega)]; exact hsL1
  -- The postcondition: the copy of `result` in the return slot.
  generalize hF : (((N6.deallocate mL2.next).deallocate mH1.next).deallocate mL1.next).deallocate M3.next = F at hsp
  have hFC : ∀ b, (b = rb ∨ (mR.next ≤ b ∧ b < MC.next)) → F.val b = MC.val b := fun b hb => by
    rw [hsp b (by cxx_omega) (by cxx_omega) (by cxx_omega) (by cxx_omega), hkN6.val b (by cxx_omega) (by cxx_omega),
      hkN5.val b (by cxx_omega) (by cxx_omega), hkN4.val b (by cxx_omega) (by cxx_omega), hkN3.val b (by cxx_omega) (by cxx_omega),
      hkN2.val b (by cxx_omega) (by cxx_omega), hkN1.val b (by cxx_omega) (by cxx_omega)]
  obtain ⟨dC, hdC⟩ := vectorAt_data hvC
  refine ⟨TR, vectorAt_congr hvC hdC (fun b hb => by simp [Ptr.block] at hb; subst hb; exact hFC _ (Or.inl rfl))
      (fun b hb => hFC b (Or.inr ⟨by have := hfrC dC hdC b hb; cxx_omega, vectorData_blk_lt hvC hdC hwfC b hb⟩)),
    hlenP TR hwR.1 (Nat.le_of_eq vR), vR, by rw [← hF]; cxx_kept, fun d hd b hb => ?_, fun q hq => ?_⟩
  · have := hfrC d (vd_keeps hd (hFC rb (Or.inl rfl)).symm) b hb; cxx_omega
  · have hrb : rb < m.next := Mem.blk_lt_of_read hwf hret
    rw [Mem.read_of_val_eq (hFC rb (Or.inl rfl)), hpC.loc q hq, Mem.read_of_val_eq (hinv5 rb (by cxx_omega) (by cxx_omega)),
      Mem.read_of_val_eq (KmR.val rb hrb)]

/-- `mul_unsigned_karatsuba_correct` for spans of fewer than `2^56` limbs. -/
theorem mul_unsigned_karatsuba_spec
    (a b da db : Ptr) (xs ys : List (BitVec W)) (rb : Nat) (rp : List Nat) (m : Mem) (hwf : m.wf)
    (ha : spanAt 64 m a da xs) (hb : spanAt 64 m b db ys) (hxl : xs.length < 2 ^ 56) (hyl : ys.length < 2 ^ 56)
    (old : Val) (hret : m.read (.loc rb rp) = some old) (hsa : a.block ≠ some rb) (hsb : b.block ≠ some rb)
    (hsda : 0 < xs.length → da.block ≠ some rb) (hsdb : 0 < ys.length → db.block ≠ some rb) :
    wpOk (Cpp.yabil.bigint.arithmetic.mul_unsigned_karatsuba a b (.loc rb rp)) (KPost xs ys rb rp m) m :=
  mul_unsigned_karatsuba_correct (max xs.length ys.length) (by cxx_omega) a b da db xs ys rb rp m hwf ha hb
    (Nat.le_refl _) old hret hsa hsb hsda hsdb

end KaratsubaProofs
