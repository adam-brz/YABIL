/-
Proofs about the comparisons of `BigInt` (libs/bigint/src/BigIntRelationOperators.cpp): `==`,
`!=`, `<`, `<=`, `>`, `>=`, `abs_lower` and `abs_greater`, for 64- and 32-bit limbs.
-/
import Gen.Bigint
import CxxTactic
import BigIntMembers

open Cxx CxxStd

namespace CompareProofs

open BigIntBasics BigIntMembers Limbs

/-! ## `==` -/

theorem eq_of_val_eq_of_length_eq (a b : List (BitVec W)) (hl : a.length = b.length) (h : value a = value b) :
    a = b := by
  induction a generalizing b with
  | nil => cases b with
    | nil => rfl
    | cons _ _ => simp at hl
  | cons x xs ih =>
    cases b with
    | nil => simp at hl
    | cons y ys =>
      simp only [value] at h
      have hx := x.isLt
      have hy := y.isLt
      have hmod := congrArg (· % 2 ^ W) h
      simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at hmod
      have hxy : x = y := BitVec.toNat_inj.mp hmod
      have hrest : 2 ^ W * value xs = 2 ^ W * value ys := by cxx_omega
      have hrest' : value xs = value ys := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos W) hrest
      rw [hxy, ih ys (by simpa using hl) hrest']

/-- A normalized array is determined by its value. -/
theorem eq_of_val_eq (a b : List (BitVec W)) (ha : Normalized a) (hb : Normalized b) (h : value a = value b) :
    a = b := by
  have h1 := fun hl => value_lt_of_length_lt a b hb hl
  have h2 := fun hl => value_lt_of_length_lt b a ha hl
  exact eq_of_val_eq_of_length_eq a b (by cxx_omega) h

/-- Two canonical `BigInt`s are equal exactly when they hold the same limbs and sign. -/
theorem eq_iff_toInt (xs ys : List (BitVec W)) (sx sy : BitVec 8) (hx : WellFormed xs sx)
    (hy : WellFormed ys sy) : (xs = ys ∧ sx = sy) ↔ toInt xs sx = toInt ys sy := by
  constructor
  · rintro ⟨rfl, rfl⟩; rfl
  · intro h
    have hzx := eq_nil_iff_val_eq_zero xs hx.1
    have hzy := eq_nil_iff_val_eq_zero ys hy.1
    have hv : value xs = value ys := by
      rcases hx.2.2 with rfl | rfl <;> rcases hy.2.2 with rfl | rfl <;> simp [toInt] at h <;> cxx_omega
    have hxs : xs = ys := eq_of_val_eq xs ys hx.1 hy.1 hv
    subst hxs
    refine ⟨rfl, ?_⟩
    by_cases h0 : xs = []
    · rw [hx.2.1 h0, hy.2.1 h0]
    · have := mt hzx.2 h0
      rcases hx.2.2 with rfl | rfl <;> rcases hy.2.2 with rfl | rfl <;> simp [toInt] at h ⊢ <;> cxx_omega

/-- **`BigInt::operator==`**: for canonical `x` and `y`, `x == y` is whether they stand
for the same integer; the memory is unchanged. -/
theorem operator_eq_correct (tb : Nat) (tp : List Nat) (ob : Nat) (op : List Nat) (xs ys : List (BitVec W))
    (sx sy : BitVec 8) (m : Mem) (hx : bigIntAt m tb tp xs sx) (hy : bigIntAt m ob op ys sy)
    (hnx : WellFormed xs sx) (hny : WellFormed ys sy) :
    wpOk (Cpp.yabil.bigint.BigInt.«operator==» (.loc tb tp) (.loc ob op))
      (fun r m' => (r = true ↔ toInt xs sx = toInt ys sy) ∧ m' = m) m := by
  obtain ⟨hvx, hsx⟩ := hx
  obtain ⟨hvy, hsy⟩ := hy
  cxx_vcgen [Cpp.yabil.bigint.BigInt.«operator==»]
  simp only [Ptr.field_loc]
  have hz := eq_iff_toInt xs ys sx sy hnx hny
  -- The comparison of the signs and limbs, taken unless both are zero.
  have hcmp : ∃ v, m.read (.loc tb (tp ++ [1])) = some v ∧ ∃ a, Storable.ofVal v = some a ∧
      ∃ v, m.read (.loc ob (op ++ [1])) = some v ∧ ∃ a_1, Storable.ofVal v = some a_1 ∧
      ((a == a_1) = true → wp (vector.equal 64 (α := BitVec W) (.loc tb (tp ++ [0])) (.loc ob (op ++ [0])))
        (fun r m' => (r = true ↔ toInt xs sx = toInt ys sy) ∧ m' = m) (fun _ _ => False) m) ∧
      (¬(a == a_1) = true → (False ↔ toInt xs sx = toInt ys sy) ∧ m = m) :=
    ⟨_, hsx, sx, by simp, _, hsy, sy, by simp,
      fun hs => wp_vector_equal hvx hvy _ _ ⟨by rw [← hz]; simp at hs; simp [hs], rfl⟩,
      fun hs => ⟨by rw [← hz]; simp at hs; simp [hs], rfl⟩⟩
  refine is_zero_correct tb tp xs m hvx _ _ ⟨fun hx0 => ?_, fun _ => hcmp⟩
  refine is_zero_correct ob op ys m hvy _ _ ⟨fun _ => hcmp, fun hy0 => ⟨?_, rfl⟩⟩
  simp at hx0 hy0
  subst hx0 hy0
  rw [← hz, hnx.2.1 rfl, hny.2.1 rfl]
  simp

/-! ## `abs_lower`, `abs_greater` -/

/-- **`BigInt::abs_lower(other)`** for canonical `x` (`this`) and `y`: `x.abs_lower(y)` is whether `|x| < |y|`; the call keeps the
memory. -/
theorem abs_lower_iff (tb : Nat) (tp : List Nat) (ob : Nat) (op : List Nat) (xs ys : List (BitVec W))
    (sx sy : BitVec 8) (m : Mem) (hwf : m.wf) (hx : bigIntAt m tb tp xs sx) (hy : bigIntAt m ob op ys sy)
    (hnx : WellFormed xs sx) (hny : WellFormed ys sy) :
    wpOk (Cpp.yabil.bigint.BigInt.abs_lower (.loc tb tp) (.loc ob op))
      (fun r m' => (r = true ↔ (toInt xs sx).natAbs < (toInt ys sy).natAbs) ∧ Keeps m m') m :=
  wp_consequence (fun r m' h => ⟨by rw [h.1, natAbs_toInt, natAbs_toInt]; exact absLowerB_iff xs ys hnx.1 hny.1,
    h.2⟩) (fun _ _ h => h) (abs_lower_correct tb tp ob op xs ys m hwf hx.1 hy.1)

/-- **`impl::abs_greater(a, b)`** for spans `a` and `b`: `abs_lower(b, a)`; the call keeps the memory. -/
theorem impl_abs_greater_correct (a b da db : Ptr) (xs ys : List (BitVec W)) (m : Mem) (hwf : m.wf)
    (ha : spanAt 64 m a da xs) (hb : spanAt 64 m b db ys) :
    wpOk (Cpp.yabil.bigint.impl.abs_greater a b) (fun r m' => r = absLowerB ys xs ∧ Keeps m m') m := by
  unfold Cpp.yabil.bigint.impl.abs_greater
  exact impl_abs_lower_correct b a db da ys xs m hwf hb ha

/-- **`BigInt::abs_greater(other)`** on objects whose vectors hold `xs` and `ys`: returns `absLowerB ys xs`. The two
spans it makes are freed; the call keeps the memory. -/
theorem abs_greater_correct (tb : Nat) (tp : List Nat) (ob : Nat) (op : List Nat) (xs ys : List (BitVec W))
    (m : Mem) (hwf : m.wf) (hx : vectorAt 64 m (.loc tb (tp ++ [0])) (xs.map Storable.toVal))
    (hy : vectorAt 64 m (.loc ob (op ++ [0])) (ys.map Storable.toVal)) :
    wpOk (Cpp.yabil.bigint.BigInt.abs_greater (.loc tb tp) (.loc ob op)) (fun r m' => r = absLowerB ys xs ∧
      Keeps m m') m := by
  unfold Cpp.yabil.bigint.BigInt.abs_greater
  exact spans_call_correct _ _ (fun xs ys => absLowerB ys xs) impl_abs_greater_correct tb tp ob op xs ys m hwf
    hx hy

/-- **`BigInt::abs_greater(other)`** for canonical `x` (`this`) and `y`: `x.abs_greater(y)` is whether `|y| < |x|`; the call keeps the
memory. -/
theorem abs_greater_iff (tb : Nat) (tp : List Nat) (ob : Nat) (op : List Nat) (xs ys : List (BitVec W))
    (sx sy : BitVec 8) (m : Mem) (hwf : m.wf) (hx : bigIntAt m tb tp xs sx) (hy : bigIntAt m ob op ys sy)
    (hnx : WellFormed xs sx) (hny : WellFormed ys sy) :
    wpOk (Cpp.yabil.bigint.BigInt.abs_greater (.loc tb tp) (.loc ob op))
      (fun r m' => (r = true ↔ (toInt ys sy).natAbs < (toInt xs sx).natAbs) ∧ Keeps m m') m :=
  wp_consequence (fun r m' h => ⟨by rw [h.1, natAbs_toInt, natAbs_toInt]; exact absLowerB_iff ys xs hny.1 hnx.1,
    h.2⟩) (fun _ _ h => h) (abs_greater_correct tb tp ob op xs ys m hwf hx.1 hy.1)

/-! ## `<`, `<=`, `>`, `>=`, `!=` -/

/-- **`BigInt::operator<`**: for canonical `x` and `y`, `x < y` is whether `x` stands for
the smaller integer; the memory keeps its blocks (the spans `abs_lower` makes are freed). -/
theorem operator_lt_correct (tb : Nat) (tp : List Nat) (ob : Nat) (op : List Nat) (xs ys : List (BitVec W))
    (sx sy : BitVec 8) (m : Mem) (hwf : m.wf) (hx : bigIntAt m tb tp xs sx) (hy : bigIntAt m ob op ys sy)
    (hnx : WellFormed xs sx) (hny : WellFormed ys sy) :
    wpOk (Cpp.yabil.bigint.BigInt.«operator<» (.loc tb tp) (.loc ob op))
      (fun r m' => (r = true ↔ toInt xs sx < toInt ys sy) ∧ Keeps m m') m := by
  obtain ⟨hvx, hsx⟩ := hx
  obtain ⟨hvy, hsy⟩ := hy
  cxx_vcgen [Cpp.yabil.bigint.BigInt.«operator<»]
  simp only [Ptr.field_loc, hsx, hsy, Option.some.injEq, exists_eq_left', ofVal_bv]
  have hkm : Keeps m m := Keeps.refl hwf
  have hzx := eq_nil_iff_val_eq_zero xs hnx.1
  have hzy := eq_nil_iff_val_eq_zero ys hny.1
  have hgt := abs_greater_correct tb tp ob op xs ys m hwf hvx hvy
  have hlt := abs_lower_correct tb tp ob op xs ys m hwf hvx hvy
  have hgi := absLowerB_iff ys xs hny.1 hnx.1
  have hli := absLowerB_iff xs ys hnx.1 hny.1
  rcases hnx with ⟨_, hx0, rfl | rfl⟩ <;> rcases hny with ⟨_, hy0, rfl | rfl⟩ <;> simp [hkm]
  · exact wp_consequence (fun r m' h => ⟨by rw [h.1, hli]; simp [toInt], h.2⟩) (fun _ _ h => h) hlt
  · first | exact hkm | (simp [toInt]; cxx_omega) | (simp [toInt]; done) | (refine ⟨?_, hkm⟩; simp [toInt]; try cxx_omega)
  · have : xs ≠ [] := fun h => absurd (hx0 h) (by decide)
    have := mt hzx.2 this
    first | exact hkm | (simp [toInt]; cxx_omega) | (simp [toInt]; done) | (refine ⟨?_, hkm⟩; simp [toInt]; try cxx_omega)
  · exact wp_consequence (fun r m' h => ⟨by rw [h.1, hgi]; simp [toInt], h.2⟩) (fun _ _ h => h) hgt

/-- **`BigInt::operator>`**: for canonical `x` and `y`, `x > y` is whether `x` stands for
the larger integer; the memory keeps its blocks. -/
theorem operator_gt_correct (tb : Nat) (tp : List Nat) (ob : Nat) (op : List Nat) (xs ys : List (BitVec W))
    (sx sy : BitVec 8) (m : Mem) (hwf : m.wf) (hx : bigIntAt m tb tp xs sx) (hy : bigIntAt m ob op ys sy)
    (hnx : WellFormed xs sx) (hny : WellFormed ys sy) :
    wpOk (Cpp.yabil.bigint.BigInt.«operator>» (.loc tb tp) (.loc ob op))
      (fun r m' => (r = true ↔ toInt xs sx > toInt ys sy) ∧ Keeps m m') m := by
  obtain ⟨hvx, hsx⟩ := hx
  obtain ⟨hvy, hsy⟩ := hy
  cxx_vcgen [Cpp.yabil.bigint.BigInt.«operator>»]
  simp only [Ptr.field_loc, hsx, hsy, Option.some.injEq, exists_eq_left', ofVal_bv]
  have hkm : Keeps m m := Keeps.refl hwf
  have hzx := eq_nil_iff_val_eq_zero xs hnx.1
  have hzy := eq_nil_iff_val_eq_zero ys hny.1
  have hgt := abs_greater_correct tb tp ob op xs ys m hwf hvx hvy
  have hlt := abs_lower_correct tb tp ob op xs ys m hwf hvx hvy
  have hgi := absLowerB_iff ys xs hny.1 hnx.1
  have hli := absLowerB_iff xs ys hnx.1 hny.1
  rcases hnx with ⟨_, hx0, rfl | rfl⟩ <;> rcases hny with ⟨_, hy0, rfl | rfl⟩ <;> simp [hkm]
  · exact wp_consequence (fun r m' h => ⟨by rw [h.1, hgi]; simp [toInt], h.2⟩) (fun _ _ h => h) hgt
  · -- `x ≥ 0 > y`: true unless both are zero, and `y` (negative) is not zero.
    have hy : ys ≠ [] := fun h => absurd (hy0 h) (by decide)
    have := mt hzy.2 hy
    have e1 : toInt ys 1#8 = -(value ys : Int) := by simp [toInt]
    have e2 : toInt xs 0#8 = (value xs : Int) := by simp [toInt]
    refine is_zero_correct tb tp xs m hvx _ _ ⟨fun _ => ?_, fun _ => ?_⟩
    · refine is_zero_correct ob op ys m hvy _ _ ⟨by rw [e1, e2]; simp [hy]; cxx_omega, hkm⟩
    · exact ⟨by rw [e1, e2]; cxx_omega, hkm⟩
  · first | exact hkm | (simp [toInt]; cxx_omega) | (simp [toInt]; done) | (refine ⟨?_, hkm⟩; simp [toInt]; try cxx_omega)
  · exact wp_consequence (fun r m' h => ⟨by rw [h.1, hli]; simp [toInt], h.2⟩) (fun _ _ h => h) hlt

/-- `x op y || x == y`, the body of `<=` and `>=`, from the specification of `op`. -/
theorem or_eq_correct (f : Ptr → Ptr → CxxM Bool) (R : Int → Int → Prop) (tb : Nat) (tp : List Nat) (ob : Nat)
    (op : List Nat) (xs ys : List (BitVec W)) (sx sy : BitVec 8) (m : Mem) (hwf : m.wf)
    (hx : bigIntAt m tb tp xs sx) (hy : bigIntAt m ob op ys sy) (hnx : WellFormed xs sx) (hny : WellFormed ys sy)
    (hf : wpOk (f (.loc tb tp) (.loc ob op)) (fun r m' => (r = true ↔ R (toInt xs sx) (toInt ys sy)) ∧ Keeps m m') m) :
    wpOk (do
      let t1 ← f (.loc tb tp) (.loc ob op)
      let mut t3 : Bool := true
      if !t1 then
        let t2 ← Cpp.yabil.bigint.BigInt.«operator==» (.loc tb tp) (.loc ob op)
        t3 := t2
      return t3)
      (fun r m' => (r = true ↔ R (toInt xs sx) (toInt ys sy) ∨ toInt xs sx = toInt ys sy) ∧ Keeps m m') m := by
  cxx_vcgen
  refine wp_consequence (fun r m1 h => ?_) (fun _ _ h => h) hf
  obtain ⟨hr, hk1⟩ := h
  refine ⟨fun hr0 => ?_, fun hr1 => ?_⟩
  · refine wp_consequence (fun r2 m2 h2 => ?_) (fun _ _ h => h)
      (operator_eq_correct tb tp ob op xs ys sx sy m1 (bigIntAt_keeps hx hwf hk1)
        (bigIntAt_keeps hy hwf hk1) hnx hny)
    obtain ⟨he, rfl⟩ := h2
    refine ⟨?_, hk1⟩
    have hR : ¬ R (toInt xs sx) (toInt ys sy) := by cases r <;> simp_all
    rw [he]; exact ⟨Or.inr, fun h => h.resolve_left hR⟩
  · simp at hr1
    exact ⟨by simp [hr.1 hr1], hk1⟩

/-- **`BigInt::operator<=`**: for canonical `x` and `y`, `x <= y` is whether `x ≤ y` for the integers
they stand for; the call keeps the memory. -/
theorem operator_le_correct (tb : Nat) (tp : List Nat) (ob : Nat) (op : List Nat) (xs ys : List (BitVec W))
    (sx sy : BitVec 8) (m : Mem) (hwf : m.wf) (hx : bigIntAt m tb tp xs sx) (hy : bigIntAt m ob op ys sy)
    (hnx : WellFormed xs sx) (hny : WellFormed ys sy) :
    wpOk (Cpp.yabil.bigint.BigInt.«operator<=» (.loc tb tp) (.loc ob op))
      (fun r m' => (r = true ↔ toInt xs sx ≤ toInt ys sy) ∧ Keeps m m') m := by
  unfold Cpp.yabil.bigint.BigInt.«operator<=»
  refine wp_consequence (fun r m' h => ⟨by rw [h.1]; cxx_omega, h.2⟩) (fun _ _ h => h)
    (or_eq_correct _ (· < ·) tb tp ob op xs ys sx sy m hwf hx hy hnx hny
      (operator_lt_correct tb tp ob op xs ys sx sy m hwf hx hy hnx hny))

/-- **`BigInt::operator>=`**: for canonical `x` and `y`, `x >= y` is whether `x ≥ y` for the integers
they stand for; the call keeps the memory. -/
theorem operator_ge_correct (tb : Nat) (tp : List Nat) (ob : Nat) (op : List Nat) (xs ys : List (BitVec W))
    (sx sy : BitVec 8) (m : Mem) (hwf : m.wf) (hx : bigIntAt m tb tp xs sx) (hy : bigIntAt m ob op ys sy)
    (hnx : WellFormed xs sx) (hny : WellFormed ys sy) :
    wpOk (Cpp.yabil.bigint.BigInt.«operator>=» (.loc tb tp) (.loc ob op))
      (fun r m' => (r = true ↔ toInt xs sx ≥ toInt ys sy) ∧ Keeps m m') m := by
  unfold Cpp.yabil.bigint.BigInt.«operator>=»
  refine wp_consequence (fun r m' h => ⟨by rw [h.1]; cxx_omega, h.2⟩) (fun _ _ h => h)
    (or_eq_correct _ (· > ·) tb tp ob op xs ys sx sy m hwf hx hy hnx hny
      (operator_gt_correct tb tp ob op xs ys sx sy m hwf hx hy hnx hny))

/-- **`BigInt::operator!=`**: for canonical `x` and `y`, `x != y` is whether `x ≠ y` for the integers
they stand for; the memory is unchanged. -/
theorem operator_ne_correct (tb : Nat) (tp : List Nat) (ob : Nat) (op : List Nat) (xs ys : List (BitVec W))
    (sx sy : BitVec 8) (m : Mem) (hx : bigIntAt m tb tp xs sx) (hy : bigIntAt m ob op ys sy)
    (hnx : WellFormed xs sx) (hny : WellFormed ys sy) :
    wpOk (Cpp.yabil.bigint.BigInt.«operator!=» (.loc tb tp) (.loc ob op))
      (fun r m' => (r = true ↔ toInt xs sx ≠ toInt ys sy) ∧ m' = m) m := by
  cxx_vcgen [Cpp.yabil.bigint.BigInt.«operator!=»]
  refine wp_consequence (fun r m' h => ?_) (fun _ _ h => h)
    (operator_eq_correct tb tp ob op xs ys sx sy m hx hy hnx hny)
  obtain ⟨he, rfl⟩ := h
  refine ⟨?_, rfl⟩
  cases r <;> simp_all

end CompareProofs
