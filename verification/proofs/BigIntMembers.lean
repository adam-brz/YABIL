/-
Proofs about the small members of `BigInt` that the other proofs call (`is_zero`, `is_negative`;
libs/bigint/src/BigInt.cpp).
-/
import Gen.Bigint
import CxxTactic
import BigIntBasics

open Cxx CxxStd

namespace BigIntMembers

open BigIntBasics Limbs

/-- **`x.is_zero()`**: whether `x` has no limbs. -/
theorem is_zero_correct (tb : Nat) (tp : List Nat) (xs : List (BitVec W)) (m : Mem)
    (hv : vectorAt 64 m (.loc tb (tp ++ [0])) (xs.map Storable.toVal)) (Q : Bool → Mem → Prop)
    (E : Exn → Mem → Prop) (hq : Q (decide (xs = [])) m) :
    wp (Cpp.yabil.bigint.BigInt.is_zero (.loc tb tp)) Q E m := by
  cxx_vcgen [Cpp.yabil.bigint.BigInt.is_zero]
  simp only [Ptr.field_loc]
  rw [wp_vector_size hv]
  have hl := vectorAt_length_lt hv
  simp only [List.length_map] at hl ⊢
  have : (BitVec.ofNat 64 xs.length == 0#64) = decide (xs = []) := by
    by_cases h0 : xs = []
    · simp [h0]
    · have hl0 : xs.length ≠ 0 := fun e => h0 (List.eq_nil_of_length_eq_zero e)
      have hb0 : BitVec.ofNat 64 xs.length ≠ 0#64 := fun e => by
        have he := congrArg BitVec.toNat e
        rw [toNat_ofNat_lt hl] at he
        exact hl0 (by simpa using he)
      simp [h0, hb0]
  simpa [wp_pure, this] using hq

/-- **`x.is_negative()`**: whether the value is below zero. -/
theorem is_negative_correct (tb : Nat) (tp : List Nat) (xs : List (BitVec W)) (s : BitVec 8) (m : Mem)
    (h : bigIntAt m tb tp xs s) (hwf : WellFormed xs s) (Q : Bool → Mem → Prop) (E : Exn → Mem → Prop)
    (hq : Q (decide (toInt xs s < 0)) m) :
    wp (Cpp.yabil.bigint.BigInt.is_negative (.loc tb tp)) Q E m := by
  cxx_vcgen [Cpp.yabil.bigint.BigInt.is_negative]
  simp only [Ptr.field_loc, h.2, Option.some.injEq, exists_eq_left', ofVal_bv]
  have he : (s == 1#8) = decide (toInt xs s < 0) := by
    rcases hwf.2.2 with rfl | rfl
    · simp [toInt]
    · by_cases h0 : xs = []
      · exact absurd (hwf.2.1 h0) (by decide)
      · have hv : value xs ≠ 0 := fun e => h0 ((eq_nil_iff_val_eq_zero xs hwf.1).mpr e)
        simp [toInt]; cxx_omega
  simpa [wp_pure, he] using hq

/-- `toInt` is positive exactly when the number is not negative and not zero. -/
theorem toInt_pos_iff (xs : List (BitVec W)) (s : BitVec 8) (hwf : WellFormed xs s) :
    0 < toInt xs s ↔ ¬(toInt xs s < 0 ∨ xs = []) := by
  have hz : xs = [] ↔ value xs = 0 := eq_nil_iff_val_eq_zero xs hwf.1
  rcases hwf.2.2 with rfl | rfl
  · simp [toInt, hz]; cxx_omega
  · by_cases h0 : xs = []
    · exact absurd (hwf.2.1 h0) (by decide)
    · have : value xs ≠ 0 := fun e => h0 (hz.mpr e)
      simp [toInt, h0]; cxx_omega

end BigIntMembers
