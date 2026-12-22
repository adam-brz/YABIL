/-
Proofs about `BigInt::divide` (libs/bigint/src/BigIntArithmeticOperators.cpp:130-161) and its helpers
(`is<int64_t>`, `fits_int64_division`, `is_normalized_for_division`), for 64- and 32-bit limbs.
-/
import Gen.Bigint
import CxxTactic
import ConversionProofs
import DivUnbalancedProofs

open Cxx CxxStd
namespace DivideProofs
open BigIntBasics BigIntMembers ConversionProofs CtorProofs DivBasecaseProofs DivRecursiveProofs DivUnbalancedProofs
  Limbs OperatorPlusProofs ShiftProofs

/-- **`x.byte_size()`**: the number of limbs times `sizeof(bigint_base_t)`. -/
theorem byte_size_correct (tb : Nat) (tp : List Nat) (xs : List (BitVec W)) (m : Mem)
    (h : vectorAt 64 m (.loc tb (tp ++ [0])) (xs.map Storable.toVal)) (Q : BitVec 64 → Mem → Prop)
    (E : Exn → Mem → Prop) (hq : Q (BitVec.ofNat 64 (xs.length * (W / 8))) m) :
    wp (Cpp.yabil.bigint.BigInt.byte_size (.loc tb tp)) Q E m := by
  unfold Cpp.yabil.bigint.BigInt.byte_size
  change wp (do
    let __t1 ← CxxStd.vector.size 64 (Ptr.field (.loc tb tp) 0)
    return (__t1 * BitVec.ofNat 64 (W / 8))) Q E m
  simp only [wp_bind, Ptr.field_loc]
  rw [wp_vector_size h, wp_pure]
  have e : BitVec.ofNat 64 (List.map Storable.toVal xs).length * BitVec.ofNat 64 (W / 8) =
      BitVec.ofNat 64 (xs.length * (W / 8)) := by
    apply BitVec.eq_of_toNat_eq
    simp only [List.length_map, BitVec.toNat_mul, BitVec.toNat_ofNat]
    rw [← Nat.mul_mod]
  rw [e]; exact hq

/-- The bit length of a normalized non-empty number: `W |xs| - countl_zero(top limb)` is `⌊log₂ value⌋ + 1`. -/
theorem bits_eq_log2 (xs : List (BitVec W)) (hn : Normalized xs) (hne : xs ≠ []) (hlen : W * xs.length < 2 ^ 64) :
    (BitVec.ofNat 64 (xs.length * (W / 8)) * 8#64 -
      BitVec.signExtend 64 (bit.countl_zero (xs.getLast hne))).toNat = (value xs).log2 + 1 := by
  have hx : xs.getLast hne ≠ 0 := by
    intro e; apply hn; rw [List.getLast?_eq_some_getLast hne, e]
  have hc := bit.countl_zero_eq (xs.getLast hne) hx (by simp [W, CppType.yabil.bigint.bigint_base_t.width])
  have hL : (xs.getLast hne).toNat.log2 < W :=
    (Nat.log2_lt (fun h => hx (BitVec.eq_of_toNat_eq (by simpa using h)))).mpr (xs.getLast hne).isLt
  have hW : W ≤ 64 := by simp [W, CppType.yabil.bigint.bigint_base_t.width]
  have hW8 : W / 8 * 8 = W := by simp [W, CppType.yabil.bigint.bigint_base_t.width]
  have hcz : (bit.countl_zero (xs.getLast hne)).toNat < 2 ^ 31 := by rw [hc]; cxx_omega
  have hse : (BitVec.signExtend 64 (bit.countl_zero (xs.getLast hne))).toNat =
      W - 1 - (xs.getLast hne).toNat.log2 := by
    rw [BitVec.signExtend_eq_setWidth_of_msb_false (BitVec.msb_eq_false_iff_two_mul_lt.mpr (by cxx_omega)),
      BitVec.toNat_setWidth, hc]
    exact Nat.mod_eq_of_lt (by cxx_omega)
  have hpos : 0 < xs.length := List.length_pos_iff.mpr hne
  have hprod : xs.length * (W / 8) * 8 = W * xs.length := by rw [Nat.mul_assoc, hW8, Nat.mul_comm]
  have hb : (BitVec.ofNat 64 (xs.length * (W / 8)) * 8#64).toNat = W * xs.length := by
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, show (8#64).toNat = 8 from rfl, Nat.mod_mul_mod, hprod]
    exact Nat.mod_eq_of_lt hlen
  rw [BitVec.toNat_sub, hb, hse, log2_val xs hn hne]
  have hWl : W ≤ W * xs.length := Nat.le_mul_of_pos_right _ hpos
  have hm : W * xs.length = W * (xs.length - 1) + W := by
    rw [← Nat.mul_succ]; congr 1; cxx_omega
  cxx_omega

/-! ### `int64_t` arithmetic -/

/-- `x` is an `int64_t` value. -/
abbrev InI64 (x : Int) : Prop := -2 ^ 63 ≤ x ∧ x < 2 ^ 63

theorem toInt_ofInt_i64 (x : Int) (h : InI64 x) : (BitVec.ofInt 64 x).toInt = x := by
  rw [BitVec.toInt_ofInt]
  exact Int.bmod_eq_of_le (by cxx_omega) (by cxx_omega)

theorem ofInt_beq_i64 (x : Int) (h : InI64 x) (c : BitVec 64) :
    (BitVec.ofInt 64 x == c) = decide (x = c.toInt) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toInt_inj, toInt_ofInt_i64 x h]

theorem sdiv_i64 (x y : Int) (hx : InI64 x) (hy : InI64 y) :
    (BitVec.ofInt 64 x).sdiv (BitVec.ofInt 64 y) = BitVec.ofInt 64 (x.tdiv y) := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_sdiv, toInt_ofInt_i64 x hx, toInt_ofInt_i64 y hy, BitVec.toInt_ofInt]

theorem tmod_i64 (x y : Int) (hx : InI64 x) : InI64 (x.tmod y) := by
  have h1 := Int.natAbs_tmod x y
  have h2 : x.natAbs % y.natAbs ≤ x.natAbs := Nat.mod_le _ _
  have hs : (0 ≤ x → 0 ≤ x.tmod y) ∧ (x < 0 → x.tmod y ≤ 0) := by
    refine ⟨fun h => Int.tmod_nonneg _ h, fun h => ?_⟩
    have := Int.tmod_nonneg y (show 0 ≤ -x by cxx_omega)
    rw [Int.neg_tmod] at this; cxx_omega
  constructor <;> cxx_omega

theorem srem_i64 (x y : Int) (hx : InI64 x) (hy : InI64 y) :
    (BitVec.ofInt 64 x).srem (BitVec.ofInt 64 y) = BitVec.ofInt 64 (x.tmod y) := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_srem, toInt_ofInt_i64 x hx, toInt_ofInt_i64 y hy, BitVec.toInt_ofInt]
  have h1 := Int.natAbs_tmod x y
  have h2 : x.natAbs % y.natAbs ≤ x.natAbs := Nat.mod_le _ _
  have hs : (0 ≤ x → 0 ≤ x.tmod y) ∧ (x < 0 → x.tmod y ≤ 0) := by
    refine ⟨fun h => Int.tmod_nonneg _ h, fun h => ?_⟩
    have := Int.tmod_nonneg y (show 0 ≤ -x by cxx_omega)
    rw [Int.neg_tmod] at this; cxx_omega
  exact (Int.bmod_eq_of_le (by cxx_omega) (by cxx_omega)).symm

theorem tdiv_i64 (x y : Int) (hx : InI64 x) (hov : ¬(x = -2 ^ 63 ∧ y = -1)) : InI64 (x.tdiv y) := by
  have h1 := Int.natAbs_tdiv x y
  by_cases hy1 : y = 1
  · subst hy1; rw [Int.tdiv_one]; exact hx
  by_cases hym : y = -1
  · subst hym; rw [Int.tdiv_neg, Int.tdiv_one]; constructor <;> cxx_omega
  by_cases hy0 : y = 0
  · subst hy0; simp; decide
  have h2 : 2 ≤ y.natAbs := by cxx_omega
  have h3 : x.natAbs / y.natAbs ≤ x.natAbs / 2 := Nat.div_le_div_left h2 (by decide)
  have h4 : x.natAbs ≤ 2 ^ 63 := by cxx_omega
  have h5 : (x.tdiv y).natAbs ≤ 2 ^ 62 := by rw [h1]; exact Nat.le_trans h3 (by cxx_omega)
  constructor <;> cxx_omega

theorem ofInt_ne_zero_i64 (y : Int) (hy : InI64 y) (h : y ≠ 0) : BitVec.ofInt 64 y ≠ 0 := fun e => by
  have := congrArg BitVec.toInt e
  rw [toInt_ofInt_i64 y hy] at this; exact h (by simpa using this)

theorem not_ovf_i64 (x y : Int) (hx : InI64 x) (hy : InI64 y) (hov : ¬(x = -2 ^ 63 ∧ y = -1)) :
    ¬(BitVec.ofInt 64 x = BitVec.intMin 64 ∧ BitVec.ofInt 64 y = BitVec.allOnes 64) := fun ⟨h1, h2⟩ => by
  apply hov
  have e1 := congrArg BitVec.toInt h1
  have e2 := congrArg BitVec.toInt h2
  rw [toInt_ofInt_i64 x hx] at e1; rw [toInt_ofInt_i64 y hy] at e2
  exact ⟨e1.trans (by decide), e2.trans (by decide)⟩

/-! ### Signs of the truncated division -/

theorem tdiv_signed (sx sy : BitVec 8) (a b : Nat) :
    (signed sx a).tdiv (signed sy b) = signed (if (sx = 1) = (sy = 1) then 0 else 1) (a / b) := by
  unfold signed
  by_cases hx : sx = 1 <;> by_cases hy : sy = 1 <;> simp only [hx, hy, ite_true, ite_false] <;>
    simp [Int.neg_tdiv, Int.tdiv_neg, ]

theorem tmod_signed (sx sy : BitVec 8) (a b : Nat) :
    (signed sx a).tmod (signed sy b) = signed sx (a % b) := by
  unfold signed
  by_cases hx : sx = 1 <;> by_cases hy : sy = 1 <;> simp only [hx, hy, ite_true, ite_false] <;>
    simp [Int.neg_tmod, Int.tmod_neg] <;> rfl

theorem tmod_scale (x y : Int) (k : Nat) : (x * 2 ^ k).tmod (y * 2 ^ k) = x.tmod y * 2 ^ k := by
  rw [Int.mul_comm x, Int.mul_comm y, Int.mul_tmod_mul_of_pos _ _ (Int.pow_pos (by decide)), Int.mul_comm]

theorem tdiv_scale (x y : Int) (k : Nat) : (x * 2 ^ k).tdiv (y * 2 ^ k) = x.tdiv y :=
  Int.mul_tdiv_mul_of_pos_left _ _ (Int.pow_pos (by decide))

/-- Shifting back a magnitude that is a multiple of `2^k`, keeping the sign. -/
theorem signed_div_pow (n : Nat) (s : BitVec 8) (hs : s = 0 ∨ s = 1) (t : Int) (k : Nat)
    (h : signed s n = t * 2 ^ k) : signed s (n / 2 ^ k) = t := by
  have hP : (0 : Int) < 2 ^ k := Int.pow_pos (by decide)
  have hc : ((n / 2 ^ k : Nat) : Int) = (n : Int) / 2 ^ k := by simp [Int.natCast_ediv]
  rcases hs with rfl | rfl
  · simp only [signed, show ¬ ((0 : BitVec 8) = 1) by decide, ite_false] at h ⊢
    rw [hc, h, Int.mul_ediv_cancel _ (by cxx_omega)]
  · simp only [signed, ite_true] at h ⊢
    have h' : (n : Int) = (-t) * 2 ^ k := by rw [Int.neg_mul]; cxx_omega
    rw [hc, h', Int.mul_ediv_cancel _ (by cxx_omega)]; cxx_omega

theorem log2_mul_pow (v k : Nat) (hv : v ≠ 0) : (v * 2 ^ k).log2 = v.log2 + k := by
  have hp := Nat.two_pow_pos k
  rw [Nat.log2_eq_iff (Nat.mul_ne_zero hv (by cxx_omega))]
  constructor
  · rw [Nat.pow_add]; exact Nat.mul_le_mul_right _ (Nat.log2_self_le hv)
  · rw [show v.log2 + k + 1 = (v.log2 + 1) + k by cxx_omega, Nat.pow_add]
    exact Nat.mul_lt_mul_of_pos_right Nat.lt_log2_self hp

/-- A normalized number whose `⌊log₂⌋` is `W n - 1` has `n` limbs and the top bit of its top limb set. -/
theorem top_of_log2 (zs : List (BitVec W)) (hn : Normalized zs) (hne : zs ≠ []) (n : Nat)
    (h : (value zs).log2 = W * n - 1) (hn0 : 0 < n) : zs.length = n ∧ 2 ^ (W - 1) ≤ (zs.getLast hne).toNat := by
  have hx : zs.getLast hne ≠ 0 := by
    intro e; apply hn; rw [List.getLast?_eq_some_getLast hne, e]
  have hv : (zs.getLast hne).toNat ≠ 0 := fun e => hx (BitVec.eq_of_toNat_eq (by simpa using e))
  have hL : (zs.getLast hne).toNat.log2 < W := (Nat.log2_lt hv).mpr (zs.getLast hne).isLt
  have hpos : 0 < zs.length := List.length_pos_iff.mpr hne
  rw [log2_val zs hn hne] at h
  have hW := W_pos
  have hWn : W * n = W * (n - 1) + W := by rw [← Nat.mul_succ]; congr 1; cxx_omega
  have hWl : W * zs.length = W * (zs.length - 1) + W := by rw [← Nat.mul_succ]; congr 1; cxx_omega
  have hlen : zs.length - 1 = n - 1 := by
    rcases Nat.lt_trichotomy (zs.length - 1) (n - 1) with hlt | heq | hgt
    · have := Nat.mul_le_mul_left W (show zs.length - 1 + 1 ≤ n - 1 by cxx_omega)
      rw [Nat.mul_succ] at this; cxx_omega
    · exact heq
    · have := Nat.mul_le_mul_left W (show n - 1 + 1 ≤ zs.length - 1 by cxx_omega)
      rw [Nat.mul_succ] at this; cxx_omega
  rw [hlen] at h
  refine ⟨by cxx_omega, (Nat.le_log2 hv).mp (by cxx_omega)⟩

/-! ### `is<int64_t>()`, `fits_int64_division`, `is_normalized_for_division` -/

/-- The magnitude of a normalized non-empty number is below `2^63` iff its bit length is below 64. -/
theorem value_lt_pow63_iff (xs : List (BitVec W)) (hn : Normalized xs) (hne : xs ≠ []) :
    value xs < 2 ^ 63 ↔ (value xs).log2 + 1 < 64 := by
  have hv : value xs ≠ 0 := fun e => hne ((eq_nil_iff_val_eq_zero xs hn).mpr e)
  rw [← Nat.log2_lt hv]; cxx_omega

/-- **`x.is<T>()`** for a 64-bit signed `T` (`long` and `long long`, one of which is `int64_t`): whether the value of
the canonical `x` is an `int64_t`. `is_power_of_2` allocates (and
frees) two iterator cells. -/
theorem is_int64_correct {f : Ptr → CxxM Bool} (tb : Nat) (tp : List Nat) (xs : List (BitVec W)) (s : BitVec 8) (m : Mem)
    (h : bigIntAt m tb tp xs s) (hwf : WellFormed xs s) (hmwf : m.wf) (hlen : W * xs.length < 2 ^ 64)
    (Q : Bool → Mem → Prop) (E : Exn → Mem → Prop)
    (hq : ∀ m' r, m'.wf → (∀ b, b < m.next → m'.val b = m.val b) → m.next ≤ m'.next →
      (r = true ↔ InI64 (toInt xs s)) → Q r m')
    (hf : IsI64 f := by first | with_reducible exact .inl rfl | with_reducible exact .inr rfl) :
    wp (f (.loc tb tp)) Q E m := by
  rcases hf with rfl | rfl
  all_goals
    cxx_unfold
    rw [wp_bind]
    refine is_zero_correct tb tp xs m h.1 _ _ ?_
    by_cases h0 : xs = []
    · simp only [h0, decide_true, ite_true, wp_pure]
      exact hq m true hmwf (fun _ _ => rfl) (Nat.le_refl _) (by subst h0; simp [toInt, value, InI64])
    simp only [h0, decide_false, Bool.false_eq_true, ite_false]
    -- The rest of the body is a part that the instances for `long` and `long long` share.
    try cxx_unfold
    have hn : 0 < xs.length := List.length_pos_iff.mpr h0
    rw [wp_bind]
    refine byte_size_correct tb tp xs m h.1 _ _ ?_
    simp only [wp_bind, Ptr.field_loc]
    refine wp_vector_back h.1 (by simpa using hn) _ _ (fun d hd => ?_)
    rw [wp_load]
    have hA := vectorAt_arrayAt h.1 hd (by simpa using hn)
    have hi : xs.length - 1 < xs.length := by cxx_omega
    refine ⟨_, by simpa using read_offset_arrayAt hA _ hi, _, Storable.ofVal_toVal _, ?_⟩
    have hlast : xs[xs.length - 1] = xs.getLast h0 := (List.getLast_eq_getElem h0).symm
    simp only [hlast]
    have hb := bits_eq_log2 xs hwf.1 h0 hlen
    generalize BitVec.ofNat 64 (xs.length * (W / 8)) * 8#64 - BitVec.signExtend 64 (bit.countl_zero (xs.getLast h0)) =
      vb at hb ⊢
    have hv0 : value xs ≠ 0 := fun e => h0 ((eq_nil_iff_val_eq_zero xs hwf.1).mpr e)
    have hlo := Nat.log2_self_le hv0
    have hhi := Nat.lt_log2_self (n := value xs)
    have htoInt := toInt_ofSign xs s hwf.2.2
    by_cases hs : (value xs).log2 + 1 < 64
    · have hu : vb.ult 64#64 = true := by simp [BitVec.ult, hb]; cxx_omega
      simp only [hu, Bool.not_true, Bool.false_eq_true, ite_false, wp_pure]
      have hlt : value xs < 2 ^ 63 := (value_lt_pow63_iff xs hwf.1 h0).mpr hs
      refine hq m true hmwf (fun _ _ => rfl) (Nat.le_refl _) ⟨fun _ => ?_, fun _ => rfl⟩
      unfold InI64; rw [htoInt]; split <;> cxx_omega
    have hu : vb.ult 64#64 = false := by simp [BitVec.ult, hb]; cxx_omega
    have hge : 2 ^ 63 ≤ value xs := Nat.le_of_not_lt (fun h => hs ((value_lt_pow63_iff xs hwf.1 h0).mp h))
    simp only [hu, Bool.not_false, ite_true, wp_bind]
    refine is_negative_correct tb tp xs s m h hwf _ _ ?_
    have he : (vb == 64#64) = decide ((value xs).log2 = 63) := by
      rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj, hb]; simp
    rw [he]
    have hpow : (value xs).log2 = 63 → (value xs = 2 ^ 63 ↔ ∃ k, value xs = 2 ^ k) := fun hl =>
      ⟨fun e => ⟨63, e⟩, fun ⟨k, hk⟩ => by rw [hk, Nat.log2_two_pow] at hl; rw [hk, hl]⟩
    have hbig : (value xs).log2 ≠ 63 → 2 ^ 64 ≤ value xs := fun hl => by
      have : 64 ≤ (value xs).log2 := by cxx_omega
      exact Nat.le_trans (Nat.pow_le_pow_right (by decide) this) hlo
    rcases hwf.2.2 with rfl | rfl
    · have hn0 : ¬ toInt xs 0 < 0 := by simp [toInt]
      simp only [hn0, decide_false, Bool.false_and, Bool.false_eq_true, ite_false, wp_pure]
      refine hq m false hmwf (fun _ _ => rfl) (Nat.le_refl _) ⟨fun h => absurd h (by simp), fun hi => ?_⟩
      unfold InI64 at hi; simp [toInt] at hi; cxx_omega
    · have hn1 : toInt xs 1 < 0 := by simp [toInt]; cxx_omega
      simp only [hn1, decide_true, Bool.true_and]
      by_cases hl : (value xs).log2 = 63
      · simp only [hl, decide_true, ite_true, wp_bind]
        refine is_power_of_2_correct tb tp xs 1 m h hmwf _ _ (fun m' r hwf' hfr hnx hr => ?_)
        rw [wp_pure]
        refine hq m' r hwf' hfr hnx (hr.trans ((hpow hl).symm.trans ?_))
        unfold InI64; simp [toInt]; cxx_omega
      · simp only [hl, decide_false, Bool.false_eq_true, ite_false, wp_pure]
        refine hq m false hmwf (fun _ _ => rfl) (Nat.le_refl _) ⟨fun h => absurd h (by simp), fun hi => ?_⟩
        have := hbig hl
        unfold InI64 at hi; simp [toInt] at hi; cxx_omega

/-- The lambda `does_overflow_division` of `fits_int64_division` (a struct at `lb` holding pointers to the dividend
and the divisor): `dividend == INT64_MIN && divisor == -1`, for `int64_t` values. -/
theorem overflow_lambda_correct (lb : Nat) (tb : Nat) (tp : List Nat) (ob : Nat) (op : List Nat)
    (xs ys : List (BitVec W)) (sx sy : BitVec 8) (m : Mem) (hx : bigIntAt m tb tp xs sx) (hy : bigIntAt m ob op ys sy)
    (hwx : WellFormed xs sx) (hwy : WellFormed ys sy) (hix : InI64 (toInt xs sx)) (hiy : InI64 (toInt ys sy))
    (hl0 : m.read (.loc lb [0]) = some (.ptr (.loc tb tp))) (hl1 : m.read (.loc lb [1]) = some (.ptr (.loc ob op)))
    (Q : Bool → Mem → Prop) (E : Exn → Mem → Prop)
    (hq : Q (decide (toInt xs sx = -2 ^ 63 ∧ toInt ys sy = -1)) m) :
    wp (Cpp.yabil.bigint.anonymous.fits_int64_division.lambda_1.«operator()» (.loc lb [])) Q E m := by
  unfold Cpp.yabil.bigint.anonymous.fits_int64_division.lambda_1.«operator()»
  simp only [wp_bind, Ptr.field_loc, List.nil_append, wp_load]
  refine ⟨_, hl0, _, Storable.ofVal_toVal _, ?_⟩
  refine to_int64_correct tb tp xs sx m hx hwx _ _ ?_
  rw [ofInt_beq_i64 _ hix, show (9223372036854775808#64).toInt = -2 ^ 63 by decide]
  by_cases h1 : toInt xs sx = -2 ^ 63
  · simp only [h1, decide_true, ite_true, wp_bind, wp_load]
    refine ⟨_, hl1, _, Storable.ofVal_toVal _, ?_⟩
    refine to_int64_correct ob op ys sy m hy hwy _ _ ?_
    rw [ofInt_beq_i64 _ hiy, show (18446744073709551615#64).toInt = -1 by decide]
    simp only [wp_pure]
    simpa [h1] using hq
  · simp only [h1, decide_false, Bool.false_eq_true, ite_false, wp_pure]
    rwa [decide_eq_false (fun h => h1 h.1)] at hq

/-- **`fits_int64_division(dividend, divisor)`**: whether both values are `int64_t` values and the quotient is one
(`INT64_MIN / -1` is not). The lambda `does_overflow_division` lives in a fresh block, freed at the end. -/
theorem fits_correct (tb : Nat) (tp : List Nat) (ob : Nat) (op : List Nat) (xs ys : List (BitVec W))
    (sx sy : BitVec 8) (m : Mem) (hmwf : m.wf) (hx : bigIntAt m tb tp xs sx) (hy : bigIntAt m ob op ys sy)
    (hwx : WellFormed xs sx) (hwy : WellFormed ys sy) (hlx : W * xs.length < 2 ^ 64) (hly : W * ys.length < 2 ^ 64)
    (Q : Bool → Mem → Prop) (E : Exn → Mem → Prop)
    (hq : ∀ m' r, m'.wf → (∀ b, b < m.next → m'.val b = m.val b) → m.next ≤ m'.next →
      (r = true ↔ InI64 (toInt xs sx) ∧ InI64 (toInt ys sy) ∧ ¬(toInt xs sx = -2 ^ 63 ∧ toInt ys sy = -1)) →
      Q r m') :
    wp (Cpp.yabil.bigint.anonymous.fits_int64_division (.loc tb tp) (.loc ob op)) Q E m := by
  cxx_vcgen [Cpp.yabil.bigint.anonymous.fits_int64_division]
  simp only [Ptr.field_loc, List.nil_append]
  have htb : tb < m.next := Mem.blk_lt_of_read hmwf hx.2
  have hob : ob < m.next := Mem.blk_lt_of_read hmwf hy.2
  generalize hM0 : m.allocate CppClass.yabil.bigint.anonymous.fits_int64_division.lambda_1.indeterminate = M0
  have hM0r : M0.read (.loc m.next []) = some (.struct [.indeterminate, .indeterminate]) := by
    rw [← hM0]; simp [Mem.read_loc, Mem.val_allocate]; rfl
  have hM0n : M0.next = m.next + 1 := by rw [← hM0]; simp
  have hM0v : ∀ b, b < m.next → M0.val b = m.val b := fun b hb => by
    rw [← hM0]; simp [Mem.val_allocate, show b ≠ m.next by cxx_omega]
  have hM0wf : M0.wf := by rw [← hM0]; exact Mem.wf_allocate hmwf _
  obtain ⟨M1, hw1⟩ := Mem.write_exists M0 m.next [0] (Storable.toVal (Ptr.loc tb tp)) _
    (by have := Mem.read_field _ _ _ 0 hM0r; simpa [Ptr.field_loc] using this)
  have hr1 : M1.read (.loc m.next [1]) = some .indeterminate := by
    rw [Mem.read_write_other _ _ _ _ _ _ _ hw1 (Or.inr (PathDisjoint.of_ne_head [] [] (by decide)))]
    have := Mem.read_field _ _ _ 1 hM0r; simpa [Ptr.field_loc] using this
  obtain ⟨M2, hw2⟩ := Mem.write_exists M1 m.next [1] (Storable.toVal (Ptr.loc ob op)) _ hr1
  refine ⟨M1, hw1, M2, hw2, ?_⟩
  have hM2v : ∀ b, b < m.next → M2.val b = m.val b := fun b hb => by
    rw [Mem.val_write_other _ _ _ _ _ _ hw2 (by cxx_omega), Mem.val_write_other _ _ _ _ _ _ hw1 (by cxx_omega), hM0v b hb]
  have hM2wf : M2.wf := Mem.wf_write (Mem.wf_write hM0wf hw1) hw2
  have hM2n : M2.next = m.next + 1 := by rw [Mem.write_next _ _ _ _ hw2, Mem.write_next _ _ _ _ hw1, hM0n]
  have hl0 : M2.read (.loc m.next [0]) = some (.ptr (.loc tb tp)) := by
    rw [Mem.read_write_other _ _ _ _ _ _ _ hw2 (Or.inr (PathDisjoint.of_ne_head [] [] (by decide))),
      Mem.read_write_same _ _ _ _ _ hw1]; rfl
  have hl1 : M2.read (.loc m.next [1]) = some (.ptr (.loc ob op)) := by
    rw [Mem.read_write_same _ _ _ _ _ hw2]; rfl
  have hx2 := bigIntAt_frame hx hmwf hM2v
  have hy2 := bigIntAt_frame hy hmwf hM2v
  refine is_int64_correct tb tp xs sx M2 hx2 hwx hM2wf hlx _ _ (fun M3 r1 hwf3 hfr3 hn3 hr1 => ?_)
  have hfin : ∀ (M : Mem) (r : Bool), M.wf → (∀ b, b < M2.next → M.val b = M2.val b) → M2.next ≤ M.next →
      (r = true ↔ InI64 (toInt xs sx) ∧ InI64 (toInt ys sy) ∧ ¬(toInt xs sx = -2 ^ 63 ∧ toInt ys sy = -1)) →
      (M.val m.next).isSome = true ∧ Q r (M.deallocate m.next) := fun M r hwfM hfrM hnM hr => by
    refine ⟨by rw [hfrM _ (by cxx_omega)]; exact Mem.val_isSome_of_read hl0, ?_⟩
    refine hq _ r (Mem.wf_deallocate hwfM (by cxx_omega)) (fun b hb => ?_) (by simp; cxx_omega) hr
    simp only [Mem.val_deallocate, show b ≠ m.next by cxx_omega, ite_false]
    rw [hfrM b (by cxx_omega), hM2v b hb]
  refine ⟨fun h1 => ?_, fun h1 => hfin M3 false hwf3 hfr3 hn3
    ⟨fun h => absurd h (by simp), fun h => absurd (hr1.mpr h.1) h1⟩⟩
  have hix := hr1.mp h1
  refine is_int64_correct ob op ys sy M3 (bigIntAt_frame hy2 hM2wf hfr3) hwy hwf3 hly _ _
    (fun M4 r2 hwf4 hfr4 hn4 hr2 => ?_)
  have hfr24 : ∀ b, b < M2.next → M4.val b = M2.val b := fun b hb => by rw [hfr4 b (by cxx_omega), hfr3 b hb]
  refine ⟨fun h2 => ?_, fun h2 => hfin M4 false hwf4 hfr24 (by cxx_omega)
    ⟨fun h => absurd h (by simp), fun h => absurd (hr2.mpr h.2.1) h2⟩⟩
  have hiy := hr2.mp h2
  refine overflow_lambda_correct m.next tb tp ob op xs ys sx sy M4 (bigIntAt_frame hx2 hM2wf hfr24)
    (bigIntAt_frame hy2 hM2wf hfr24) hwx hwy hix hiy (by rw [Mem.read_of_val_eq (hfr24 _ (by cxx_omega))]; exact hl0)
    (by rw [Mem.read_of_val_eq (hfr24 _ (by cxx_omega))]; exact hl1) _ _ ?_
  exact hfin M4 _ hwf4 hfr24 (by cxx_omega)
    ⟨fun h => ⟨hix, hiy, fun hc => by simp at h; cxx_omega⟩, fun h => by have := h.2.2; simp; cxx_omega⟩

theorem testBit_top (w x : Nat) (hw : 0 < w) (hx : x < 2 ^ w) : x.testBit (w - 1) = decide (2 ^ (w - 1) ≤ x) := by
  have hp : 2 ^ w = 2 * 2 ^ (w - 1) := by rw [← Nat.pow_succ']; congr 1; cxx_omega
  have hpos := Nat.two_pow_pos (w - 1)
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have h2 : x / 2 ^ (w - 1) < 2 := (Nat.div_lt_iff_lt_mul hpos).mpr (by rw [Nat.mul_comm]; cxx_omega)
  rw [Nat.mod_eq_of_lt h2]
  by_cases h : 2 ^ (w - 1) ≤ x
  · have : 1 ≤ x / 2 ^ (w - 1) := (Nat.le_div_iff_mul_le hpos).mpr (by cxx_omega)
    simp [h]; cxx_omega
  · have : x / 2 ^ (w - 1) = 0 := Nat.div_eq_of_lt (by cxx_omega)
    simp [h, this]

/-- **`is_normalized_for_division(n)`**: whether the top bit of the top limb of `n` (non-zero) is set. -/
theorem is_normalized_correct (ob : Nat) (op : List Nat) (ys : List (BitVec W)) (sy : BitVec 8) (m : Mem)
    (h : bigIntAt m ob op ys sy) (hne : ys ≠ []) (hlen : W * ys.length < 2 ^ 64) (Q : Bool → Mem → Prop)
    (E : Exn → Mem → Prop) (hq : Q (decide (2 ^ (W - 1) ≤ (ys.getLast hne).toNat)) m) :
    wp (Cpp.yabil.bigint.impl.is_normalized_for_division (.loc ob op)) Q E m := by
  unfold Cpp.yabil.bigint.impl.is_normalized_for_division
  simp only [wp_bind]
  refine byte_size_correct ob op ys m h.1 _ _ ?_
  refine get_bit_correct ob op ys sy m h _ _ _ ?_
  have hpos : 0 < ys.length := List.length_pos_iff.mpr hne
  have hW := W_pos
  have hW8 : W / 8 * 8 = W := by simp [W, CppType.yabil.bigint.bigint_base_t.width]
  have hWl : W ≤ W * ys.length := Nat.le_mul_of_pos_right _ hpos
  have hn : (BitVec.ofNat 64 (ys.length * (W / 8)) * 8#64 - 1#64).toNat = W * ys.length - 1 := by
    have hprod : ys.length * (W / 8) * 8 = W * ys.length := by rw [Nat.mul_assoc, hW8, Nat.mul_comm]
    have hb : (BitVec.ofNat 64 (ys.length * (W / 8)) * 8#64).toNat = W * ys.length := by
      rw [BitVec.toNat_mul, BitVec.toNat_ofNat, show (8#64).toNat = 8 from rfl, Nat.mod_mul_mod, hprod]
      exact Nat.mod_eq_of_lt hlen
    rw [BitVec.toNat_sub, hb]; simp; cxx_omega
  have he : W * ys.length - 1 = (W - 1) + W * (ys.length - 1) := by
    have : W * ys.length = W * (ys.length - 1) + W := by rw [← Nat.mul_succ]; congr 1; cxx_omega
    cxx_omega
  have hd : (W * ys.length - 1) / W = ys.length - 1 := by
    rw [he, Nat.add_mul_div_left _ _ hW, Nat.div_eq_of_lt (by cxx_omega)]; simp
  have hm : (W * ys.length - 1) % W = W - 1 := by
    rw [he, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by cxx_omega)]
  rw [hn, testBit_val, hd, hm, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by cxx_omega),
    Option.getD_some, ← List.getLast_eq_getElem hne]
  rw [show (ys.getLast hne).getLsbD (W - 1) = (ys.getLast hne).toNat.testBit (W - 1) from rfl,
    testBit_top W _ hW (ys.getLast hne).isLt]
  exact hq

/-! ### `std::pair<BigInt, BigInt>` -/

open Cpp.std.«pair<yabil::bigint::BigInt, yabil::bigint::BigInt>» in
/-- `pair<BigInt, BigInt>(BigInt &&, BigInt &&)` from two temporaries `ub`, `wb` (each in its own block) into the
live pair `ret`: `ret` holds their values, the temporaries are left zero (empty vectors, `Plus`). Only the three blocks
change, and the rest of `ret`'s block (the paths disjoint from `rp`) reads the same. -/
theorem pair_ctor_move_move_correct (rb : Nat) (rp : List Nat) (ub wb : Nat) (xs ys : List (BitVec W))
    (sx sy : BitVec 8) (m : Mem) (hwf : m.wf) (a0 a1 c0 c1 : Val)
    (hret : m.read (.loc rb rp) = some (.struct [.struct [a0, a1], .struct [c0, c1]]))
    (hx : bigIntAt m ub [] xs sx) (hy : bigIntAt m wb [] ys sy) (hur : ub ≠ rb) (hwr : wb ≠ rb) (huw : ub ≠ wb)
    (hdx : ∀ d, vectorData m (.loc ub ([] ++ [0])) d → d.block ≠ some rb ∧ d.block ≠ some wb)
    (hdy : ∀ d, vectorData m (.loc wb ([] ++ [0])) d → d.block ≠ some rb ∧ d.block ≠ some ub) :
    wpOk ((cxx_fn% std.«pair<yabil::bigint::BigInt, yabil::bigint::BigInt>».ctor
      "ctor<yabil::bigint::BigInt, yabil::bigint::BigInt") (.loc rb rp) (.loc ub []) (.loc wb []))
      (fun _ m' => bigIntAt m' rb (rp ++ [0]) xs sx ∧ bigIntAt m' rb (rp ++ [1]) ys sy ∧
        m'.read (.loc ub ([] ++ [0])) = some (.struct [.ptr .null, .bv 64 0, .bv 64 0]) ∧
        m'.read (.loc wb ([] ++ [0])) = some (.struct [.ptr .null, .bv 64 0, .bv 64 0]) ∧
        m'.read (.loc ub ([] ++ [1])) = some (.bv 8 0) ∧ m'.read (.loc wb ([] ++ [1])) = some (.bv 8 0) ∧
        (∀ d, vectorData m (.loc ub ([] ++ [0])) d → vectorData m' (.loc rb (rp ++ [0] ++ [0])) d) ∧
        (∀ d, vectorData m (.loc wb ([] ++ [0])) d → vectorData m' (.loc rb (rp ++ [1] ++ [0])) d) ∧
        (∀ b, b ≠ rb → b ≠ ub → b ≠ wb → m'.val b = m.val b) ∧ m'.wf ∧ m'.next = m.next ∧
        (∀ q, PathDisjoint rp q → m'.read (.loc rb q) = m.read (.loc rb q))) m := by
  cxx_unfold
  rw [wpOk, wp_noexceptGuard]
  simp only [wp_bind, Ptr.field_loc, wp_pure]
  have hdis : PathDisjoint (rp ++ [0]) (rp ++ [1]) := PathDisjoint.append_singleton (by decide)
  have hr0 : m.read (.loc rb (rp ++ [0])) = some (.struct [a0, a1]) := by
    have := Mem.read_field _ _ _ 0 hret; simpa [Ptr.field_loc] using this
  have hr1 : m.read (.loc rb (rp ++ [1])) = some (.struct [c0, c1]) := by
    have := Mem.read_field _ _ _ 1 hret; simpa [Ptr.field_loc] using this
  refine wp_consequence (fun _ m1 h => ?_) (fun _ _ h => h)
    (ctor_move_paths rb (rp ++ [0]) ub [] xs sx m hwf hx a0 a1 hr0 (Ne.symm hur) (fun d hd => (hdx d hd).1))
  obtain ⟨hx1, he1, ⟨⟨-, hs1⟩, -⟩, hvd1, hf1, hwf1, hn1, hp1, -⟩ := h
  have hy1 : bigIntAt m1 wb [] ys sy := bigIntAt_congr hy (hf1 wb hwr (Ne.symm huw))
    (fun d hd b hb => hf1 b (fun e => (hdy d hd).1 (e ▸ hb)) (fun e => (hdy d hd).2 (e ▸ hb)))
  have hdy1 : ∀ d, vectorData m1 (.loc wb ([] ++ [0])) d → d.block ≠ some rb := fun d hd =>
    (hdy d (vectorData_frame hd (fun b hb => by
      simp [Ptr.block] at hb; subst hb; exact (hf1 _ hwr (Ne.symm huw)).symm))).1
  refine wp_consequence (fun _ m2 h => ?_) (fun _ _ h => h)
    (ctor_move_paths rb (rp ++ [1]) wb [] ys sy m1 hwf1 hy1 c0 c1 (by rw [hp1 _ hdis]; exact hr1) (Ne.symm hwr) hdy1)
  obtain ⟨hy2, he2, ⟨⟨-, hs2⟩, -⟩, hvd2, hf2, hwf2, hn2, hp2, -⟩ := h
  have hub2 : m2.val ub = m1.val ub := hf2 ub hur huw
  refine ⟨?_, hy2, by rw [Mem.read_of_val_eq hub2]; exact he1, he2, by rw [Mem.read_of_val_eq hub2]; exact hs1, hs2,
    fun d hd => ?_,
    fun d hd => hvd2 d (vectorData_frame hd (fun b hb => by
      simp [Ptr.block] at hb; subst hb; exact (hf1 _ hwr (Ne.symm huw)))), fun b h1 h2 h3 => ?_, hwf2, by cxx_omega,
    fun q hq => by rw [hp2 q (hq.append_left 1), hp1 q (hq.append_left 0)]⟩
  · obtain ⟨d0, hd0⟩ := vectorAt_data hx.1
    refine ⟨vectorAt_of_read hx1.1 (hvd1 d0 hd0) (hp2 _ (PathDisjoint.append_left hdis 0).symm)
      (fun b hb => hf2 b (fun e => (hdx d0 hd0).1 (e ▸ hb)) (fun e => (hdx d0 hd0).2 (e ▸ hb))), ?_⟩
    · rw [hp2 _ (PathDisjoint.append_left hdis 1).symm]; exact hx1.2
  · have := hvd1 d hd
    unfold vectorData at this ⊢; simp only [Ptr.field_loc] at this ⊢
    rw [hp2 _ (PathDisjoint.append_left (PathDisjoint.append_left hdis 0) 0).symm]; exact this
  · rw [hf2 b h1 h3, hf1 b h1 h2]

/-- `BigInt()` in a fresh temporary (`alloc`, the zero value, then the constructor's two stores): an empty `BigInt`
at `M.next`, the other blocks unchanged. -/
theorem empty_temp_correct (M : Mem) (hwf : M.wf) (K : Mem → Prop)
    (hK : ∀ M', M'.wf → M'.next = M.next + 1 → (∀ b, b < M.next → M'.val b = M.val b) →
      bigIntAt M' M.next [] [] 0 →
      M'.read (.loc M.next ([] ++ [0])) = some (.struct [.ptr .null, .bv 64 0, .bv 64 0]) → K M') :
    ∃ m1, (M.allocate CppClass.yabil.bigint.BigInt.indeterminate).write (.loc M.next [])
        CppClass.yabil.bigint.BigInt.zero = some m1 ∧
      ∃ m2, m1.write ((Ptr.loc M.next []).field 0) (.struct [.ptr .null, .bv 64 0, .bv 64 0]) = some m2 ∧
        ∃ m3, m2.write ((Ptr.loc M.next []).field 1) (Storable.toVal (0#8)) = some m3 ∧ K m3 := by
  simp only [Ptr.field_loc, List.nil_append]
  have hr0 : (M.allocate CppClass.yabil.bigint.BigInt.indeterminate).read (.loc M.next []) =
      some CppClass.yabil.bigint.BigInt.indeterminate := by simp [Mem.read_loc, Mem.val_allocate]
  obtain ⟨m1, hw1⟩ := Mem.write_exists _ M.next [] CppClass.yabil.bigint.BigInt.zero _ hr0
  have hz : m1.read (.loc M.next []) = some CppClass.yabil.bigint.BigInt.zero := Mem.read_write_same _ _ _ _ _ hw1
  have hz0 := Mem.read_field _ _ _ 0 hz
  simp only [Ptr.field_loc] at hz0
  obtain ⟨m2, hw2⟩ := Mem.write_exists _ M.next [0] (.struct [.ptr .null, .bv 64 0, .bv 64 0]) _ hz0
  have hz1 : m2.read (.loc M.next [1]) = some (.bv 8 0) := by
    rw [Mem.read_write_other _ _ _ _ _ _ _ hw2 (Or.inr (PathDisjoint.of_ne_head [] [] (by decide)))]
    have := Mem.read_field _ _ _ 1 hz; simpa [Ptr.field_loc, CppClass.yabil.bigint.BigInt.zero] using this
  obtain ⟨m3, hw3⟩ := Mem.write_exists _ M.next [1] (Storable.toVal (0#8)) _ hz1
  refine ⟨m1, hw1, m2, hw2, m3, hw3, ?_⟩
  have he : m3.read (.loc M.next ([] ++ [0])) = some (.struct [.ptr .null, .bv 64 0, .bv 64 0]) := by
    rw [List.nil_append, Mem.read_write_other _ _ _ _ _ _ _ hw3 (Or.inr (PathDisjoint.of_ne_head [] [] (by decide))),
      Mem.read_write_same _ _ _ _ _ hw2]
  have hfr : ∀ b, b < M.next → m3.val b = M.val b := fun b hb => by
    rw [Mem.val_write_other _ _ _ _ _ _ hw3 (by cxx_omega), Mem.val_write_other _ _ _ _ _ _ hw2 (by cxx_omega),
      Mem.val_write_other _ _ _ _ _ _ hw1 (by cxx_omega)]
    simp [Mem.val_allocate, show b ≠ M.next by cxx_omega]
  refine hK m3 (Mem.wf_write (Mem.wf_write (Mem.wf_write (Mem.wf_allocate hwf _) hw1) hw2) hw3)
    (by rw [Mem.write_next _ _ _ _ hw3, Mem.write_next _ _ _ _ hw2, Mem.write_next _ _ _ _ hw1]; simp) hfr
    ⟨by simpa using vectorAt_empty_of_read he, Mem.read_write_same _ _ _ _ _ hw3⟩ he

/-- The destructor of a `BigInt` temporary whose vector was moved from: frees nothing but the temporary. -/
theorem empty_dtor_free {M : Mem} {t : Nat} {s : BitVec 8} (hwf : M.wf)
    (he : M.read (.loc t ([] ++ [0])) = some (.struct [.ptr .null, .bv 64 0, .bv 64 0]))
    (hs : M.read (.loc t ([] ++ [1])) = some (.bv 8 s)) (Q : Mem → Prop) (E : Exn → Mem → Prop)
    (hK : ∀ M', M'.wf → M'.next = M.next → (∀ b, b ≠ t → M'.val b = M.val b) → Q M') :
    wp (Cpp.yabil.bigint.BigInt.dtor (.loc t [])) (fun _ m' => (m'.val t).isSome = true ∧ Q (m'.deallocate t)) E M :=
  dtor_free_temp (zs := []) hwf ⟨by simpa using vectorAt_empty_of_read he, hs⟩
    (fun d hd e => by rw [vectorData_null_block he hd] at e; simp at e) Q E
    (fun M' a b c => hK M' a b (fun b hb => c b hb (fun d hd e => by rw [vectorData_null_block he hd] at e; simp at e)))

/-- A vector that reads `{null, 0, 0}` has the null data pointer. -/
theorem vectorData_null {m : Mem} {p : Ptr} (h : m.read p = some (.struct [.ptr .null, .bv 64 0, .bv 64 0])) :
    vectorData m p .null := by
  unfold vectorData; rw [Mem.read_field _ _ _ 0 h]; rfl

/-- A `BigInt` without storage survives a memory change that keeps its block. -/
theorem bigIntAt_null_frame {M M' : Mem} {zb : Nat} {p : List Nat} {zs : List (BitVec W)} {s : BitVec 8}
    (h : bigIntAt M zb p zs s) (hd : vectorData M (.loc zb (p ++ [0])) .null) (hb : M'.val zb = M.val zb) :
    bigIntAt M' zb p zs s :=
  bigIntAt_congr h hb (fun d hd' b e => by rw [vectorData_unique hd' hd] at e; simp [Ptr.block] at e)

/-- The sign test of a non-zero canonical number is its sign byte. -/
theorem neg_iff_sign (xs : List (BitVec W)) (s : BitVec 8) (hw : WellFormed xs s) (hne : xs ≠ []) :
    decide (toInt xs s < 0) = decide (s = 1) := by
  have hv : value xs ≠ 0 := fun e => hne ((eq_nil_iff_val_eq_zero xs hw.1).mpr e)
  rcases hw.2.2 with rfl | rfl <;> simp [toInt] <;> cxx_omega

/-- `quotient_sign` of `divide`, from the two sign bytes. -/
theorem quot_sign (sx sy : BitVec 8) (hx : sx = 0 ∨ sx = 1) (hy : sy = 0 ∨ sy = 1)
    {inst : Decidable (((if decide (sx = 1) = true then 1#32 else 0#32) !=
      if decide (sy = 1) = true then 1#32 else 0#32) = true)} :
    @ite _ (((if decide (sx = 1) = true then 1#32 else 0#32) != if decide (sy = 1) = true then 1#32 else 0#32) = true)
      inst 1#8 0#8 = if (sx = 1) = (sy = 1) then 0 else 1 := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp

/-- The remainder's sign of `divide`: the dividend's sign byte. -/
theorem rem_sign (sx : BitVec 8) (hx : sx = 0 ∨ sx = 1) {inst : Decidable (decide (sx = 1) = true)} :
    @ite _ (decide (sx = 1) = true) inst 1#8 0#8 = sx := by
  rcases hx with rfl | rfl <;> simp

/-- What `BigInt(std::vector &&, Sign)` makes of a magnitude: a canonical number of value `±|ys|`. -/
theorem ctor_sign_value (ys : List (BitVec W)) (s : BitVec 8) (hs : s = 0 ∨ s = 1) (hn : Normalized ys) :
    WellFormed ys (if ys = [] then 0 else s) ∧ toInt ys (if ys = [] then 0 else s) = signed s (value ys) := by
  by_cases h : ys = []
  · subst h; simp [WellFormed, Normalized, toInt, value, signed]
  · simp only [h, ite_false]; exact ⟨⟨hn, fun e => absurd e h, hs⟩, rfl⟩

open Cpp.std.«pair<yabil::bigint::BigInt, yabil::bigint::BigInt>» in
/-- `pair<BigInt, BigInt>(const BigInt &, BigInt &&)`: a copy of the `BigInt` at (`ab`, `ap`) (in fresh storage) and
the value moved from the temporary `wb` into the live pair `ret`, `wb` left zero (an empty vector, `Plus`); among the
existing blocks only `ret`'s and `wb`'s change, and the rest of `ret`'s block (the paths disjoint from `rp`) reads the
same. -/
theorem pair_ctor_copy_move_bigint_correct (rb : Nat) (rp : List Nat) (ab : Nat) (ap : List Nat) (wb : Nat)
    (xs ys : List (BitVec W)) (sx sy : BitVec 8) (m : Mem) (hwf : m.wf) (a0 a1 c0 c1 : Val)
    (hret : m.read (.loc rb rp) = some (.struct [.struct [a0, a1], .struct [c0, c1]]))
    (hx : bigIntAt m ab ap xs sx) (hy : bigIntAt m wb [] ys sy) (har : ab ≠ rb) (hwr : wb ≠ rb)
    (hdx : ∀ d, vectorData m (.loc ab (ap ++ [0])) d → d.block ≠ some rb)
    (hdy : ∀ d, vectorData m (.loc wb ([] ++ [0])) d → d.block ≠ some rb) :
    wpOk ((cxx_fn% std.«pair<yabil::bigint::BigInt, yabil::bigint::BigInt>».ctor
      "ctor<const yabil::bigint::BigInt &, yabil::bigint::BigInt") (.loc rb rp) (.loc ab ap) (.loc wb []))
      (fun _ m' => bigIntAt m' rb (rp ++ [0]) xs sx ∧ bigIntAt m' rb (rp ++ [1]) ys sy ∧
        m'.read (.loc wb ([] ++ [0])) = some (.struct [.ptr .null, .bv 64 0, .bv 64 0]) ∧
        m'.read (.loc wb ([] ++ [1])) = some (.bv 8 0) ∧
        (∀ d, vectorData m' (.loc rb (rp ++ [0] ++ [0])) d → ∀ b, d.block = some b → m.next ≤ b) ∧
        (∀ d, vectorData m (.loc wb ([] ++ [0])) d → vectorData m' (.loc rb (rp ++ [1] ++ [0])) d) ∧
        (∀ b, b < m.next → b ≠ rb → b ≠ wb → m'.val b = m.val b) ∧ m'.wf ∧ m.next ≤ m'.next ∧
        (∀ q, PathDisjoint rp q → m'.read (.loc rb q) = m.read (.loc rb q))) m := by
  cxx_unfold
  rw [wpOk]
  simp only [wp_bind, Ptr.field_loc, wp_pure]
  have hdis : PathDisjoint (rp ++ [0]) (rp ++ [1]) := PathDisjoint.append_singleton (by decide)
  have hr0 : m.read (.loc rb (rp ++ [0])) = some (.struct [a0, a1]) := by
    have := Mem.read_field _ _ _ 0 hret; simpa [Ptr.field_loc] using this
  have hr1 : m.read (.loc rb (rp ++ [1])) = some (.struct [c0, c1]) := by
    have := Mem.read_field _ _ _ 1 hret; simpa [Ptr.field_loc] using this
  have hwb : wb < m.next := Mem.blk_lt_of_read hwf hy.2
  have hrb : rb < m.next := Mem.blk_lt_of_read hwf hret
  obtain ⟨dy, hdyv⟩ := vectorAt_data hy.1
  have hdyl := vectorData_blk_lt hy.1 hdyv hwf
  refine wp_consequence (fun _ m1 h => ?_) (fun _ _ h => h)
    (ctor_copy_paths rb (rp ++ [0]) ab ap xs sx m hwf hx a0 a1 hr0 (Ne.symm har) hdx)
  obtain ⟨hx1, hwf1, hn1, hf1, hfr1, hp1⟩ := h
  have hwb1 : m1.val wb = m.val wb := hf1 wb hwb hwr
  have hy1 : bigIntAt m1 wb [] ys sy := bigIntAt_congr hy hwb1 (fun d hd b hb => by
    rw [vectorData_unique hd hdyv] at hb; exact hf1 b (hdyl b hb) (fun e => hdy dy hdyv (e ▸ hb)))
  have hdyv1 : vectorData m1 (.loc wb ([] ++ [0])) dy :=
    vectorData_frame hdyv (fun b hb => by simp [Ptr.block] at hb; subst hb; exact hwb1)
  refine wp_consequence (fun _ m2 h => ?_) (fun _ _ h => h)
    (ctor_move_paths rb (rp ++ [1]) wb [] ys sy m1 hwf1 hy1 c0 c1 (by rw [hp1 _ hdis]; exact hr1) (Ne.symm hwr)
      (fun d hd => by rw [vectorData_unique hd hdyv1]; exact hdy dy hdyv))
  obtain ⟨hy2, he2, ⟨⟨-, hs2⟩, -⟩, hvd2, hf2, hwf2, hn2, hp2, -⟩ := h
  obtain ⟨dx, hdxv⟩ := vectorAt_data hx1.1
  have hdxb : ∀ b, dx.block = some b → m.next ≤ b ∧ b < m1.next := fun b hb =>
    ⟨hfr1 dx hdxv b hb, vectorData_blk_lt hx1.1 hdxv hwf1 b hb⟩
  have hdxv2 : vectorData m2 (.loc rb (rp ++ [0] ++ [0])) dx := by
    have h := hdxv; unfold vectorData at h ⊢; simp only [Ptr.field_loc] at h ⊢
    rw [hp2 _ (PathDisjoint.append_left (PathDisjoint.append_left hdis 0) 0).symm]; exact h
  refine ⟨⟨vectorAt_of_read hx1.1 hdxv (hp2 _ (PathDisjoint.append_left hdis 0).symm)
      (fun b hb => by have := hdxb b hb; exact hf2 b (by cxx_omega) (by cxx_omega)),
      by rw [hp2 _ (PathDisjoint.append_left hdis 1).symm]; exact hx1.2⟩, hy2, he2, hs2,
    fun d hd b hb => by rw [vectorData_unique hd hdxv2] at hb; exact (hdxb b hb).1,
    fun d hd => hvd2 d (vectorData_frame hd (fun b hb => by simp [Ptr.block] at hb; subst hb; exact hwb1)),
    fun b hb h1 h2 => by rw [hf2 b h1 h2, hf1 b hb h1], hwf2, by cxx_omega,
    fun q hq => by rw [hp2 q (hq.append_left 1), hp1 q (hq.append_left 0)]⟩

/-- `~pair()` of a `pair<BigInt, BigInt>` at (`t`, `[]`) (storages in different blocks), then the free of `t`. -/
theorem bigint_pair_dtor_free {M : Mem} {t : Nat} {l0 l1 : List Val} (hwf : M.wf)
    (h0 : vectorAt 64 M (.loc t ([] ++ [0] ++ [0])) l0) (h1 : vectorAt 64 M (.loc t ([] ++ [1] ++ [0])) l1)
    (hap : StorageApart M (.loc t ([] ++ [0] ++ [0])) (.loc t ([] ++ [1] ++ [0])))
    (Q : Mem → Prop) (E : Exn → Mem → Prop)
    (hK : ∀ M', M'.wf → M'.next = M.next →
      (∀ b, b ≠ t → (∀ d, vectorData M (.loc t ([] ++ [0] ++ [0])) d → d.block ≠ some b) →
        (∀ d, vectorData M (.loc t ([] ++ [1] ++ [0])) d → d.block ≠ some b) → M'.val b = M.val b) → Q M') :
    wp (Cpp.std.«pair<yabil::bigint::BigInt, yabil::bigint::BigInt>».dtor (.loc t []))
      (fun _ m' => (m'.val t).isSome = true ∧ Q (m'.deallocate t)) E M := by
  obtain ⟨d0, hd0⟩ := vectorAt_data h0
  obtain ⟨d1, hd1⟩ := vectorAt_data h1
  have ht : t < M.next := by
    obtain ⟨_, _, hr, _⟩ := h0; obtain ⟨v, hv⟩ := read_of_read_append hr; exact Mem.blk_lt_of_read hwf hv
  cxx_vcgen [Cpp.std.«pair<yabil::bigint::BigInt, yabil::bigint::BigInt>».dtor, Cpp.yabil.bigint.BigInt.dtor]
  simp only [Ptr.field_loc]
  apply wp_vector_dtor hwf h1
  intro M1 hkM1 hn1 hp1
  have hf1 := hkM1.val_of_next_eq hwf hn1
  have hwf1 := hkM1.wf
  have hf1' : ∀ b, d1.block ≠ some b → M1.val b = M.val b := fun b hb =>
    hf1 b (fun d hd e => by rw [vectorData_unique hd hd1] at e; exact hb e)
  have hdis1 : PathDisjoint ([] ++ [1]) ([] ++ [0]) := PathDisjoint.append_singleton (by decide)
  have hdis : PathDisjoint ([] ++ [1] ++ [0]) ([] ++ [0] ++ [0]) :=
    (PathDisjoint.append_left (PathDisjoint.append_left hdis1 0).symm 0).symm
  have hr0 : M1.read (.loc t ([] ++ [0] ++ [0])) = M.read (.loc t ([] ++ [0] ++ [0])) := hp1 t _ rfl _ hdis
  have h0' : vectorAt 64 M1 (.loc t ([] ++ [0] ++ [0])) l0 := vectorAt_of_read_eq h0 hr0 (fun d hd b hb => by
    rw [vectorData_unique hd hd0] at hb; exact hf1' b (hap d0 d1 hd0 hd1 b hb))
  have hd0' : vectorData M1 (.loc t ([] ++ [0] ++ [0])) d0 := by
    unfold vectorData at hd0 ⊢
    simp only [Ptr.field_loc] at hd0 ⊢
    rw [hp1 t _ rfl _ (PathDisjoint.append_left hdis.symm 0).symm]; exact hd0
  apply wp_vector_dtor hwf1 h0'
  intro M2 hkM2 hn2 _
  have hf2 := hkM2.val_of_next_eq hwf1 hn2
  have hwf2 := hkM2.wf
  have hf2' : ∀ b, d0.block ≠ some b → M2.val b = M1.val b := fun b hb =>
    hf2 b (fun d hd e => by rw [vectorData_unique hd hd0'] at e; exact hb e)
  obtain ⟨_, _, hr, _⟩ := h0
  obtain ⟨v, hv⟩ := read_of_read_append hr
  have hb0 := vectorData_block_ne_self h0' hd0'
  have hb1 := vectorData_block_ne_self h1 hd1
  refine ⟨by rw [hf2' t hb0, hf1' t hb1]; exact Mem.val_isSome_of_read hv,
    hK _ (Mem.wf_deallocate hwf2 (by cxx_omega)) (by simp [hn2, hn1]) (fun b hbt h0b h1b => ?_)⟩
  rw [Mem.val_deallocate_ne hbt, hf2' b (h0b d0 hd0), hf1' b (h1b d1 hd1)]

/-- The shift amount of `divide`: a sign-extended small `countl_zero`. -/
theorem signExtend_small (c : BitVec 32) (h : c.toNat < 2 ^ 31) : (BitVec.signExtend 64 c).toNat = c.toNat := by
  rw [BitVec.signExtend_eq_setWidth_of_msb_false (by rw [BitVec.msb_eq_false_iff_two_mul_lt]; cxx_omega),
    BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by cxx_omega)]

/-! ### `BigInt::divide` -/

/-- What `divide` leaves in the pair `ret` (`rb`, `rp`): the canonical quotient and remainder of the truncated
division (C++'s `/` and `%`), in fresh storages in different blocks; among the existing blocks only `ret`'s
changes, and the rest of `ret`'s block (the paths disjoint from `rp`) reads the same. -/
abbrev DividePost (xs ys : List (BitVec W)) (sx sy : BitVec 8) (rb : Nat) (rp : List Nat) (m m' : Mem) : Prop :=
  ∃ qs rs : List (BitVec W), ∃ sq sr : BitVec 8,
    bigIntAt m' rb (rp ++ [0]) qs sq ∧ bigIntAt m' rb (rp ++ [1]) rs sr ∧ WellFormed qs sq ∧ WellFormed rs sr ∧
    toInt qs sq = (toInt xs sx).tdiv (toInt ys sy) ∧ toInt rs sr = (toInt xs sx).tmod (toInt ys sy) ∧
    m'.wf ∧ m.next ≤ m'.next ∧ (∀ b, b < m.next → b ≠ rb → m'.val b = m.val b) ∧
    (∀ d, vectorData m' (.loc rb (rp ++ [0] ++ [0])) d → ∀ b, d.block = some b → m.next ≤ b) ∧
    (∀ d, vectorData m' (.loc rb (rp ++ [1] ++ [0])) d → ∀ b, d.block = some b → m.next ≤ b) ∧
    StorageApart m' (.loc rb (rp ++ [0] ++ [0])) (.loc rb (rp ++ [1] ++ [0])) ∧
    (∀ q, PathDisjoint rp q → m'.read (.loc rb q) = m.read (.loc rb q))

/-- The statement of `divide` for a divisor whose top limb has its top bit set (the inner call of the general case). -/
abbrev DivideNormSpec : Prop :=
  ∀ (tb : Nat) (tp : List Nat) (ob : Nat) (op : List Nat) (rb : Nat) (rp : List Nat) (xs ys : List (BitVec W))
    (sx sy : BitVec 8) (m : Mem), m.wf →
    bigIntAt m tb tp xs sx → bigIntAt m ob op ys sy → WellFormed xs sx → WellFormed ys sy →
    xs.length < 2 ^ 54 → ys.length < 2 ^ 54 → ∀ (hy0 : ys ≠ []), 2 ^ (W - 1) ≤ (ys.getLast hy0).toNat →
    ∀ a0 a1 c0 c1 : Val, m.read (.loc rb rp) = some (.struct [.struct [a0, a1], .struct [c0, c1]]) →
    wpOk (Cpp.yabil.bigint.BigInt.divide (.loc tb tp) (.loc ob op) (.loc rb rp))
      (fun _ m' => DividePost xs ys sx sy rb rp m m') m

set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
/-- The body of `BigInt::divide(other)`, the inner call of the shift case given by `hinner`. -/
theorem divide_core (tb : Nat) (tp : List Nat) (ob : Nat)
    (op : List Nat) (rb : Nat) (rp : List Nat) (xs ys : List (BitVec W)) (sx sy : BitVec 8) (m : Mem) (hwf : m.wf)
    (hx : bigIntAt m tb tp xs sx) (hy : bigIntAt m ob op ys sy) (hwx : WellFormed xs sx) (hwy : WellFormed ys sy)
    (hxl : xs.length < 2 ^ 54) (hyl : ys.length < 2 ^ 54) (hy0 : ys ≠ [])
    (a0 a1 c0 c1 : Val) (hret : m.read (.loc rb rp) = some (.struct [.struct [a0, a1], .struct [c0, c1]]))
    (hinner : ¬ 2 ^ (W - 1) ≤ (ys.getLast hy0).toNat →
      xs.length < 2 ^ 53 ∧ ys.length < 2 ^ 53 ∧ DivideNormSpec) :
    wpOk (Cpp.yabil.bigint.BigInt.divide (.loc tb tp) (.loc ob op) (.loc rb rp))
      (fun _ m' => DividePost xs ys sx sy rb rp m m') m := by
  have hW64 : W ≤ 64 := by simp [W, CppType.yabil.bigint.bigint_base_t.width]
  have hlx : W * xs.length < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hW64) (by cxx_omega)
  have hly : W * ys.length < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hW64) (by cxx_omega)
  have htb : tb < m.next := Mem.blk_lt_of_read hwf hx.2
  have hob : ob < m.next := Mem.blk_lt_of_read hwf hy.2
  have hrb : rb < m.next := Mem.blk_lt_of_read hwf hret
  rw [Cpp.yabil.bigint.BigInt.divide]
  cxx_vcgen [vector.ctor, Cpp.yabil.bigint.BigInt.«ctor()»]
  refine is_zero_correct ob op ys m hy.1 _ _ ⟨fun h => absurd h (by simp [hy0]), fun _ => ?_⟩
  refine is_zero_correct tb tp xs m hx.1 _ _ ⟨fun hx0 => ?_, fun hx0 => ?_⟩
  · -- `this` is zero: `{BigInt(), BigInt()}`.
    have hx0' : xs = [] := of_decide_eq_true hx0
    refine empty_temp_correct m hwf _ (fun M1 hwf1 hn1 hfr1 hb1 he1 => ?_)
    refine empty_temp_correct M1 hwf1 _ (fun M2 hwf2 hn2 hfr2 hb2 he2 => ?_)
    have hfr02 : ∀ b, b < m.next → M2.val b = m.val b := fun b hb => by rw [hfr2 b (by cxx_omega), hfr1 b hb]
    have he1' : M2.read (.loc m.next ([] ++ [0])) = some (.struct [.ptr .null, .bv 64 0, .bv 64 0]) := by
      rw [Mem.read_of_val_eq (hfr2 _ (by cxx_omega))]; exact he1
    refine wp_consequence (fun _ M3 h => ?_) (fun _ _ h => h)
      (pair_ctor_move_move_correct rb rp m.next M1.next [] [] 0 0 M2 hwf2 a0 a1 c0 c1
        (by rw [Mem.read_of_val_eq (hfr02 _ hrb)]; exact hret)
        (bigIntAt_frame hb1 hwf1 hfr2) hb2 (by cxx_omega) (by cxx_omega) (by cxx_omega)
        (fun d hd => by rw [vectorData_null_block he1' hd]; simp)
        (fun d hd => by rw [vectorData_null_block he2 hd]; simp))
    obtain ⟨hq0, hq1, he3a, he3b, hs3a, hs3b, hvd0, hvd1, hf3, hwf3, hn3, hp3⟩ := h
    refine empty_dtor_free hwf3 he3b hs3b _ _ (fun M4 hwf4 hn4 hf4 => ?_)
    have h43 : M4.val m.next = M3.val m.next := hf4 _ (by cxx_omega)
    refine empty_dtor_free hwf4
      (by rw [Mem.read_of_val_eq h43]; exact he3a) (by rw [Mem.read_of_val_eq h43]; exact hs3a) _ _
      (fun M5 hwf5 hn5 hf5 => ?_)
    have hd0 := hvd0 _ (vectorData_null he1')
    have hd1 := hvd1 _ (vectorData_null he2)
    have hrb5 : M5.val rb = M3.val rb := by rw [hf5 _ (by cxx_omega), hf4 _ (by cxx_omega)]
    have hz : ∀ s, toInt ([] : List (BitVec W)) s = 0 := fun s => by simp [toInt, value]
    refine ⟨[], [], 0, 0, bigIntAt_null_frame hq0 hd0 hrb5, bigIntAt_null_frame hq1 hd1 hrb5,
      ⟨by simp [Normalized], fun _ => rfl, Or.inl rfl⟩, ⟨by simp [Normalized], fun _ => rfl, Or.inl rfl⟩,
      by rw [hx0', hz, hz, Int.zero_tdiv], by rw [hx0', hz, hz, Int.zero_tmod], hwf5, by cxx_omega,
      fun b hb hbr => ?_, fun d hd b e => ?_, fun d hd b e => ?_, fun d0 d1 h0 h1 b e => ?_,
      fun q hq => by rw [Mem.read_of_val_eq hrb5, hp3 q hq, Mem.read_of_val_eq (hfr02 _ hrb)]⟩
    · rw [hf5 _ (by cxx_omega), hf4 _ (by cxx_omega), hf3 _ hbr (by cxx_omega) (by cxx_omega), hfr02 b hb]
    all_goals
      have hd0' : vectorData M5 (.loc rb (rp ++ [0] ++ [0])) .null :=
        vectorData_frame hd0 (fun b hb => by simp [Ptr.block] at hb; subst hb; exact hrb5)
      have hd1' : vectorData M5 (.loc rb (rp ++ [1] ++ [0])) .null :=
        vectorData_frame hd1 (fun b hb => by simp [Ptr.block] at hb; subst hb; exact hrb5)
      first
        | (rw [vectorData_unique hd hd0'] at e; simp [Ptr.block] at e)
        | (rw [vectorData_unique hd hd1'] at e; simp [Ptr.block] at e)
        | (rw [vectorData_unique h0 hd0'] at e; simp [Ptr.block] at e)
  have hx0' : xs ≠ [] := fun e => hx0 (by simp [e])
  have hxv : toInt xs sx ≠ 0 := fun e => hx0' ((eq_nil_iff_val_eq_zero xs hwx.1).mpr (by
    rcases hwx.2.2 with rfl | rfl <;> simp [toInt] at e <;> cxx_omega))
  have hyv : toInt ys sy ≠ 0 := fun e => hy0 ((eq_nil_iff_val_eq_zero ys hwy.1).mpr (by
    rcases hwy.2.2 with rfl | rfl <;> simp [toInt] at e <;> cxx_omega))
  refine fits_correct tb tp ob op xs ys sx sy m hwf hx hy hwx hwy hlx hly _ _
    (fun M1 f hwf1 hfr1 hn1 hf => ⟨fun hft => ?_, fun hft => ?_⟩)
  · -- Both fit in `int64_t`: `{BigInt(a / b), BigInt(a % b)}`.
    obtain ⟨hix, hiy, hov⟩ := hf.mp hft
    have hx1 := bigIntAt_frame hx hwf hfr1
    have hy1 := bigIntAt_frame hy hwf hfr1
    refine to_int64_correct tb tp xs sx M1 hx1 hwx _ _ ?_
    refine to_int64_correct ob op ys sy M1 hy1 hwy _ _ ?_
    have hnz := ofInt_ne_zero_i64 _ hiy hyv
    have hno := not_ovf_i64 _ _ hix hiy hov
    rw [sdiv_i64 _ _ hix hiy, srem_i64 _ _ hix hiy]
    refine ⟨hnz, hno, ?_⟩
    refine wp_consequence (fun _ M2 h => ⟨hnz, hno, ?_⟩) (fun _ _ h => h.elim)
      (ctor_int64_correct M1.next [] _ _ (Mem.wf_allocate hwf1 _) _ _
        (by simp [Mem.read_loc, Mem.val_allocate, CppClass.yabil.bigint.BigInt.indeterminate]; exact ⟨rfl, rfl⟩))
    obtain ⟨qs, sq, hq2, hwq, htq, hwf2, hn2, hfr2, hfresh2, -⟩ := h
    refine wp_consequence (fun _ M3 h => ?_) (fun _ _ h => h.elim)
      (ctor_int64_correct M2.next [] _ _ (Mem.wf_allocate hwf2 _) _ _
        (by simp [Mem.read_loc, Mem.val_allocate, CppClass.yabil.bigint.BigInt.indeterminate]; exact ⟨rfl, rfl⟩))
    obtain ⟨rs, sr, hr3, hwr, htr, hwf3, hn3, hfr3, hfresh3, -⟩ := h
    simp only [Mem.allocate_next] at hn2 hn3 hfr2 hfr3 hfresh2 hfresh3
    have hfr2' : ∀ b, b < M1.next → M2.val b = M1.val b := fun b hb => by
      rw [hfr2 b (by cxx_omega) (by cxx_omega)]; simp [Mem.val_allocate, show b ≠ M1.next by cxx_omega]
    have hfr3' : ∀ b, b < M2.next → M3.val b = M2.val b := fun b hb => by
      rw [hfr3 b (by cxx_omega) (by cxx_omega)]; simp [Mem.val_allocate, show b ≠ M2.next by cxx_omega]
    obtain ⟨dq, hdq⟩ := vectorAt_data hq2.1
    obtain ⟨dr, hdr⟩ := vectorAt_data hr3.1
    have hdqb : ∀ b, dq.block = some b → M1.next + 1 ≤ b ∧ b < M2.next := fun b hb =>
      ⟨hfresh2 dq hdq b hb, vectorData_blk_lt hq2.1 hdq hwf2 b hb⟩
    have hdrb : ∀ b, dr.block = some b → M2.next + 1 ≤ b := fun b hb => hfresh3 dr hdr b hb
    have hdq3 : vectorData M3 (.loc M1.next ([] ++ [0])) dq :=
      vectorData_frame hdq (fun b hb => by simp [Ptr.block] at hb; subst hb; exact hfr3' _ (by cxx_omega))
    have hq3 : bigIntAt M3 M1.next [] qs sq := bigIntAt_congr hq2 (hfr3' _ (by cxx_omega))
      (fun d hd b hb => by rw [vectorData_unique hd hdq] at hb; exact hfr3' b (hdqb b hb).2)
    have hfr03 : ∀ b, b < m.next → M3.val b = m.val b := fun b hb => by
      rw [hfr3' b (by cxx_omega), hfr2' b (by cxx_omega), hfr1 b hb]
    refine wp_consequence (fun _ M4 h => ?_) (fun _ _ h => h)
      (pair_ctor_move_move_correct rb rp M1.next M2.next qs rs sq sr M3 hwf3 a0 a1 c0 c1
        (by rw [Mem.read_of_val_eq (hfr03 _ hrb)]; exact hret) hq3 hr3 (by cxx_omega) (by cxx_omega) (by cxx_omega)
        (fun d hd => by
          rw [vectorData_unique hd hdq3]
          exact ⟨fun e => by have := hdqb _ e; cxx_omega, fun e => by have := hdqb _ e; cxx_omega⟩)
        (fun d hd => by
          rw [vectorData_unique hd hdr]
          exact ⟨fun e => by have := hdrb _ e; cxx_omega, fun e => by have := hdrb _ e; cxx_omega⟩))
    obtain ⟨hq4, hr4, he4a, he4b, hs4a, hs4b, hvd0, hvd1, hf4, hwf4, hn4, hp4⟩ := h
    refine empty_dtor_free hwf4 he4b hs4b _ _ (fun M5 hwf5 hn5 hf5 => ?_)
    have h54 : M5.val M1.next = M4.val M1.next := hf5 _ (by cxx_omega)
    refine empty_dtor_free hwf5 (by rw [Mem.read_of_val_eq h54]; exact he4a)
      (by rw [Mem.read_of_val_eq h54]; exact hs4a) _ _ (fun M6 hwf6 hn6 hf6 => ?_)
    have hf64 : ∀ b, b ≠ M1.next → b ≠ M2.next → M6.val b = M4.val b := fun b h1 h2 => by
      rw [hf6 b h1, hf5 b h2]
    have hd0 := hvd0 dq hdq3
    have hd1 := hvd1 dr hdr
    have hd0' : vectorData M6 (.loc rb (rp ++ [0] ++ [0])) dq :=
      vectorData_frame hd0 (fun b hb => by simp [Ptr.block] at hb; subst hb; exact hf64 _ (by cxx_omega) (by cxx_omega))
    have hd1' : vectorData M6 (.loc rb (rp ++ [1] ++ [0])) dr :=
      vectorData_frame hd1 (fun b hb => by simp [Ptr.block] at hb; subst hb; exact hf64 _ (by cxx_omega) (by cxx_omega))
    refine ⟨qs, rs, sq, sr, bigIntAt_congr hq4 (hf64 _ (by cxx_omega) (by cxx_omega)) (fun d hd b hb => ?_),
      bigIntAt_congr hr4 (hf64 _ (by cxx_omega) (by cxx_omega)) (fun d hd b hb => ?_), hwq, hwr,
      by rw [htq, toInt_ofInt_i64 _ (tdiv_i64 _ _ hix hov)], by rw [htr, toInt_ofInt_i64 _ (tmod_i64 _ _ hix)],
      hwf6, by cxx_omega, fun b hb hbr => ?_, fun d hd b e => ?_, fun d hd b e => ?_, fun d0 d1 h0 h1 b e => ?_,
      fun q hq => by
        rw [Mem.read_of_val_eq (hf64 rb (by cxx_omega) (by cxx_omega)), hp4 q hq, Mem.read_of_val_eq (hfr03 _ hrb)]⟩
    · rw [vectorData_unique hd hd0] at hb; have := hdqb b hb; exact hf64 b (by cxx_omega) (by cxx_omega)
    · rw [vectorData_unique hd hd1] at hb; have := hdrb b hb; exact hf64 b (by cxx_omega) (by cxx_omega)
    · rw [hf64 b (by cxx_omega) (by cxx_omega), hf4 b hbr (by cxx_omega) (by cxx_omega), hfr03 b hb]
    · rw [vectorData_unique hd hd0'] at e; have := hdqb b e; cxx_omega
    · rw [vectorData_unique hd hd1'] at e; have := hdrb b e; cxx_omega
    · rw [vectorData_unique h0 hd0'] at e; rw [vectorData_unique h1 hd1']
      intro e'; have := hdqb b e; have := hdrb b e'; cxx_omega
  have hx1 := bigIntAt_frame hx hwf hfr1
  have hy1 := bigIntAt_frame hy hwf hfr1
  refine is_normalized_correct ob op ys sy M1 hy1 hy0 hly _ _ ⟨fun hnf => ?_, fun hnf => ?_⟩
  · -- The divisor's top bit is clear: shift both by `k = countl_zero(top)`, divide, shift the remainder back.
    have hnt : ¬ 2 ^ (W - 1) ≤ (ys.getLast hy0).toNat := of_decide_eq_false hnf
    obtain ⟨hxl3, hyl3, hspec⟩ := hinner hnt
    have hpos : 0 < ys.length := List.length_pos_iff.mpr hy0
    have htop0 : ys.getLast hy0 ≠ 0 := by intro e; apply hwy.1; rw [List.getLast?_eq_some_getLast hy0, e]
    have htopv : (ys.getLast hy0).toNat ≠ 0 := fun h => htop0 (BitVec.eq_of_toNat_eq (by simpa using h))
    have hlog : (ys.getLast hy0).toNat.log2 < W - 1 := (Nat.log2_lt htopv).mpr (by cxx_omega)
    have hk := CxxStd.bit.countl_zero_eq _ htop0 (by cxx_omega : W < 2 ^ 32)
    unfold Cpp.yabil.bigint.BigInt.raw_data
    simp only [wp_pure, Ptr.field_loc]
    refine wp_vector_back hy1.1 (by simpa using hpos) _ _ (fun d hd => ?_)
    have hA := vectorAt_arrayAt hy1.1 hd (by simpa using hpos)
    refine ⟨_, by simpa using read_offset_arrayAt hA _ (show ys.length - 1 < ys.length by cxx_omega), _,
      Storable.ofVal_toVal _, ?_⟩
    rw [← List.getLast_eq_getElem hy0]
    have hKn : (BitVec.signExtend 64 (CxxStd.bit.countl_zero (ys.getLast hy0))).toNat =
        W - 1 - (ys.getLast hy0).toNat.log2 := by
      rw [signExtend_small _ (by rw [hk]; cxx_omega), hk]
    generalize BitVec.signExtend 64 (CxxStd.bit.countl_zero (ys.getLast hy0)) = K at hKn
    have hkW : K.toNat < W := by cxx_omega
    have hk0 : 0 < K.toNat := by cxx_omega
    -- `(*this << k)` at `A + 1` and `(other << k)`, with the pair `[quotient, remainder]` at `A = M1.next`.
    simp only [Mem.allocate_next]
    have hN0wf := Mem.wf_allocate (Mem.wf_allocate hwf1
      CppClass.std.«pair<yabil::bigint::BigInt, yabil::bigint::BigInt>».indeterminate)
      CppClass.yabil.bigint.BigInt.indeterminate
    have hN0 : ∀ b, b < m.next →
        ((M1.allocate CppClass.std.«pair<yabil::bigint::BigInt, yabil::bigint::BigInt>».indeterminate).allocate
          CppClass.yabil.bigint.BigInt.indeterminate).val b = m.val b := fun b hb => by
      rw [Mem.val_allocate_ne (by simp; cxx_omega), Mem.val_allocate_ne (by cxx_omega), hfr1 b hb]
    have hN0A : ((M1.allocate
        CppClass.std.«pair<yabil::bigint::BigInt, yabil::bigint::BigInt>».indeterminate).allocate
        CppClass.yabil.bigint.BigInt.indeterminate).read (.loc M1.next []) =
        some CppClass.std.«pair<yabil::bigint::BigInt, yabil::bigint::BigInt>».indeterminate := by
      simp [Mem.read_loc, Mem.val_allocate]
    have hN0T : ((M1.allocate
        CppClass.std.«pair<yabil::bigint::BigInt, yabil::bigint::BigInt>».indeterminate).allocate
        CppClass.yabil.bigint.BigInt.indeterminate).read (.loc (M1.next + 1) []) =
        some CppClass.yabil.bigint.BigInt.indeterminate := by
      simp [Mem.read_loc, Mem.val_allocate]
    have hN0n : ((M1.allocate
        CppClass.std.«pair<yabil::bigint::BigInt, yabil::bigint::BigInt>».indeterminate).allocate
        CppClass.yabil.bigint.BigInt.indeterminate).next = M1.next + 1 + 1 := by simp
    have hN0M : ∀ b, b < M1.next →
        ((M1.allocate CppClass.std.«pair<yabil::bigint::BigInt, yabil::bigint::BigInt>».indeterminate).allocate
          CppClass.yabil.bigint.BigInt.indeterminate).val b = M1.val b := fun b hb => by
      rw [Mem.val_allocate_ne (by simp; cxx_omega), Mem.val_allocate_ne (Nat.ne_of_lt hb)]
    generalize (M1.allocate CppClass.std.«pair<yabil::bigint::BigInt, yabil::bigint::BigInt>».indeterminate).allocate
      CppClass.yabil.bigint.BigInt.indeterminate = N0 at hN0wf hN0 hN0A hN0T hN0n hN0M ⊢
    obtain ⟨dx, hdx⟩ := vectorAt_data hx.1
    obtain ⟨dy, hdy⟩ := vectorAt_data hy.1
    have hdxl := vectorData_blk_lt hx.1 hdx hwf
    have hdyl := vectorData_blk_lt hy.1 hdy hwf
    refine wp_consequence (fun _ S1 h1 => ?_) (fun _ _ h => h.elim)
      (ShiftProofs.shl_correct tb tp (M1.next + 1) [] xs sx K N0 hN0wf (bigIntAt_frame hx hwf hN0) hwx.2.2
        (by rw [Nat.div_eq_of_lt hkW]; cxx_omega) _ _ hN0T (by cxx_omega)
        (fun d hd e => by rw [vectorData_unique hd (vectorData_frame' hdx htb hN0)] at e; have := hdxl _ e; cxx_omega))
    obtain ⟨zs, sz, hz1, hwz, htz, -, hkS1, hfrS1, -⟩ := h1
    have hwfS1 := hkS1.wf
    have hnS1 := hkS1.next_le
    have hfS1 := hkS1.val
    have hS1 : ∀ b, b < m.next → (S1.allocate CppClass.yabil.bigint.BigInt.indeterminate).val b = m.val b :=
      fun b hb => by rw [Mem.val_allocate_ne (by cxx_omega), hfS1 b (by cxx_omega) (by cxx_omega), hN0 b hb]
    have hT2 : (S1.allocate CppClass.yabil.bigint.BigInt.indeterminate).read (.loc S1.next []) =
        some CppClass.yabil.bigint.BigInt.indeterminate := by simp [Mem.read_loc, Mem.val_allocate]
    refine wp_consequence (fun _ S2 h2 => ?_) (fun _ _ h => h.elim)
      (ShiftProofs.shl_correct ob op S1.next [] ys sy K _ (Mem.wf_allocate hwfS1 _) (bigIntAt_frame hy hwf hS1)
        hwy.2.2 (by rw [Nat.div_eq_of_lt hkW]; cxx_omega) _ _ hT2 (by cxx_omega)
        (fun d hd e => by rw [vectorData_unique hd (vectorData_frame' hdy hob hS1)] at e; have := hdyl _ e; cxx_omega))
    obtain ⟨ws, sw, hw2, hww, htw, -, hkS2, hfrS2, -⟩ := h2
    have hwfS2 := hkS2.wf
    have hnS2 := hkS2.next_le
    have hfS2 := hkS2.val
    simp only [Mem.allocate_next] at hnS2 hfS2 hfrS2
    -- The values and sizes of the shifted operands.
    have hyv0 : value ys ≠ 0 := fun e => hy0 ((eq_nil_iff_val_eq_zero ys hwy.1).mpr e)
    have hpow : ∀ n : Nat, (2 : Int) ^ n = ((2 ^ n : Nat) : Int) := fun n => by simp
    have hvz : value zs = value xs * 2 ^ K.toNat := by
      rw [← natAbs_toInt zs sz, htz, Int.natAbs_mul, natAbs_toInt, hpow, Int.natAbs_natCast]
    have hvw : value ws = value ys * 2 ^ K.toNat := by
      rw [← natAbs_toInt ws sw, htw, Int.natAbs_mul, natAbs_toInt, hpow, Int.natAbs_natCast]
    have hw0 : ws ≠ [] := fun e => by
      rw [(eq_nil_iff_val_eq_zero ws hww.1).mp e] at hvw
      exact Nat.mul_ne_zero hyv0 (Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos _)) hvw.symm
    have hWn : W * ys.length = W * (ys.length - 1) + W := by rw [← Nat.mul_succ]; congr 1; cxx_omega
    have hlogw : (value ws).log2 = W * ys.length - 1 := by
      rw [hvw, log2_mul_pow _ _ hyv0, log2_val ys hwy.1 hy0, hKn]; cxx_omega
    obtain ⟨hwlen, htopw⟩ := top_of_log2 ws hww.1 hw0 ys.length hlogw hpos
    have hzlen : zs.length ≤ xs.length + 1 := length_le_of_value_lt_pow zs hwz.1 _ (by
      rw [hvz, Nat.mul_succ, Nat.pow_add]
      exact Nat.mul_lt_mul_of_lt_of_le (value_lt xs) (Nat.pow_le_pow_right (by decide) (by cxx_omega)) (Nat.two_pow_pos _))
    -- The inner `divide` into the pair at `A`.
    obtain ⟨dz, hdzv⟩ := vectorAt_data hz1.1
    have hdzb : ∀ b, dz.block = some b → M1.next + 1 + 1 ≤ b ∧ b < S1.next := fun b hb =>
      ⟨by have := hfrS1 dz hdzv b hb; cxx_omega, vectorData_blk_lt hz1.1 hdzv hwfS1 b hb⟩
    obtain ⟨dw, hdwv⟩ := vectorAt_data hw2.1
    have hdwb : ∀ b, dw.block = some b → S1.next + 1 ≤ b ∧ b < S2.next := fun b hb =>
      ⟨hfrS2 dw hdwv b hb, vectorData_blk_lt hw2.1 hdwv hwfS2 b hb⟩
    have hS21 : ∀ b, b < S1.next → S2.val b = S1.val b := fun b hb => by
      rw [hfS2 b (by cxx_omega) (by cxx_omega), Mem.val_allocate_ne (Nat.ne_of_lt hb)]
    have hz2 : bigIntAt S2 (M1.next + 1) [] zs sz := bigIntAt_frame hz1 hwfS1 hS21
    have hdzv2 : vectorData S2 (.loc (M1.next + 1) ([] ++ [0])) dz := vectorData_frame' hdzv (by cxx_omega) hS21
    have hL2 : ∀ b, b < m.next → S2.val b = m.val b := fun b hb => by
      rw [hS21 b (by cxx_omega), hfS1 b (by cxx_omega) (by cxx_omega), hN0 b hb]
    have hA2 : S2.read (.loc M1.next []) =
        some CppClass.std.«pair<yabil::bigint::BigInt, yabil::bigint::BigInt>».indeterminate := by
      rw [Mem.read_of_val_eq (hS21 _ (by cxx_omega)), Mem.read_of_val_eq (hfS1 _ (by cxx_omega) (by cxx_omega))]; exact hN0A
    refine wp_consequence (fun _ S3 h3 => ?_) (fun _ _ h => h.elim)
      (hspec (M1.next + 1) [] S1.next [] M1.next [] zs ws sz sw S2 hwfS2 hz2 hw2 hwz hww
        (by cxx_omega) (by cxx_omega) hw0 htopw _ _ _ _ hA2)
    obtain ⟨qs, rs, sq, sr, hq3, hr3, hwq, hwr, htq, htr, hwfS3, hnS3, hfS3, hfq3, hfr3, hap3, -⟩ := h3
    obtain ⟨dq, hdqv⟩ := vectorAt_data hq3.1
    obtain ⟨dr, hdrv⟩ := vectorAt_data hr3.1
    have hdqb : ∀ b, dq.block = some b → S2.next ≤ b ∧ b < S3.next := fun b hb =>
      ⟨hfq3 dq hdqv b hb, vectorData_blk_lt hq3.1 hdqv hwfS3 b hb⟩
    have hdrb : ∀ b, dr.block = some b → S2.next ≤ b ∧ b < S3.next := fun b hb =>
      ⟨hfr3 dr hdrv b hb, vectorData_blk_lt hr3.1 hdrv hwfS3 b hb⟩
    have hqr : ∀ b, dq.block = some b → dr.block ≠ some b := fun b hb => hap3 dq dr hdqv hdrv b hb
    -- `~BigInt()` of the two shifted operands.
    have hw3 : bigIntAt S3 S1.next [] ws sw := bigIntAt_congr hw2 (hfS3 _ (by cxx_omega) (by cxx_omega))
      (fun d hd b hb => by
        rw [vectorData_unique hd hdwv] at hb; have := hdwb b hb; exact hfS3 b (by cxx_omega) (by cxx_omega))
    have hdwv3 : vectorData S3 (.loc S1.next ([] ++ [0])) dw := vectorData_frame hdwv (fun b hb => by
      simp [Ptr.block] at hb; subst hb; exact hfS3 _ (by cxx_omega) (by cxx_omega))
    refine dtor_free_temp hwfS3 hw3
      (fun d hd e => by rw [vectorData_unique hd hdwv3] at e; have := hdwb _ e; cxx_omega) _ _
      (fun S4 hwfS4 hnS4 hfS4 => ?_)
    have hS43 : ∀ b, b ≠ S1.next → dw.block ≠ some b → S4.val b = S3.val b := fun b h1 h2 =>
      hfS4 b h1 (fun d hd e => by rw [vectorData_unique hd hdwv3] at e; exact h2 e)
    have hz3 : bigIntAt S3 (M1.next + 1) [] zs sz := bigIntAt_congr hz2 (hfS3 _ (by cxx_omega) (by cxx_omega))
      (fun d hd b hb => by
        rw [vectorData_unique hd hdzv2] at hb; have := hdzb b hb; exact hfS3 b (by cxx_omega) (by cxx_omega))
    have hdzv3 : vectorData S3 (.loc (M1.next + 1) ([] ++ [0])) dz := vectorData_frame hdzv2 (fun b hb => by
      simp [Ptr.block] at hb; subst hb; exact hfS3 _ (by cxx_omega) (by cxx_omega))
    have hz4 : bigIntAt S4 (M1.next + 1) [] zs sz := bigIntAt_congr hz3
      (hS43 _ (by cxx_omega) (fun e => by have := hdwb _ e; cxx_omega))
      (fun d hd b hb => by
        rw [vectorData_unique hd hdzv3] at hb; have := hdzb b hb
        exact hS43 b (by cxx_omega) (fun e => by have := hdwb _ e; cxx_omega))
    have hdzv4 : vectorData S4 (.loc (M1.next + 1) ([] ++ [0])) dz := vectorData_frame hdzv3 (fun b hb => by
      simp [Ptr.block] at hb; subst hb; exact hS43 _ (by cxx_omega) (fun e => by have := hdwb _ e; cxx_omega))
    refine wp_consequence (fun _ m' h => ⟨h.1, ?_⟩) (fun _ _ h => h)
      (dtor_free_temp hwfS4 hz4
        (fun d hd e => by rw [vectorData_unique hd hdzv4] at e; have := hdzb _ e; cxx_omega)
        (fun M => M.wf ∧ M.next = S4.next ∧ ∀ b, b ≠ M1.next + 1 →
          (∀ d, vectorData S4 (.loc (M1.next + 1) ([] ++ [0])) d → d.block ≠ some b) → M.val b = S4.val b) _
        (fun M' a b c => ⟨a, b, c⟩))
    obtain ⟨-, hwfS5, hnS5, hfS5⟩ := h
    generalize m'.deallocate (M1.next + 1) = S5 at hwfS5 hnS5 hfS5 ⊢
    have hS54 : ∀ b, b ≠ M1.next + 1 → dz.block ≠ some b → S5.val b = S4.val b := fun b h1 h2 =>
      hfS5 b h1 (fun d hd e => by rw [vectorData_unique hd hdzv4] at e; exact h2 e)
    -- Blocks the destructors keep: below `S1.next` but the operands' storages and `A + 1`, and the new ones.
    have hS53 : ∀ b, b ≠ M1.next + 1 → b ≠ S1.next → dz.block ≠ some b → dw.block ≠ some b →
        S5.val b = S3.val b := fun b h1 h2 h3 h4 => by rw [hS54 b h1 h3, hS43 b h2 h4]
    have hkeep : ∀ b, (b < m.next ∨ b = M1.next ∨ S2.next ≤ b) → S5.val b = S3.val b := fun b hb =>
      hS53 b (by cxx_omega) (by cxx_omega) (fun e => by have := hdzb _ e; cxx_omega) (fun e => by have := hdwb _ e; cxx_omega)
    have hL5 : ∀ b, b < m.next → S5.val b = m.val b := fun b hb => by
      rw [hkeep b (Or.inl hb), hfS3 b (by cxx_omega) (by cxx_omega), hL2 b hb]
    have hr5 : bigIntAt S5 M1.next ([] ++ [1]) rs sr := bigIntAt_congr hr3 (hkeep _ (Or.inr (Or.inl rfl)))
      (fun d hd b hb => by rw [vectorData_unique hd hdrv] at hb; exact hkeep b (Or.inr (Or.inr (hdrb b hb).1)))
    have hq5 : bigIntAt S5 M1.next ([] ++ [0]) qs sq := bigIntAt_congr hq3 (hkeep _ (Or.inr (Or.inl rfl)))
      (fun d hd b hb => by rw [vectorData_unique hd hdqv] at hb; exact hkeep b (Or.inr (Or.inr (hdqb b hb).1)))
    -- `remainder >> k` at `S5.next`.
    have hrv : value rs = value zs % value ws := by
      have h := congrArg Int.natAbs htr
      rw [natAbs_toInt, show toInt zs sz = signed sz (value zs) from rfl, show toInt ws sw = signed sw (value ws) from rfl,
        tmod_signed] at h
      rw [h]; unfold signed; split <;> simp only [Int.natAbs_neg, Int.natAbs_natCast]
    have hwpos : 0 < value ws := by rw [hvw]; exact Nat.mul_pos (Nat.pos_of_ne_zero hyv0) (Nat.two_pow_pos _)
    have hrlen : rs.length ≤ ws.length := length_le_of_value_lt_pow rs hwr.1 _
      (by rw [hrv]; exact Nat.lt_trans (Nat.mod_lt _ hwpos) (value_lt ws))
    have hS5a : ∀ b, b < S5.next → (S5.allocate CppClass.yabil.bigint.BigInt.indeterminate).val b = S5.val b :=
      fun b hb => Mem.val_allocate_ne (Nat.ne_of_lt hb)
    have hT3 : (S5.allocate CppClass.yabil.bigint.BigInt.indeterminate).read (.loc S5.next []) =
        some CppClass.yabil.bigint.BigInt.indeterminate := by simp [Mem.read_loc, Mem.val_allocate]
    have hnS53 : S5.next = S3.next := by cxx_omega
    have hdrv5 : vectorData (S5.allocate CppClass.yabil.bigint.BigInt.indeterminate)
        (.loc M1.next ([] ++ [1] ++ [0])) dr := vectorData_frame hdrv (fun b hb => by
      simp [Ptr.block] at hb; subst hb; rw [hS5a _ (by cxx_omega)]; exact hkeep _ (Or.inr (Or.inl rfl)))
    refine wp_consequence (fun _ S6 h6 => ?_) (fun _ _ h => h.elim)
      (ShiftProofs.shr_correct M1.next ([] ++ [1]) S5.next [] rs sr K _ (Mem.wf_allocate hwfS5 _)
        (bigIntAt_frame hr5 hwfS5 hS5a) hwr.2.2 (by cxx_omega) _ _ hT3 (by cxx_omega)
        (fun d hd e => by rw [vectorData_unique hd hdrv5] at e; have := hdrb _ e; cxx_omega))
    obtain ⟨us, su, hu6, hwu, htu, hr6, hwfS6, hnS6, hfS6, hfrS6, -⟩ := h6
    simp only [Mem.allocate_next] at hnS6 hfS6 hfrS6
    have hS65 : ∀ b, b < S5.next → S6.val b = S5.val b := fun b hb => by
      rw [hfS6 b (by cxx_omega) (by cxx_omega), hS5a b hb]
    have hL6 : ∀ b, b < m.next → S6.val b = m.val b := fun b hb => by rw [hS65 b (by cxx_omega), hL5 b hb]
    obtain ⟨du, hduv⟩ := vectorAt_data hu6.1
    have hdub : ∀ b, du.block = some b → S5.next + 1 ≤ b ∧ b < S6.next := fun b hb =>
      ⟨hfrS6 du hduv b hb, vectorData_blk_lt hu6.1 hduv hwfS6 b hb⟩
    -- `return {quotient, remainder >> k}`: copy the quotient, move the shifted remainder.
    have hq6 : bigIntAt S6 M1.next ([] ++ [0]) qs sq := bigIntAt_frame hq5 hwfS5 hS65
    have hdqv6 : vectorData S6 (.loc M1.next ([] ++ [0] ++ [0])) dq := vectorData_frame hdqv (fun b hb => by
      simp [Ptr.block] at hb; subst hb; rw [hS65 _ (by cxx_omega)]; exact hkeep _ (Or.inr (Or.inl rfl)))
    refine wp_consequence (fun _ S7 h7 => ?_) (fun _ _ h => h.elim)
      (pair_ctor_copy_move_bigint_correct rb rp M1.next ([] ++ [0]) S5.next qs us sq su S6 hwfS6 a0 a1 c0 c1
        (by rw [Mem.read_of_val_eq (hL6 rb hrb)]; exact hret) hq6 hu6 (by cxx_omega) (by cxx_omega)
        (fun d hd e => by rw [vectorData_unique hd hdqv6] at e; have := hdqb _ e; cxx_omega)
        (fun d hd e => by rw [vectorData_unique hd hduv] at e; have := hdub _ e; cxx_omega))
    obtain ⟨hq7, hu7, he7, hs7, hfc7, hvd7, hf7, hwfS7, hnS7, hp7⟩ := h7
    refine empty_dtor_free hwfS7 he7 hs7 _ _ (fun S8 hwfS8 hnS8 hfS8 => ?_)
    -- `~pair()` of `[quotient, remainder]`.
    have hS86 : ∀ b, b < S6.next → b ≠ rb → b ≠ S5.next → S8.val b = S6.val b := fun b h1 h2 h3 => by
      rw [hfS8 b h3, hf7 b h1 h2 h3]
    have hkeep8 : ∀ b, (b = M1.next ∨ S2.next ≤ b ∧ b < S3.next) → S8.val b = S6.val b := fun b hb =>
      hS86 b (by cxx_omega) (by cxx_omega) (by cxx_omega)
    have hq8 : vectorAt 64 S8 (.loc M1.next ([] ++ [0] ++ [0])) (qs.map Storable.toVal) :=
      vectorAt_congr hq6.1 hdqv6 (fun b hb => by simp [Ptr.block] at hb; subst hb; exact hkeep8 _ (Or.inl rfl))
        (fun b hb => hkeep8 b (Or.inr (hdqb b hb)))
    obtain ⟨dr6, hdrv6⟩ := vectorAt_data hr6.1
    have hdr6 : dr6 = dr := vectorData_unique hdrv6 (vectorData_frame hdrv5 (fun b hb => by
      simp [Ptr.block] at hb; subst hb; exact hfS6 _ (by cxx_omega) (by cxx_omega)))
    subst hdr6
    have hr8 : vectorAt 64 S8 (.loc M1.next ([] ++ [1] ++ [0])) (rs.map Storable.toVal) :=
      vectorAt_congr hr6.1 hdrv6 (fun b hb => by simp [Ptr.block] at hb; subst hb; exact hkeep8 _ (Or.inl rfl))
        (fun b hb => hkeep8 b (Or.inr (hdrb b hb)))
    have hA86 : S8.val M1.next = S6.val M1.next := hkeep8 _ (Or.inl rfl)
    have hap8 : StorageApart S8 (.loc M1.next ([] ++ [0] ++ [0])) (.loc M1.next ([] ++ [1] ++ [0])) := by
      refine fun d0 d1 h0 h1 b e => ?_
      rw [vectorData_unique h0 (vectorData_frame hdqv6 (fun b hb => by
        simp [Ptr.block] at hb; subst hb; exact hA86))] at e
      rw [vectorData_unique h1 (vectorData_frame hdrv6 (fun b hb => by
        simp [Ptr.block] at hb; subst hb; exact hA86))]
      exact hqr b e
    refine bigint_pair_dtor_free hwfS8 hq8 hr8 hap8 _ _ (fun S9 hwfS9 hnS9 hfS9 => ?_)
    have hdqv8 : vectorData S8 (.loc M1.next ([] ++ [0] ++ [0])) dq := vectorData_frame hdqv6 (fun b hb => by
      simp [Ptr.block] at hb; subst hb; exact hA86)
    have hdrv8 : vectorData S8 (.loc M1.next ([] ++ [1] ++ [0])) dr6 := vectorData_frame hdrv6 (fun b hb => by
      simp [Ptr.block] at hb; subst hb; exact hA86)
    have hS97 : ∀ b, b ≠ M1.next → b ≠ S5.next → ¬ (S2.next ≤ b ∧ b < S3.next) → S9.val b = S7.val b :=
      fun b h1 h2 h3 => by
        rw [hfS9 b h1 (fun d hd e => by rw [vectorData_unique hd hdqv8] at e; exact h3 (hdqb b e))
          (fun d hd e => by rw [vectorData_unique hd hdrv8] at e; exact h3 (hdrb b e)), hfS8 b h2]
    -- The final pair and the values.
    obtain ⟨dc, hdcv⟩ := vectorAt_data hq7.1
    have hdcb : ∀ b, dc.block = some b → S6.next ≤ b := hfc7 dc hdcv
    have hduv7 := hvd7 du hduv
    have hrb9 : S9.val rb = S7.val rb := hS97 _ (by cxx_omega) (by cxx_omega) (by cxx_omega)
    have hdcv9 : vectorData S9 (.loc rb (rp ++ [0] ++ [0])) dc := vectorData_frame hdcv (fun b hb => by
      simp [Ptr.block] at hb; subst hb; exact hrb9)
    have hduv9 : vectorData S9 (.loc rb (rp ++ [1] ++ [0])) du := vectorData_frame hduv7 (fun b hb => by
      simp [Ptr.block] at hb; subst hb; exact hrb9)
    have htmod : signed sr (value rs) = (toInt xs sx).tmod (toInt ys sy) * 2 ^ K.toNat := by
      rw [show signed sr (value rs) = toInt rs sr from rfl, htr, htz, htw, tmod_scale]
    refine ⟨qs, us, sq, su, bigIntAt_congr hq7 hrb9 (fun d hd b hb => ?_),
      bigIntAt_congr hu7 hrb9 (fun d hd b hb => ?_),
      hwq, hwu, by rw [htq, htz, htw, tdiv_scale], by rw [htu]; exact signed_div_pow _ sr hwr.2.2 _ _ htmod,
      hwfS9, by cxx_omega, fun b hb hbr => ?_, fun d hd b e => ?_, fun d hd b e => ?_, fun d0 d1 h0 h1 b e => ?_,
      fun q hq => by rw [Mem.read_of_val_eq hrb9, hp7 q hq, Mem.read_of_val_eq (hL6 rb hrb)]⟩
    · rw [vectorData_unique hd hdcv] at hb; have := hdcb b hb; exact hS97 b (by cxx_omega) (by cxx_omega) (by cxx_omega)
    · rw [vectorData_unique hd hduv7] at hb; have := hdub b hb; exact hS97 b (by cxx_omega) (by cxx_omega) (by cxx_omega)
    · rw [hS97 b (by cxx_omega) (by cxx_omega) (by cxx_omega), hf7 b (by cxx_omega) hbr (by cxx_omega), hL6 b hb]
    · rw [vectorData_unique hd hdcv9] at e; have := hdcb b e; cxx_omega
    · rw [vectorData_unique hd hduv9] at e; have := hdub b e; cxx_omega
    · rw [vectorData_unique h0 hdcv9] at e; rw [vectorData_unique h1 hduv9]
      intro e'; have := hdcb b e; have := hdub b e'; cxx_omega
  -- Normalized divisor: `div_unsigned(data, other.data)` and the signs.
  have htop : 2 ^ (W - 1) ≤ (ys.getLast hy0).toNat := by simpa using hnf
  cxx_unfold_classes
  cxx_unfold_classes
  simp only [Ptr.field_loc, Mem.allocate_next]
  obtain ⟨dx, hdx⟩ := vectorAt_data hx.1
  obtain ⟨dy, hdy⟩ := vectorAt_data hy.1
  have hdxl := vectorData_blk_lt hx.1 hdx hwf
  have hdyl := vectorData_blk_lt hy.1 hdy hwf
  -- `span(data)` at `A + 1`, `span(other.data)` at `A + 2`, `div_unsigned` into the pair `arg_1` at `A`.
  have hN0 : ∀ b, b < m.next → ((M1.allocate PAIR).allocate SPN).val b = m.val b := fun b hb => by
    rw [Mem.val_allocate_ne (by simp; cxx_omega), Mem.val_allocate_ne (by cxx_omega), hfr1 b hb]
  refine wp_span_ctor_vector (M1.next + 1) [] _ xs _
    (vectorAt_frame hx.1 hwf hN0) SPN (by simp [Mem.read_loc, Mem.val_allocate])
    (fun d hd e => by rw [vectorData_unique hd (vectorData_frame' hdx htb hN0)] at e; have := hdxl _ e; cxx_omega) _ _
    (fun P1 d1 hs1 hd1 hcP1 => ?_)
  have hf1 := hcP1.val_ne
  have hwfP1 := hcP1.wf (Mem.wf_allocate (Mem.wf_allocate hwf1 _) _)
  have hnP1 := hcP1.next_eq
  simp only [Mem.allocate_next] at hnP1
  rw [hnP1]
  have hP1 : ∀ b, b < m.next → (P1.allocate SPN).val b = m.val b := fun b hb => by
    rw [Mem.val_allocate_ne (by cxx_omega), hf1 b (by cxx_omega), hN0 b hb]
  refine wp_span_ctor_vector (M1.next + 1 + 1) [] _ ys _ (vectorAt_frame hy.1 hwf hP1) SPN
    (by simp [Mem.read_loc, Mem.val_allocate, hnP1])
    (fun d hd e => by rw [vectorData_unique hd (vectorData_frame' hdy hob hP1)] at e; have := hdyl _ e; cxx_omega) _ _
    (fun P2 d2 hs2 hd2 hcP2 => ?_)
  have hf2 := hcP2.val_ne
  have hwfP2 := hcP2.wf (Mem.wf_allocate hwfP1 _)
  have hnP2 := hcP2.next_eq
  simp only [Mem.allocate_next, hnP1] at hnP2
  have hP21 : ∀ b, b < P1.next → P2.val b = P1.val b := fun b hb => by
    rw [hf2 b (by cxx_omega), Mem.val_allocate_ne (Nat.ne_of_lt hb)]
  have hP2 : ∀ b, b < m.next → P2.val b = m.val b := fun b hb => by
    rw [hf2 b (by cxx_omega), hP1 b hb]
  have hA2 : P2.read (.loc M1.next []) = some PAIR := by
    rw [Mem.read_of_val_eq (hP21 _ (by cxx_omega)), Mem.read_of_val_eq (hf1 _ (by cxx_omega))]
    simp [Mem.read_loc, Mem.val_allocate]
  refine wp_consequence (fun _ P3 h3 => ?_) (fun _ _ h => h.elim)
    (div_unsigned_correct _ _ _ _ xs ys M1.next [] P2 hwfP2
      (spanAt_frame hs1 hwfP1 hP21) hs2 hxl hyl hy0 htop VEC VEC hA2)
  obtain ⟨qs, rs, hq3, hr3, hval3, hrlt3, hnq3, hwfP3, hnP3, hf3, hrl3, hdq3, hdr3, hap3⟩ := h3
  refine ⟨by rw [hf3 _ (by cxx_omega) (by cxx_omega)]; exact Mem.val_isSome_of_read hs2.1, ?_⟩
  refine ⟨by
    rw [Mem.val_deallocate_ne (by cxx_omega), hf3 _ (by cxx_omega) (by cxx_omega), hP21 _ (by cxx_omega)]
    exact Mem.val_isSome_of_read hs1.1, ?_⟩
  have hwfP4 : ((P3.deallocate (M1.next + 1 + 1)).deallocate (M1.next + 1)).wf :=
    Mem.wf_deallocate (Mem.wf_deallocate hwfP3 (by cxx_omega)) (by simp; cxx_omega)
  have hR4 : ∀ b, b ≠ M1.next + 1 → b ≠ M1.next + 1 + 1 →
      ((P3.deallocate (M1.next + 1 + 1)).deallocate (M1.next + 1)).val b = P3.val b := fun b h1 h2 => by
    rw [Mem.val_deallocate_ne h1, Mem.val_deallocate_ne h2]
  generalize hm4 : (P3.deallocate (M1.next + 1 + 1)).deallocate (M1.next + 1) = P4 at hwfP4 hR4 ⊢
  have hnP4 : P4.next = P3.next := by rw [← hm4]; simp
  have hP4 : ∀ b, b < m.next → P4.val b = m.val b := fun b hb => by
    rw [hR4 b (by cxx_omega) (by cxx_omega), hf3 b (by cxx_omega) (by cxx_omega), hP2 b hb]
  -- The three sign tests.
  have hx4 := bigIntAt_frame hx hwf hP4
  have hy4 := bigIntAt_frame hy hwf hP4
  refine is_negative_correct tb tp xs sx P4 hx4 hwx _ _ ?_
  refine is_negative_correct ob op ys sy P4 hy4 hwy _ _ ?_
  refine is_negative_correct tb tp xs sx P4 hx4 hwx _ _ ?_
  rw [neg_iff_sign xs sx hwx hx0', neg_iff_sign ys sy hwy hy0, quot_sign sx sy hwx.2.2 hwy.2.2]
  rw [rem_sign sx hwx.2.2]
  generalize hqg : (if (sx = 1) = (sy = 1) then (0 : BitVec 8) else 1) = qsg
  have hqsg : qsg = 0 ∨ qsg = 1 := by rw [← hqg]; split <;> simp
  -- `BigInt{std::move(q), quotient_sign}` at `P4.next`.
  have hdis : PathDisjoint ([] ++ [0]) ([] ++ [1]) := PathDisjoint.append_singleton (by decide)
  obtain ⟨dq, hdqv⟩ := vectorAt_data hq3
  obtain ⟨dr, hdrv⟩ := vectorAt_data hr3
  have hdqb : ∀ b, dq.block = some b → M1.next + 1 + 1 + 1 ≤ b ∧ b < P4.next := fun b hb =>
    ⟨by have := hdq3 dq hdqv b hb; cxx_omega, by have := vectorData_blk_lt hq3 hdqv hwfP3 b hb; cxx_omega⟩
  have hdrb : ∀ b, dr.block = some b → M1.next + 1 + 1 + 1 ≤ b ∧ b < P4.next := fun b hb =>
    ⟨by have := hdr3 dr hdrv b hb; cxx_omega, by have := vectorData_blk_lt hr3 hdrv hwfP3 b hb; cxx_omega⟩
  have hqr : ∀ b, dq.block = some b → dr.block ≠ some b := fun b hb => hap3 dq dr hdqv hdrv b hb
  have hR4a : ∀ b, b < P4.next → b ≠ M1.next + 1 → b ≠ M1.next + 1 + 1 →
      (P4.allocate BIG).val b = P3.val b := fun b h0 h1 h2 => by rw [Mem.val_allocate_ne (Nat.ne_of_lt h0), hR4 b h1 h2]
  have hq4 : vectorAt 64 (P4.allocate BIG) (.loc M1.next ([] ++ [0])) (qs.map Storable.toVal) :=
    vectorAt_congr hq3 hdqv
      (fun b hb => by simp [Ptr.block] at hb; subst hb; exact hR4a _ (by cxx_omega) (by cxx_omega) (by cxx_omega))
      (fun b hb => by have := hdqb b hb; exact hR4a _ (by cxx_omega) (by cxx_omega) (by cxx_omega))
  have hdq4 : vectorData (P4.allocate BIG) (.loc M1.next ([] ++ [0])) dq := vectorData_frame hdqv (fun b hb => by
    simp [Ptr.block] at hb; subst hb; exact hR4a _ (by cxx_omega) (by cxx_omega) (by cxx_omega))
  have hdr4 : vectorData (P4.allocate BIG) (.loc M1.next ([] ++ [1])) dr := vectorData_frame hdrv (fun b hb => by
    simp [Ptr.block] at hb; subst hb; exact hR4a _ (by cxx_omega) (by cxx_omega) (by cxx_omega))
  have hr4 : vectorAt 64 (P4.allocate BIG) (.loc M1.next ([] ++ [1])) (rs.map Storable.toVal) :=
    vectorAt_congr hr3 hdrv
      (fun b hb => by simp [Ptr.block] at hb; subst hb; exact hR4a _ (by cxx_omega) (by cxx_omega) (by cxx_omega))
      (fun b hb => by have := hdrb b hb; exact hR4a _ (by cxx_omega) (by cxx_omega) (by cxx_omega))
  refine wp_consequence (fun _ P5 h5 => ?_) (fun _ _ h => h.elim)
    (ctor_vector_sign_paths P4.next [] M1.next ([] ++ [0]) qs qsg (P4.allocate BIG) (Mem.wf_allocate hwfP4 _) VEC
      .indeterminate (by simp [Mem.read_loc, Mem.val_allocate]) hq4 (by cxx_omega)
      (fun d hd e => by rw [vectorData_unique hd hdq4] at e; have := hdqb _ e; cxx_omega))
  obtain ⟨q1, hq1v, hq1s, hq1val, hq1n, he5, hkP5, hd5, hp5, -⟩ := h5
  have hwfP5 := hkP5.wf
  have hnP5 := hkP5.next_le
  have hf5 := OperatorPlusProofs.movedBlocks_val hkP5
  simp only [Mem.allocate_next] at hnP5 hf5
  have hM5 : ∀ b, b < P4.next → b ≠ M1.next → dq.block ≠ some b → P5.val b = P4.val b :=
    fun b h1 h2 h3 => by
    rw [hf5 b (by cxx_omega) (by cxx_omega) h2 (fun d hd e => by rw [vectorData_unique hd hdq4] at e; exact h3 e),
      Mem.val_allocate_ne (Nat.ne_of_lt h1)]
  -- `BigInt{std::move(r), sign}` at `P5.next`.
  have hr5 : vectorAt 64 (P5.allocate BIG) (.loc M1.next ([] ++ [1])) (rs.map Storable.toVal) :=
    vectorAt_of_read hr4 hdr4 (by rw [Mem.read_of_val_eq (Mem.val_allocate_ne (by cxx_omega)), hp5 _ hdis])
      (fun b hb => by
        have := hdrb b hb
        rw [Mem.val_allocate_ne (by cxx_omega), hM5 b (by cxx_omega) (by cxx_omega) (fun e => hqr b e hb), Mem.val_allocate_ne (by cxx_omega)])
  have hdr5 : vectorData (P5.allocate BIG) (.loc M1.next ([] ++ [1])) dr := by
    have h := hdr4; unfold vectorData at h ⊢; simp only [Ptr.field_loc] at h ⊢
    rw [Mem.read_of_val_eq (Mem.val_allocate_ne (by cxx_omega)), hp5 _ (PathDisjoint.append_left hdis.symm 0).symm]; exact h
  refine wp_consequence (fun _ P6 h6 => ?_) (fun _ _ h => h.elim)
    (ctor_vector_sign_paths P5.next [] M1.next ([] ++ [1]) rs sx (P5.allocate BIG) (Mem.wf_allocate hwfP5 _) VEC
      .indeterminate (by simp [Mem.read_loc, Mem.val_allocate]) hr5 (by cxx_omega)
      (fun d hd e => by rw [vectorData_unique hd hdr5] at e; have := hdrb _ e; cxx_omega))
  obtain ⟨r1, hr1v, hr1s, hr1val, hr1n, he6, hkP6, hd6, hp6, -⟩ := h6
  have hwfP6 := hkP6.wf
  have hnP6 := hkP6.next_le
  have hf6 := OperatorPlusProofs.movedBlocks_val hkP6
  simp only [Mem.allocate_next] at hnP6 hf6
  have hM6 : ∀ b, b < P5.next → b ≠ M1.next → dr.block ≠ some b → P6.val b = P5.val b :=
    fun b h1 h2 h3 => by
    rw [hf6 b (by cxx_omega) (by cxx_omega) h2 (fun d hd e => by rw [vectorData_unique hd hdr5] at e; exact h3 e),
      Mem.val_allocate_ne (Nat.ne_of_lt h1)]
  have hlow6 : ∀ b, b < m.next → P6.val b = m.val b := fun b hb => by
    rw [hM6 b (by cxx_omega) (by cxx_omega) (fun e => by have := hdrb _ e; cxx_omega),
      hM5 b (by cxx_omega) (by cxx_omega) (fun e => by have := hdqb _ e; cxx_omega), hP4 b hb]
  have hdq6 : vectorData P6 (.loc P4.next ([] ++ [0])) dq := vectorData_frame (hd5 dq hdq4) (fun b hb => by
    simp [Ptr.block] at hb; subst hb; exact hM6 _ (by cxx_omega) (by cxx_omega) (fun e => by have := hdrb _ e; cxx_omega))
  have hdr6 : vectorData P6 (.loc P5.next ([] ++ [0])) dr := hd6 dr hdr5
  have hq6 : bigIntAt P6 P4.next [] q1 (if q1 = [] then 0 else qsg) :=
    bigIntAt_congr ⟨hq1v, hq1s⟩ (hM6 _ (by cxx_omega) (by cxx_omega) (fun e => by have := hdrb _ e; cxx_omega))
      (fun d hd b hb => by
        rw [vectorData_unique hd (hd5 dq hdq4)] at hb
        have := hdqb b hb; exact hM6 b (by cxx_omega) (by cxx_omega) (fun e => hqr b hb e))
  -- `return {quotient, remainder}` (moved), the two temporaries' and `arg_1`'s destructors.
  refine wp_consequence (fun _ P7 h7 => ?_) (fun _ _ h => h.elim)
    (pair_ctor_move_move_correct rb rp P4.next P5.next q1 r1 _ _ P6 hwfP6 a0 a1 c0 c1
      (by rw [Mem.read_of_val_eq (hlow6 rb hrb)]; exact hret) hq6 ⟨hr1v, hr1s⟩ (by cxx_omega) (by cxx_omega) (by cxx_omega)
      (fun d hd => by
        rw [vectorData_unique hd hdq6]
        exact ⟨fun e => by have := hdqb _ e; cxx_omega, fun e => by have := hdqb _ e; cxx_omega⟩)
      (fun d hd => by
        rw [vectorData_unique hd hdr6]
        exact ⟨fun e => by have := hdrb _ e; cxx_omega, fun e => by have := hdrb _ e; cxx_omega⟩))
  obtain ⟨hq7, hr7, he7a, he7b, hs7a, hs7b, hvd0, hvd1, hf7, hwfP7, hnP7, hp7⟩ := h7
  refine empty_dtor_free hwfP7 he7b hs7b _ _ (fun P8 hwfP8 hnP8 hf8 => ?_)
  have h87 : P8.val P4.next = P7.val P4.next := hf8 _ (by cxx_omega)
  refine empty_dtor_free hwfP8 (by rw [Mem.read_of_val_eq h87]; exact he7a)
    (by rw [Mem.read_of_val_eq h87]; exact hs7a) _ _ (fun P9 hwfP9 hnP9 hf9 => ?_)
  have hA9 : P9.val M1.next = P6.val M1.next := by
    rw [hf9 _ (by cxx_omega), hf8 _ (by cxx_omega), hf7 _ (by cxx_omega) (by cxx_omega) (by cxx_omega)]
  have he9a : P9.read (.loc M1.next ([] ++ [0])) = some (.struct [.ptr .null, .bv 64 0, .bv 64 0]) := by
    rw [Mem.read_of_val_eq hA9, hp6 _ hdis.symm, Mem.read_of_val_eq (Mem.val_allocate_ne (by cxx_omega))]; exact he5
  have he9b : P9.read (.loc M1.next ([] ++ [1])) = some (.struct [.ptr .null, .bv 64 0, .bv 64 0]) := by
    rw [Mem.read_of_val_eq hA9]; exact he6
  refine pair_dtor_free hwfP9 (vectorAt_empty_of_read he9a) (vectorAt_empty_of_read he9b)
    (fun d0 d1 h0 h1 b hb e => by rw [vectorData_null_block he9a h0] at hb; simp at hb) _ _
    (fun P10 hwfP10 hnP10 hf10 => ?_)
  have hf107 : ∀ b, b ≠ M1.next → b ≠ P4.next → b ≠ P5.next → P10.val b = P7.val b := fun b h1 h2 h3 => by
    rw [hf10 b h1 (fun d hd e => by rw [vectorData_null_block he9a hd] at e; simp at e)
      (fun d hd e => by rw [vectorData_null_block he9b hd] at e; simp at e), hf9 b h2, hf8 b h3]
  have hdq10 : vectorData P10 (.loc rb (rp ++ [0] ++ [0])) dq := vectorData_frame (hvd0 dq hdq6) (fun b hb => by
    simp [Ptr.block] at hb; subst hb; exact hf107 _ (by cxx_omega) (by cxx_omega) (by cxx_omega))
  have hdr10 : vectorData P10 (.loc rb (rp ++ [1] ++ [0])) dr := vectorData_frame (hvd1 dr hdr6) (fun b hb => by
    simp [Ptr.block] at hb; subst hb; exact hf107 _ (by cxx_omega) (by cxx_omega) (by cxx_omega))
  -- The values: `|x| = q |y| + r`, `r < |y|`, and the signs of the truncated division.
  obtain ⟨hwq1, htq1⟩ := ctor_sign_value q1 qsg hqsg hq1n
  obtain ⟨hwr1, htr1⟩ := ctor_sign_value r1 sx hwx.2.2 hr1n
  have hypos : 0 < value ys := Nat.pos_of_ne_zero (fun e => hy0 ((eq_nil_iff_val_eq_zero ys hwy.1).mpr e))
  have hdiv : value xs / value ys = value qs := by
    rw [hval3, Nat.add_comm, Nat.add_mul_div_right _ _ hypos, Nat.div_eq_of_lt hrlt3, Nat.zero_add]
  have hmod : value xs % value ys = value rs := by
    rw [hval3, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrlt3]
  refine ⟨q1, r1, _, _, bigIntAt_congr hq7 (hf107 _ (by cxx_omega) (by cxx_omega) (by cxx_omega)) (fun d hd b hb => ?_),
    bigIntAt_congr hr7 (hf107 _ (by cxx_omega) (by cxx_omega) (by cxx_omega)) (fun d hd b hb => ?_), hwq1, hwr1, ?_, ?_,
    hwfP10, by cxx_omega, fun b hb hbr => ?_, fun d hd b e => ?_, fun d hd b e => ?_, fun d0 d1 h0 h1 b e => ?_,
    fun q hq => by
      rw [Mem.read_of_val_eq (hf107 rb (by cxx_omega) (by cxx_omega) (by cxx_omega)), hp7 q hq,
        Mem.read_of_val_eq (hlow6 rb hrb)]⟩
  · rw [vectorData_unique hd (hvd0 dq hdq6)] at hb; have := hdqb b hb
    exact hf107 b (by cxx_omega) (by cxx_omega) (by cxx_omega)
  · rw [vectorData_unique hd (hvd1 dr hdr6)] at hb; have := hdrb b hb
    exact hf107 b (by cxx_omega) (by cxx_omega) (by cxx_omega)
  · rw [htq1, hq1val, ← hdiv, ← hqg]; exact (tdiv_signed sx sy _ _).symm
  · rw [htr1, hr1val, ← hmod]; exact (tmod_signed sx sy _ _).symm
  · rw [hf107 b (by cxx_omega) (by cxx_omega) (by cxx_omega), hf7 b hbr (by cxx_omega) (by cxx_omega), hlow6 b hb]
  · rw [vectorData_unique hd hdq10] at e; have := hdqb b e; cxx_omega
  · rw [vectorData_unique hd hdr10] at e; have := hdrb b e; cxx_omega
  · rw [vectorData_unique h0 hdq10] at e; rw [vectorData_unique h1 hdr10]; exact hqr b e

/-- **`x.divide(y)` for a normalized divisor** (the top bit of `y`'s top limb set): the truncated quotient and
remainder (`div_unsigned` and the signs). -/
theorem divide_normalized_correct : DivideNormSpec := by
  intro tb tp ob op rb rp xs ys sx sy m hwf hx hy hwx hwy hxl hyl hy0 htop a0 a1 c0 c1 hret
  exact divide_core tb tp ob op rb rp xs ys sx sy m hwf hx hy hwx hwy hxl hyl hy0 a0 a1 c0 c1 hret
    (fun h => absurd htop h)

/-- **`x.divide(y)`** (`std::pair<BigInt, BigInt>`) for `y ≠ 0`: the pair `ret` holds
`x / y` and `x % y` of C++ (the quotient truncated towards zero, the remainder with the sign of `x`), canonical, in
fresh storages; among the existing blocks only `ret`'s changes, and the rest of `ret`'s block (the paths disjoint from
`rp`) reads the same. A divisor whose top bit is clear is shifted left by
`countl_zero` of its top limb (with the dividend), divided by the normalized case, and the remainder shifted back. -/
theorem divide_correct (tb : Nat) (tp : List Nat) (ob : Nat)
    (op : List Nat) (rb : Nat) (rp : List Nat) (xs ys : List (BitVec W)) (sx sy : BitVec 8) (m : Mem) (hwf : m.wf)
    (hx : bigIntAt m tb tp xs sx) (hy : bigIntAt m ob op ys sy) (hwx : WellFormed xs sx) (hwy : WellFormed ys sy)
    (hxl : xs.length < 2 ^ 53) (hyl : ys.length < 2 ^ 53) (hy0 : ys ≠ [])
    (a0 a1 c0 c1 : Val) (hret : m.read (.loc rb rp) = some (.struct [.struct [a0, a1], .struct [c0, c1]])) :
    wpOk (Cpp.yabil.bigint.BigInt.divide (.loc tb tp) (.loc ob op) (.loc rb rp))
      (fun _ m' => DividePost xs ys sx sy rb rp m m') m :=
  divide_core tb tp ob op rb rp xs ys sx sy m hwf hx hy hwx hwy (by cxx_omega) (by cxx_omega) hy0
    a0 a1 c0 c1 hret (fun _ => ⟨hxl, hyl, divide_normalized_correct⟩)

end DivideProofs
