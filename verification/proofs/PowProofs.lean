/-
Proofs about `math::pow(number, n)` of libs/math/src/Math.cpp (from line 17) and its recursion `pow_recursive`, for
64- and 32-bit limbs. They live in the division area: `root` divides (`operator/`), whose proof needs the division chain.
-/
import Gen.Bigint
import CxxTactic
import PowModProofs

open Cxx CxxStd
namespace PowProofs
open BigIntBasics BigIntMembers CompareProofs CtorProofs DivideProofs Limbs OperatorMulProofs PowModProofs ShiftProofs
  SignParityProofs ThrowProofs

/-- Two new blocks. -/
def alloc2 (m : Mem) : Mem :=
  (m.allocate CppClass.yabil.bigint.BigInt.indeterminate).allocate CppClass.yabil.bigint.BigInt.indeterminate

theorem alloc2_facts (m : Mem) (hwf : m.wf) : (alloc2 m).wf ∧ (alloc2 m).next = m.next + 2 ∧
    (∀ b, b < m.next → (alloc2 m).val b = m.val b) ∧
    (∃ v0 v1, (alloc2 m).read (.loc m.next []) = some (.struct [v0, v1])) ∧
    (∃ v0 v1, (alloc2 m).read (.loc (m.next + 1) []) = some (.struct [v0, v1])) := by
  obtain ⟨v, s, hB⟩ := bigint_ind_eq
  unfold alloc2
  refine ⟨Mem.wf_allocate (Mem.wf_allocate hwf _) _, by simp,
    fun b hb => by rw [alloc_val _ _ b (by simp; cxx_omega), alloc_val _ _ b hb], ⟨v, s, ?_⟩, ⟨v, s, ?_⟩⟩
  · rw [alloc_read_old _ _ _ (by simp only [Mem.allocate_next]; cxx_omega)]
    simp [Mem.read_loc, hB]
  · simp [Mem.read_loc, hB]

/-- The size bound that `pow_recursive(x, n)` keeps: `|x|` and `|x|^(2n)` fit in fewer than `2^55` limbs. -/
def PowFits (A n : Nat) : Prop := A < 2 ^ (W * 2 ^ 55) ∧ A ^ (2 * n) < 2 ^ (W * 2 ^ 55)

theorem pow_le_pow_of_pos {A a b : Nat} (h : a ≤ b) (hab : 0 < a ∨ 0 < A) : A ^ a ≤ A ^ b := by
  rcases Nat.eq_zero_or_pos A with rfl | hA
  · rcases hab with ha | ha
    · simp [Nat.zero_pow ha, Nat.zero_pow (show 0 < b by cxx_omega)]
    · cxx_omega
  · exact Nat.pow_le_pow_right hA h

/-- The recursive call on `x * x` and `n / 2` keeps `PowFits`. -/
theorem PowFits.sq {A n : Nat} (h : PowFits A n) (hn : 1 ≤ n) : PowFits (A * A) (n / 2) := by
  refine ⟨Nat.lt_of_le_of_lt ?_ h.2, ?_⟩
  · rw [← Nat.pow_two]; exact pow_le_pow_of_pos (by cxx_omega) (Or.inl (by decide))
  · rw [← Nat.pow_two, ← Nat.pow_mul]
    rcases Nat.eq_zero_or_pos (n / 2) with h0 | h0
    · rw [h0, Nat.mul_zero, Nat.pow_zero]; exact Nat.one_lt_two_pow (by decide)
    · exact Nat.lt_of_le_of_lt (pow_le_pow_of_pos (by cxx_omega) (Or.inl (by cxx_omega))) h.2

/-- `A ^ (2 * (n / 2)) ≤ A ^ (2 * n)`, for the operand of the multiplication of the odd case. -/
theorem PowFits.half {A n : Nat} (h : PowFits A n) : A ^ (2 * (n / 2)) < 2 ^ (W * 2 ^ 55) := by
  rcases Nat.eq_zero_or_pos (n / 2) with h0 | h0
  · rw [h0, Nat.mul_zero, Nat.pow_zero]; exact Nat.one_lt_two_pow (by decide)
  · exact Nat.lt_of_le_of_lt (pow_le_pow_of_pos (by cxx_omega) (Or.inl (by cxx_omega))) h.2

theorem int_sq_pow (x : Int) : ∀ j : Nat, (x * x) ^ j = x ^ (2 * j)
  | 0 => by simp
  | j + 1 => by
    rw [Int.pow_succ, int_sq_pow x j, show 2 * (j + 1) = 2 * j + 1 + 1 by cxx_omega, Int.pow_succ, Int.pow_succ,
      Int.mul_assoc]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
/-- **`pow_recursive(number, n)`** for canonical `number` and `n ≥ 0` (`PowFits`): `number ^ n`
in `ret` (another block than `number`, outside its storage), with fresh storage. -/
theorem pow_recursive_correct (k : Nat) (xb : Nat) (xp : List Nat) (nb : Nat)
    (np : List Nat) (rb : Nat) (rp : List Nat) (xs ns : List (BitVec W)) (sx : BitVec 8) (m : Mem) (hwf : m.wf)
    (hx : bigIntAt m xb xp xs sx) (hn : bigIntAt m nb np ns 0) (hwx : WellFormed xs sx) (hwn : WellFormed ns 0)
    (hk : value ns ≤ k) (hfit : PowFits (value xs) (value ns)) (hnl : ns.length < 2 ^ 60)
    (v0 v1 : Val) (hret : m.read (.loc rb rp) = some (.struct [v0, v1])) (hrx : rb ≠ xb)
    (hrsx : ∀ d, vectorData m (.loc xb (xp ++ [0])) d → d.block ≠ some rb) :
    wpOk (Cpp.yabil.math.anonymous.pow_recursive (.loc xb xp) (.loc nb np) (.loc rb rp))
      (fun _ m' => CtorPost m rb rp (toInt xs sx ^ value ns) m') m := by
  induction k using Nat.strongRecOn generalizing xb xp nb np rb rp xs ns sx m v0 v1 with
  | _ k ih =>
  rw [Cpp.yabil.math.anonymous.pow_recursive]
  cxx_vcgen
  have hxb : xb < m.next := Mem.blk_lt_of_read hwf hx.2
  have hrb : rb < m.next := Mem.blk_lt_of_read hwf hret
  have hxst : ∀ d, vectorData m (.loc xb (xp ++ [0])) d → ∀ c, d.block = some c → c < m.next := fun d hd c e =>
    vectorData_blk_lt hx.1 hd hwf c e
  have hW1 : 1 ≤ W := by simp [W, CppType.yabil.bigint.bigint_base_t.width]
  have hxl : xs.length ≤ 2 ^ 55 := length_le_of_value_lt_pow xs hwx.1 _ hfit.1
  -- `one_const(1)` at `O = m.next`
  refine wp_consequence (fun _ M1 h1 => ?_) (fun _ _ h => h.elim) (new_int_correct m hwf 1#32)
  obtain ⟨os, so, ⟨ho, hwf1, hn1, hf1, hs1⟩, hwo, hvo⟩ := h1
  have hvo1 : toInt os so = 1 := by rw [hvo]; decide
  have hx1 : bigIntAt M1 xb xp xs sx := bigIntAt_frame hx hwf hf1
  have hn1' : bigIntAt M1 nb np ns 0 := bigIntAt_frame hn hwf hf1
  have hret1 : M1.read (.loc rb rp) = some (.struct [v0, v1]) := by rw [Mem.read_of_val_eq (hf1 rb hrb)]; exact hret
  have oO1 : ObjIn M1 m.next os so (m.next + 1) M1.next := ⟨ho, fun d hd c hc =>
    ⟨hs1 c ⟨d, hd, hc⟩, vectorData_blk_lt ho.1 hd hwf1 c hc⟩⟩
  -- The end: `~BigInt()` of `one_const`, from a memory where only `ret` and blocks from `M1.next` changed.
  have finish : ∀ (M : Mem) (zs : List (BitVec W)) (sz : BitVec 8), M.wf → M1.next ≤ M.next →
      (∀ c, c < M1.next → c ≠ rb → M.val c = M1.val c) → bigIntAt M rb rp zs sz → WellFormed zs sz →
      toInt zs sz = toInt xs sx ^ value ns → (∀ d, vectorData M (.loc rb (rp ++ [0])) d → ∀ c, d.block = some c →
        M1.next ≤ c) → (∀ q, PathDisjoint rp q → M.read (.loc rb q) = m.read (.loc rb q)) →
      wp (Cpp.yabil.bigint.BigInt.dtor (.loc m.next []))
        (fun _ m' => (m'.val m.next).isSome = true ∧ CtorPost m rb rp (toInt xs sx ^ value ns) (m'.deallocate m.next))
        (fun _ _ => False) M := by
    intro M zs sz hwfM hnM hfM hzM hwz hvz hsM hpM
    refine wp_consequence (fun _ m' h => ⟨h.1, ?_⟩) (fun _ _ h => h)
      (dtor_band hwfM (oO1.keep (fun c hc => hfM c (by cxx_omega) (by cxx_omega))) (by cxx_omega) _)
    obtain ⟨hwf2, hn2, hf2⟩ := h.2
    have hrv : (m'.deallocate m.next).val rb = M.val rb := hf2 rb (by cxx_omega) (Or.inl (by cxx_omega))
    exact ⟨zs, sz, bigIntAt_congr hzM hrv (fun d hd c e => hf2 c (by have := hsM d hd c e; cxx_omega)
        (Or.inr (hsM d hd c e))), hwz, hvz, hwf2, by cxx_omega,
      fun b hb hne => by rw [hf2 b (by cxx_omega) (Or.inl (by cxx_omega)), hfM b (by cxx_omega) hne, hf1 b hb],
      fun d hd c e => by have := hsM d ((vectorData_iff hrv _ d).1 hd) c e; cxx_omega,
      fun q hq => by rw [Mem.read_of_val_eq hrv, hpM q hq]⟩
  refine is_zero_correct nb np ns M1 hn1'.1 _ _ ⟨fun hz => ?_, fun hz => ?_⟩
  · -- `n == 0`: `return one_const;`
    have hn0 : ns = [] := by simpa using hz
    refine wp_consequence (fun _ M2 h2 => ?_) (fun _ _ h => h.elim)
      (ctor_move_paths rb rp m.next [] os so M1 hwf1 ho v0 v1 hret1 (by cxx_omega)
        (fun d hd e => by have := hs1 rb ⟨d, hd, e⟩; cxx_omega))
    obtain ⟨hz2, he2, ⟨⟨-, hsg2⟩, -⟩, hvd2, hf2, hwf2, hn2, hpT2, -⟩ := h2
    refine wp_consequence (fun _ m3 h => ⟨h.1, ?_⟩) (fun _ _ h => h) (empty_dtor_free hwf2 he2 hsg2
      (fun M => M.wf ∧ M.next = M2.next ∧ ∀ b, b ≠ m.next → M.val b = M2.val b) _ (fun M a b c => ⟨a, b, c⟩))
    obtain ⟨hwf3, hn3, hf3⟩ := h.2
    obtain ⟨dO, hdO⟩ := vectorAt_data ho.1
    have hdret := hvd2 dO hdO
    have hrv : (m3.deallocate m.next).val rb = M2.val rb := hf3 rb (by cxx_omega)
    refine ⟨os, so, bigIntAt_congr hz2 hrv (fun d hd c e => hf3 c (by
        rw [vectorData_unique hd hdret] at e; have := hs1 c ⟨dO, hdO, e⟩; cxx_omega)), hwo,
      by rw [hvo1, hn0]; simp [value], hwf3, by cxx_omega, fun b hb hne => ?_, fun d hd c e => ?_,
      fun q hq => by rw [Mem.read_of_val_eq hrv, hpT2 q hq, Mem.read_of_val_eq (hf1 rb hrb)]⟩
    · rw [hf3 b (by cxx_omega), hf2 b hne (by cxx_omega), hf1 b hb]
    · rw [vectorData_unique ((vectorData_iff hrv _ d).1 hd) hdret] at e
      have := hs1 c ⟨dO, hdO, e⟩; cxx_omega
  have hns0 : ns ≠ [] := by simpa using hz
  have hN1 : 1 ≤ value ns := Nat.pos_of_ne_zero fun e => hns0 ((eq_nil_iff_val_eq_zero ns hwn.1).mpr e)
  refine wp_consequence (fun r M2 h2 => ?_) (fun _ _ h => h.elim)
    (CompareProofs.operator_eq_correct nb np m.next [] ns os 0 so M1 hn1' ho hwn hwo)
  obtain ⟨hiff, hM2⟩ := h2
  subst M2
  refine ⟨fun hr => ?_, fun hr => ?_⟩
  · -- `n == 1`: `return number;`
    have h1 : value ns = 1 := by
      have := hiff.1 hr; rw [hvo1, toInt_zero] at this; exact_mod_cast this
    refine wp_consequence (fun _ M2 h2 => ?_) (fun _ _ h => h.elim)
      (ctor_copy_paths rb rp xb xp xs sx M1 hwf1 hx1 v0 v1 hret1 hrx (fun d hd e => hrsx d
        ((vectorData_iff (hf1 xb hxb) _ d).1 hd) e))
    obtain ⟨hz2, hwf2, hn2, hf2, hs2, hp2⟩ := h2
    exact finish M2 xs sx hwf2 hn2 hf2 hz2 hwx (by rw [h1, Int.pow_one]) hs2
      (fun q hq => by rw [hp2 q hq, Mem.read_of_val_eq (hf1 rb hrb)])
  have hn2 : 2 ≤ value ns := by
    have : ¬ value ns = 1 := fun h => hr (hiff.2 (by rw [hvo1, toInt_zero, h]; rfl))
    cxx_omega
  have hxs1 : ∀ d, vectorData M1 (.loc xb (xp ++ [0])) d → ∀ c, d.block = some c → c < m.next := fun d hd c e =>
    hxst d ((vectorData_iff (hf1 xb hxb) _ d).1 hd) c e
  have hnst : ∀ d, vectorData M1 (.loc nb (np ++ [0])) d → ∀ c, d.block = some c → c < m.next := fun d hd c e =>
    vectorData_blk_lt hn.1 ((vectorData_iff (hf1 nb (Mem.blk_lt_of_read hwf hn.2)) _ d).1 hd) hwf c e
  have hnb : nb < m.next := Mem.blk_lt_of_read hwf hn.2
  have hA1 := alloc_val M1 CppClass.yabil.bigint.BigInt.indeterminate
  have hval_sq : ∀ (zs : List (BitVec W)) (sz : BitVec 8), WellFormed zs sz →
      toInt zs sz = toInt xs sx * toInt xs sx → value zs = value xs * value xs := fun zs sz hw h => by
    have := congrArg Int.natAbs h
    rw [natAbs_toInt, Int.natAbs_mul, natAbs_toInt] at this; exact this
  have hfit2 := hfit.sq (by cxx_omega)
  refine SignParityProofs.is_even_correct nb np ns 0 M1 hn1' _ _ ⟨fun hev => ?_, fun hodd => ?_⟩
  · -- even: `return pow_recursive(number * number, n >> 1);`
    have hev' : value ns % 2 = 0 := by
      have := hev; simp only [toInt_zero, decide_eq_true_eq] at this; cxx_omega
    obtain ⟨u0, u1, hu⟩ := alloc_bigint_read M1
    have hfA : ∀ b, b < m.next → (M1.allocate CppClass.yabil.bigint.BigInt.indeterminate).val b = m.val b :=
      fun b hb => by rw [hA1 b (by cxx_omega), hf1 b hb]
    refine wp_consequence (fun _ M2 h2 => ?_) (fun _ _ h => h.elim)
      (operator_mul_correct xb xp xb xp M1.next [] xs xs sx sx _ (Mem.wf_allocate hwf1 _)
        (bigIntAt_frame hx1 hwf1 hA1) (bigIntAt_frame hx1 hwf1 hA1) hwx.2.2 hwx.2.2 (by cxx_omega) (by cxx_omega) u0 u1 hu
        (by cxx_omega) (by cxx_omega)
        (fun d hd e => by have := hxs1 d ((vectorData_iff (hA1 xb (by cxx_omega)) _ d).1 hd) _ e; cxx_omega)
        (fun d hd e => by have := hxs1 d ((vectorData_iff (hA1 xb (by cxx_omega)) _ d).1 hd) _ e; cxx_omega))
    obtain ⟨zs, sz, hz2, hwz, hvz, hx2, -, hwf2, hn2', hf2, hs2, -⟩ := h2
    simp only [Mem.allocate_next] at hn2' hf2 hs2
    have hk2 : ∀ b, b < M1.next → M2.val b = M1.val b := fun b hb => by
      rw [hf2 b (by cxx_omega) (by cxx_omega), hA1 b hb]
    have hvz' := hval_sq zs sz hwz hvz
    obtain ⟨w0, w1, hw⟩ := alloc_bigint_read M2
    have hA2 := alloc_val M2 CppClass.yabil.bigint.BigInt.indeterminate
    refine wp_consequence (fun _ M3 h3 => ?_) (fun _ _ h => h.elim)
      (shr_correct nb np M2.next [] ns 0 (1#64) _ (Mem.wf_allocate hwf2 _)
        (bigIntAt_frame (bigIntAt_frame hn1' hwf1 hk2) hwf2 hA2) (Or.inl rfl) hnl w0 w1 hw (by cxx_omega)
        (fun d hd e => by
          have := hnst d ((vectorData_iff ((hA2 nb (by cxx_omega)).trans (hk2 nb (by cxx_omega))) _ d).1 hd) _ e; cxx_omega))
    obtain ⟨q, sq, hq3, hwq, hvq, -, hwf3, hn3, hf3, hs3, -⟩ := h3
    simp only [Mem.allocate_next] at hn3 hf3 hs3
    have hsq : sq = 0 := sign_zero_of_nonneg q sq hwq (by rw [hvq]; simp; cxx_omega)
    subst hsq
    have hvq' : value q = value ns / 2 := by rw [toInt_zero] at hvq; simp at hvq; exact_mod_cast hvq
    have hk3 : ∀ b, b < M2.next → M3.val b = M2.val b := fun b hb => by
      rw [hf3 b (by cxx_omega) (by cxx_omega), hA2 b hb]
    have hk31 : ∀ b, b < m.next → M3.val b = m.val b := fun b hb => by
      rw [hk3 b (by cxx_omega), hk2 b (by cxx_omega), hf1 b hb]
    have hzl : zs.length ≤ 2 ^ 55 := length_le_of_value_lt_pow zs hwz.1 _ (by rw [hvz']; exact hfit2.1)
    refine wp_consequence (fun _ M4 h4 => ?_) (fun _ _ h => h.elim)
      (ih (value q) (by cxx_omega) M1.next [] M2.next [] rb rp zs q sz M3 hwf3
        (bigIntAt_frame hz2 hwf2 hk3) hq3 hwz hwq (Nat.le_refl _) (by rw [hvz', hvq']; exact hfit2)
        (by have := length_le_of_value_le q ns hwq.1 (by rw [hvq']; cxx_omega); cxx_omega) v0 v1
        (by rw [Mem.read_of_val_eq (hk31 rb hrb)]; exact hret) (by cxx_omega)
        (fun d hd e => by have := hs2 d ((vectorData_iff (hk3 _ (by cxx_omega)) _ d).1 hd) _ e; cxx_omega))
    obtain ⟨ys, sy, hy4, hwy, hvy, hwf4, hn4, hf4, hs4, hpath4⟩ := h4
    have o6 : ObjIn M4 M2.next q 0 (M2.next + 1) M3.next :=
      (show ObjIn M3 M2.next q 0 (M2.next + 1) M3.next from ⟨hq3, fun d hd c hc =>
        ⟨hs3 d hd c hc, vectorData_blk_lt hq3.1 hd hwf3 c hc⟩⟩).keep (fun c hc => hf4 c (by cxx_omega) (by cxx_omega))
    refine wp_consequence (fun _ m5 h => ⟨h.1, ?_⟩) (fun _ _ h => h) (dtor_band hwf4 o6 (by cxx_omega) _)
    obtain ⟨hwf5, hn5, hf5⟩ := h.2
    generalize m5.deallocate M2.next = M5 at hwf5 hn5 hf5 ⊢
    have o4 : ObjIn M5 M1.next zs sz (M1.next + 1) M2.next :=
      (((show ObjIn M2 M1.next zs sz (M1.next + 1) M2.next from ⟨hz2, fun d hd c hc =>
        ⟨hs2 d hd c hc, vectorData_blk_lt hz2.1 hd hwf2 c hc⟩⟩).keep (fun c hc => hk3 c (by cxx_omega))).keep
        (fun c hc => hf4 c (by cxx_omega) (by cxx_omega))).keep (fun c hc => hf5 c (by cxx_omega) (Or.inl (by cxx_omega)))
    refine wp_consequence (fun _ m6 h => ⟨h.1, ?_⟩) (fun _ _ h => h) (dtor_band hwf5 o4 (by cxx_omega) _)
    obtain ⟨hwf6, hn6, hf6⟩ := h.2
    generalize m6.deallocate M1.next = M6 at hwf6 hn6 hf6 ⊢
    have hrv : M6.val rb = M4.val rb := by
      rw [hf6 rb (by cxx_omega) (Or.inl (by cxx_omega)), hf5 rb (by cxx_omega) (Or.inl (by cxx_omega))]
    refine finish M6 ys sy hwf6 (by cxx_omega) (fun c hc hne => ?_) (bigIntAt_congr hy4 hrv (fun d hd c e => ?_)) hwy ?_
      (fun d hd c e => ?_) ?_
    · rw [hf6 c (by cxx_omega) (Or.inl (by cxx_omega)), hf5 c (by cxx_omega) (Or.inl (by cxx_omega)), hf4 c (by cxx_omega) hne,
        hk3 c (by cxx_omega), hk2 c hc]
    · have := hs4 d hd c e
      rw [hf6 c (by cxx_omega) (Or.inr (by cxx_omega)), hf5 c (by cxx_omega) (Or.inr (by cxx_omega))]
    · rw [hvy, hvz, int_sq_pow, hvq', Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hev')]
    · have := hs4 d ((vectorData_iff hrv _ d).1 hd) c e; cxx_omega
    · intro q hq; rw [Mem.read_of_val_eq hrv, hpath4 q hq, Mem.read_of_val_eq (hk31 rb hrb)]
  · -- odd: `return pow_recursive(number * number, n >> 1) * number;`
    have hodd' : value ns % 2 = 1 := by
      have := hodd; simp only [toInt_zero, decide_eq_true_eq] at this; cxx_omega
    simp only [Mem.allocate_next]
    rw [show (M1.allocate CppClass.yabil.bigint.BigInt.indeterminate).allocate
      CppClass.yabil.bigint.BigInt.indeterminate = alloc2 M1 from rfl]
    obtain ⟨hwfA, hnA, hfA, ⟨t0, t1, ht8⟩, ⟨u0, u1, hu⟩⟩ := alloc2_facts M1 hwf1
    generalize alloc2 M1 = A at hwfA hnA hfA ht8 hu ⊢
    have hfAm : ∀ b, b < m.next → A.val b = m.val b := fun b hb => by rw [hfA b (by cxx_omega), hf1 b hb]
    refine wp_consequence (fun _ M2 h2 => ?_) (fun _ _ h => h.elim)
      (operator_mul_correct xb xp xb xp (M1.next + 1) [] xs xs sx sx A hwfA
        (bigIntAt_frame hx1 hwf1 hfA) (bigIntAt_frame hx1 hwf1 hfA) hwx.2.2 hwx.2.2 (by cxx_omega) (by cxx_omega) u0 u1 hu
        (by cxx_omega) (by cxx_omega)
        (fun d hd e => by have := hxs1 d ((vectorData_iff (hfA xb (by cxx_omega)) _ d).1 hd) _ e; cxx_omega)
        (fun d hd e => by have := hxs1 d ((vectorData_iff (hfA xb (by cxx_omega)) _ d).1 hd) _ e; cxx_omega))
    obtain ⟨zs, sz, hz2, hwz, hvz, hx2, -, hwf2, hn2', hf2, hs2, -⟩ := h2
    have hk2 : ∀ b, b < A.next → b ≠ M1.next + 1 → M2.val b = A.val b := hf2
    have hvz' := hval_sq zs sz hwz hvz
    obtain ⟨w0, w1, hw⟩ := alloc_bigint_read M2
    have hA2 := alloc_val M2 CppClass.yabil.bigint.BigInt.indeterminate
    have hnv2 : (M2.allocate CppClass.yabil.bigint.BigInt.indeterminate).val nb = M1.val nb := by
      rw [hA2 nb (by cxx_omega), hk2 nb (by cxx_omega) (by cxx_omega), hfA nb (by cxx_omega)]
    refine wp_consequence (fun _ M3 h3 => ?_) (fun _ _ h => h.elim)
      (shr_correct nb np M2.next [] ns 0 (1#64) _ (Mem.wf_allocate hwf2 _)
        (bigIntAt_congr hn1' hnv2 (fun d hd c e => by
          have := hnst d hd c e
          rw [hA2 c (by cxx_omega), hk2 c (by cxx_omega) (by cxx_omega), hfA c (by cxx_omega)])) (Or.inl rfl) hnl w0 w1 hw
        (by cxx_omega) (fun d hd e => by have := hnst d ((vectorData_iff hnv2 _ d).1 hd) _ e; cxx_omega))
    obtain ⟨q, sq, hq3, hwq, hvq, -, hwf3, hn3, hf3, hs3, -⟩ := h3
    simp only [Mem.allocate_next] at hn3 hf3 hs3
    have hsq : sq = 0 := sign_zero_of_nonneg q sq hwq (by rw [hvq]; simp; cxx_omega)
    subst hsq
    have hvq' : value q = value ns / 2 := by rw [toInt_zero] at hvq; simp at hvq; exact_mod_cast hvq
    have hk3 : ∀ b, b < M2.next → M3.val b = M2.val b := fun b hb => by
      rw [hf3 b (by cxx_omega) (by cxx_omega), hA2 b hb]
    have hk31 : ∀ b, b < m.next → M3.val b = m.val b := fun b hb => by
      rw [hk3 b (by cxx_omega), hk2 b (by cxx_omega) (by cxx_omega), hfAm b hb]
    have hzl : zs.length ≤ 2 ^ 55 := length_le_of_value_lt_pow zs hwz.1 _ (by rw [hvz']; exact hfit2.1)
    have ht83 : M3.read (.loc M1.next []) = some (.struct [t0, t1]) := by
      rw [Mem.read_of_val_eq (hk3 _ (by cxx_omega)), Mem.read_of_val_eq (hk2 _ (by cxx_omega) (by cxx_omega))]; exact ht8
    refine wp_consequence (fun _ M4 h4 => ?_) (fun _ _ h => h.elim)
      (ih (value q) (by cxx_omega) (M1.next + 1) [] M2.next [] M1.next [] zs q sz M3 hwf3
        (bigIntAt_frame hz2 hwf2 hk3) hq3 hwz hwq (Nat.le_refl _) (by rw [hvz', hvq']; exact hfit2)
        (by have := length_le_of_value_le q ns hwq.1 (by rw [hvq']; cxx_omega); cxx_omega) t0 t1 ht83 (by cxx_omega)
        (fun d hd e => by have := hs2 d ((vectorData_iff (hk3 _ (by cxx_omega)) _ d).1 hd) _ e; cxx_omega))
    obtain ⟨ps, sp, hp4, hwp, hvp, hwf4, hn4, hf4, hs4, -⟩ := h4
    have hk41 : ∀ b, b < m.next → M4.val b = m.val b := fun b hb => by
      rw [hf4 b (by cxx_omega) (by cxx_omega), hk31 b hb]
    have hpv : value ps = value xs ^ (2 * (value ns / 2)) := by
      have := congrArg Int.natAbs hvp
      rw [natAbs_toInt, Int.natAbs_pow, natAbs_toInt, hvz', hvq', ← Nat.pow_two,
        ← Nat.pow_mul] at this
      exact this
    have hpl : ps.length ≤ 2 ^ 55 := length_le_of_value_lt_pow ps hwp.1 _ (by rw [hpv]; exact hfit.half)
    have hx4 : bigIntAt M4 xb xp xs sx := bigIntAt_frame hx hwf hk41
    refine wp_consequence (fun _ M5 h5 => ?_) (fun _ _ h => h.elim)
      (operator_mul_correct M1.next [] xb xp rb rp ps xs sp sx M4 hwf4 hp4 hx4 hwp.2.2 hwx.2.2
        (by cxx_omega) (by cxx_omega) v0 v1 (by rw [Mem.read_of_val_eq (hk41 rb hrb)]; exact hret) (by cxx_omega) hrx
        (fun d hd e => by have := hs4 d hd _ e; cxx_omega)
        (fun d hd e => hrsx d ((vectorData_iff (hk41 xb hxb) _ d).1 hd) e))
    obtain ⟨ys, sy, hy5, hwy, hvy, -, -, hwf5, hn5, hf5, hs5, hpath5⟩ := h5
    have o8 : ObjIn M5 M1.next ps sp M3.next M4.next :=
      (show ObjIn M4 M1.next ps sp M3.next M4.next from ⟨hp4, fun d hd c hc =>
        ⟨hs4 d hd c hc, vectorData_blk_lt hp4.1 hd hwf4 c hc⟩⟩).keep (fun c hc => hf5 c (by cxx_omega) (by cxx_omega))
    refine wp_consequence (fun _ m6 h => ⟨h.1, ?_⟩) (fun _ _ h => h) (dtor_band hwf5 o8 (by cxx_omega) _)
    obtain ⟨hwf6, hn6, hf6⟩ := h.2
    generalize m6.deallocate M1.next = M6 at hwf6 hn6 hf6 ⊢
    have o11 : ObjIn M6 M2.next q 0 (M2.next + 1) M3.next :=
      (((show ObjIn M3 M2.next q 0 (M2.next + 1) M3.next from ⟨hq3, fun d hd c hc =>
        ⟨hs3 d hd c hc, vectorData_blk_lt hq3.1 hd hwf3 c hc⟩⟩).keep (fun c hc => hf4 c (by cxx_omega) (by cxx_omega))).keep
        (fun c hc => hf5 c (by cxx_omega) (by cxx_omega))).keep (fun c hc => hf6 c (by cxx_omega) (Or.inl (by cxx_omega)))
    refine wp_consequence (fun _ m7 h => ⟨h.1, ?_⟩) (fun _ _ h => h) (dtor_band hwf6 o11 (by cxx_omega) _)
    obtain ⟨hwf7, hn7, hf7⟩ := h.2
    generalize m7.deallocate M2.next = M7 at hwf7 hn7 hf7 ⊢
    have o9 : ObjIn M7 (M1.next + 1) zs sz (M1.next + 2) M2.next :=
      (((((show ObjIn M2 (M1.next + 1) zs sz (M1.next + 2) M2.next from ⟨hz2, fun d hd c hc =>
        ⟨by have := hs2 d hd c hc; cxx_omega, vectorData_blk_lt hz2.1 hd hwf2 c hc⟩⟩).keep
        (fun c hc => hk3 c (by cxx_omega))).keep (fun c hc => hf4 c (by cxx_omega) (by cxx_omega))).keep
        (fun c hc => hf5 c (by cxx_omega) (by cxx_omega))).keep (fun c hc => hf6 c (by cxx_omega) (Or.inl (by cxx_omega)))).keep
        (fun c hc => hf7 c (by cxx_omega) (Or.inl (by cxx_omega)))
    refine wp_consequence (fun _ m8 h => ⟨h.1, ?_⟩) (fun _ _ h => h) (dtor_band hwf7 o9 (by cxx_omega) _)
    obtain ⟨hwf8, hn8, hf8⟩ := h.2
    generalize m8.deallocate (M1.next + 1) = M8 at hwf8 hn8 hf8 ⊢
    have hkD : ∀ c, c ≠ M1.next → c ≠ M1.next + 1 → c ≠ M2.next → (c < M1.next ∨ M4.next ≤ c) →
        M8.val c = M5.val c := fun c h1 h2 h3 h4 => by
      rw [hf8 c h2 (by cxx_omega), hf7 c h3 (by cxx_omega), hf6 c h1 (by cxx_omega)]
    have hrv : M8.val rb = M5.val rb := hkD rb (by cxx_omega) (by cxx_omega) (by cxx_omega) (Or.inl (by cxx_omega))
    refine finish M8 ys sy hwf8 (by cxx_omega) (fun c hc hne => ?_) (bigIntAt_congr hy5 hrv (fun d hd c e => ?_)) hwy ?_
      (fun d hd c e => ?_) ?_
    · rw [hkD c (by cxx_omega) (by cxx_omega) (by cxx_omega) (Or.inl hc), hf5 c (by cxx_omega) hne, hf4 c (by cxx_omega) (by cxx_omega),
        hk3 c (by cxx_omega), hk2 c (by cxx_omega) (by cxx_omega), hfA c hc]
    · have := hs5 d hd c e; exact hkD c (by cxx_omega) (by cxx_omega) (by cxx_omega) (Or.inr this)
    · rw [hvy, hvp, hvz, int_sq_pow, hvq', ← Int.pow_succ]
      congr 1; cxx_omega
    · have := hs5 d ((vectorData_iff hrv _ d).1 hd) c e; cxx_omega
    · intro q hq; rw [Mem.read_of_val_eq hrv, hpath5 q hq, Mem.read_of_val_eq (hk41 rb hrb)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
/-- **`math::pow(number, n)`** for canonical `number` and `n ≥ 0` (`PowFits`): `number ^ n` in `ret`
(another block than `number`, outside its storage), with fresh storage. -/
theorem pow_correct (xb : Nat) (xp : List Nat) (nb : Nat) (np : List Nat)
    (rb : Nat) (rp : List Nat) (xs ns : List (BitVec W)) (sx sn : BitVec 8) (m : Mem) (hwf : m.wf)
    (hx : bigIntAt m xb xp xs sx) (hn : bigIntAt m nb np ns sn) (hwx : WellFormed xs sx) (hwn : WellFormed ns sn)
    (hn0 : 0 ≤ toInt ns sn) (hfit : PowFits (value xs) (value ns)) (hnl : ns.length < 2 ^ 60)
    (v0 v1 : Val) (hret : m.read (.loc rb rp) = some (.struct [v0, v1])) (hrx : rb ≠ xb)
    (hrsx : ∀ d, vectorData m (.loc xb (xp ++ [0])) d → d.block ≠ some rb) :
    wpOk ((cxx_fn% yabil.math.pow : Ptr → Ptr → Ptr → CxxM Unit) (.loc xb xp) (.loc nb np) (.loc rb rp))
      (fun _ m' => CtorPost m rb rp (toInt xs sx ^ (toInt ns sn).toNat) m') m := by
  have hsn : sn = 0 := sign_zero_of_nonneg ns sn hwn hn0
  subst hsn
  rw [toInt_zero, Int.toNat_natCast]
  cxx_vcgen [cxx_fn% yabil.math.pow : Ptr → Ptr → Ptr → CxxM Unit, Cpp.yabil.bigint.BigInt.get_sign]
  -- `pow_recursive` into `ret`, then `set_sign(new_sign)` with the sign of the power.
  have tail : ∀ s' : BitVec 8, (s' = 0 ∨ s' = 1) → (s' = 0 → 0 ≤ toInt xs sx ^ value ns) →
      (s' = 1 → toInt xs sx ^ value ns ≤ 0) →
      wp (Cpp.yabil.math.anonymous.pow_recursive (.loc xb xp) (.loc nb np) (.loc rb rp))
        (fun _ m' => wp (Cpp.yabil.bigint.BigInt.set_sign (.loc rb rp) s')
          (fun _ m' => CtorPost m rb rp (toInt xs sx ^ value ns) m')
          (fun _ m' => wp (Cpp.yabil.bigint.BigInt.dtor (.loc rb rp)) (fun _ _ => False) (fun _ _ => False) m') m')
        (fun _ _ => False) m := by
    intro s' hs' h0 h1
    refine wp_consequence (fun _ M1 h => ?_) (fun _ _ h => h)
      (pow_recursive_correct (value ns) xb xp nb np rb rp xs ns sx m hwf hx hn hwx hwn (Nat.le_refl _) hfit
        hnl v0 v1 hret hrx hrsx)
    obtain ⟨ys, sy, hy, hwy, hvy, hwf1, hn1, hf1, hs1, hp1⟩ := h
    refine SignParityProofs.set_sign_correct rb rp ys sy M1 hy hwy hwf1 s' hs' _ _
      (fun M2 hy2 hwy2 hv2 hwf2 hn2 hf2 hd2 hp2 => ?_)
    have habs : (value ys : Int) = (toInt xs sx ^ value ns).natAbs := by rw [← hvy, natAbs_toInt]
    refine ⟨ys, _, hy2, hwy2, ?_, hwf2, by cxx_omega, fun b hb hne => by rw [hf2 b hne, hf1 b hb hne],
      fun d hd c e => ?_, fun q hq => by rw [hp2 q hq, hp1 q hq]⟩
    · rw [hv2, habs]
      rcases hs' with rfl | rfl
      · simp only [show ¬((0 : BitVec 8) = 1) by decide, ite_false]; have := h0 rfl; cxx_omega
      · simp only [ite_true]; have := h1 rfl; cxx_omega
    · obtain ⟨d1, hd1⟩ := vectorAt_data hy.1
      rw [vectorData_unique hd (hd2 d1 hd1)] at e
      exact hs1 d1 hd1 c e
  refine is_negative_correct nb np ns 0 m hn hwn _ _ ⟨fun h => absurd h (by simp [toInt]), fun _ => ?_⟩
  simp only [Ptr.field_loc]
  refine ⟨_, hx.2, sx, rfl, fun hs1 => ?_, fun hs1 => ?_⟩
  · -- `number < 0`: the sign is `Minus` for an odd `n`.
    have hsx : sx = 1 := by simpa using hs1
    have hneg : toInt xs sx = -(value xs : Int) := by rw [hsx]; simp [toInt]
    refine SignParityProofs.is_even_correct nb np ns 0 m hn _ _ ?_
    by_cases he : value ns % 2 = 0
    · have hd : decide (toInt ns 0 % 2 = 0) = true := by rw [toInt_zero]; simp; cxx_omega
      rw [hd]
      exact tail _ (Or.inl (by decide)) (fun _ => Int.pow_nonneg_of_even he) (fun h => absurd h (by decide))
    · have hd : decide (toInt ns 0 % 2 = 0) = false := by rw [toInt_zero]; simp; cxx_omega
      rw [hd]
      refine tail _ (Or.inr (by decide)) (fun h => absurd h (by decide)) (fun _ => ?_)
      rw [hneg, Int.neg_pow, show value ns % 2 = 1 by cxx_omega, Int.pow_one]
      have := Int.pow_nonneg (m := value ns) (Int.natCast_nonneg (value xs)); cxx_omega
  · -- `number ≥ 0`: `Plus`.
    have hsx : sx = 0 := by rcases hwx.2.2 with h | h <;> simp_all
    exact tail _ (Or.inl rfl) (fun _ => Int.pow_nonneg (by rw [hsx]; simp [toInt])) (fun h => absurd h (by decide))

/-- **`math::pow(number, n)` for `n < 0`** throws `std::invalid_argument` before touching memory: the exception object
is the one new block. -/
theorem pow_throws_neg (xb : Nat) (xp : List Nat) (nb : Nat) (np : List Nat) (rb : Nat) (rp : List Nat)
    (ns : List (BitVec W)) (sn : BitVec 8) (m : Mem) (hwf : m.wf) (hn : bigIntAt m nb np ns sn)
    (hwn : WellFormed ns sn) (hneg : toInt ns sn < 0) (Q : Unit → Mem → Prop) (E : Exn → Mem → Prop)
    (hE : ∀ e M', e.type = "std::invalid_argument" → M'.wf → M'.next = m.next + 1 →
      (∀ b, b < m.next → M'.val b = m.val b) → E e M') :
    wp ((cxx_fn% yabil.math.pow : Ptr → Ptr → Ptr → CxxM Unit) (.loc xb xp) (.loc nb np) (.loc rb rp)) Q E m := by
  cxx_vcgen [cxx_fn% yabil.math.pow : Ptr → Ptr → Ptr → CxxM Unit]
  refine is_negative_correct nb np ns sn m hn hwn _ _ ⟨fun _ => ?_, fun h => absurd hneg (by simpa using h)⟩
  exact ctor_literal_frame m hwf _ _ _ (fun M' a b c => hE _ M' rfl a b c)

end PowProofs
