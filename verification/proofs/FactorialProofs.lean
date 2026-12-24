/-
Proof about `math::factorial` (libs/math/src/Math.cpp), for 64- and 32-bit limbs.
-/
import Gen.Bigint
import CxxTactic
import CtorProofs
import OperatorMulProofs

open Cxx CxxStd
namespace FactorialProofs
open BigIntBasics CtorProofs KaratsubaProofs Limbs OperatorMulProofs

/-- `n!`. -/
def natFactorial : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * natFactorial n

theorem natFactorial_lt (i : Nat) (h : i ≤ 2 ^ 64) : natFactorial i < 2 ^ (64 * i + 1) := by
  induction i with
  | zero => simp [natFactorial]
  | succ i ih =>
    have ih := ih (by cxx_omega)
    have : 2 ^ (64 * (i + 1) + 1) = 2 ^ 64 * 2 ^ (64 * i + 1) := by rw [← Nat.pow_add]; congr 1; cxx_omega
    rw [this, natFactorial]
    exact Nat.mul_lt_mul_of_le_of_lt h ih (by cxx_omega)

/-- A normalized number below `2^(64 j + 1)` has at most `2 j + 1` limbs. -/
theorem length_le_of_value_lt_two_pow (xs : List (BitVec W)) (hn : Normalized xs) (j : Nat) (h : value xs < 2 ^ (64 * j + 1)) :
    xs.length ≤ 2 * j + 1 := by
  by_cases he : xs = []
  · simp [he]
  · have hp := pow_le_val xs hn he
    have hlt : 2 ^ (W * (xs.length - 1)) < 2 ^ (64 * j + 1) := Nat.lt_of_le_of_lt hp h
    rw [Nat.pow_lt_pow_iff_right (by decide)] at hlt
    have hW : 32 ≤ W := by decide
    have : 32 * (xs.length - 1) < 64 * j + 1 :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hW) hlt
    cxx_omega

/-- The loop invariant of `factorial`: `result` holds `i!` (in the sense of `CtorPost` from the initial memory). -/
abbrev FactInv (m : Mem) (rb : Nat) (rp : List Nat) (n i : BitVec 64) (M : Mem) : Prop :=
  i.toNat ≤ n.toNat ∧ CtorPost m rb rp (natFactorial i.toNat) M

/-- **`math::factorial(n)`**, built in the return slot `ret`: the canonical `BigInt` of `n!`, for `n < 2^54`. Only the block of
`ret` changes below `m.next`; the limbs are in fresh storage, and the rest of `ret`'s block (the paths disjoint from
`rp`) reads the same. -/
theorem factorial_correct (n : BitVec 64) (hn : n.toNat < 2 ^ 54) (rb : Nat)
    (rp : List Nat) (m : Mem) (hwf : m.wf)
    (v0 v1 : Val) (hret : m.read (.loc rb rp) = some (.struct [v0, v1])) :
    wpOk (Cpp.yabil.math.factorial n (.loc rb rp)) (fun _ m' => CtorPost m rb rp (natFactorial n.toNat) m') m := by
  unfold Cpp.yabil.math.factorial
  simp only [wp_bind]
  refine wp_consequence (fun _ M0 h0 => ?_) (fun _ _ h => h) (ctor_unsigned_correct rb rp 1 0 (Or.inl rfl) m hwf v0 v1 hret)
  have h0' : FactInv m rb rp n 0#64 M0 := ⟨by simp, by simpa [signed, natFactorial] using h0⟩
  -- The `try` around the loop: on a throw, `result` is destroyed.
  simp only [wp_tryCatch, wp_earlyReturn, EarlyReturn.runK, wp_bind, wp_pure]
  refine wp_forever _ _ (fun ⟨i⟩ => FactInv m rb rp n i) (fun st _ => n.toNat - st.i.toNat) _ _ M0 h0' (fun st M hI => ?_)
  obtain ⟨i⟩ := st
  obtain ⟨hin, xs, sx, hx, hwx, hvx, hwfM, hnM, hfrM, hfrsM, hpM⟩ := hI
  have hrb : rb < m.next := Mem.blk_lt_of_read hwf hret
  by_cases hlt : i.toNat < n.toNat
  · have hult : i.ult n = true := by simpa [BitVec.ult] using hlt
    simp only [hult, Bool.not_true, Bool.false_eq_true, ite_false, wp_bind, wp_alloc, wp_onThrow]
    have hi1 : (i + 1#64).toNat = i.toNat + 1 := by rw [BitVec.toNat_add]; simp; cxx_omega
    -- The temporary `BigInt(i + 1)` at `M.next`.
    have hAM : ∀ b, b < M.next → (M.allocate CppClass.yabil.bigint.BigInt.indeterminate).val b = M.val b := by
      intro b hb; simp [Mem.val_allocate, show b ≠ M.next by cxx_omega]
    obtain ⟨w0, w1, hT⟩ : ∃ w0 w1, (M.allocate CppClass.yabil.bigint.BigInt.indeterminate).read (.loc M.next []) =
        some (.struct [w0, w1]) := ⟨_, _, by simp [Mem.read_loc, CppClass.yabil.bigint.BigInt.indeterminate]; exact ⟨rfl, rfl⟩⟩
    refine wp_consequence (fun _ M1 h1 => ?_) (fun _ _ h => h.elim)
      (ctor_uint64_correct M.next [] (i + 1#64) 0 (Or.inl rfl) _ (Mem.wf_allocate hwfM _) w0 w1 hT)
    obtain ⟨ys, sy, hy, hwy, hvy, hwf1, hn1, hfr1, hfrs1, -⟩ := h1
    simp only [Mem.allocate_next] at hn1 hfr1 hfrs1
    obtain ⟨dx, hdx⟩ := vectorAt_data hx.1
    have hdxl := vectorData_blk_lt hx.1 hdx hwfM
    have hdxm := hfrsM dx hdx
    have hrbM : rb < M.next := by cxx_omega
    have hM1 : ∀ b, b < M.next → M1.val b = M.val b := fun b hb => by rw [hfr1 b (by cxx_omega) (by cxx_omega), hAM b hb]
    have hx1 : bigIntAt M1 rb rp xs sx :=
      bigIntAt_congr hx (hM1 _ hrbM) (fun d hd b hb => by rw [vectorData_unique hd hdx] at hb; exact hM1 b (hdxl b hb))
    have hdx1 : vectorData M1 (.loc rb (rp ++ [0])) dx :=
      vectorData_frame hdx (fun b hb => by simp [Ptr.block] at hb; subst hb; exact hM1 _ hrbM)
    have hvxf : value xs = natFactorial i.toNat := value_eq_of_toInt hvx
    have hvyv : value ys = i.toNat + 1 := by rw [value_eq_of_toInt (v := (i + 1#64).toNat) (by simpa [signed] using hvy), hi1]
    have hxl : xs.length < 2 ^ 56 := by
      have := length_le_of_value_lt_two_pow xs hwx.1 i.toNat (by rw [hvxf]; exact natFactorial_lt _ (by cxx_omega))
      cxx_omega
    have hyl : ys.length < 2 ^ 56 := by
      have := length_le_of_value_lt_two_pow ys hwy.1 1 (by rw [hvyv]; cxx_omega)
      cxx_omega
    refine wp_consequence (fun _ M2 h2 => ?_) (fun _ _ h => h.elim)
      (mulAssign_correct rb rp M.next [] xs ys sx sy M1 hwf1 hx1 hy hwx.2.2 hwy.2.2 hxl hyl)
    obtain ⟨-, zs, sz, hz, hwz, hvz, hwf2, hn2, hfr2, hfrs2, hp2⟩ := h2
    -- `~BigInt()` of the temporary and its free. Changed so far: `result` (`rb`) and its old storage (in
    -- `[m.next, M.next)`).
    obtain ⟨dy, hdy⟩ := vectorAt_data hy.1
    have hdyl := vectorData_blk_lt hy.1 hdy hwf1
    have hdyf := hfrs1 dy hdy
    have hinv2 : ∀ b, b < M1.next → ¬ (b = rb ∨ (m.next ≤ b ∧ b < M.next)) → M2.val b = M1.val b := fun b hb hD =>
      hfr2 b hb (fun e => hD (Or.inl e)) (fun d₀ hd₀ e => by
        rw [vectorData_unique hd₀ hdx1] at e; have := hdxl b e; have := hdxm b e; exact hD (Or.inr ⟨by cxx_omega, by cxx_omega⟩))
    simp only [wp_free_loc, wp_pure]
    refine bigint_dtor_free (K := fun M' => FactInv m rb rp n (i + 1#64) M' ∧ n.toNat - (i + 1#64).toNat < n.toNat - i.toNat)
      hwf1 hwf2 hinv2 hy hdy (fun b hb => ⟨hdyf b hb, hdyl b hb⟩) (Nat.le_refl _) (by cxx_omega)
      (by cxx_omega) (fun _ _ _ => by cxx_omega) _ (fun M3 hn3 hinv3 hk3 => ?_)
    obtain ⟨dz, hdz⟩ := vectorAt_data hz.1
    have hdzf := hfrs2 dz hdz
    have hrbn : rb ≠ M.next := by cxx_omega
    have hwf3 := hk3.wf
    have hrb2 : rb < M2.next := Mem.blk_lt_of_read hwf2 hz.2
    have hz3 : bigIntAt M3 rb rp zs sz :=
      bigIntAt_congr hz (hk3.val rb hrb2 (by cxx_omega)) (fun d hd b hb => by
        rw [vectorData_unique hd hdz] at hb; have := hdzf b hb
        exact hk3.val b (vectorData_blk_lt hz.1 hdz hwf2 b hb) (by cxx_omega))
    refine ⟨⟨by cxx_omega, zs, sz, hz3, hwz, ?_, hwf3, by cxx_omega, fun b hb hne => ?_, fun d hd b hb => ?_,
      fun q hq => by rw [Mem.read_of_val_eq (hk3.val rb hrb2 (by cxx_omega)), hp2 q hq, Mem.read_of_val_eq (hM1 _ hrbM),
        hpM q hq]⟩, by cxx_omega⟩
    · rw [hvz, hvx, hi1, toInt_ofSign _ _ hwy.2.2]
      have hsy : sy = 0 := by
        rcases hwy.2.2 with h | h
        · exact h
        · exfalso; have := hvy; rw [h] at this; simp [toInt, signed] at this; cxx_omega
      simp [hsy, hvyv, natFactorial, Int.mul_comm]
    · rw [hinv3 b (by cxx_omega) (by cxx_omega), hM1 b (by cxx_omega), hfrM b hb hne]
    · have hd2 : vectorData M2 (.loc rb (rp ++ [0])) d :=
        vectorData_frame hd (fun b' hb' => by simp [Ptr.block] at hb'; subst hb'; exact (hk3.val _ hrb2 (by cxx_omega)).symm)
      rw [vectorData_unique hd2 hdz] at hb
      have := hdzf b hb; cxx_omega
  · have hult : i.ult n = false := by simpa [BitVec.ult] using hlt
    have hin' : i = n := BitVec.eq_of_toNat_eq (by cxx_omega)
    subst hin'
    simp only [hult, Bool.not_false, ite_true, wp_pure]
    exact ⟨xs, sx, hx, hwx, hvx, hwfM, hnM, hfrM, hfrsM, hpM⟩

end FactorialProofs
