/-
Proofs about `math::log2_int` of libs/math/src/Math.cpp, `⌊log₂ number⌋` from the size and the top limb, for 64- and
32-bit limbs.
-/
import Gen.Bigint
import CxxTactic
import BigIntMembers
import ThrowProofs

open Cxx CxxStd

namespace MathProofs

open BigIntBasics BigIntMembers Limbs ThrowProofs

/-- The value `log2_int` computes from the size `n` and the top limb `x`:
`(n - 1) * W + (W - countl_zero(x)) - 1`, without overflow. -/
theorem log2_int_arith (n : Nat) (x : BitVec W) (hx : x ≠ 0) (hn : 1 ≤ n) (hnW : W * n < 2 ^ 64) :
    (BitVec.ofNat 64 n - 1#64) * BitVec.ofNat 64 W + (BitVec.ofNat 64 W - BitVec.signExtend 64 (bit.countl_zero x))
      - 1#64 = BitVec.ofNat 64 (W * (n - 1) + x.toNat.log2) := by
  have hc := bit.countl_zero_eq x hx (by simp [W, CppType.yabil.bigint.bigint_base_t.width])
  have hL : x.toNat.log2 < W := (Nat.log2_lt (fun h => hx (BitVec.eq_of_toNat_eq (by simpa using h)))).mpr x.isLt
  have hW : W ≤ 64 := by simp [W, CppType.yabil.bigint.bigint_base_t.width]
  have hcz : (bit.countl_zero x).toNat < 2 ^ 31 := by rw [hc]; cxx_omega
  have hse : (BitVec.signExtend 64 (bit.countl_zero x)).toNat = W - 1 - x.toNat.log2 := by
    rw [BitVec.signExtend_eq_setWidth_of_msb_false (BitVec.msb_eq_false_iff_two_mul_lt.mpr (by cxx_omega)),
      BitVec.toNat_setWidth, hc]
    exact Nat.mod_eq_of_lt (by cxx_omega)
  generalize x.toNat.log2 = L at hL hse ⊢
  have hW0 : 0 < W := W_pos
  have hprod : W * (n - 1) + W = W * n := by
    rw [← Nat.mul_succ]; congr 1; cxx_omega
  have hW64 : W < 2 ^ 64 := by cxx_omega
  have hn64 : n < 2 ^ 64 := by
    have := Nat.le_mul_of_pos_left n hW0; cxx_omega
  have t1 : (BitVec.ofNat 64 n - 1#64).toNat = n - 1 := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64,
      show 1 % 2 ^ 64 = 1 from rfl]
    cxx_omega
  have t2 : ((BitVec.ofNat 64 n - 1#64) * BitVec.ofNat 64 W).toNat = W * (n - 1) := by
    rw [BitVec.toNat_mul, t1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hW64, Nat.mul_comm]
    exact Nat.mod_eq_of_lt (by cxx_omega)
  have t3 : (BitVec.ofNat 64 W - BitVec.signExtend 64 (bit.countl_zero x)).toNat = L + 1 := by
    rw [BitVec.toNat_sub, hse, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hW64]; cxx_omega
  have t4 : ((BitVec.ofNat 64 n - 1#64) * BitVec.ofNat 64 W +
      (BitVec.ofNat 64 W - BitVec.signExtend 64 (bit.countl_zero x))).toNat = W * (n - 1) + L + 1 := by
    rw [BitVec.toNat_add, t2, t3]; exact Nat.mod_eq_of_lt (by cxx_omega)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, t4, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  cxx_omega

/-- **`math::log2_int(number)`**: `⌊log₂ number⌋`; unless `number > 0` it throws `std::invalid_argument`: the
exception object is the only new block and no existing block changes. The size in bits must fit in 64 bits
(`W * size < 2^64`). -/
theorem log2_int_correct (tb : Nat) (tp : List Nat) (xs : List (BitVec W)) (s : BitVec 8) (m : Mem)
    (h : bigIntAt m tb tp xs s) (hwf : WellFormed xs s) (hmwf : m.wf) (hlen : W * xs.length < 2 ^ 64)
    (Q : BitVec 64 → Mem → Prop) (E : Exn → Mem → Prop)
    (hq : 0 < toInt xs s → Q (BitVec.ofNat 64 (value xs).log2) m)
    (he : toInt xs s ≤ 0 → ∀ e m', e.type = "std::invalid_argument" → m'.wf → m'.next = m.next + 1 →
      (∀ b, b < m.next → m'.val b = m.val b) → E e m') :
    wp (Cpp.yabil.math.log2_int (.loc tb tp)) Q E m := by
  unfold Cpp.yabil.math.log2_int
  rw [wp_bind]
  refine is_negative_correct tb tp xs s m h hwf _ _ ?_
  have hpos := toInt_pos_iff xs s hwf
  by_cases hneg : toInt xs s < 0
  · simp only [hneg, decide_true, Bool.not_true, Bool.false_eq_true, ite_false, ite_true]
    exact wp_throw_invalid_argument_frame _ _ _ _ _ hmwf (he (by cxx_omega))
  · simp only [hneg, decide_false, Bool.not_false, ite_true]
    rw [wp_bind]
    refine is_zero_correct tb tp xs m h.1 _ _ ?_
    by_cases h0 : xs = []
    · simp only [h0, decide_true, ite_true]
      exact wp_throw_invalid_argument_frame _ _ _ _ _ hmwf (he (by subst h0; simp [toInt, value]))
    · simp only [h0, decide_false, Bool.false_eq_true, ite_false]
      have hgt : 0 < toInt xs s := hpos.mpr (by simp [hneg, h0])
      have hn : 0 < xs.length := List.length_pos_iff.mpr h0
      unfold Cpp.yabil.bigint.BigInt.raw_data
      simp only [wp_bind, wp_pure, Ptr.field_loc]
      rw [wp_vector_size h.1]
      refine wp_vector_back h.1 (by simpa using hn) _ _ (fun d hd => ?_)
      rw [wp_load]
      have hA := vectorAt_arrayAt h.1 hd hn
      have hi : xs.length - 1 < xs.length := by cxx_omega
      refine ⟨_, by simpa using read_offset_arrayAt hA _ hi, _, Storable.ofVal_toVal _, ?_⟩
      simp only [List.length_map]
      have hlast : xs[xs.length - 1] = xs.getLast h0 := (List.getLast_eq_getElem h0).symm
      have hx : xs.getLast h0 ≠ 0 := by
        intro e; apply hwf.1; rw [List.getLast?_eq_some_getLast h0, e]
      rw [hlast, log2_int_arith _ _ hx hn hlen, ← log2_val xs hwf.1 h0]
      exact hq hgt

end MathProofs
