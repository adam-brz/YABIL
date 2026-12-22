/-
Proofs about `BigInt::operator/=` and `BigInt::operator%=` (libs/bigint/src/BigIntArithmeticOperators.cpp:208-216), and
the throws of `divide`, `operator/`, `/=` and `%=` for a zero divisor, for 64- and 32-bit limbs.
-/
import Gen.Bigint
import CxxTactic
import PowModProofs

open Cxx CxxStd
namespace DivAssignProofs
open BigIntBasics BigIntMembers CtorProofs DivOperatorProofs DivideProofs Limbs OperatorMulProofs PowModProofs
  ThrowProofs

/-- The temporary of `*this = *this op other`, a `BigInt` allocated at `m.next`: the operands and the return slot as
`op` needs them. -/
theorem temp_setup (tb : Nat) (tp : List Nat) (ob : Nat) (op : List Nat) (xs ys : List (BitVec W))
    (sx sy : BitVec 8) (m : Mem) (hwf : m.wf)
    (hx : bigIntAt m tb tp xs sx) (hy : bigIntAt m ob op ys sy) :
    let M := m.allocate CppClass.yabil.bigint.BigInt.indeterminate
    M.wf ∧ bigIntAt M tb tp xs sx ∧ bigIntAt M ob op ys sy ∧ ∃ v0 v1, M.read (.loc m.next []) = some (.struct [v0, v1]) := by
  intro M
  have hA0 : ∀ b, b < m.next → M.val b = m.val b := fun b hb => Mem.val_allocate_ne (Nat.ne_of_lt hb)
  refine ⟨Mem.wf_allocate hwf _, bigIntAt_frame hx hwf hA0, bigIntAt_frame hy hwf hA0, _, _, by
    simp [M, Mem.read_loc, CppClass.yabil.bigint.BigInt.indeterminate]; exact ⟨rfl, rfl⟩⟩

set_option maxHeartbeats 4000000 in
/-- **`x /= y`** for `y ≠ 0` (`*this = *this / other`): `this` ends canonical and stands for the quotient
truncated towards zero; only the block of `this` and its old storage change below `m.next`, and the new limbs are in
fresh storage. -/
theorem divAssign_correct (tb : Nat) (tp : List Nat) (ob : Nat)
    (op : List Nat) (xs ys : List (BitVec W)) (sx sy : BitVec 8) (m : Mem) (hwf : m.wf)
    (hx : bigIntAt m tb tp xs sx) (hy : bigIntAt m ob op ys sy) (hwx : WellFormed xs sx) (hwy : WellFormed ys sy)
    (hxl : xs.length < 2 ^ 53) (hyl : ys.length < 2 ^ 53) (hy0 : ys ≠ []) :
    wpOk (Cpp.yabil.bigint.BigInt.«operator/=» (.loc tb tp) (.loc ob op))
      (AssignPost m tb tp ((toInt xs sx).tdiv (toInt ys sy))) m := by
  cxx_vcgen [Cpp.yabil.bigint.BigInt.«operator/=»]
  obtain ⟨hwf0, hx0, hy0', v0, v1, hret⟩ := temp_setup tb tp ob op xs ys sx sy m hwf hx hy
  refine wp_consequence (fun _ M1 h => ?_) (fun _ _ h => h.elim)
    (div_correct tb tp ob op m.next [] xs ys sx sy _ hwf0 hx0 hy0' hwx hwy hxl hyl hy0 _ _ hret)
  obtain ⟨zs, sz, hz, hwfz, hval, hwf1, hn1, hfr1, hfresh1, -⟩ := h
  simp only [Mem.allocate_next] at hn1 hfr1 hfresh1
  exact assign_tail tb tp xs sx m hwf hx _ M1 zs sz hz hwfz hval hwf1 hn1 hfr1 hfresh1

set_option maxHeartbeats 4000000 in
/-- **`x %= y`** for `y ≠ 0` (`*this = *this % other`): `this` ends canonical and stands
for the remainder of the truncated division (the sign of `x`); the frame as for `/=`. -/
theorem modAssign_correct (tb : Nat) (tp : List Nat) (ob : Nat)
    (op : List Nat) (xs ys : List (BitVec W)) (sx sy : BitVec 8) (m : Mem) (hwf : m.wf)
    (hx : bigIntAt m tb tp xs sx) (hy : bigIntAt m ob op ys sy) (hwx : WellFormed xs sx) (hwy : WellFormed ys sy)
    (hxl : xs.length < 2 ^ 53) (hyl : ys.length < 2 ^ 53) (hy0 : ys ≠ []) :
    wpOk (Cpp.yabil.bigint.BigInt.«operator%=» (.loc tb tp) (.loc ob op))
      (AssignPost m tb tp ((toInt xs sx).tmod (toInt ys sy))) m := by
  cxx_vcgen [Cpp.yabil.bigint.BigInt.«operator%=»]
  obtain ⟨hwf0, hx0, hy0', v0, v1, hret⟩ := temp_setup tb tp ob op xs ys sx sy m hwf hx hy
  refine wp_consequence (fun _ M1 h => ?_) (fun _ _ h => h.elim)
    (mod_correct tb tp ob op m.next [] xs ys sx sy _ hwf0 hx0 hy0' hwx hwy hxl hyl hy0 _ _ hret)
  obtain ⟨zs, sz, hz, hwfz, hval, hwf1, hn1, hfr1, hfresh1, -⟩ := h
  simp only [Mem.allocate_next] at hn1 hfr1 hfresh1
  exact assign_tail tb tp xs sx m hwf hx _ M1 zs sz hz hwfz hval hwf1 hn1 hfr1 hfresh1

/-! ### A zero divisor -/

/-- What a throw for a zero divisor leaves: a `std::invalid_argument`, the blocks below `m.next` unchanged. -/
abbrev ThrowsZero (m : Mem) (e : Exn) (m' : Mem) : Prop :=
  e.type = "std::invalid_argument" ∧ m'.wf ∧ m.next ≤ m'.next ∧ ∀ b, b < m.next → m'.val b = m.val b

/-- **`x.divide(y)` for `y == 0`** throws `std::invalid_argument` and no existing block changes. -/
theorem divide_throws_zero (tb : Nat) (tp : List Nat) (ob : Nat) (op : List Nat) (rb : Nat) (rp : List Nat) (m : Mem)
    (hwf : m.wf) (hy : vectorAt 64 m (.loc ob (op ++ [0])) (([] : List (BitVec W)).map Storable.toVal))
    (Q : Unit → Mem → Prop) :
    wp (Cpp.yabil.bigint.BigInt.divide (.loc tb tp) (.loc ob op) (.loc rb rp)) Q (ThrowsZero m) m := by
  rw [Cpp.yabil.bigint.BigInt.divide]
  cxx_vcgen
  refine is_zero_correct ob op [] m hy _ _ ⟨fun _ => ?_, fun h => absurd (by decide) h⟩
  exact ctor_literal_frame m hwf _ _ _ (fun M' a b c => ⟨rfl, a, by cxx_omega, c⟩)

/-- **`x / y` for `y == 0`** throws `std::invalid_argument`: in the `int64_t` shortcut when `x` fits, else in
`divide`. -/
theorem div_throws_zero (tb : Nat) (tp : List Nat) (ob : Nat) (op : List Nat) (rb : Nat) (rp : List Nat)
    (xs : List (BitVec W)) (sx : BitVec 8) (m : Mem) (hwf : m.wf) (hx : bigIntAt m tb tp xs sx)
    (hy : bigIntAt m ob op [] 0) (hwx : WellFormed xs sx) (hxl : xs.length < 2 ^ 53) (Q : Unit → Mem → Prop) :
    wp (Cpp.yabil.bigint.BigInt.«operator/» (.loc tb tp) (.loc ob op) (.loc rb rp)) Q (ThrowsZero m) m := by
  have hW64 : W ≤ 64 := by simp [W, CppType.yabil.bigint.bigint_base_t.width]
  have hlx : W * xs.length < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hW64) (by cxx_omega)
  have hw0 : WellFormed ([] : List (BitVec W)) 0 := ⟨by simp [Normalized], fun _ => rfl, Or.inl rfl⟩
  cxx_vcgen [Cpp.yabil.bigint.BigInt.«operator/»]
  refine fits_correct tb tp ob op xs [] sx 0 m hwf hx hy hwx hw0 hlx (by simp) _ _
    (fun M1 f hwf1 hfr1 hn1 hf => ⟨fun _ => ?_, fun _ => ?_⟩)
  · refine is_zero_correct ob op [] M1 (bigIntAt_frame hy hwf hfr1).1 _ _ ⟨fun _ => ?_, fun h => absurd (by decide) h⟩
    exact ctor_literal_frame M1 hwf1 _ _ _ (fun M' a b c => ⟨rfl, a, by cxx_omega, fun b hb => by
      rw [c b (by cxx_omega), hfr1 b hb]⟩)
  · have hA1 : ∀ (v : Val) b, b < M1.next → (M1.allocate v).val b = M1.val b := fun _ _ hb => Mem.val_allocate_ne (Nat.ne_of_lt hb)
    refine wp_consequence (fun _ _ h => h) (fun e M' ⟨h1, h2, h3, h4⟩ =>
      ⟨by rw [h4 _ (by simp)]; simp [Mem.val_allocate], h1, Mem.wf_deallocate h2 (b := M1.next) (by simp at h3; cxx_omega), by simp at h3 ⊢; cxx_omega,
      fun b hb => by rw [Mem.val_deallocate_ne (by cxx_omega), h4 b (by simp; cxx_omega), hA1 _ b (by cxx_omega), hfr1 b hb]⟩)
      (divide_throws_zero tb tp ob op M1.next [] _ (Mem.wf_allocate hwf1 _)
        (bigIntAt_frame (bigIntAt_frame hy hwf hfr1) hwf1 (hA1 _)).1 _)

/-- **`x /= y` for `y == 0`** throws `std::invalid_argument` from `x / y`. -/
theorem divAssign_throws_zero (tb : Nat) (tp : List Nat) (ob : Nat) (op : List Nat) (xs : List (BitVec W))
    (sx : BitVec 8) (m : Mem) (hwf : m.wf) (hx : bigIntAt m tb tp xs sx) (hy : bigIntAt m ob op [] 0)
    (hwx : WellFormed xs sx) (hxl : xs.length < 2 ^ 53) (Q : Ptr → Mem → Prop) :
    wp (Cpp.yabil.bigint.BigInt.«operator/=» (.loc tb tp) (.loc ob op)) Q (ThrowsZero m) m := by
  cxx_vcgen [Cpp.yabil.bigint.BigInt.«operator/=»]
  have hA0 : ∀ b, b < m.next → (m.allocate CppClass.yabil.bigint.BigInt.indeterminate).val b = m.val b :=
    fun b hb => Mem.val_allocate_ne (Nat.ne_of_lt hb)
  refine wp_consequence (fun _ _ h => h) (fun e M' ⟨h1, h2, h3, h4⟩ => ⟨by rw [h4 _ (by simp)]; simp [Mem.val_allocate],
    h1, Mem.wf_deallocate h2 (b := m.next) (by simp at h3; cxx_omega), by simp at h3 ⊢; cxx_omega,
    fun b hb => by rw [Mem.val_deallocate_ne (by cxx_omega), h4 b (by simp; cxx_omega), hA0 b hb]⟩)
    (div_throws_zero tb tp ob op m.next [] xs sx _ (Mem.wf_allocate hwf _) (bigIntAt_frame hx hwf hA0)
      (bigIntAt_frame hy hwf hA0) hwx hxl _)

/-- **`x %= y` for `y == 0`** throws `std::invalid_argument` from `x % y`. -/
theorem modAssign_throws_zero (tb : Nat) (tp : List Nat) (ob : Nat) (op : List Nat) (m : Mem) (hwf : m.wf)
    (hy : bigIntAt m ob op [] 0) (Q : Ptr → Mem → Prop) :
    wp (Cpp.yabil.bigint.BigInt.«operator%=» (.loc tb tp) (.loc ob op)) Q (ThrowsZero m) m := by
  cxx_vcgen [Cpp.yabil.bigint.BigInt.«operator%=»]
  have hA0 : ∀ b, b < m.next → (m.allocate CppClass.yabil.bigint.BigInt.indeterminate).val b = m.val b :=
    fun b hb => Mem.val_allocate_ne (Nat.ne_of_lt hb)
  exact mod_throws_zero tb tp ob op m.next [] _ (Mem.wf_allocate hwf _) (bigIntAt_frame hy hwf hA0).1 _ _
    (fun e M' h1 h2 h3 h4 => ⟨by rw [h4 _ (by simp)]; simp [Mem.val_allocate], h1,
      Mem.wf_deallocate h2 (b := m.next) (by simp at h3; cxx_omega), by simp at h3 ⊢; cxx_omega,
      fun b hb => by rw [Mem.val_deallocate_ne (by cxx_omega), h4 b (by simp; cxx_omega), hA0 b hb]⟩)

end DivAssignProofs
