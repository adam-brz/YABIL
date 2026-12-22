/-
Proofs about `BigInt::operator/` and `BigInt::operator%(const BigInt &)`
(libs/bigint/src/BigIntArithmeticOperators.cpp:67-99), for 64- and 32-bit limbs.
-/
import Gen.Bigint
import CxxTactic
import DivideProofs
import ModDigitProofs

open Cxx CxxStd
namespace DivOperatorProofs
open BigIntBasics BigIntMembers ConversionProofs CtorProofs DivBasecaseProofs DivUnbalancedProofs DivideProofs Limbs
  ModDigitProofs

/-- Code that throws nothing satisfies any exception postcondition. -/
theorem wp_exn_false {α : Type} {x : CxxM α} {Q : α → Mem → Prop} {E : Exn → Mem → Prop} {m : Mem}
    (h : wp x Q (fun _ _ => False) m) : wp x Q E m :=
  wp_consequence (fun _ _ h => h) (fun _ _ h => h.elim) h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
/-- The tail of `operator/` and `operator%` (`return divide(other).first` or `.second`): `divide` into a fresh pair at
`M.next`, the move of its field `k` into `ret`, the pair's destructor and free. `M` is `m` after the shortcut tests. -/
theorem divide_field_correct (tb : Nat) (tp : List Nat) (ob : Nat)
    (op : List Nat) (rb : Nat) (rp : List Nat) (xs ys : List (BitVec W)) (sx sy : BitVec 8) (m M : Mem) (hwf : m.wf)
    (hx : bigIntAt m tb tp xs sx) (hy : bigIntAt m ob op ys sy) (hwx : WellFormed xs sx) (hwy : WellFormed ys sy)
    (hxl : xs.length < 2 ^ 53) (hyl : ys.length < 2 ^ 53) (hy0 : ys ≠ [])
    (v0 v1 : Val) (hret : m.read (.loc rb rp) = some (.struct [v0, v1]))
    (hMwf : M.wf) (hMn : m.next ≤ M.next) (hMf : ∀ b, b < m.next → M.val b = m.val b) (k : Nat) (hk : k = 0 ∨ k = 1) :
    wp (Cpp.yabil.bigint.BigInt.divide (.loc tb tp) (.loc ob op) (.loc M.next []))
      (fun _ m1 => wp (Cpp.yabil.bigint.BigInt.«ctor(BigInt &&)» (.loc rb rp) ((Ptr.loc M.next []).field k))
        (fun _ m2 => wp (Cpp.std.«pair<yabil::bigint::BigInt, yabil::bigint::BigInt>».dtor (.loc M.next []))
          (fun _ m3 => (m3.val M.next).isSome = true ∧
            CtorPost m rb rp (if k = 0 then (toInt xs sx).tdiv (toInt ys sy) else (toInt xs sx).tmod (toInt ys sy))
              (m3.deallocate M.next))
          (fun _ _ => False) m2)
        (fun _ _ => False) m1)
      (fun _ _ => False)
      (M.allocate CppClass.std.«pair<yabil::bigint::BigInt, yabil::bigint::BigInt>».indeterminate) := by
  have hrb : rb < m.next := Mem.blk_lt_of_read hwf hret
  have hM0 : ∀ b, b < m.next →
      (M.allocate CppClass.std.«pair<yabil::bigint::BigInt, yabil::bigint::BigInt>».indeterminate).val b = m.val b :=
    fun b hb => by rw [Mem.val_allocate_ne (by cxx_omega), hMf b hb]
  have hA0 : (M.allocate CppClass.std.«pair<yabil::bigint::BigInt, yabil::bigint::BigInt>».indeterminate).read
      (.loc M.next []) = some CppClass.std.«pair<yabil::bigint::BigInt, yabil::bigint::BigInt>».indeterminate := by
    simp [Mem.read_loc, Mem.val_allocate]
  refine wp_consequence (fun _ S1 h1 => ?_) (fun _ _ h => h)
    (divide_correct tb tp ob op M.next [] xs ys sx sy _ (Mem.wf_allocate hMwf _)
      (bigIntAt_frame hx hwf hM0) (bigIntAt_frame hy hwf hM0) hwx hwy hxl hyl hy0 _ _ _ _ hA0)
  obtain ⟨qs, rs, sq, sr, hq1, hr1, hwq, hwr, htq, htr, hwf1, hn1, hf1, hfq1, hfr1, hap1, -⟩ := h1
  simp only [Mem.allocate_next] at hn1 hf1 hfq1 hfr1
  obtain ⟨dq, hdqv⟩ := vectorAt_data hq1.1
  obtain ⟨dr, hdrv⟩ := vectorAt_data hr1.1
  have hdqb : ∀ b, dq.block = some b → M.next + 1 ≤ b := fun b hb => hfq1 dq hdqv b hb
  have hdrb : ∀ b, dr.block = some b → M.next + 1 ≤ b := fun b hb => hfr1 dr hdrv b hb
  have hqr : ∀ b, dq.block = some b → dr.block ≠ some b := fun b hb => hap1 dq dr hdqv hdrv b hb
  have hret1 : S1.read (.loc rb rp) = some (.struct [v0, v1]) := by
    rw [Mem.read_of_val_eq (hf1 rb (by cxx_omega) (by cxx_omega)), Mem.read_of_val_eq (hM0 rb hrb)]; exact hret
  have hL1 : ∀ b, b < m.next → S1.val b = m.val b := fun b hb => by rw [hf1 b (by cxx_omega) (by cxx_omega), hM0 b hb]
  have hdis : PathDisjoint ([] ++ [0]) ([] ++ [1]) := PathDisjoint.append_singleton (by decide)
  have h0_10 : PathDisjoint ([] ++ [0]) ([] ++ [1] ++ [0]) := (PathDisjoint.append_left hdis.symm 0).symm
  have h1_00 : PathDisjoint ([] ++ [1]) ([] ++ [0] ++ [0]) := (PathDisjoint.append_left hdis 0).symm
  simp only [Ptr.field_loc]
  rcases hk with rfl | rfl
  · -- `.first`: move the quotient; the remainder's vector stays for the pair's destructor.
    refine wp_consequence (fun _ S2 h2 => ?_) (fun _ _ h => h.elim)
      (ctor_move_paths rb rp M.next ([] ++ [0]) qs sq S1 hwf1 hq1 v0 v1 hret1 (by cxx_omega)
        (fun d hd e => by rw [vectorData_unique hd hdqv] at e; have := hdqb _ e; cxx_omega))
    obtain ⟨hq2, he2, ⟨⟨-, hs2⟩, -⟩, hvd2, hf2, hwf2, hn2, hpT, hpO⟩ := h2
    have hr2 : vectorAt 64 S2 (.loc M.next ([] ++ [1] ++ [0])) (rs.map Storable.toVal) :=
      vectorAt_of_read hr1.1 hdrv (hpO _ h0_10)
        (fun b hb => by have := hdrb b hb; exact hf2 b (by cxx_omega) (by cxx_omega))
    refine bigint_pair_dtor_free hwf2 (vectorAt_empty_of_read he2) hr2
      (fun d0 d1 h0 h1 b hb e => by rw [vectorData_null_block he2 h0] at hb; simp at hb) _ _
      (fun S3 hwf3 hn3 hf3 => ?_)
    have hdrv2 : vectorData S2 (.loc M.next ([] ++ [1] ++ [0])) dr := by
      have h := hdrv; unfold vectorData at h ⊢; simp only [Ptr.field_loc] at h ⊢
      rw [hpO _ (PathDisjoint.append_left h0_10.symm 0).symm]; exact h
    have hf32 : ∀ b, b ≠ M.next → dr.block ≠ some b → S3.val b = S2.val b := fun b h1 h2 =>
      hf3 b h1 (fun d hd e => by rw [vectorData_null_block he2 hd] at e; simp at e)
        (fun d hd e => by rw [vectorData_unique hd hdrv2] at e; exact h2 e)
    have hdq2 := hvd2 dq hdqv
    refine ⟨qs, sq, bigIntAt_congr hq2 (hf32 _ (by cxx_omega) (fun e => by have := hdrb _ e; cxx_omega))
      (fun d hd b hb => by
        rw [vectorData_unique hd hdq2] at hb; have := hdqb b hb; exact hf32 b (by cxx_omega) (hqr b hb)),
      hwq, by rw [htq]; rfl, hwf3, by cxx_omega, fun b hb hbr => ?_, fun d hd b hb => ?_, fun q hq => by
        rw [Mem.read_of_val_eq (hf32 rb (by cxx_omega) (fun e => by have := hdrb _ e; cxx_omega)), hpT q hq,
          Mem.read_of_val_eq (hL1 rb hrb)]⟩
    · rw [hf32 b (by cxx_omega) (fun e => by have := hdrb _ e; cxx_omega), hf2 b hbr (by cxx_omega), hL1 b hb]
    · have hd3 : vectorData S3 (.loc rb (rp ++ [0])) dq := vectorData_frame hdq2 (fun b' hb' => by
        simp [Ptr.block] at hb'; subst hb'; exact hf32 _ (by cxx_omega) (fun e => by have := hdrb _ e; cxx_omega))
      rw [vectorData_unique hd hd3] at hb; have := hdqb b hb; cxx_omega
  · -- `.second`: move the remainder; the quotient's vector stays for the pair's destructor.
    refine wp_consequence (fun _ S2 h2 => ?_) (fun _ _ h => h.elim)
      (ctor_move_paths rb rp M.next ([] ++ [1]) rs sr S1 hwf1 hr1 v0 v1 hret1 (by cxx_omega)
        (fun d hd e => by rw [vectorData_unique hd hdrv] at e; have := hdrb _ e; cxx_omega))
    obtain ⟨hr2, he2, ⟨⟨-, hs2⟩, -⟩, hvd2, hf2, hwf2, hn2, hpT, hpO⟩ := h2
    have hq2 : vectorAt 64 S2 (.loc M.next ([] ++ [0] ++ [0])) (qs.map Storable.toVal) :=
      vectorAt_of_read hq1.1 hdqv (hpO _ h1_00)
        (fun b hb => by have := hdqb b hb; exact hf2 b (by cxx_omega) (by cxx_omega))
    refine bigint_pair_dtor_free hwf2 hq2 (vectorAt_empty_of_read he2)
      (fun d0 d1 h0 h1 b hb e => by rw [vectorData_null_block he2 h1] at e; simp at e) _ _
      (fun S3 hwf3 hn3 hf3 => ?_)
    have hdqv2 : vectorData S2 (.loc M.next ([] ++ [0] ++ [0])) dq := by
      have h := hdqv; unfold vectorData at h ⊢; simp only [Ptr.field_loc] at h ⊢
      rw [hpO _ (PathDisjoint.append_left h1_00.symm 0).symm]; exact h
    have hf32 : ∀ b, b ≠ M.next → dq.block ≠ some b → S3.val b = S2.val b := fun b h1 h2 =>
      hf3 b h1 (fun d hd e => by rw [vectorData_unique hd hdqv2] at e; exact h2 e)
        (fun d hd e => by rw [vectorData_null_block he2 hd] at e; simp at e)
    have hdr2 := hvd2 dr hdrv
    refine ⟨rs, sr, bigIntAt_congr hr2 (hf32 _ (by cxx_omega) (fun e => by have := hdqb _ e; cxx_omega))
      (fun d hd b hb => by
        rw [vectorData_unique hd hdr2] at hb; have := hdrb b hb
        exact hf32 b (by cxx_omega) (fun e => hqr b e hb)),
      hwr, by rw [htr]; rfl, hwf3, by cxx_omega, fun b hb hbr => ?_, fun d hd b hb => ?_, fun q hq => by
        rw [Mem.read_of_val_eq (hf32 rb (by cxx_omega) (fun e => by have := hdqb _ e; cxx_omega)), hpT q hq,
          Mem.read_of_val_eq (hL1 rb hrb)]⟩
    · rw [hf32 b (by cxx_omega) (fun e => by have := hdqb _ e; cxx_omega), hf2 b hbr (by cxx_omega), hL1 b hb]
    · have hd3 : vectorData S3 (.loc rb (rp ++ [0])) dr := vectorData_frame hdr2 (fun b' hb' => by
        simp [Ptr.block] at hb'; subst hb'; exact hf32 _ (by cxx_omega) (fun e => by have := hdqb _ e; cxx_omega))
      rw [vectorData_unique hd hd3] at hb; have := hdrb b hb; cxx_omega

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
/-- **`x / y`** for `y ≠ 0`: the quotient truncated towards zero (C++'s `/`), canonical,
in fresh storage at `ret`. -/
theorem div_correct (tb : Nat) (tp : List Nat) (ob : Nat)
    (op : List Nat) (rb : Nat) (rp : List Nat) (xs ys : List (BitVec W)) (sx sy : BitVec 8) (m : Mem) (hwf : m.wf)
    (hx : bigIntAt m tb tp xs sx) (hy : bigIntAt m ob op ys sy) (hwx : WellFormed xs sx) (hwy : WellFormed ys sy)
    (hxl : xs.length < 2 ^ 53) (hyl : ys.length < 2 ^ 53) (hy0 : ys ≠ [])
    (v0 v1 : Val) (hret : m.read (.loc rb rp) = some (.struct [v0, v1])) :
    wpOk (Cpp.yabil.bigint.BigInt.«operator/» (.loc tb tp) (.loc ob op) (.loc rb rp))
      (fun _ m' => CtorPost m rb rp ((toInt xs sx).tdiv (toInt ys sy)) m') m := by
  have hW64 : W ≤ 64 := by simp [W, CppType.yabil.bigint.bigint_base_t.width]
  have hlx : W * xs.length < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hW64) (by cxx_omega)
  have hly : W * ys.length < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hW64) (by cxx_omega)
  have hrb : rb < m.next := Mem.blk_lt_of_read hwf hret
  cxx_vcgen [Cpp.yabil.bigint.BigInt.«operator/»]
  refine fits_correct tb tp ob op xs ys sx sy m hwf hx hy hwx hwy hlx hly _ _
    (fun M1 f hwf1 hfr1 hn1 hf => ⟨fun hft => ?_, fun hft => ?_⟩)
  · -- Both fit in `int64_t`: `BigInt(a / b)`.
    obtain ⟨hix, hiy, hov⟩ := hf.mp hft
    have hx1 := bigIntAt_frame hx hwf hfr1
    have hy1 := bigIntAt_frame hy hwf hfr1
    have hyv : toInt ys sy ≠ 0 := fun e => hy0 ((eq_nil_iff_val_eq_zero ys hwy.1).mpr (by
      rcases hwy.2.2 with rfl | rfl <;> simp [toInt] at e <;> cxx_omega))
    refine is_zero_correct ob op ys M1 hy1.1 _ _ ⟨fun h => absurd h (by simp [hy0]), fun _ => ?_⟩
    refine to_int64_correct tb tp xs sx M1 hx1 hwx _ _ ?_
    refine to_int64_correct ob op ys sy M1 hy1 hwy _ _ ?_
    have hnz := ofInt_ne_zero_i64 _ hiy hyv
    have hno := not_ovf_i64 _ _ hix hiy hov
    rw [sdiv_i64 _ _ hix hiy]
    refine ⟨hnz, hno, ?_⟩
    refine wp_consequence (fun _ M2 h => ?_) (fun _ _ h => h)
      (ctor_int64_correct rb rp _ M1 hwf1 v0 v1 (by rw [Mem.read_of_val_eq (hfr1 rb hrb)]; exact hret))
    obtain ⟨zs, sz, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
    exact ⟨zs, sz, h1, h2, by rw [h3, toInt_ofInt_i64 _ (tdiv_i64 _ _ hix hov)], h4, by cxx_omega,
      fun b hb hbr => by rw [h6 b (by cxx_omega) hbr, hfr1 b hb], fun d hd b hb => by have := h7 d hd b hb; cxx_omega,
      fun q hq => by rw [h8 q hq, Mem.read_of_val_eq (hfr1 rb hrb)]⟩
  · -- `return divide(other).first`.
    exact wp_exn_false (divide_field_correct tb tp ob op rb rp xs ys sx sy m M1 hwf hx hy hwx hwy
      hxl hyl hy0 v0 v1 hret hwf1 hn1 hfr1 0 (Or.inl rfl))

/-- **`BigInt(bigint_base_t number, Sign sign)`** (`BigIntImpl.h:15` with one limb per number), the constructor
`operator%` calls for `BigInt(*this % d, sign)`: the canonical `BigInt` of `sign` applied to `number`. Named by its
caller and type, the instance is `ctor<uint64_t>` with 64-bit limbs and `ctor<unsigned int>` with 32-bit limbs. -/
theorem ctor_digit_correct (tb : Nat) (tp : List Nat) (number : BitVec W) (s : BitVec 8) (hs : s = 0 ∨ s = 1)
    (m : Mem) (hwf : m.wf) (v0 v1 : Val) (hthis : m.read (.loc tb tp) = some (.struct [v0, v1])) :
    wpOk ((cxx_fn% yabil.bigint.BigInt.ctor in Cpp.yabil.bigint.BigInt.«operator%(const BigInt &) const» :
      Ptr → BitVec W → BitVec 8 → CxxM Unit) (.loc tb tp) number s)
      (fun _ m' => CtorPost m tb tp (signed s number.toNat) m') m := by
  cxx_vcgen [cxx_fn% yabil.bigint.BigInt.ctor in Cpp.yabil.bigint.BigInt.«operator%(const BigInt &) const» :
      Ptr → BitVec W → BitVec 8 → CxxM Unit, vector.ctor]
  simp only [Ptr.field_loc]
  obtain ⟨m1, m2, hw1, hw2⟩ := ctor_writes s hthis
  obtain ⟨hwf2, hn2, htb, he, hs2, hf2⟩ := ctor_init hwf hthis hw1 hw2
  have hp2 := ctor_init_paths hw1 hw2
  refine ⟨m1, hw1, m2, hw2, fun hz => ?_, fun hz => ?_⟩
  · have hn0 : number = 0 := beq_iff_eq.mp hz
    have h0 : signed s number.toNat = 0 := by simp [hn0, signed]
    rw [h0]
    exact ctor_zero hwf2 hn2 he hs2 hf2 hp2
  · refine ⟨_, by simp only [Mem.read_loc, Mem.val_allocate, ↓reduceIte]; rfl, _, Storable.ofVal_toVal _, ?_⟩
    refine push_cell (building_init hwf2 hn2 htb he hs2 hf2 hp2) (by decide) _ _ (fun M1 hB1 => ?_)
    -- The constructor's `try` around its body: the body returns normally.
    simp only [← wp_exceptT_run, wp_exceptT_pure, wp_pure]
    exact wp_of_wpOk (normalize_building_eq hs hB1 (by simp [value]))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
/-- **`x % y`** for `y ≠ 0`: the remainder of the truncated division (C++'s `%`, the
sign of `x`), canonical, in fresh storage at `ret`. -/
theorem mod_correct (tb : Nat) (tp : List Nat) (ob : Nat)
    (op : List Nat) (rb : Nat) (rp : List Nat) (xs ys : List (BitVec W)) (sx sy : BitVec 8) (m : Mem) (hwf : m.wf)
    (hx : bigIntAt m tb tp xs sx) (hy : bigIntAt m ob op ys sy) (hwx : WellFormed xs sx) (hwy : WellFormed ys sy)
    (hxl : xs.length < 2 ^ 53) (hyl : ys.length < 2 ^ 53) (hy0 : ys ≠ [])
    (v0 v1 : Val) (hret : m.read (.loc rb rp) = some (.struct [v0, v1])) :
    wpOk (Cpp.yabil.bigint.BigInt.«operator%(const BigInt &) const» (.loc tb tp) (.loc ob op) (.loc rb rp))
      (fun _ m' => CtorPost m rb rp ((toInt xs sx).tmod (toInt ys sy)) m') m := by
  have hW64 : W ≤ 64 := by simp [W, CppType.yabil.bigint.bigint_base_t.width]
  have hlx : W * xs.length < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hW64) (by cxx_omega)
  have hly : W * ys.length < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hW64) (by cxx_omega)
  have hrb : rb < m.next := Mem.blk_lt_of_read hwf hret
  have hyv : toInt ys sy ≠ 0 := fun e => hy0 ((eq_nil_iff_val_eq_zero ys hwy.1).mpr (by
    rcases hwy.2.2 with rfl | rfl <;> simp [toInt] at e <;> cxx_omega))
  cxx_vcgen [Cpp.yabil.bigint.BigInt.«operator%(const BigInt &) const»]
  refine is_zero_correct ob op ys m hy.1 _ _ ⟨fun h => absurd h (by simp [hy0]), fun _ => ?_⟩
  refine fits_correct tb tp ob op xs ys sx sy m hwf hx hy hwx hwy hlx hly _ _
    (fun M1 f hwf1 hfr1 hn1 hf => ⟨fun hft => ?_, fun hft => ?_⟩)
  · -- Both fit in `int64_t`: `BigInt(a % b)`.
    obtain ⟨hix, hiy, hov⟩ := hf.mp hft
    have hx1 := bigIntAt_frame hx hwf hfr1
    have hy1 := bigIntAt_frame hy hwf hfr1
    refine to_int64_correct tb tp xs sx M1 hx1 hwx _ _ ?_
    refine to_int64_correct ob op ys sy M1 hy1 hwy _ _ ?_
    have hnz := ofInt_ne_zero_i64 _ hiy hyv
    have hno := not_ovf_i64 _ _ hix hiy hov
    rw [srem_i64 _ _ hix hiy]
    refine ⟨hnz, hno, ?_⟩
    refine wp_consequence (fun _ M2 h => ?_) (fun _ _ h => h)
      (ctor_int64_correct rb rp _ M1 hwf1 v0 v1 (by rw [Mem.read_of_val_eq (hfr1 rb hrb)]; exact hret))
    obtain ⟨zs, sz, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
    exact ⟨zs, sz, h1, h2, by rw [h3, toInt_ofInt_i64 _ (tmod_i64 _ _ hix)], h4, by cxx_omega,
      fun b hb hbr => by rw [h6 b (by cxx_omega) hbr, hfr1 b hb], fun d hd b hb => by have := h7 d hd b hb; cxx_omega,
      fun q hq => by rw [h8 q hq, Mem.read_of_val_eq (hfr1 rb hrb)]⟩
  have hx1 := bigIntAt_frame hx hwf hfr1
  have hy1 := bigIntAt_frame hy hwf hfr1
  have htail := divide_field_correct tb tp ob op rb rp xs ys sx sy m M1 hwf hx hy hwx hwy hxl hyl
    hy0 v0 v1 hret hwf1 hn1 hfr1 1 (Or.inr rfl)
  simp only [Ptr.field_loc]
  rw [wp_vector_size hy1.1]
  refine ⟨fun hsz => ?_, fun _ => wp_exn_false htail⟩
  -- One limb `d` (non-zero) and `Plus`: `BigInt(*this % d, sign)` (the bound on `d` is not needed).
  have hl1 : ys.length = 1 := by
    have h := congrArg BitVec.toNat (beq_iff_eq.mp hsz)
    simp only [List.length_map, BitVec.toNat_ofNat] at h
    rw [Nat.mod_eq_of_lt (by cxx_omega)] at h; simpa using h
  obtain ⟨d, rfl⟩ : ∃ d, ys = [d] := by
    match ys, hl1 with
    | [d], _ => exact ⟨d, rfl⟩
  have hd0 : d ≠ 0 := fun e => by subst e; exact hwy.1 rfl
  refine ⟨_, hy1.2, _, Storable.ofVal_toVal _, fun hs0 => ?_, fun _ => wp_exn_false htail⟩
  have hsy : sy = 0 := beq_iff_eq.mp hs0
  have hA0 : ∀ dd, vectorData M1 (.loc ob (op ++ [0])) dd →
      M1.read (dd.offset ((0 : Nat) : Int)) = some (Storable.toVal d) := fun dd hdd => by
    simpa using read_offset_arrayAt (vectorAt_arrayAt hy1.1 hdd (by simp)) 0 (by simp)
  refine wp_vector_front hy1.1 (by simp) _ _ (fun dd hdd => ?_)
  refine ⟨_, by simpa using hA0 dd hdd, _, Storable.ofVal_toVal _, ⟨fun _ => ?_, fun _ => wp_exn_false htail⟩⟩
  refine wp_vector_front hy1.1 (by simp) _ _ (fun dd hdd => ?_)
  refine ⟨_, by simpa using hA0 dd hdd, _, Storable.ofVal_toVal _, ?_⟩
  refine wp_consequence (fun r M2 h => ?_) (fun _ _ h => h)
    (ModDigitProofs.mod_digit_correct tb tp xs d M1 hwf1 hx1.1 hd0)
  obtain ⟨hr, hwf2, hn2, hf2, -, -, -, -⟩ := h
  have htb : tb < m.next := Mem.blk_lt_of_read hwf hx.2
  refine ⟨_, by rw [Mem.read_of_val_eq (hf2 tb (by cxx_omega))]; exact hx1.2, _, Storable.ofVal_toVal _, ?_⟩
  refine wp_consequence (fun _ M3 h => ?_) (fun _ _ h => h)
    (ctor_digit_correct rb rp r sx hwx.2.2 M2 hwf2 v0 v1
      (by rw [Mem.read_of_val_eq (hf2 rb (by cxx_omega)), Mem.read_of_val_eq (hfr1 rb hrb)]; exact hret))
  obtain ⟨zs, sz, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨zs, sz, h1, h2, ?_, h4, by cxx_omega,
    fun b hb hbr => by rw [h6 b (by cxx_omega) hbr, hf2 b (by cxx_omega), hfr1 b hb], fun d hd b hb => by
      have := h7 d hd b hb; cxx_omega, fun q hq => by
      rw [h8 q hq, Mem.read_of_val_eq (hf2 rb (by cxx_omega)), Mem.read_of_val_eq (hfr1 rb hrb)]⟩
  subst hsy
  rw [h3, hr, show toInt xs sx = signed sx (value xs) from rfl,
    show toInt [d] 0 = signed 0 (value [d]) from rfl, tmod_signed]
  simp [value]

end DivOperatorProofs
