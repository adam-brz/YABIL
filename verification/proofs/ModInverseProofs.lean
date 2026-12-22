/-
Proofs about `mod_inverse` of libs/math/src/Math.cpp (from line 205), for 64- and 32-bit limbs: the
`std::invalid_argument` for `n ≤ 0`; for `n > 0` the inverse for `gcd(a, n) = 1`, and the `std::runtime_error` (its
message built with `a.to_str()`) otherwise.
-/
import Gen.Bigint
import CxxTactic
import ExtGcdProofs
import ThrowProofs
import ToStringPow2Proofs

open Cxx CxxStd
namespace ModInverseProofs
open BigIntBasics BigIntMembers CompareProofs CtorProofs DivBasecaseProofs DivOperatorProofs ExtGcdProofs Limbs
  OperatorPlusProofs Strings ToString10Proofs ToStringPow2Proofs

/-- The string literals `mod_inverse` reads when it throws: `"0"` (in `to_string`), `"number: "` and
`" is not invertible"`, as at the start of the program. -/
def Lits (m : Mem) : Prop :=
  m.read Cpp.string_literal_4907F150260F32CE = some (.array [.bv 8 48, .bv 8 0]) ∧
  m.read Cpp.string_literal_1DEF8EBA026FF4F6 = some (.array (([110, 117, 109, 98, 101, 114, 58, 32, 0] :
    List (BitVec 8)).map Storable.toVal)) ∧
  m.read Cpp.string_literal_134E36469C135CD8 = some (.array (([32, 105, 115, 32, 110, 111, 116, 32, 105, 110, 118,
    101, 114, 116, 105, 98, 108, 101, 0] : List (BitVec 8)).map Storable.toVal))

/-- `Lits` holds in `Cpp.initialMem impl`, the memory the program starts with, on every implementation `impl`. -/
theorem lits_initial (impl : Implementation) : Lits (Cpp.initialMem impl) := by
  simp only [Lits, Cpp.string_literal_4907F150260F32CE.eq_loc, Cpp.string_literal_1DEF8EBA026FF4F6.eq_loc,
    Cpp.string_literal_134E36469C135CD8.eq_loc]
  simp [Cpp.initialMem, Mem.read_loc]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
/-- **`math::mod_inverse(a, n)`** for `n > 0` (canonical `a`, `n`; `n` of fewer than `2^51` limbs):
for `gcd(a, n) = 1` the inverse of `a` modulo `n` in `[0, n)`, in fresh storage; otherwise (`a` of fewer than `2^50`
limbs, the literals as at the start) a `std::runtime_error`. -/
theorem mod_inverse_spec (ab : Nat) (ap : List Nat) (nb : Nat)
    (np : List Nat) (rb : Nat) (rp : List Nat) (xs ns : List (BitVec W)) (sx sn : BitVec 8) (m : Mem) (hwf : m.wf)
    (hx : bigIntAt m ab ap xs sx) (hn : bigIntAt m nb np ns sn) (hwx : WellFormed xs sx) (hwn : WellFormed ns sn)
    (hxl : xs.length < 2 ^ 53) (hnl : ns.length < 2 ^ 51) (hpos : 0 < toInt ns sn)
    (hthrow : Int.gcd (toInt xs sx) (toInt ns sn) ≠ 1 → xs.length < 2 ^ 50 ∧ Lits m)
    (v0 v1 : Val) (hret : m.read (.loc rb rp) = some (.struct [v0, v1]))
    (hrn : rb ≠ nb) (hrsn : ∀ d, vectorData m (.loc nb (np ++ [0])) d → d.block ≠ some rb) :
    wp (Cpp.yabil.math.mod_inverse (.loc ab ap) (.loc nb np) (.loc rb rp)) (fun _ m' =>
      Int.gcd (toInt xs sx) (toInt ns sn) = 1 ∧ ∃ v, CtorPost m rb rp v m' ∧
        0 ≤ v ∧ v < toInt ns sn ∧ (toInt xs sx * v) % toInt ns sn = 1 % toInt ns sn)
      (fun e _ => Int.gcd (toInt xs sx) (toInt ns sn) ≠ 1 ∧ e.type = "std::runtime_error") m := by
  have hN0 : toInt ns sn ≠ 0 := by cxx_omega
  have hNa : 0 < (toInt ns sn).natAbs := Int.natAbs_pos.mpr hN0
  have hns0 : ns ≠ [] := fun e => by
    have h := natAbs_toInt ns sn; rw [(eq_nil_iff_val_eq_zero ns hwn.1).mp e] at h; cxx_omega
  cxx_vcgen [Cpp.yabil.math.mod_inverse]
  -- `n.is_negative() || n.is_zero()` is false.
  refine is_negative_correct nb np ns sn m hn hwn _ _ ⟨fun _ => ?_, fun h => absurd hpos (by simp at h; cxx_omega)⟩
  refine is_zero_correct nb np ns m hn.1 _ _ ⟨fun hz => absurd (by simpa using hz) hns0, fun _ => ?_⟩
  simp only [Mem.allocate_next, Ptr.field_loc]
  rw [show (((m.allocate TripleInd).allocate CppClass.yabil.bigint.BigInt.indeterminate).allocate
    CppClass.yabil.bigint.BigInt.indeterminate).allocate CppClass.yabil.bigint.BigInt.indeterminate = alloc4 m from rfl]
  obtain ⟨hwf0, hn0, hf0, ⟨a0, a1, c0, c1, c2, c3, hR0⟩, ⟨u10, u11, hr1⟩, ⟨u20, u21, hr2⟩, ⟨u30, u31, hr3⟩⟩ :=
    alloc4_facts m hwf
  generalize alloc4 m = M0 at hwf0 hn0 hf0 hR0 hr1 hr2 hr3 ⊢
  have hnb : nb < m.next := Mem.blk_lt_of_read hwf hn.2
  have hrb : rb < m.next := Mem.blk_lt_of_read hwf hret
  -- What stays below `m.next`.
  have keepN : ∀ M' : Mem, (∀ b, b < m.next → M'.val b = m.val b) → bigIntAt M' nb np ns sn := fun M' h =>
    bigIntAt_congr hn (h nb hnb) (fun d hd b hb => h b (vectorData_blk_lt hn.1 hd hwf b hb))
  have hdN : ∀ M' : Mem, (∀ b, b < m.next → M'.val b = m.val b) →
      ∀ d, vectorData M' (.loc nb (np ++ [0])) d → ∀ b, d.block = some b → b < m.next := fun M' h d hd b hb =>
    vectorData_blk_lt hn.1 ((vectorData_iff (h nb hnb) _ d).1 hd) hwf b hb
  -- `__t3 = a % n`
  refine wp_consequence (fun _ M1 h1 => ?_) (fun _ _ h => h.elim)
    (mod_correct ab ap nb np (m.next + 3) [] xs ns sx sn M0 hwf0
      (bigIntAt_frame hx hwf hf0) (keepN M0 hf0) hwx hwn hxl (by cxx_omega) hns0 u30 u31 hr3)
  obtain ⟨z3, s3, hz3, hw3, hv3, hwf1, hn1, hf1, hs1, -⟩ := h1
  have hfr1 : ∀ b, b < m.next → M1.val b = m.val b := fun b hb => by rw [hf1 b (by cxx_omega) (by cxx_omega), hf0 b hb]
  have hz3l : value z3 < value ns := by
    rw [← natAbs_toInt z3 s3, ← natAbs_toInt ns sn, hv3, Int.natAbs_tmod]
    exact Nat.mod_lt _ hNa
  -- `__t2 = __t3 + n`
  refine wp_consequence (fun _ M2 h2 => ?_) (fun _ _ h => h.elim)
    (operator_plus_correct (m.next + 3) [] nb np (m.next + 2) [] z3 ns s3 sn M1 hwf1 hz3 (keepN M1 hfr1) hw3.1 hwn.1
      hw3.2.2 hwn.2.2 (by have := length_le_of_value_lt z3 ns hw3.1 hz3l; cxx_omega) (by cxx_omega) u20 u21
      (by rw [Mem.read_of_val_eq (hf1 _ (by cxx_omega) (by cxx_omega))]; exact hr2) (by cxx_omega) (by cxx_omega) (Or.inl (by cxx_omega))
      (fun d hd e => by have := hs1 d hd _ e; cxx_omega) (fun d hd e => by have := hdN M1 hfr1 d hd _ e; cxx_omega))
  obtain ⟨z2, s2, hz2, hw2, hv2, hz3', -, hk2, hs2, -⟩ := h2
  have hwf2 := hk2.wf
  have hn2 := hk2.next_le
  have hf2 := hk2.val
  have hfr2 : ∀ b, b < m.next → M2.val b = m.val b := fun b hb => by rw [hf2 b (by cxx_omega) (by cxx_omega), hfr1 b hb]
  -- The values: `__t3 = a tmod n`, `__t2 = __t3 + n ≥ 0`, `__t1 = __t2 tmod n = a emod n`.
  have hlt := Int.natAbs_tmod (toInt xs sx) (toInt ns sn)
  have hlt2 := Nat.mod_lt (toInt xs sx).natAbs hNa
  have hrange : 0 ≤ toInt z2 s2 := by rw [hv2, hv3]; cxx_omega
  have hz2l : value z2 < 2 * value ns := by
    rw [← natAbs_toInt z2 s2, ← natAbs_toInt ns sn, hv2, hv3]; cxx_omega
  have hz2len : z2.length ≤ ns.length + 1 := by
    have hW1 : 1 ≤ W := by simp [W, CppType.yabil.bigint.bigint_base_t.width]
    refine length_le_of_value_lt_pow z2 hw2.1 _ (Nat.lt_of_lt_of_le hz2l ?_)
    rw [Nat.mul_add, Nat.pow_add, Nat.mul_comm 2]
    exact Nat.mul_le_mul (Nat.le_of_lt (Limbs.value_lt ns)) (Nat.le_trans (by decide : 2 ≤ 2 ^ 1)
      (Nat.pow_le_pow_right (by decide) (by cxx_omega)))
  -- `__t1 = __t2 % n`
  refine wp_consequence (fun _ M3 h3 => ?_) (fun _ _ h => h.elim)
    (mod_correct (m.next + 2) [] nb np (m.next + 1) [] z2 ns s2 sn M2 hwf2
      hz2 (keepN M2 hfr2) hw2 hwn (by cxx_omega) (by cxx_omega) hns0 u10 u11
      (by rw [Mem.read_of_val_eq (hf2 _ (by cxx_omega) (by cxx_omega)), Mem.read_of_val_eq (hf1 _ (by cxx_omega) (by cxx_omega))]
          exact hr1))
  obtain ⟨z1, s1, hz1, hw1, hv1, hwf3, hn3, hf3, hs3, -⟩ := h3
  have hfr3 : ∀ b, b < m.next → M3.val b = m.val b := fun b hb => by rw [hf3 b (by cxx_omega) (by cxx_omega), hfr2 b hb]
  have hA : toInt z1 s1 = toInt xs sx % toInt ns sn := by
    rw [hv1, hv2, hv3, Int.tmod_eq_emod_of_nonneg (by rw [← hv3, ← hv2]; exact hrange), Int.tmod_def,
      show toInt xs sx - toInt ns sn * (toInt xs sx).tdiv (toInt ns sn) + toInt ns sn =
        toInt xs sx + toInt ns sn * (1 - (toInt xs sx).tdiv (toInt ns sn)) by grind, Int.add_mul_emod_self_left]
  have hA0 : 0 ≤ toInt z1 s1 := by rw [hA]; exact Int.emod_nonneg _ hN0
  have hA1 : toInt z1 s1 < toInt ns sn := by rw [hA]; exact Int.emod_lt_of_pos _ hpos
  have hgA : Int.gcd (toInt z1 s1) (toInt ns sn) = Int.gcd (toInt xs sx) (toInt ns sn) := by
    rw [hA, Int.emod_def, Int.gcd_comm, Int.mul_comm, Int.gcd_sub_mul_right_right, Int.gcd_comm]
  have hz1l : value z1 < value ns := by
    rw [← natAbs_toInt z1 s1, ← natAbs_toInt ns sn]; cxx_omega
  -- `extended_gcd(__t1, n)` into `result`
  refine wp_consequence (fun _ M4 h4 => ?_) (fun _ _ h => h.elim)
    (extended_gcd_correct (m.next + 1) [] nb np m.next [] z1 ns s1 sn M3 hwf3
      hz1 (keepN M3 hfr3) hw1 hwn
      (by have := length_le_of_value_lt z1 ns hw1.1 hz1l; cxx_omega) hnl a0 a1 c0 c1 c2 c3
      (by rw [Mem.read_of_val_eq (hf3 _ (by cxx_omega) (by cxx_omega)), Mem.read_of_val_eq (hf2 _ (by cxx_omega) (by cxx_omega)),
          Mem.read_of_val_eq (hf1 _ (by cxx_omega) (by cxx_omega))]; exact hR0))
  obtain ⟨g, sg, cs, ss, ct, st, hT4, hwg, hwc, hwt, he, hgv, hcs, hwf4, hn4, hf4, -⟩ := h4
  rw [hgA] at hgv
  -- `~BigInt()` of `__t1`, `__t2`, `__t3` and their frees.
  have o1 : ObjIn M4 (m.next + 1) z1 s1 M2.next M3.next :=
    (show ObjIn M3 (m.next + 1) z1 s1 M2.next M3.next from
      ⟨hz1, fun d hd c hc => ⟨hs3 d hd c hc, vectorData_blk_lt hz1.1 hd hwf3 c hc⟩⟩).keep
      (fun c hc => hf4 c (by cxx_omega) (by cxx_omega))
  have o2 : ObjIn M4 (m.next + 2) z2 s2 M1.next M2.next :=
    ((show ObjIn M2 (m.next + 2) z2 s2 M1.next M2.next from
      ⟨hz2, fun d hd c hc => ⟨hs2 d hd c hc, vectorData_blk_lt hz2.1 hd hwf2 c hc⟩⟩).keep
      (fun c hc => hf3 c (by cxx_omega) (by cxx_omega))).keep (fun c hc => hf4 c (by cxx_omega) (by cxx_omega))
  have o3 : ObjIn M4 (m.next + 3) z3 s3 M0.next M1.next :=
    (((show ObjIn M1 (m.next + 3) z3 s3 M0.next M1.next from
      ⟨hz3, fun d hd c hc => ⟨hs1 d hd c hc, vectorData_blk_lt hz3.1 hd hwf1 c hc⟩⟩).keep
      (fun c hc => hf2 c (by cxx_omega) (by cxx_omega))).keep (fun c hc => hf3 c (by cxx_omega) (by cxx_omega))).keep
      (fun c hc => hf4 c (by cxx_omega) (by cxx_omega))
  refine wp_consequence (fun _ m5 h => ⟨h.1, ?_⟩) (fun _ _ h => h) (dtor_band hwf4 o1 (by cxx_omega) _)
  obtain ⟨hwf5, hn5, hf5⟩ := h.2
  generalize m5.deallocate (m.next + 1) = M5 at hwf5 hn5 hf5 ⊢
  refine wp_consequence (fun _ m6 h => ⟨h.1, ?_⟩) (fun _ _ h => h)
    (dtor_band hwf5 (o2.keep (fun c hc => hf5 c (by cxx_omega) (by cxx_omega))) (by cxx_omega) _)
  obtain ⟨hwf6, hn6, hf6⟩ := h.2
  generalize m6.deallocate (m.next + 2) = M6 at hwf6 hn6 hf6 ⊢
  refine wp_consequence (fun _ m7 h => ⟨h.1, ?_⟩) (fun _ _ h => h)
    (dtor_band hwf6 ((o3.keep (fun c hc => hf5 c (by cxx_omega) (by cxx_omega))).keep
      (fun c hc => hf6 c (by cxx_omega) (by cxx_omega))) (by cxx_omega) _)
  obtain ⟨hwf7, hn7, hf7⟩ := h.2
  generalize m7.deallocate (m.next + 3) = M7 at hwf7 hn7 hf7 ⊢
  have hfr7 : ∀ b, b < m.next → M7.val b = m.val b := fun b hb => by
    rw [hf7 b (by cxx_omega) (by cxx_omega), hf6 b (by cxx_omega) (by cxx_omega), hf5 b (by cxx_omega) (by cxx_omega),
      hf4 b (by cxx_omega) (by cxx_omega), hfr3 b hb]
  have hT7 : TripleAt M3.next M7 m.next [] g sg cs ss ct st := hT4.keep hwf4
    (by rw [hf7 _ (by cxx_omega) (by cxx_omega), hf6 _ (by cxx_omega) (by cxx_omega), hf5 _ (by cxx_omega) (by cxx_omega)])
    (fun b hb _ => by rw [hf7 b (by cxx_omega) (by cxx_omega), hf6 b (by cxx_omega) (by cxx_omega), hf5 b (by cxx_omega) (by cxx_omega)])
  -- `result.first > BigInt(1)` is false.
  refine wp_consequence (fun _ M8 h8 => ?_) (fun _ _ h => h.elim) (new_int_correct M7 hwf7 1#32)
  obtain ⟨o, so, ⟨ho, hwf8, hn8, hf8, hs8⟩, hwo, hvo⟩ := h8
  have hT8 := hT7.keep hwf7 (hf8 m.next (by cxx_omega)) (fun b _ hb => hf8 b hb)
  refine wp_consequence (fun r M9 h9 => ?_) (fun _ _ h => h.elim)
    (CompareProofs.operator_gt_correct m.next ([] ++ [0]) M7.next [] g o sg so M8 hwf8 hT8.1 ho hwg hwo)
  obtain ⟨hiff, hwf9, hn9, hf9⟩ := h9
  have o9 : ObjIn M9 M7.next o so (M7.next + 1) M8.next :=
    (show ObjIn M8 M7.next o so (M7.next + 1) M8.next from ⟨ho, fun d hd c hc =>
      ⟨hs8 c ⟨d, hd, hc⟩, vectorData_blk_lt ho.1 hd hwf8 c hc⟩⟩).keep (fun c hc => hf9 c (by cxx_omega))
  refine wp_consequence (fun _ m10 h => ⟨h.1, ?_⟩) (fun _ _ h => h) (dtor_band hwf9 o9 (by cxx_omega) _)
  obtain ⟨hwf10, hn10, hf10⟩ := h.2
  generalize m10.deallocate M7.next = M10 at hwf10 hn10 hf10 ⊢
  have hf710 : ∀ b, b < M7.next → M10.val b = M7.val b := fun b hb => by
    rw [hf10 b (by cxx_omega) (by cxx_omega), hf9 b (by cxx_omega), hf8 b hb]
  have hfr10 : ∀ b, b < m.next → M10.val b = m.val b := fun b hb => by rw [hf710 b (by cxx_omega), hfr7 b hb]
  have hT10 := hT7.keep hwf7 (hf710 m.next (by cxx_omega)) (fun b _ hb => hf710 b hb)
  obtain hg | hg := Decidable.em (Int.gcd (toInt xs sx) (toInt ns sn) ≠ 1)
  · -- `gcd(a, n) > 1`: the `throw`.
    obtain ⟨hxl50, hl0, hlN, hlI⟩ := hthrow hg
    have hg2 : toInt g sg > toInt o so := by
      have : 0 < Int.gcd (toInt xs sx) (toInt ns sn) := Int.gcd_pos_of_ne_zero_right _ hN0
      have h1 : (1#32).toInt = 1 := by decide
      rw [hgv, hvo]; cxx_omega
    refine ⟨fun _ => ?_, fun hr => absurd (hiff.2 hg2) hr⟩
    -- The four temporaries: the exception `R` and the strings `S1 = "number: " + a + " is not invertible"`,
    -- `S2 = "number: " + a`, `S3 = a.to_str()`.
    have hab : ab < m.next := Mem.blk_lt_of_read hwf hx.2
    have hInvB : Cpp.string_literal_134E36469C135CD8.memoryBlock < m.next := Mem.blk_lt_of_read hwf hlI
    have hNumB : Cpp.string_literal_1DEF8EBA026FF4F6.memoryBlock < m.next := Mem.blk_lt_of_read hwf hlN
    have hZeroB : Cpp.string_literal_4907F150260F32CE.memoryBlock < m.next := Mem.blk_lt_of_read hwf hl0
    have hmM : m.next < M10.next := by cxx_omega
    generalize hA : (((M10.allocate CppClass.std.runtime_error.indeterminate).allocate
      CppClass.std.string_i8.indeterminate).allocate CppClass.std.string_i8.indeterminate).allocate
      CppClass.std.string_i8.indeterminate = A
    have hAn : A.next = M10.next + 1 + 1 + 1 + 1 := by rw [← hA]; simp
    have hwfA : A.wf := by
      rw [← hA]; exact Mem.wf_allocate (Mem.wf_allocate (Mem.wf_allocate (Mem.wf_allocate hwf10 _) _) _) _
    have hAv : ∀ b, b < M10.next → A.val b = M10.val b := fun b hb => by
      rw [← hA, alloc_val _ _ b (by simp; cxx_omega), alloc_val _ _ b (by simp; cxx_omega), alloc_val _ _ b (by simp; cxx_omega),
        alloc_val _ _ b hb]
    have hrA : ∀ k, k < 4 → ∃ v, A.read (.loc (M10.next + k) []) = some v := fun k hk => by
      rw [← hA]
      rcases k with _ | _ | _ | _ | k
      · exact ⟨_, by simp [Mem.read_loc, Mem.val_allocate]; rfl⟩
      · exact ⟨_, by simp [Mem.read_loc, Mem.val_allocate]; rfl⟩
      · exact ⟨_, by simp [Mem.read_loc, Mem.val_allocate]; rfl⟩
      · exact ⟨_, by simp [Mem.read_loc, Mem.val_allocate]; rfl⟩
      · cxx_omega
    obtain ⟨o3, ho3⟩ := hrA 3 (by cxx_omega)
    obtain ⟨o2, ho2⟩ := hrA 2 (by cxx_omega)
    obtain ⟨o1, ho1⟩ := hrA 1 (by cxx_omega)
    obtain ⟨o0, ho0⟩ := hrA 0 (by cxx_omega)
    simp only [Nat.add_zero] at ho0
    have hfrA : ∀ b, b < m.next → A.val b = m.val b := fun b hb => by rw [hAv b (by cxx_omega), hfr10 b hb]
    have hW64 : W ≤ 64 := by decide
    have hWl := Nat.mul_le_mul_right xs.length hW64
    have hlenD : (string.decimal (toInt xs sx)).length ≤ W * xs.length + 1 :=
      decimal_length_le (v := W * xs.length) _ (by rw [natAbs_toInt]; exact Limbs.value_lt xs)
    -- `a.to_str()` into `S3`.
    refine wp_consequence (fun _ B1 hB1 => ?_) (fun _ _ h => h.elim)
      (to_str_correct ab ap xs sx 10 (by decide) (by decide) (M10.next + 1 + 1 + 1) [] _ A hwfA
        (bigIntAt_frame hx hwf hfrA) hwx hxl50 (by rw [← hA]; simp [Mem.read_loc, Mem.val_allocate]; rfl) (by cxx_omega)
        (fun d hd e => by
          have hab := Mem.blk_lt_of_read hwf hx.2
          have := vectorData_blk_lt hx.1 ((vectorData_iff (hfrA ab (by cxx_omega)) _ d).mp hd) hwf _ e
          cxx_omega)
        (by rw [Cpp.string_literal_4907F150260F32CE.eq_loc, Mem.read_of_val_eq (hfrA _ hZeroB), ← Cpp.string_literal_4907F150260F32CE.eq_loc]; exact hl0))
    rw [toText, ← decimal_sign] at hB1
    obtain ⟨hs3, hd3, hf3B, hwfB1, hnB1⟩ := hB1
    have hfrB1 : ∀ b, b < M10.next → B1.val b = M10.val b := fun b hb => by
      rw [hf3B b (by cxx_omega) (by cxx_omega), hAv b hb]
    -- `S2 = "number: " + S3`.
    have hAN : arrayAt B1 (Cpp.string_literal_1DEF8EBA026FF4F6.field 0)
        (([110, 117, 109, 98, 101, 114, 58, 32] : List (BitVec 8)) ++ [0]) :=
      arrayAt_lit ((Mem.read_of_val_eq (show B1.val Cpp.string_literal_1DEF8EBA026FF4F6.memoryBlock = m.val Cpp.string_literal_1DEF8EBA026FF4F6.memoryBlock by
        rw [hfrB1 _ (by cxx_omega), hfr10 _ hNumB])).trans hlN)
    refine wp_string_cstr_concat hwfB1 (by rw [Mem.read_of_val_eq (hf3B _ (by cxx_omega) (by cxx_omega))]; exact ho2) hAN
      (by decide) hs3 (fun pb pp ob op h1 h2 => Or.inl (by simp only [Ptr.loc.injEq] at h1 h2; cxx_omega))
      (fun e he h => by simp [Ptr.block] at h; have := hd3 e _ he h; cxx_omega)
      (by simp only [List.length_cons, List.length_nil]; cxx_omega) _ _
      (fun B2 hs2 hs3' hkB2 hfreshB2 _ => ?_)
    have hwfB2 := hkB2.wf
    have hnB2 := hkB2.next_le
    have hfrB2' := hkB2.val
    have hfrB2 : ∀ b, b < M10.next → B2.val b = M10.val b := fun b hb => by
      rw [hfrB2' b (by cxx_omega) (by simp [Ptr.block]; cxx_omega), hfrB1 b hb]
    -- `S1 = S2 + " is not invertible"`.
    have hAI : arrayAt B2 (Cpp.string_literal_134E36469C135CD8.field 0)
        (([32, 105, 115, 32, 110, 111, 116, 32, 105, 110, 118, 101, 114, 116, 105, 98, 108, 101] : List (BitVec 8)) ++
          [0]) :=
      arrayAt_lit ((Mem.read_of_val_eq (show B2.val Cpp.string_literal_134E36469C135CD8.memoryBlock = m.val Cpp.string_literal_134E36469C135CD8.memoryBlock by
        rw [hfrB2 _ (by cxx_omega), hfr10 _ hInvB])).trans hlI)
    refine wp_string_concat_cstr hwfB2 (by
        rw [Mem.read_of_val_eq (hfrB2' _ (by cxx_omega) (by simp [Ptr.block])), Mem.read_of_val_eq (hf3B _ (by cxx_omega)
          (by cxx_omega))]; exact ho1) hs2 hAI (by decide)
      (fun pb pp ob op h1 h2 => Or.inl (by simp only [Ptr.loc.injEq] at h1 h2; cxx_omega))
      (fun e he h => by simp [Ptr.block] at h; have := hfreshB2 e _ he h; cxx_omega)
      (by simp only [List.length_append, List.length_cons, List.length_nil]; cxx_omega) _ _
      (fun B3 hs1 hs2' hkB3 hfreshB3 _ => ?_)
    have hwfB3 := hkB3.wf
    have hnB3 := hkB3.next_le
    have hfrB3 := hkB3.val
    have hs3B3 := string_keep hs3' hwfB2 (fun b => b < B2.next ∧ b ≠ M10.next + 1) ⟨by cxx_omega, by cxx_omega⟩
      (fun d b hd hb => ⟨stringData_blk_lt hs3' hwfB2 hd b hb, by
        have := hd3 d b ((stringData_of_val (hfrB2' _ (by cxx_omega) (by simp [Ptr.block]))).mp hd) hb
        cxx_omega⟩)
      (fun b hb hP => hfrB3 b hP.1 (by simp [Ptr.block]; cxx_omega))
    have hfrB3' : ∀ b, b < M10.next → B3.val b = M10.val b := fun b hb => by
      rw [hfrB3 b (by cxx_omega) (by simp [Ptr.block]; cxx_omega), hfrB2 b hb]
    -- `std::runtime_error(S1)` in `R`.
    obtain ⟨vR, hR3⟩ : ∃ v, B3.read (.loc M10.next []) = some v := ⟨_, by
      rw [Mem.read_of_val_eq (hfrB3 _ (by cxx_omega) (by simp [Ptr.block])),
        Mem.read_of_val_eq (hfrB2' _ (by cxx_omega) (by simp [Ptr.block])), Mem.read_of_val_eq (hf3B _ (by cxx_omega)
          (by cxx_omega))]; exact ho0⟩
    simp only [wp_bind, wp_stdexcept_ctor_string _ hs1, wp_storeVal]
    obtain ⟨B5, hw5⟩ := Mem.write_exists (B3.allocate (.array (string.charVals
      (([110, 117, 109, 98, 101, 114, 58, 32] : List (BitVec 8)) ++ string.decimal (toInt xs sx) ++
        [32, 105, 115, 32, 110, 111, 116, 32, 105, 110, 118, 101, 114, 116, 105, 98, 108, 101]))))
      M10.next [] (.struct [.ptr ((Ptr.loc B3.next []).field 0)]) vR
      (by rw [alloc_read_old _ _ _ (by cxx_omega)]; exact hR3)
    refine ⟨B5, hw5, ?_⟩
    have hwf5 := Mem.wf_write (Mem.wf_allocate hwfB3 _) hw5
    have hn5 : B5.next = B3.next + 1 := by rw [Mem.write_next _ _ _ _ hw5]; simp
    have hf5 : ∀ b, b < B3.next → b ≠ M10.next → B5.val b = B3.val b := fun b hb hne => by
      rw [Mem.val_write_other _ _ _ _ _ _ hw5 (by cxx_omega), alloc_val _ _ b hb]
    -- Where the storages of the strings are: `S3`'s in `[A.next, B1.next)`, `S2`'s in `[B1.next, B2.next)`, `S1`'s in
    -- `[B2.next, B3.next)`.
    have hS3r : ∀ X : Mem, X.val (M10.next + 1 + 1 + 1) = B1.val (M10.next + 1 + 1 + 1) →
        ∀ d b, stringData X (.loc (M10.next + 1 + 1 + 1) []) d → d.block = some b → A.next ≤ b ∧ b < B1.next :=
      fun X hX d b hd hb => have hd' := (stringData_of_val hX).mp hd
        ⟨hd3 d b hd' hb, stringData_blk_lt hs3 hwfB1 hd' b hb⟩
    have hS2r : ∀ X : Mem, X.val (M10.next + 1 + 1) = B2.val (M10.next + 1 + 1) →
        ∀ d b, stringData X (.loc (M10.next + 1 + 1) []) d → d.block = some b → B1.next ≤ b ∧ b < B2.next :=
      fun X hX d b hd hb => have hd' := (stringData_of_val hX).mp hd
        ⟨hfreshB2 d b hd' hb, stringData_blk_lt hs2 hwfB2 hd' b hb⟩
    have hS1r : ∀ X : Mem, X.val (M10.next + 1) = B3.val (M10.next + 1) →
        ∀ d b, stringData X (.loc (M10.next + 1) []) d → d.block = some b → B2.next ≤ b ∧ b < B3.next :=
      fun X hX d b hd hb => have hd' := (stringData_of_val hX).mp hd
        ⟨hfreshB3 d b hd' hb, stringData_blk_lt hs1 hwfB3 hd' b hb⟩
    have h23 : B3.val (M10.next + 1 + 1) = B2.val (M10.next + 1 + 1) := hfrB3 _ (by cxx_omega) (by simp [Ptr.block])
    have h33 : B3.val (M10.next + 1 + 1 + 1) = B1.val (M10.next + 1 + 1 + 1) := by
      rw [hfrB3 _ (by cxx_omega) (by simp [Ptr.block]), hfrB2' _ (by cxx_omega) (by simp [Ptr.block])]
    -- The destructors of `S1`, `S2`, `S3` and their frees.
    have hs1_5 := string_keep hs1 hwfB3 (fun b => b ≠ M10.next) (by cxx_omega)
      (fun d b hd hb => by have := hS1r B3 rfl d b hd hb; cxx_omega) (fun b hb hP => hf5 b hb hP)
    have h15 : B5.val (M10.next + 1) = B3.val (M10.next + 1) := hf5 _ (by cxx_omega) (by cxx_omega)
    refine string_dtor_free hs1_5 hwf5 _ _ (fun D1 hwfD1 hnD1 hfD1 => ?_)
    have hfD1' : ∀ b, b < B2.next → b ≠ M10.next + 1 → b ≠ M10.next → D1.val b = B3.val b := fun b hb h1 h0 => by
      rw [hfD1 b h1 (fun d hd e => by have := hS1r B5 h15 d b hd e; cxx_omega), hf5 b (by cxx_omega) h0]
    have hs2_1 := string_keep hs2' hwfB3 (fun b => b < B2.next ∧ b ≠ M10.next + 1 ∧ b ≠ M10.next)
      ⟨by cxx_omega, by cxx_omega, by cxx_omega⟩ (fun d b hd hb => by have := hS2r B3 h23 d b hd hb; cxx_omega)
      (fun b hb hP => hfD1' b hP.1 hP.2.1 hP.2.2)
    have h21 : D1.val (M10.next + 1 + 1) = B3.val (M10.next + 1 + 1) := hfD1' _ (by cxx_omega) (by cxx_omega) (by cxx_omega)
    refine string_dtor_free hs2_1 hwfD1 _ _ (fun D2 hwfD2 hnD2 hfD2 => ?_)
    have hfD2' : ∀ b, b < B1.next → b ≠ M10.next + 1 + 1 → b ≠ M10.next + 1 → b ≠ M10.next → D2.val b = B3.val b :=
      fun b hb h2 h1 h0 => by
        rw [hfD2 b h2 (fun d hd e => by have := hS2r D1 (h21.trans h23) d b hd e; cxx_omega), hfD1' b (by cxx_omega) h1 h0]
    have hs3_2 := string_keep hs3B3 hwfB3 (fun b => b < B1.next ∧ b ≠ M10.next + 1 + 1 ∧ b ≠ M10.next + 1 ∧
        b ≠ M10.next) ⟨by cxx_omega, by cxx_omega, by cxx_omega, by cxx_omega⟩
      (fun d b hd hb => by have := hS3r B3 h33 d b hd hb; cxx_omega)
      (fun b hb hP => hfD2' b hP.1 hP.2.1 hP.2.2.1 hP.2.2.2)
    have h32 : D2.val (M10.next + 1 + 1 + 1) = B3.val (M10.next + 1 + 1 + 1) :=
      hfD2' _ (by cxx_omega) (by cxx_omega) (by cxx_omega) (by cxx_omega)
    refine string_dtor_free hs3_2 hwfD2 _ _ (fun D3 hwfD3 hnD3 hfD3 => ?_)
    -- `~pair()` of `result`.
    have hD3 : ∀ b, b < M10.next → D3.val b = M10.val b := fun b hb => by
      rw [hfD3 b (by cxx_omega) (fun d hd e => by have := hS3r D2 (h32.trans h33) d b hd e; cxx_omega),
        hfD2' b (by cxx_omega) (by cxx_omega) (by cxx_omega) (by cxx_omega), hfrB3' b hb]
    exact triple_dtor_free hwfD3 (hT10.keep hwf10 (hD3 _ (by cxx_omega)) (fun b _ hb => hD3 b hb))
      (fun _ => Int.gcd (toInt xs sx) (toInt ns sn) ≠ 1) _ (fun _ _ _ _ => hg)
  replace hg : Int.gcd (toInt xs sx) (toInt ns sn) = 1 := Decidable.not_not.mp hg
  have hg1 : toInt g sg = 1 := by
    rw [hgv, hg]; rfl
  have hcsN : (toInt cs ss).natAbs < (toInt ns sn).natAbs := by
    have := hcs (by cxx_omega); rw [hg1] at this; simpa using this
  have key : ∀ v k : Int, v = toInt cs ss + toInt ns sn * k →
      toInt xs sx * v % toInt ns sn = 1 % toInt ns sn := by
    intro v k hv
    have hq := Int.emod_add_mul_ediv (toInt xs sx) (toInt ns sn)
    rw [← hA] at hq
    rw [hg1] at he
    generalize toInt xs sx / toInt ns sn = q at hq
    rw [show toInt xs sx * v = 1 + toInt ns sn * (q * toInt cs ss + toInt z1 s1 * k + toInt ns sn * q * k -
      toInt ct st) by rw [hv, ← hq]; grind, Int.add_mul_emod_self_left]
  refine ⟨fun hr => absurd (hiff.1 hr) (by rw [hg1, hvo]; decide), fun _ => ?_⟩
  -- `~pair()` of `result` after the result is in `ret`.
  have tail : ∀ (M11 : Mem) (zs : List (BitVec W)) (sz : BitVec 8), M11.wf → M10.next ≤ M11.next →
      (∀ b, b < M10.next → b ≠ rb → M11.val b = M10.val b) → bigIntAt M11 rb rp zs sz → WellFormed zs sz →
      (∀ d, vectorData M11 (.loc rb (rp ++ [0])) d → ∀ b, d.block = some b → M10.next ≤ b) →
      0 ≤ toInt zs sz → toInt zs sz < toInt ns sn → toInt xs sx * toInt zs sz % toInt ns sn = 1 % toInt ns sn →
      (∀ q, PathDisjoint rp q → M11.read (.loc rb q) = m.read (.loc rb q)) →
      wp (Cpp.std.«pair<yabil::bigint::BigInt, std::pair<yabil::bigint::BigInt, yabil::bigint::BigInt>>».dtor
        (.loc m.next [])) (fun _ m' => (m'.val m.next).isSome = true ∧ Int.gcd (toInt xs sx) (toInt ns sn) = 1 ∧
          ∃ v, CtorPost m rb rp v (m'.deallocate m.next) ∧ 0 ≤ v ∧ v < toInt ns sn ∧
            toInt xs sx * v % toInt ns sn = 1 % toInt ns sn) (fun _ _ => False) M11 := by
    intro M11 zs sz hwf11 hn11 hf11 hz hwz hsz e0 e1 e2 hp11
    have hk11 : M11.val m.next = M10.val m.next := hf11 m.next (by cxx_omega) (by cxx_omega)
    have hT11 := hT10.keep hwf10 hk11 (fun b _ hb => hf11 b hb (by cxx_omega))
    have hTS : ∀ (p : List Nat) (l : List Val), vectorAt 64 M10 (.loc m.next p) l →
        FreshStore M3.next M10 (.loc m.next p) → ∀ d, vectorData M11 (.loc m.next p) d → ∀ b, d.block = some b →
        M3.next ≤ b ∧ b < M10.next := fun p l hv hfs d hd b hb =>
      have hd' := (vectorData_iff hk11 p d).1 hd
      ⟨hfs d hd' b hb, vectorData_blk_lt hv hd' hwf10 b hb⟩
    obtain ⟨t0, t1, t2, f0, f1, f2, -, -, -⟩ := hT10
    refine wp_consequence (fun _ m12 h => ⟨h.1, ?_⟩) (fun _ _ h => h)
      (triple_dtor_free hwf11 hT11 (fun M' => M'.wf ∧ M'.next = M11.next ∧ ∀ b, b ≠ m.next →
        (∀ d, vectorData M11 (.loc m.next ([] ++ [0] ++ [0])) d → d.block ≠ some b) →
        (∀ d, vectorData M11 (.loc m.next ([] ++ [1] ++ [0] ++ [0])) d → d.block ≠ some b) →
        (∀ d, vectorData M11 (.loc m.next ([] ++ [1] ++ [1] ++ [0])) d → d.block ≠ some b) → M'.val b = M11.val b) _
        (fun M' a b c => ⟨a, b, c⟩))
    obtain ⟨hwf12, hn12, hf12⟩ := h.2
    generalize m12.deallocate m.next = M12 at hwf12 hn12 hf12 ⊢
    have hout : ∀ b, b ≠ m.next → (b < M3.next ∨ M10.next ≤ b) → M12.val b = M11.val b := fun b h1 h2 =>
      hf12 b h1 (fun d hd e => by have := hTS _ _ t0.1 f0 d hd b e; cxx_omega)
        (fun d hd e => by have := hTS _ _ t1.1 f1 d hd b e; cxx_omega)
        (fun d hd e => by have := hTS _ _ t2.1 f2 d hd b e; cxx_omega)
    have hrv : M12.val rb = M11.val rb := hout rb (by cxx_omega) (by cxx_omega)
    refine ⟨hg, toInt zs sz, ⟨zs, sz, bigIntAt_congr hz hrv (fun d hd b hb => hout b
        (by have := hsz d hd b hb; cxx_omega) (by have := hsz d hd b hb; cxx_omega)), hwz, rfl, hwf12, by cxx_omega,
      fun b hb hne => ?_, fun d hd b hb => ?_, fun q hq => by rw [Mem.read_of_val_eq hrv, hp11 q hq]⟩, e0, e1, e2⟩
    · rw [hout b (by cxx_omega) (by cxx_omega), hf11 b (by cxx_omega) hne, hfr10 b hb]
    · have := hsz d ((vectorData_iff hrv _ d).1 hd) b hb; cxx_omega
  have hcs10 : bigIntAt M10 m.next ([] ++ [1] ++ [0]) cs ss := hT10.2.1
  have hret10 : M10.read (.loc rb rp) = some (.struct [v0, v1]) := by
    rw [Mem.read_of_val_eq (hfr10 rb hrb)]; exact hret
  have hcsl : cs.length ≤ ns.length := length_le_of_value_lt cs ns hwc.1 (by
    rw [← natAbs_toInt cs ss, ← natAbs_toInt ns sn]; exact hcsN)
  refine is_negative_correct _ _ _ _ _ hcs10 hwc _ _ ⟨fun hneg => ?_, fun hnn => ?_⟩
  · -- `x + n`
    have hneg' : toInt cs ss < 0 := by simpa using hneg
    refine wp_consequence (fun _ M11 h => ?_) (fun _ _ h => h.elim)
      (operator_plus_correct m.next ([] ++ [1] ++ [0]) nb np rb rp cs ns ss sn M10 hwf10 hcs10 (keepN M10 hfr10)
        hwc.1 hwn.1 hwc.2.2 hwn.2.2 (by cxx_omega) (by cxx_omega) v0 v1 hret10 (by cxx_omega) hrn (Or.inl (by cxx_omega))
        (fun d hd e => by have := hT10.2.2.2.2.1 d hd rb e; cxx_omega)
        (fun d hd e => hrsn d ((vectorData_iff (hfr10 nb hnb) _ d).1 hd) e))
    obtain ⟨zs, sz, hz, hwz, hvz, -, -, hk11, hs11, hp11⟩ := h
    have hwf11 := hk11.wf
    have hn11 := hk11.next_le
    have hf11 := hk11.val
    exact wp_consequence (fun _ _ h => h) (fun _ _ h => h.elim)
      (tail M11 zs sz hwf11 hn11 hf11 hz hwz hs11 (by cxx_omega) (by cxx_omega) (key _ 1 (by rw [hvz]; cxx_omega))
        (fun q hq => by rw [hp11 q hq, Mem.read_of_val_eq (hfr10 rb hrb)]))
  · -- `x`
    have hnn' : 0 ≤ toInt cs ss := by simpa using hnn
    refine wp_consequence (fun _ M11 h => ?_) (fun _ _ h => h.elim)
      (ctor_copy_paths rb rp m.next ([] ++ [1] ++ [0]) cs ss M10 hwf10 hcs10 v0 v1 hret10 (by cxx_omega)
        (fun d hd e => by have := hT10.2.2.2.2.1 d hd rb e; cxx_omega))
    obtain ⟨hz, hwf11, hn11, hf11, hs11, hp11⟩ := h
    exact wp_consequence (fun _ _ h => h) (fun _ _ h => h.elim)
      (tail M11 cs ss hwf11 hn11 hf11 hz hwc hs11 hnn' (by cxx_omega) (key _ 0 (by cxx_omega))
        (fun q hq => by rw [hp11 q hq, Mem.read_of_val_eq (hfr10 rb hrb)]))

/-- **`math::mod_inverse(a, n)`** for `n > 0` and `gcd(a, n) = 1` (canonical `a`, `n`; `n` of fewer than `2^51` limbs):
the inverse of `a` modulo `n` in `[0, n)`, in fresh storage. -/
theorem mod_inverse_correct (ab : Nat) (ap : List Nat) (nb : Nat)
    (np : List Nat) (rb : Nat) (rp : List Nat) (xs ns : List (BitVec W)) (sx sn : BitVec 8) (m : Mem) (hwf : m.wf)
    (hx : bigIntAt m ab ap xs sx) (hn : bigIntAt m nb np ns sn) (hwx : WellFormed xs sx) (hwn : WellFormed ns sn)
    (hxl : xs.length < 2 ^ 53) (hnl : ns.length < 2 ^ 51) (hpos : 0 < toInt ns sn)
    (hg : Int.gcd (toInt xs sx) (toInt ns sn) = 1) (v0 v1 : Val) (hret : m.read (.loc rb rp) = some (.struct [v0, v1]))
    (hrn : rb ≠ nb) (hrsn : ∀ d, vectorData m (.loc nb (np ++ [0])) d → d.block ≠ some rb) :
    wpOk (Cpp.yabil.math.mod_inverse (.loc ab ap) (.loc nb np) (.loc rb rp)) (fun _ m' => ∃ v, CtorPost m rb rp v m' ∧
      0 ≤ v ∧ v < toInt ns sn ∧ (toInt xs sx * v) % toInt ns sn = 1 % toInt ns sn) m :=
  wp_consequence (fun _ _ h => h.2) (fun _ _ h => h.1 hg)
    (mod_inverse_spec ab ap nb np rb rp xs ns sx sn m hwf hx hn hwx hwn hxl hnl hpos
      (fun h => absurd hg h) v0 v1 hret hrn hrsn)

/-- **`math::mod_inverse(a, n)`** for `n > 0` and `gcd(a, n) ≠ 1` (canonical `a` of fewer than `2^50` limbs, `n` of
fewer than `2^51`, the literals as at the start): `throw std::runtime_error("number: " + a.to_str() + " is not
invertible")`. -/
theorem mod_inverse_throws (ab : Nat) (ap : List Nat) (nb : Nat)
    (np : List Nat) (rb : Nat) (rp : List Nat) (xs ns : List (BitVec W)) (sx sn : BitVec 8) (m : Mem) (hwf : m.wf)
    (hx : bigIntAt m ab ap xs sx) (hn : bigIntAt m nb np ns sn) (hwx : WellFormed xs sx) (hwn : WellFormed ns sn)
    (hxl : xs.length < 2 ^ 50) (hnl : ns.length < 2 ^ 51) (hpos : 0 < toInt ns sn)
    (hg : Int.gcd (toInt xs sx) (toInt ns sn) ≠ 1) (hlit : Lits m) (v0 v1 : Val)
    (hret : m.read (.loc rb rp) = some (.struct [v0, v1]))
    (hrn : rb ≠ nb) (hrsn : ∀ d, vectorData m (.loc nb (np ++ [0])) d → d.block ≠ some rb) :
    wp (Cpp.yabil.math.mod_inverse (.loc ab ap) (.loc nb np) (.loc rb rp)) (fun _ _ => False)
      (fun e _ => e.type = "std::runtime_error") m :=
  wp_consequence (fun _ _ h => hg h.1) (fun _ _ h => h.2)
    (mod_inverse_spec ab ap nb np rb rp xs ns sx sn m hwf hx hn hwx hwn (by cxx_omega) hnl hpos
      (fun _ => ⟨hxl, hlit⟩) v0 v1 hret hrn hrsn)

/-- **`math::mod_inverse(a, n)` for `n ≤ 0`** (canonical `n`) throws `std::invalid_argument`: the exception object is
the only new block and no existing block changes. -/
theorem mod_inverse_throws_nonpos (ab : Nat) (ap : List Nat) (nb : Nat) (np : List Nat) (rb : Nat) (rp : List Nat)
    (ns : List (BitVec W)) (sn : BitVec 8) (m : Mem) (hwf : m.wf) (hn : bigIntAt m nb np ns sn)
    (hwn : WellFormed ns sn) (hnp : toInt ns sn ≤ 0) :
    wp (Cpp.yabil.math.mod_inverse (.loc ab ap) (.loc nb np) (.loc rb rp)) (fun _ _ => False)
      (fun e m' => e.type = "std::invalid_argument" ∧ m'.wf ∧ m'.next = m.next + 1 ∧
        ∀ b, b < m.next → m'.val b = m.val b) m := by
  cxx_vcgen [Cpp.yabil.math.mod_inverse]
  refine is_negative_correct nb np ns sn m hn hwn _ _ ⟨fun _ => ?_, fun _ =>
    ThrowProofs.ctor_literal_frame m hwf _ _ _ (fun M' a b c => ⟨a, b, c⟩)⟩
  have hns0 : ns = [] := by
    rcases hwn.2.2 with rfl | rfl
    · exact (eq_nil_iff_val_eq_zero ns hwn.1).mpr (by rw [toInt_zero] at hnp; cxx_omega)
    · exact (eq_nil_iff_val_eq_zero ns hwn.1).mpr (by simp_all [toInt])
  exact is_zero_correct nb np ns m hn.1 _ _ ⟨fun _ => ThrowProofs.ctor_literal_frame m hwf _ _ _
    (fun M' a b c => ⟨a, b, c⟩), fun hz => absurd hns0 (by simpa using hz)⟩

end ModInverseProofs
