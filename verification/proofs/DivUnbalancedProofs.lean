/-
Proofs about the unbalanced division (libs/bigint/src/arithmetic/Div.cpp, `div_unsigned_unbalanced`), for 64- and
32-bit limbs.
-/
import Gen.Bigint
import CxxTactic
import DivRecursiveProofs

open Cxx CxxStd
namespace DivUnbalancedProofs
open AddAssignProofs BigIntBasics CtorProofs DivBasecaseProofs DivHelpersProofs DivRecursiveProofs InplaceProofs
  KaratsubaProofs Limbs OperatorPlusProofs ShiftProofs

/-- One turn of the `while (m > n)` loop on values: `a = T b β^(s+n) + A` with `A = A_lo + β^s A_hi` and
`A_hi = q b + r` give `a = (T β^n + q) b β^s + (β^s r + A_lo)`. -/
theorem unb_step (a T bv A Alo Ahi q r P Pn : Nat) (hinv : T * bv * (P * Pn) + A = a) (hA : A = Alo + P * Ahi)
    (hd : Ahi = q * bv + r) : (T * Pn + q) * bv * P + (P * r + Alo) = a := by
  subst hA hd; rw [← hinv]; grind

/-- The new `A = β^s r + A_lo` is below `β^(s+n)` for `r < b < β^n`, `A_lo < β^s`. -/
theorem unb_bound (r Alo bv P Pn : Nat) (hr : r < bv) (hlo : Alo < P) (hb : bv ≤ Pn) : P * r + Alo < P * Pn := by
  have h1 : P * (r + 1) ≤ P * Pn := Nat.mul_le_mul_left _ (by cxx_omega)
  rw [Nat.mul_succ] at h1; cxx_omega

/-- A value `T` with `T b β^m ≤ a`, `0 < b`, `a < β^L`, normalized: at most `L` limbs. -/
theorem unb_len (zs : List (BitVec W)) (hn : Normalized zs) (bv P a L : Nat) (hb : 0 < bv) (hP : 0 < P)
    (h : value zs * bv * P ≤ a) (ha : a < 2 ^ (W * L)) : zs.length ≤ L := by
  refine length_le_of_value_lt_pow zs hn L (Nat.lt_of_le_of_lt ?_ ha)
  have h1 : value zs ≤ value zs * bv := Nat.le_mul_of_pos_right _ hb
  have h2 : value zs * bv ≤ value zs * bv * P := Nat.le_mul_of_pos_right _ hP
  cxx_omega

theorem value_rep_app0 (s : Nat) (rs : List (BitVec W)) :
    value (List.replicate s 0#W ++ rs ++ [0#W]) = 2 ^ (W * s) * value rs := by
  rw [List.append_assoc, value_rep_append, value_append_single]; simp

theorem value_split_min (As : List (BitVec W)) (s : Nat) :
    value As = value (As.take (min s As.length)) + 2 ^ (W * s) * value (As.drop (min s As.length)) := by
  by_cases h : s ≤ As.length
  · rw [Nat.min_eq_left h]; exact value_take_drop As s
  · rw [Nat.min_eq_right (by cxx_omega), List.take_of_length_le (Nat.le_refl _), List.drop_of_length_le (Nat.le_refl _)]
    simp [value]

theorem value_take_min_lt (As : List (BitVec W)) (s : Nat) : value (As.take (min s As.length)) < 2 ^ (W * s) :=
  Nat.lt_of_lt_of_le (value_lt _) (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by simp; cxx_omega)))

/-- The data pointer of an empty vector without storage (`{nullptr, 0, 0}`) is in no block. -/
theorem vectorData_null_block {M : Mem} {p : Ptr} {d : Ptr}
    (he : M.read p = some (.struct [.ptr .null, .bv 64 0, .bv 64 0])) (hd : vectorData M p d) : d.block = none := by
  unfold vectorData at hd; rw [Mem.read_field _ _ _ 0 he] at hd
  simp at hd; subst hd; rfl

theorem unb_final (a T bv P A q r : Nat) (h1 : T * bv * P + A = a) (h2 : A = q * bv + r) :
    (T * P + q) * bv + r = a := by
  subst h2; rw [← h1]; grind

/-- `pair(const vector &, vector &&)` (`return {Q.raw_data(), std::move(r)};`): a copy of `u1` and the vector moved
from `(ob, op)` in the live object `ret`; `(ob, op)` is left empty, the rest of its object keeps its value. -/
theorem pair_ctor_copy_move_correct (rb : Nat) (rp : List Nat) (u1 : Ptr) (ob : Nat) (op : List Nat)
    (l1 l2 : List Val) (m : Mem) (hwf : m.wf) (v0 v1 : Val) (hret : m.read (.loc rb rp) = some (.struct [v0, v1]))
    (h1 : vectorAt 64 m u1 l1) (h2 : vectorAt 64 m (.loc ob op) l2) (hob : ob ≠ rb)
    (hd2 : ∀ d, vectorData m (.loc ob op) d → d.block ≠ some rb) :
    wpOk ((cxx_fn% std.pair.ctor "ctor<const std::vector") (.loc rb rp) u1 (.loc ob op))
      (fun _ m' => vectorAt 64 m' (.loc rb (rp ++ [0])) l1 ∧ vectorAt 64 m' (.loc rb (rp ++ [1])) l2 ∧
        m'.wf ∧ m.next ≤ m'.next ∧ (∀ b, b < m.next → b ≠ rb → b ≠ ob → m'.val b = m.val b) ∧
        (∀ d, vectorData m' (.loc rb (rp ++ [0])) d → ∀ b, d.block = some b → m.next ≤ b) ∧
        (∀ d, vectorData m (.loc ob op) d → vectorData m' (.loc rb (rp ++ [1])) d) ∧
        m'.read (.loc ob op) = some (.struct [.ptr .null, .bv 64 0, .bv 64 0]) ∧
        (∀ q, PathDisjoint op q → m'.read (.loc ob q) = m.read (.loc ob q))) m := by
  cxx_unfold
  simp only [wp_bind, Ptr.field_loc, wp_pure]
  have hdis : PathDisjoint (rp ++ [0]) (rp ++ [1]) := PathDisjoint.append_singleton (by decide)
  have hr0 : m.read (.loc rb (rp ++ [0])) = some v0 := by
    have := Mem.read_field _ _ _ 0 hret; simpa [Ptr.field_loc] using this
  have hr1 : m.read (.loc rb (rp ++ [1])) = some v1 := by
    have := Mem.read_field _ _ _ 1 hret; simpa [Ptr.field_loc] using this
  have hobn : ob < m.next := by
    obtain ⟨_, _, he, hlt⟩ := vectorAt_blk_lt h2 hwf; simp only [Ptr.loc.injEq] at he; cxx_omega
  refine wp_vector_ctor_copy 64 _ rb (rp ++ [0]) u1 l1 m hwf h1 v0 hr0 _ _
    (fun m1 hv1 hkm1 hfr1 _ hp1 => ?_)
  have hwf1 := hkm1.wf
  have hn1 := hkm1.next_le
  have hf1 := hkm1.val
  replace hp1 := hp1.loc
  obtain ⟨d2, hd2'⟩ := vectorAt_data h2
  have h2' : vectorAt 64 m1 (.loc ob op) l2 :=
    vectorAt_congr h2 hd2' (fun b hb => by simp [Ptr.block] at hb; subst hb; exact hf1 _ hobn hob)
      (fun b hb => hf1 _ (vectorData_blk_lt h2 hd2' hwf b hb) (fun e => hd2 d2 hd2' (by rw [hb, e])))
  have hd2m1 : vectorData m1 (.loc ob op) d2 := vectorData_frame hd2' (fun b hb => by
    simp [Ptr.block] at hb; subst hb; exact hf1 _ hobn hob)
  refine wp_vector_ctor_move rb (rp ++ [1]) ob op l2 m1 hwf1 h2' v1 (by rw [hp1 _ hdis]; exact hr1) (Ne.symm hob)
    (fun d hd e => by rw [vectorData_unique hd hd2m1] at e; exact hd2 d2 hd2' e) _ _
    (fun m2 hv2 he2 hvd2 hk2 hn2 hpath2 hpathO => ?_)
  have hf2 := fun b h1 h2 => hk2.val_of_next_eq hwf1 hn2 b ⟨h1, h2⟩
  have hwf2 := hk2.wf
  replace hpath2 := hpath2.loc
  replace hpathO := hpathO.loc
  obtain ⟨e1, he1⟩ := vectorAt_data hv1
  have he1b : ∀ b, e1.block = some b → m.next ≤ b := fun b hb => hfr1 e1 he1 b hb
  have hrb : rb < m.next := Mem.blk_lt_of_read hwf hret
  refine ⟨vectorAt_of_read hv1 he1 (hpath2 _ hdis.symm) (fun b hb => hf2 b (by have := he1b b hb; cxx_omega)
      (by have := he1b b hb; cxx_omega)), hv2, hwf2, by cxx_omega,
    fun b hb h1 h2 => by rw [hf2 b h1 h2, hf1 b hb h1], fun d hd b hb => ?_,
    fun d hd => hvd2 d (vectorData_frame hd (fun b hb => by
      simp [Ptr.block] at hb; subst hb; exact hf1 _ hobn hob)), he2,
    fun q hq => by rw [hpathO q hq, Mem.read_of_val_eq (hf1 _ hobn hob)]⟩
  have hd1 : vectorData m1 (.loc rb (rp ++ [0])) d := by
    unfold vectorData at hd ⊢; simp only [Ptr.field_loc] at hd ⊢
    rw [← hpath2 (rp ++ [0] ++ [0]) (PathDisjoint.append_left hdis 0).symm]; exact hd
  exact hfr1 d hd1 b hb

set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
/-- **`div_unsigned_unbalanced(a, b)`** (the unbalanced division of Brent and Zimmermann, *Modern Computer Arithmetic*,
§1.4.3), for a divisor `b` whose top limb has its top bit set: the `m < 0` branch,
the copy `A` of `a`, the loop `while (m > n)` (`div_unsigned_recursive` on the top `2n` limbs of `A`, `Q <<= W n`,
`Q += q`, `A = r β^(m-n) + A_lo` by `shift_digits_left`, `resize` and `inplace_plain_add`, `m -= n`; invariant
`a = Q b β^m + A`, `|A| ≤ m + n`), the last `div_unsigned_recursive(A, b)`, `Q <<= W m`, `Q += q`, the pair
`{Q.raw_data(), std::move(r)}` and the destructors. The pair in `ret` holds `q` (normalized) and `r` with `a = q b + r`,
`r < b`; among the existing blocks only `ret`'s changes. -/
theorem div_unsigned_unbalanced_correct (sa da sb db : Ptr)
    (xs ys : List (BitVec W)) (rb : Nat) (rp : List Nat) (m : Mem) (hwf : m.wf)
    (ha : spanAt 64 m sa da xs) (hb : spanAt 64 m sb db ys) (hxl : xs.length < 2 ^ 54) (hyl : ys.length < 2 ^ 54)
    (hbne : ys ≠ []) (htop : 2 ^ (W - 1) ≤ (ys.getLast hbne).toNat)
    (v0 v1 : Val) (hret : m.read (.loc rb rp) = some (.struct [v0, v1])) :
    wpOk (Cpp.yabil.bigint.arithmetic.div_unsigned_unbalanced sa sb (.loc rb rp))
      (fun _ m' => DivPost xs ys rb rp m m') m := by
  have hpos : 0 < ys.length := List.length_pos_iff.mpr hbne
  have hlast : ys.getLast hbne = ys[ys.length - 1] := List.getLast_eq_getElem hbne
  rw [Cpp.yabil.bigint.arithmetic.div_unsigned_unbalanced]
  cxx_vcgen [span.empty, span.back, vector.ctor, Cpp.yabil.bigint.BigInt.«ctor()»]
  cxx_unfold_classes
  cxx_unfold_classes
  refine ⟨_, Mem.read_field _ _ _ 1 hb.1, _, Storable.ofVal_toVal _, fun hne => ?_, fun he => ?_⟩
  rotate_left
  · exfalso; apply he
    simp only [beq_eq_false_iff_ne, ne_eq]
    intro h0
    have := congrArg BitVec.toNat h0
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by cxx_omega)] at this
    have : ys.length = 0 := this.trans rfl
    cxx_omega
  rw [wp_span_fields hb]
  refine ⟨fun _ => ?_, fun h => absurd hpos h⟩
  have hoff : ((ys.length : Int) - 1) = ((ys.length - 1 : Nat) : Int) := by cxx_omega
  simp only [hoff]
  refine ⟨_, read_offset_arrayAt (hb.2.2 hpos) _ (by cxx_omega), _, Storable.ofVal_toVal _, ?_⟩
  refine ⟨fun _ => ?_, fun h => by rw [← hlast, countl_zero_top _ htop] at h; simp at h⟩
  rw [wp_span_size hb, wp_span_size ha]
  have hxi : (BitVec.ofNat 64 xs.length).toInt = xs.length := toInt_ofNat_small (by cxx_omega)
  have hyi : (BitVec.ofNat 64 ys.length).toInt = ys.length := toInt_ofNat_small (by cxx_omega)
  obtain ⟨hov, hmi⟩ := ssub_small (a := BitVec.ofNat 64 xs.length) (b := BitVec.ofNat 64 ys.length)
    (by cxx_omega) (by cxx_omega)
  have hrb : rb < m.next := Mem.blk_lt_of_read hwf hret
  have hnorm : Normalized ys := by
    unfold Normalized; rw [List.getLast?_eq_some_getLast hbne]
    intro h; simp only [Option.some.injEq] at h; rw [h] at htop
    have := Nat.two_pow_pos (W - 1); simp at htop <;> cxx_omega
  refine ⟨hov, fun hlt => ?_, fun hge => ?_⟩
  · -- `m < 0`: `{{}, std::vector(a.begin(), a.end())}`.
    have hm0 : xs.length < ys.length := by
      have h := hlt
      simp only [BitVec.slt, decide_eq_true_eq, hmi, hxi, hyi, BitVec.toInt_zero] at h
      cxx_omega
    obtain ⟨m1, hw1⟩ := Mem.write_exists (m.allocate (.struct [.indeterminate, .indeterminate,
        .indeterminate])) m.next []
      (.struct [.ptr .null, .bv 64 0, .bv 64 0]) _ (by simp [Mem.read_loc, Mem.val_allocate]; rfl)
    refine ⟨m1, hw1, ?_⟩
    have hwf1 : m1.wf := Mem.wf_write (Mem.wf_allocate hwf _) hw1
    have hn1 : m1.next = m.next + 1 := by rw [Mem.write_next _ _ _ _ hw1]; simp
    have hf1 : ∀ b, b < m.next → m1.val b = m.val b := fun b hb => by
      rw [Mem.val_write_other _ _ _ _ _ _ hw1 (by cxx_omega)]; simp [Mem.val_allocate, show b ≠ m.next by cxx_omega]
    have he1 : m1.read (.loc m.next []) = some (.struct [.ptr .null, .bv 64 0, .bv 64 0]) :=
      Mem.read_write_same _ _ _ _ _ hw1
    -- `M2`: the cell of `std::vector(a.begin(), a.end())`.
    have hwf2 : (m1.allocate (.struct [.indeterminate, .indeterminate, .indeterminate])).wf := Mem.wf_allocate hwf1 _
    have hf2 : ∀ b, b < m.next → (m1.allocate (.struct [.indeterminate, .indeterminate, .indeterminate])).val b =
        m.val b := fun b hb => by
      simp [Mem.val_allocate, show b ≠ m1.next by cxx_omega, hf1 b hb]
    have ha2 := spanAt_frame ha hwf hf2
    rw [wp_span_begin ha2, wp_span_end ha2]
    refine wp_vector_ctor_range 64 _ m1.next [] (xs := xs) _ hwf2 _ (by simp [Mem.read_loc, Mem.val_allocate]; rfl)
      (fun _ => by simp [Storable.toVal]) ha2.2.2 rfl (by cxx_omega) _ _ (fun m3 hv3 hkm3 hfr3 _ => ?_)
    have hwf3 := hkm3.wf
    have hn3 := hkm3.next_le
    have hf3 := hkm3.val
    simp only [Mem.allocate_next] at hn3 hf3 hfr3
    have hm3 : ∀ b, b < m.next → m3.val b = m.val b := fun b hb => by rw [hf3 b (by cxx_omega) (by cxx_omega), hf2 b hb]
    have he3 : m3.read (.loc m.next []) = some (.struct [.ptr .null, .bv 64 0, .bv 64 0]) := by
      rw [Mem.read_loc, hf3 _ (by cxx_omega) (by cxx_omega)]; rw [Mem.read_loc] at he1
      simpa [Mem.val_allocate, show m.next ≠ m1.next by cxx_omega] using he1
    have hv3e : vectorAt 64 m3 (.loc m.next []) ([] : List Val) := vectorAt_empty_of_read he3
    obtain ⟨d3, hd3⟩ := vectorAt_data hv3
    have hd3b : ∀ b, d3.block = some b → m1.next + 1 ≤ b ∧ b < m3.next := fun b hb =>
      ⟨hfr3 d3 hd3 b hb, vectorData_blk_lt hv3 hd3 hwf3 b hb⟩
    refine wp_consequence (fun _ m4 h4 => ?_) (fun _ _ h => h)
      (pair_ctor_check_correct rb rp (.loc m.next []) (.loc m1.next []) [] (xs.map Storable.toVal) m3 hwf3 v0 v1
        (by rw [Mem.read_of_val_eq (hm3 rb hrb)]; exact hret) hv3e hv3 (by simp [Ptr.block]; cxx_omega)
        (fun d hd e => by rw [vectorData_unique hd hd3] at e; have := hd3b _ e; cxx_omega))
    obtain ⟨hq4, hr4, hwf4, hn4, hf4, hfq4, hfr4, hap4⟩ := h4
    have hv4 : vectorAt 64 m4 (.loc m1.next []) (xs.map Storable.toVal) :=
      vectorAt_congr hv3 hd3 (fun b hb => by simp [Ptr.block] at hb; subst hb; exact hf4 _ (by cxx_omega) (by cxx_omega))
        (fun b hb => hf4 b (hd3b b hb).2 (by have := (hd3b b hb).1; cxx_omega))
    have hd4 : vectorData m4 (.loc m1.next []) d3 :=
      vectorData_frame hd3 (fun b hb => by simp [Ptr.block] at hb; subst hb; exact hf4 _ (by cxx_omega) (by cxx_omega))
    refine wp_vector_dtor hwf4 hv4 _ _ (fun m5 hkm5 hn5 _ => ?_)
    have hf5 := hkm5.val_of_next_eq hwf4 hn5
    have hwf5 := hkm5.wf
    have hf5' : ∀ b, ¬ (m1.next + 1 ≤ b ∧ b < m3.next) → m5.val b = m4.val b := fun b hb =>
      hf5 b (fun d hd e => by rw [vectorData_unique hd hd4] at e; exact hb (hd3b b e))
    have he5 : m5.read (.loc m.next []) = some (.struct [.ptr .null, .bv 64 0, .bv 64 0]) := by
      rw [Mem.read_of_val_eq (hf5' _ (by cxx_omega)), Mem.read_of_val_eq (hf4 _ (by cxx_omega) (by cxx_omega))]; exact he3
    obtain ⟨_, _, hr3, _⟩ := hv3
    refine ⟨by rw [hf5' _ (by cxx_omega), hf4 _ (by cxx_omega) (by cxx_omega)]; exact Mem.val_isSome_of_read hr3, ?_⟩
    have he6 : (m5.deallocate m1.next).read (.loc m.next []) = some (.struct [.ptr .null, .bv 64 0, .bv 64 0]) := by
      rw [Mem.read_of_val_eq (Mem.val_deallocate_ne (by cxx_omega))]; exact he5
    refine wp_vector_dtor (Mem.wf_deallocate hwf5 (by cxx_omega)) (vectorAt_empty_of_read he6) _ _
      (fun m7 hkm7 hn7 _ => ?_)
    have hf7 := hkm7.val_of_next_eq (Mem.wf_deallocate hwf5 (by cxx_omega)) hn7
    have hwf7 := hkm7.wf
    have hf7' : ∀ b, m7.val b = (m5.deallocate m1.next).val b := fun b => hf7 b (fun d hd e => by
      unfold vectorData at hd; rw [Mem.read_field _ _ _ 0 he6] at hd
      simp at hd; subst hd; simp [Ptr.block] at e)
    refine ⟨by rw [hf7', Mem.val_deallocate_ne (by cxx_omega)]; exact Mem.val_isSome_of_read he5, ?_⟩
    have hfin : ∀ b, (b = rb ∨ m3.next ≤ b) → (m7.deallocate m.next).val b = m4.val b := fun b hb => by
      rw [Mem.val_deallocate_ne (by cxx_omega), hf7', Mem.val_deallocate_ne (by cxx_omega), hf5' b (by cxx_omega)]
    obtain ⟨dq4, hdq4⟩ := vectorAt_data hq4
    obtain ⟨dr4, hdr4⟩ := vectorAt_data hr4
    refine ⟨[], xs, vectorAt_congr hq4 hdq4 (fun b hb => by simp [Ptr.block] at hb; exact hfin b (Or.inl hb.symm))
        (fun b hb => hfin b (Or.inr (hfq4 dq4 hdq4 b hb))),
      vectorAt_congr hr4 hdr4 (fun b hb => by simp [Ptr.block] at hb; exact hfin b (Or.inl hb.symm))
        (fun b hb => hfin b (Or.inr (hfr4 dr4 hdr4 b hb))),
      by simp [value], value_lt_of_length_lt xs ys hnorm hm0, by simp [Normalized],
      Mem.wf_deallocate hwf7 (by simp [hn7]; cxx_omega), by simp [hn7]; cxx_omega, fun b hb hne => ?_, Nat.le_of_lt hm0,
      fun d hd b hb => ?_, fun d hd b hb => ?_, hap4.frame (hfin rb (Or.inl rfl))⟩
    · rw [Mem.val_deallocate_ne (show b ≠ m.next by cxx_omega), hf7', Mem.val_deallocate_ne (show b ≠ m1.next by cxx_omega),
          hf5' b (by cxx_omega),
        hf4 b (by cxx_omega) hne, hm3 b hb]
    · have hd4 : vectorData m4 (.loc rb (rp ++ [0])) d := vectorData_frame hd (fun b' hb' => by
        simp [Ptr.block] at hb'; subst hb'; exact (hfin _ (Or.inl rfl)).symm)
      have := hfq4 d hd4 b hb; cxx_omega
    · have hd4 : vectorData m4 (.loc rb (rp ++ [1])) d := vectorData_frame hd (fun b' hb' => by
        simp [Ptr.block] at hb'; subst hb'; exact (hfin _ (Or.inl rfl)).symm)
      have := hfr4 d hd4 b hb; cxx_omega
  · have hge' : ys.length ≤ xs.length := by
      have h := hge; simp only [BitVec.slt, decide_eq_true_eq, hmi, hxi, hyi, BitVec.toInt_zero] at h; cxx_omega
    have hmBi : (BitVec.ofNat 64 xs.length - BitVec.ofNat 64 ys.length).toInt =
        ((xs.length - ys.length : Nat) : Int) := by
      rw [hmi, hxi, hyi]; cxx_omega
    generalize BitVec.ofNat 64 xs.length - BitVec.ofNat 64 ys.length = mB at hmBi ⊢
    -- `A{a.begin(), a.end()}` at `m.next`.
    have hA0 : ∀ b, b < m.next → (m.allocate VEC).val b = m.val b := fun b hb => Mem.val_allocate_ne (Nat.ne_of_lt hb)
    have ha1 := spanAt_frame ha hwf hA0
    rw [wp_span_begin ha1, wp_span_end ha1]
    refine wp_vector_ctor_range 64 _ m.next [] (xs := xs) _ (Mem.wf_allocate hwf _) _
      (by simp [Mem.read_loc, Mem.val_allocate]; rfl) (fun _ => by simp [Storable.toVal]) ha1.2.2 rfl (by cxx_omega) _ _
      (fun M1 hv1 hkM1 hfr1 _ => ?_)
    have hwf1 := hkM1.wf
    have hn1 := hkM1.next_le
    have hf1 := hkM1.val
    simp only [Mem.allocate_next] at hn1 hf1 hfr1
    have hm1 : ∀ b, b < m.next → M1.val b = m.val b := fun b hb => by rw [hf1 b (by cxx_omega) (by cxx_omega), hA0 b hb]
    -- `BigInt Q` at `cQ = M1.next`.
    simp only [Ptr.field_loc]
    obtain ⟨Q1, hwQ1⟩ := Mem.write_exists (M1.allocate BIG) M1.next ([] ++ [0])
      (.struct [.ptr .null, .bv 64 0, .bv 64 0]) _ (by simp [Mem.read_loc, Mem.val_allocate]; rfl)
    refine ⟨Q1, hwQ1, ?_⟩
    obtain ⟨Q2, hwQ2⟩ := Mem.write_exists Q1 M1.next ([] ++ [1]) (Storable.toVal (0#8)) .indeterminate (by
      rw [Mem.read_write_other _ _ _ _ _ _ _ hwQ1 (Or.inr (PathDisjoint.append_singleton (by decide)))]
      simp [Mem.read_loc, Mem.val_allocate])
    refine ⟨Q2, hwQ2, ?_⟩
    have hwfQ2 : Q2.wf := Mem.wf_write (Mem.wf_write (Mem.wf_allocate hwf1 _) hwQ1) hwQ2
    have hnQ2 : Q2.next = M1.next + 1 := by rw [Mem.write_next _ _ _ _ hwQ2, Mem.write_next _ _ _ _ hwQ1]; simp
    have hfQ2 : ∀ b, b ≠ M1.next → Q2.val b = M1.val b := fun b hb => by
      rw [Mem.val_write_other _ _ _ _ _ _ hwQ2 (Ne.symm hb), Mem.val_write_other _ _ _ _ _ _ hwQ1 (Ne.symm hb)]
      simp [Mem.val_allocate, hb]
    have hQ0 : bigIntAt Q2 M1.next [] ([] : List (BitVec W)) 0 := by
      refine ⟨vectorAt_empty_of_read ?_, ?_⟩
      · rw [Mem.read_write_other _ _ _ _ _ _ _ hwQ2 (Or.inr (PathDisjoint.append_singleton (by decide)))]
        exact Mem.read_write_same _ _ _ _ _ hwQ1
      · exact Mem.read_write_same _ _ _ _ _ hwQ2
    have heQ0 : Q2.read (.loc M1.next ([] ++ [0])) = some (.struct [.ptr .null, .bv 64 0, .bv 64 0]) := by
      rw [Mem.read_write_other _ _ _ _ _ _ _ hwQ2 (Or.inr (PathDisjoint.append_singleton (by decide)))]
      exact Mem.read_write_same _ _ _ _ _ hwQ1
    have hQ2A : ∀ b, b < M1.next → Q2.val b = M1.val b := fun b hb => hfQ2 b (by cxx_omega)
    -- The loop `while (m > n)`: `a = Q b β^m + A`, `|A| ≤ m + n`.
    refine wp_forever _ _ (fun (mv : BitVec 64) M => ∃ (mm : Nat) (As zs : List (BitVec W)), mv.toInt = (mm : Int) ∧
        vectorAt 64 M (.loc m.next []) (As.map Storable.toVal) ∧
        (∀ d, vectorData M (.loc m.next []) d → ∀ b, d.block = some b → m.next < b ∧ b ≠ M1.next) ∧
        bigIntAt M M1.next [] zs 0 ∧ Normalized zs ∧
        (∀ d, vectorData M (.loc M1.next ([] ++ [0])) d → ∀ b, d.block = some b → m.next < b ∧ b ≠ M1.next) ∧
        (∀ d0 d1, vectorData M (.loc m.next []) d0 → vectorData M (.loc M1.next ([] ++ [0])) d1 → Apart d0 d1) ∧
        As.length ≤ mm + ys.length ∧ value zs * value ys * 2 ^ (W * mm) + value As = value xs ∧ mm + ys.length ≤ xs.length ∧
        M.wf ∧ M1.next < M.next ∧ (∀ b, b < m.next → M.val b = m.val b))
      (fun mv _ => mv.toNat) _ _ Q2
      ⟨xs.length - ys.length, xs, [], hmBi, vectorAt_frame hv1 hwf1 hQ2A,
        fun d hd b hb => by
          have hd1 : vectorData M1 (.loc m.next []) d := vectorData_frame hd (fun b hb => by
            simp [Ptr.block] at hb; subst hb; exact (hQ2A _ (by cxx_omega)).symm)
          have := hfr1 d hd1 b hb; have := vectorData_blk_lt hv1 hd1 hwf1 b hb; cxx_omega,
        hQ0, by simp [Normalized], fun d hd b hb => by rw [vectorData_null_block heQ0 hd] at hb; simp at hb,
        fun d0 d1 _ hd1 b _ e => by rw [vectorData_null_block heQ0 hd1] at e; simp at e,
        by cxx_omega, by simp [value], by cxx_omega, hwfQ2, by cxx_omega, fun b hb => by rw [hQ2A b (by cxx_omega), hm1 b hb]⟩
      (fun mv M hI => ?_)
    obtain ⟨mm, As, zs, hmv, hvA, hdA, hQ, hzn, hdQ, hap, hAl, hval, hmm, hwfM, hnM, hlowM⟩ := hI
    cxx_vcgen
    have hdM : ∀ b, b < m.next → M.val b = m.val b := hlowM
    have hyv : 0 < value ys := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) (pow_le_val ys hnorm hbne)
    have hzl : zs.length ≤ xs.length :=
      unb_len zs hzn (value ys) (2 ^ (W * mm)) (value xs) xs.length hyv (Nat.two_pow_pos _) (by cxx_omega) (value_lt xs)
    have hAb : m.next < M.next := by cxx_omega
    obtain ⟨dA, hdA'⟩ := vectorAt_data hvA
    have hdAb : ∀ b, dA.block = some b → m.next < b ∧ b ≠ M1.next ∧ b < M.next := fun b hb =>
      ⟨(hdA dA hdA' b hb).1, (hdA dA hdA' b hb).2, vectorData_blk_lt hvA hdA' hwfM b hb⟩
    obtain ⟨dQ, hdQv⟩ := vectorAt_data hQ.1
    have hdQb : ∀ b, dQ.block = some b → m.next < b ∧ b ≠ M1.next ∧ b < M.next := fun b hb =>
      ⟨(hdQ dQ hdQv b hb).1, (hdQ dQ hdQv b hb).2, vectorData_blk_lt hQ.1 hdQv hwfM b hb⟩
    have hdAQ : ∀ b, dA.block = some b → dQ.block ≠ some b := fun b hb => hap dA dQ hdA' hdQv b hb
    have hW64 : W ≤ 64 := by decide
    refine ⟨fun hdone => ?_, fun hgo => ?_⟩
    · -- After the loop (`m ≤ n`): `auto [q, r] = div_unsigned_recursive(A, b)` into `arg_1` at `M.next`.
      have hle : mm ≤ ys.length := by
        simp only [BitVec.slt, hyi, hmv, decide_eq_false_iff_not] at hdone; cxx_omega
      have hN1 : ∀ b, b < M.next → ((M.allocate PAIR).allocate SPN).val b = M.val b := fun b hb => by
        rw [Mem.val_allocate_ne (by simp; cxx_omega), Mem.val_allocate_ne (Nat.ne_of_lt hb)]
      refine wp_span_ctor_vector (M.next + 1) [] _ As _
        (vectorAt_frame hvA hwfM hN1) SPN (by simp [Mem.read_loc, Mem.val_allocate])
        (fun d hd e => by
          rw [vectorData_unique hd (vectorData_frame' hdA' (by cxx_omega) hN1)] at e; have := hdAb _ e; cxx_omega) _ _
        (fun P1 d1 hs1 hd1 hcP1 => ?_)
      have hf1 := hcP1.val_ne
      have hwf1 := hcP1.wf (Mem.wf_allocate (Mem.wf_allocate hwfM _) _)
      have hn1 := hcP1.next_eq
      rw [vectorData_unique hd1 (vectorData_frame' hdA' (by cxx_omega) hN1)] at hs1
      simp only [Mem.allocate_next] at hn1
      have hP1 : ∀ b, b < M.next → P1.val b = M.val b := fun b hb => by rw [hf1 b (by cxx_omega), hN1 b hb]
      have hlowP1 : ∀ b, b < m.next → P1.val b = m.val b := fun b hb => by rw [hP1 b (by cxx_omega), hdM b hb]
      refine wp_consequence (fun _ P2 h2 => ?_) (fun _ _ h => h.elim)
        (div_unsigned_recursive_correct _ _ _ _ _ As ys M.next [] _ hwf1 hs1
          (spanAt_frame hb hwf hlowP1) (Nat.le_refl _) (by cxx_omega) (by cxx_omega) hbne htop (by cxx_omega) VEC VEC
          (by rw [Mem.read_of_val_eq (hf1 _ (by cxx_omega))]; simp [Mem.read_loc, Mem.val_allocate]))
      obtain ⟨qs, rs, hq2, hr2, hval2, hrlt2, hnq2, hwf2, hn2, hf2, hrl2, hdq2, hdr2, hap2⟩ := h2
      obtain ⟨dq, hdqv⟩ := vectorAt_data hq2
      have hdqb : ∀ b, dq.block = some b → M.next + 2 ≤ b ∧ b < P2.next := fun b hb =>
        ⟨by have := hdq2 dq hdqv b hb; cxx_omega, vectorData_blk_lt hq2 hdqv hwf2 b hb⟩
      obtain ⟨dr, hdrv⟩ := vectorAt_data hr2
      have hdrb : ∀ b, dr.block = some b → M.next + 2 ≤ b ∧ b < P2.next := fun b hb =>
        ⟨by have := hdr2 dr hdrv b hb; cxx_omega, vectorData_blk_lt hr2 hdrv hwf2 b hb⟩
      have hdqr : ∀ b, dq.block = some b → dr.block ≠ some b := fun b h1 h2 => hap2 dq dr hdqv hdrv b h1 h2
      -- `free __t47`.
      simp only [Mem.allocate_next]
      refine ⟨by rw [hf2 _ (by cxx_omega) (by cxx_omega)]; exact Mem.val_isSome_of_read hs1.1, ?_⟩
      have hwf3 : (P2.deallocate (M.next + 1)).wf := Mem.wf_deallocate hwf2 (by cxx_omega)
      have hR3 : ∀ b, b ≠ M.next + 1 → (P2.deallocate (M.next + 1)).val b = P2.val b := fun b hb => Mem.val_deallocate_ne hb
      generalize hm3 : P2.deallocate (M.next + 1) = P3 at hwf3 hR3 ⊢
      have hn3 : P3.next = P2.next := by rw [← hm3]; simp
      have hP3 : ∀ b, b < M.next → P3.val b = M.val b := fun b hb => by
        rw [hR3 b (by cxx_omega), hf2 b (by cxx_omega) (by cxx_omega), hP1 b hb]
      have hq3 : vectorAt 64 P3 (.loc M.next ([] ++ [0])) (qs.map Storable.toVal) :=
        vectorAt_congr hq2 hdqv (fun b hb => by simp [Ptr.block] at hb; subst hb; exact hR3 _ (by cxx_omega))
          (fun b hb => hR3 b (by have := hdqb b hb; cxx_omega))
      have hdq3 : vectorData P3 (.loc M.next ([] ++ [0])) dq := vectorData_frame hdqv (fun b hb => by
        simp [Ptr.block] at hb; subst hb; exact hR3 _ (by cxx_omega))
      -- `Q <<= digit_bit_size * m`.
      have hmvn : mv.toNat = mm := by have := toNat_of_toInt_nonneg mv (by rw [hmv]; cxx_omega); rw [hmv] at this; cxx_omega
      have hWm : W * mv.toNat < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hW64) (by cxx_omega)
      have hQ3 : bigIntAt P3 M1.next [] zs 0 := bigIntAt_frame hQ hwfM hP3
      have hdQ3 := vectorData_frame' hdQv (by cxx_omega) hP3
      refine wp_consequence (fun _ P4 h4 => ?_) (fun _ _ h => h.elim)
        (ShiftProofs.shlAssignDigits_correct M1.next [] zs 0 _ mm
          (by rw [mul_lit_toNat _ _ (by decide) hWm, hmvn]) P3 hwf3 hQ3 (Or.inl rfl)
          (by rw [mul_lit_toNat _ _ (by decide) hWm, hmvn, Nat.mul_div_cancel_left _ W_pos]; cxx_omega))
      obtain ⟨-, zs1, sz1, hQ4, hw4, hv4, hwf4, hf4, hn4, hst4⟩ := h4
      have hsz1 : sz1 = 0 := sign_zero_of_nonneg zs1 sz1 hw4 (by
        rw [hv4, toInt_zero]; exact Int.mul_nonneg (Int.natCast_nonneg _) (Int.pow_nonneg (by decide)))
      subst hsz1
      have hv4' : value zs1 = value zs * 2 ^ (W * mm) := by
        rw [toInt_zero, toInt_zero] at hv4; exact_mod_cast hv4
      have hzl1 : zs1.length ≤ zs.length + mm := length_le_of_value_lt_pow zs1 hw4.1 _ (by
        rw [hv4', Nat.mul_add, Nat.pow_add]
        exact Nat.mul_lt_mul_of_pos_right (value_lt zs) (Nat.two_pow_pos _))
      have hM4 : ∀ b, b < P3.next → b ≠ M1.next → dQ.block ≠ some b → P4.val b = P3.val b := fun b h1 h2 h3 =>
        hf4 b h1 h2 (fun d hd e => by rw [vectorData_unique hd hdQ3] at e; exact h3 e)
      obtain ⟨dQ1, hdQ1v⟩ := vectorAt_data hQ4.1
      have hdQ1b : ∀ b, dQ1.block = some b → b < P4.next ∧ (P3.next ≤ b ∨ (m.next < b ∧ b ≠ M1.next ∧ b < M.next)) :=
        fun b hb => ⟨vectorData_blk_lt hQ4.1 hdQ1v hwf4 b hb, by
          by_cases hlt : b < P3.next
          · have := hst4 dQ1 b hdQ1v hb hlt; rw [vectorData_unique this hdQ3] at hb; exact Or.inr (hdQb b hb)
          · exact Or.inl (by cxx_omega)⟩
      have hdQ1e : ∀ b, dQ1.block = some b → b < P3.next → dQ.block = some b := fun b hb hlt => by
        have := hst4 dQ1 b hdQ1v hb hlt; rw [vectorData_unique this hdQ3] at hb; exact hb
      -- `BigInt{std::move(q)}` at `P4.next`.
      have hM4a : ∀ b, b < P4.next → (P4.allocate BIG).val b = P4.val b := fun b hb => Mem.val_allocate_ne (Nat.ne_of_lt hb)
      have harg4 : P4.val M.next = P3.val M.next := hM4 _ (by cxx_omega) (by cxx_omega) (fun e => by have := hdQb _ e; cxx_omega)
      have hq4 : vectorAt 64 (P4.allocate BIG) (.loc M.next ([] ++ [0])) (qs.map Storable.toVal) :=
        vectorAt_congr hq3 hdq3 (fun b hb => by simp [Ptr.block] at hb; subst hb; rw [hM4a _ (by cxx_omega), harg4])
          (fun b hb => by
            have := hdqb b hb
            rw [hM4a _ (by cxx_omega), hM4 b (by cxx_omega) (by cxx_omega) (fun e => by have := hdQb _ e; cxx_omega)])
      have hdq4 : vectorData (P4.allocate BIG) (.loc M.next ([] ++ [0])) dq := vectorData_frame hdq3 (fun b hb => by
        simp [Ptr.block] at hb; subst hb; rw [hM4a _ (by cxx_omega), harg4])
      refine wp_consequence (fun _ P5 h5 => ?_) (fun _ _ h => h.elim)
        (ctor_vector_sign_paths P4.next [] M.next ([] ++ [0]) qs 0#8 (P4.allocate BIG) (Mem.wf_allocate hwf4 _) VEC
          .indeterminate (by simp [Mem.read_loc, Mem.val_allocate]) hq4 (by cxx_omega)
          (fun d hd e => by rw [vectorData_unique hd hdq4] at e; have := hdqb _ e; cxx_omega))
      obtain ⟨q1, hq1v, hq1s, hq1val, hq1n, he5, hk5, hd5, hp5, -⟩ := h5
      have hwf5 := hk5.wf
      have hn5 := hk5.next_le
      have hf5 := OperatorPlusProofs.movedBlocks_val hk5
      simp only [Mem.allocate_next] at hn5 hf5
      have hq1s' : P5.read (.loc P4.next ([] ++ [1])) = some (.bv 8 0) := by rw [hq1s]; split <;> rfl
      have hdq5 := hd5 dq hdq4
      have hM5 : ∀ b, b < P4.next → b ≠ M.next → dq.block ≠ some b → P5.val b = P4.val b := fun b h1 h2 h3 => by
        rw [hf5 b (by cxx_omega) (by cxx_omega) h2 (fun d hd e => by rw [vectorData_unique hd hdq4] at e; exact h3 e),
            hM4a b h1]
      have hQ1ok : ∀ b, dQ1.block = some b → P5.val b = P4.val b := fun b hb => by
        have := hdQ1b b hb
        exact hM5 b this.1 (by cxx_omega) (fun e => by have := hdqb _ e; cxx_omega)
      have hQ5 : bigIntAt P5 M1.next [] zs1 0 := bigIntAt_congr hQ4
        (hM5 _ (by cxx_omega) (by cxx_omega) (fun e => by have := hdqb _ e; cxx_omega))
        (fun d hd b hb => by rw [vectorData_unique hd hdQ1v] at hb; exact hQ1ok b hb)
      have hdQ1_5 : vectorData P5 (.loc M1.next ([] ++ [0])) dQ1 := vectorData_frame hdQ1v (fun b hb => by
        simp [Ptr.block] at hb; subst hb; exact hM5 _ (by cxx_omega) (by cxx_omega) (fun e => by have := hdqb _ e; cxx_omega))
      have hq1l : q1.length ≤ As.length := by
        refine length_le_of_value_lt_pow q1 hq1n _ ?_
        rw [hq1val]
        refine Nat.lt_of_le_of_lt ?_ (value_lt As)
        rw [hval2]
        exact Nat.le_add_right_of_le (Nat.le_mul_of_pos_right _ hyv)
      refine wp_consequence (fun _ P6 h6 => ?_) (fun _ _ h => h.elim)
        (add_assign_correct M1.next [] P4.next [] zs1 q1 0 0 P5 hwf5 hQ5 ⟨hq1v, hq1s'⟩ hw4
          ⟨hq1n, fun _ => rfl, Or.inl rfl⟩ (by cxx_omega) (by cxx_omega) (by cxx_omega)
          (fun d hd e => by rw [vectorData_unique hd hdQ1_5] at e; have := hdQ1b _ e; cxx_omega)
          (fun d hd e => by rw [vectorData_unique hd hdQ1_5] at e; have := hdQ1b _ e; cxx_omega)
          (fun d hd e => by rw [vectorData_unique hd hdq5] at e; have := hdqb _ e; cxx_omega)
          (fun dx dy hdx hdy b ex ey => by
            rw [vectorData_unique hdx hdQ1_5] at ex; rw [vectorData_unique hdy hdq5] at ey
            have := hdQ1b _ ex; have := hdqb _ ey; cxx_omega))
      obtain ⟨-, zs2, sz2, hQ6, hw6, hv6, hwf6, hn6, hf6, hd6, -⟩ := h6
      have hsz2 : sz2 = 0 := sign_zero_of_nonneg zs2 sz2 hw6 (by rw [hv6, toInt_zero, toInt_zero]; cxx_omega)
      subst hsz2
      have hv6' : value zs2 = value zs1 + value q1 := by rw [toInt_zero, toInt_zero, toInt_zero] at hv6; exact_mod_cast hv6
      have hM6 : ∀ b, b < P5.next → b ≠ M1.next → dQ1.block ≠ some b → P6.val b = P5.val b := fun b h1 h2 h3 =>
        hf6 b h1 h2 (fun d hd e => by rw [vectorData_unique hd hdQ1_5] at e; exact h3 e)
      -- `~BigInt()` of `__t50`, `free __t50`.
      have hq6 : bigIntAt P6 P4.next [] q1 0 := bigIntAt_congr ⟨hq1v, hq1s'⟩
        (hM6 _ (by cxx_omega) (by cxx_omega) (fun e => by have := hdQ1b _ e; cxx_omega))
        (fun d hd b hb => by
          rw [vectorData_unique hd hdq5] at hb; have := hdqb b hb
          exact hM6 b (by cxx_omega) (by cxx_omega)
              (fun e => by have := hdQ1b _ e; have := hdQb b (hdQ1e b e (by cxx_omega)); cxx_omega))
      have hdq6 : vectorData P6 (.loc P4.next ([] ++ [0])) dq := vectorData_frame hdq5 (fun b hb => by
        simp [Ptr.block] at hb; subst hb; exact hM6 _ (by cxx_omega) (by cxx_omega) (fun e => by have := hdQ1b _ e; cxx_omega))
      refine wp_consequence (fun _ m' h => ?_) (fun _ _ h => h) (dtor_free_temp hwf6 hq6
        (fun d hd e => by rw [vectorData_unique hd hdq6] at e; have := hdqb _ e; cxx_omega)
        (fun M' => M'.wf ∧ M'.next = P6.next ∧ ∀ b, b ≠ P4.next →
          (∀ d, vectorData P6 (.loc P4.next ([] ++ [0])) d → d.block ≠ some b) → M'.val b = P6.val b) _
        (fun M' h1 h2 h3 => ⟨h1, h2, h3⟩))
      obtain ⟨his7, hwf7, hn7, hf7⟩ := h
      refine ⟨his7, ?_⟩
      generalize m'.deallocate P4.next = P7 at hwf7 hn7 hf7 ⊢
      have hR7 : ∀ b, b ≠ P4.next → dq.block ≠ some b → P7.val b = P6.val b := fun b h1 h2 =>
        hf7 b h1 (fun d hd e => by rw [vectorData_unique hd hdq6] at e; exact h2 e)
      -- `Q`'s storage `dQ2`: `dQ` or new after `P3.next`.
      obtain ⟨dQ2, hdQ2v⟩ := vectorAt_data hQ6.1
      have hdQ2b : ∀ b, dQ2.block = some b → b < P6.next ∧ m.next < b ∧ b ≠ M1.next ∧
          (b < M.next ∨ (P3.next ≤ b ∧ b ≠ P4.next)) := fun b hb => by
        have hlt := vectorData_blk_lt hQ6.1 hdQ2v hwf6 b hb
        by_cases h5 : b < P5.next
        · have h' := hd6 dQ2 b hdQ2v hb h5
          rw [vectorData_unique h' hdQ1_5] at hb
          have := hdQ1b b hb; cxx_omega
        · cxx_omega
      have hdQ2e : ∀ b, dQ2.block = some b → b < M.next → dQ.block = some b := fun b hb hlt => by
        have h' := hd6 dQ2 b hdQ2v hb (by cxx_omega)
        rw [vectorData_unique h' hdQ1_5] at hb
        exact hdQ1e b hb (by cxx_omega)
      have hP7Q : ∀ b, b = M1.next ∨ dQ2.block = some b → P7.val b = P6.val b := fun b hb => by
        have hbz : b ≠ P4.next ∧ dq.block ≠ some b := by
          rcases hb with h | h
          · subst h; exact ⟨by cxx_omega, fun e => by have := hdqb _ e; cxx_omega⟩
          · have := hdQ2b b h; exact ⟨by cxx_omega, fun e => by have := hdqb _ e; cxx_omega⟩
        exact hR7 b hbz.1 hbz.2
      have hQ7 : bigIntAt P7 M1.next [] zs2 0 := bigIntAt_congr hQ6 (hP7Q _ (Or.inl rfl))
        (fun d hd b hb => by rw [vectorData_unique hd hdQ2v] at hb; exact hP7Q b (Or.inr hb))
      have hdQ7 : vectorData P7 (.loc M1.next ([] ++ [0])) dQ2 := vectorData_frame hdQ2v (fun b hb => by
        simp [Ptr.block] at hb; subst hb; exact hP7Q _ (Or.inl rfl))
      -- `arg_1.second` in `P7`.
      have hp8 : PathDisjoint ([] ++ [0]) ([] ++ [1]) := PathDisjoint.append_singleton (by decide)
      have hargP7 : P7.val M.next = P5.val M.next := by
        rw [hR7 M.next (by cxx_omega) (fun e => by have := hdqb _ e; cxx_omega),
          hM6 M.next (by cxx_omega) (by cxx_omega) (fun e => by have := hdQ1b _ e; cxx_omega)]
      have hr7 : vectorAt 64 P7 (.loc M.next ([] ++ [1])) (rs.map Storable.toVal) :=
        vectorAt_of_read_eq hr2 (by
            rw [Mem.read_of_val_eq hargP7, hp5 _ hp8, Mem.read_of_val_eq (hM4a _ (by cxx_omega)), Mem.read_of_val_eq harg4,
              Mem.read_of_val_eq (hR3 _ (by cxx_omega))])
          (fun d hd b hb => by
            rw [vectorData_unique hd hdrv] at hb; have := hdrb b hb
            rw [hR7 b (by cxx_omega) (fun e => hdqr b e hb), hM6 b (by cxx_omega) (by cxx_omega) (fun e => by
                have := hdQ1b _ e; cxx_omega),
              hM5 b (by cxx_omega) (by cxx_omega) (fun e => hdqr b e hb), hM4 b (by cxx_omega) (by cxx_omega)
                (fun e => by have := hdQb _ e; cxx_omega), hR3 b (by cxx_omega)])
      have hdr7 : vectorData P7 (.loc M.next ([] ++ [1])) dr := by
        obtain ⟨d', hd'⟩ := vectorAt_data hr7
        have : vectorData P2 (.loc M.next ([] ++ [1])) d' := by
          unfold vectorData at hd' ⊢; simp only [Ptr.field_loc] at hd' ⊢
          rw [Mem.read_of_val_eq hargP7, hp5 _ (PathDisjoint.append_left hp8.symm 0).symm,
            Mem.read_of_val_eq (hM4a _ (by cxx_omega)), Mem.read_of_val_eq harg4,
            Mem.read_of_val_eq (hR3 _ (by cxx_omega))] at hd'
          exact hd'
        rw [vectorData_unique this hdrv] at hd'; exact hd'
      have he7 : P7.read (.loc M.next ([] ++ [0])) = some (.struct [.ptr .null, .bv 64 0, .bv 64 0]) := by
        rw [Mem.read_of_val_eq hargP7]; exact he5
      -- `return {Q.raw_data(), std::move(r)}`.
      simp only [Cpp.yabil.bigint.BigInt.raw_data, wp_pure, Ptr.field_loc]
      have hrbM : rb < m.next := hrb
      have hP7low : ∀ b, b < m.next → P7.val b = m.val b := fun b hb => by
        rw [hR7 b (by cxx_omega) (fun e => by have := hdqb _ e; cxx_omega), hM6 b (by cxx_omega) (by cxx_omega)
            (fun e => by have := hdQ1b _ e; cxx_omega),
          hM5 b (by cxx_omega) (by cxx_omega) (fun e => by have := hdqb _ e; cxx_omega),
          hM4 b (by cxx_omega) (by cxx_omega) (fun e => by have := hdQb _ e; cxx_omega), hP3 b (by cxx_omega), hdM b hb]
      refine wp_consequence (fun _ P8 h8 => ?_) (fun _ _ h => h.elim)
        (pair_ctor_copy_move_correct rb rp (.loc M1.next ([] ++ [0])) M.next ([] ++ [1]) _ _ P7 hwf7 v0 v1
          (by rw [Mem.read_of_val_eq (hP7low rb hrb)]; exact hret) hQ7.1 hr7 (by cxx_omega)
          (fun d hd e => by rw [vectorData_unique hd hdr7] at e; have := hdrb _ e; cxx_omega))
      obtain ⟨hc8, hm8, hwf8, hn8, hf8, hdc8, hdm8, he8, hp8'⟩ := h8
      have hdr8 := hdm8 dr hdr7
      -- `~pair()` of `arg_1` (both vectors moved from), `free arg_1`.
      have he80 : P8.read (.loc M.next ([] ++ [0])) = some (.struct [.ptr .null, .bv 64 0, .bv 64 0]) := by
        rw [hp8' _ hp8.symm]; exact he7
      refine wp_consequence (fun _ m' h => ?_) (fun _ _ h => h)
        (pair_dtor_free hwf8 (vectorAt_empty_of_read he80) (vectorAt_empty_of_read he8)
          (fun d0 d1 h0 h1 b hb e => by rw [vectorData_null_block he80 h0] at hb; simp at hb)
          (fun M'' => M''.wf ∧ M''.next = P8.next ∧ ∀ b, b ≠ M.next → M''.val b = P8.val b) _
          (fun M'' a b c => ⟨a, b, fun b h1 => c b h1
            (fun d hd e => by rw [vectorData_null_block he80 hd] at e; simp at e)
            (fun d hd e => by rw [vectorData_null_block he8 hd] at e; simp at e)⟩))
      obtain ⟨his9, hwf9, hn9, hf9⟩ := h
      refine ⟨his9, ?_⟩
      generalize m'.deallocate M.next = P9 at hwf9 hn9 hf9 ⊢
      -- `~BigInt()` of `Q`, `free Q`.
      have hQ8ok : ∀ b, b = M1.next ∨ dQ2.block = some b → P9.val b = P7.val b := fun b hb => by
        have hbz : b < P7.next ∧ b ≠ rb ∧ b ≠ M.next := by
          rcases hb with h | h
          · subst h; exact ⟨by cxx_omega, by cxx_omega, by cxx_omega⟩
          · have := hdQ2b b h; cxx_omega
        rw [hf9 b hbz.2.2, hf8 b hbz.1 hbz.2.1 hbz.2.2]
      have hQ9 : bigIntAt P9 M1.next [] zs2 0 := bigIntAt_congr hQ7 (hQ8ok _ (Or.inl rfl))
        (fun d hd b hb => by rw [vectorData_unique hd hdQ7] at hb; exact hQ8ok b (Or.inr hb))
      have hdQ9 : vectorData P9 (.loc M1.next ([] ++ [0])) dQ2 := vectorData_frame hdQ7 (fun b hb => by
        simp [Ptr.block] at hb; subst hb; exact hQ8ok _ (Or.inl rfl))
      refine wp_consequence (fun _ m' h => ?_) (fun _ _ h => h) (dtor_free_temp hwf9 hQ9
        (fun d hd e => by rw [vectorData_unique hd hdQ9] at e; have := hdQ2b _ e; cxx_omega)
        (fun M' => M'.wf ∧ M'.next = P9.next ∧ ∀ b, b ≠ M1.next → dQ2.block ≠ some b → M'.val b = P9.val b) _
        (fun M' h1 h2 h3 => ⟨h1, h2, fun b hb hd => h3 b hb (fun d hd' e => by
          rw [vectorData_unique hd' hdQ9] at e; exact hd e)⟩))
      obtain ⟨his10, hwf10, hn10, hf10⟩ := h
      refine ⟨his10, ?_⟩
      generalize m'.deallocate M1.next = P10 at hwf10 hn10 hf10 ⊢
      -- `~vector()` of `A`, `free A`.
      have hAok : ∀ b, b = m.next ∨ dA.block = some b → P10.val b = M.val b := fun b hb => by
        have hbz : b < M.next ∧ m.next ≤ b ∧ b ≠ M1.next ∧ dQ.block ≠ some b := by
          rcases hb with h | h
          · subst h; exact ⟨by cxx_omega, by cxx_omega, by cxx_omega, fun e => by have := hdQb _ e; cxx_omega⟩
          · have := hdAb b h; exact ⟨by cxx_omega, by cxx_omega, by cxx_omega, hdAQ b h⟩
        obtain ⟨h1, h2, h3, h4⟩ := hbz
        have hQ2b : dQ2.block ≠ some b := fun e => by
          rcases (hdQ2b b e).2.2.2 with h | h
          · exact h4 (hdQ2e b e h)
          · cxx_omega
        have hQ1b : dQ1.block ≠ some b := fun e => h4 (hdQ1e b e (by cxx_omega))
        rw [hf10 b h3 hQ2b, hf9 b (by cxx_omega), hf8 b (by cxx_omega) (by cxx_omega) (by cxx_omega),
          hR7 b (by cxx_omega) (fun e => by have := hdqb _ e; cxx_omega), hM6 b (by cxx_omega) h3 hQ1b,
          hM5 b (by cxx_omega) (by cxx_omega) (fun e => by have := hdqb _ e; cxx_omega), hM4 b (by cxx_omega) h3 h4, hP3 b h1]
      have hA10 : vectorAt 64 P10 (.loc m.next []) (As.map Storable.toVal) :=
        vectorAt_congr hvA hdA' (fun b hb => by simp [Ptr.block] at hb; subst hb; exact hAok _ (Or.inl rfl))
          (fun b hb => hAok b (Or.inr hb))
      have hdA10 : vectorData P10 (.loc m.next []) dA := vectorData_frame hdA' (fun b hb => by
        simp [Ptr.block] at hb; subst hb; exact hAok _ (Or.inl rfl))
      refine wp_consequence (fun _ m' h => ?_) (fun _ _ h => h) (vdtor_free_temp hwf10 hA10
        (fun M' => M'.wf ∧ M'.next = P10.next ∧ ∀ b, b ≠ m.next → dA.block ≠ some b → M'.val b = P10.val b) _
        (fun M' h1 h2 h3 => ⟨h1, h2, fun b hb hd => h3 b hb (fun d hd' e => by
          rw [vectorData_unique hd' hdA10] at e; exact hd e)⟩))
      obtain ⟨his11, hwf11, hn11, hf11⟩ := h
      refine ⟨his11, ?_⟩
      generalize m'.deallocate m.next = Fn at hwf11 hn11 hf11 ⊢
      -- `DivPost`.
      have hFin : ∀ b, b ≠ M.next → b ≠ M1.next → b ≠ m.next → dQ2.block ≠ some b → dA.block ≠ some b →
          Fn.val b = P8.val b := fun b h1 h2 h3 h4 h5 => by rw [hf11 b h3 h5, hf10 b h2 h4, hf9 b h1]
      obtain ⟨dc, hdcv⟩ := vectorAt_data hc8
      have hdcb : ∀ b, dc.block = some b → P7.next ≤ b := fun b hb => hdc8 dc hdcv b hb
      have hokC : ∀ b, b = rb ∨ dc.block = some b ∨ dr.block = some b → Fn.val b = P8.val b := fun b hb => by
        have hbz : b ≠ M.next ∧ b ≠ M1.next ∧ b ≠ m.next ∧ (b < m.next ∨ M.next + 2 ≤ b) := by
          rcases hb with h | h | h
          · subst h; cxx_omega
          · have := hdcb b h; cxx_omega
          · have := hdrb b h; cxx_omega
        refine hFin b hbz.1 hbz.2.1 hbz.2.2.1 (fun e => ?_) (fun e => by have := hdAb _ e; cxx_omega)
        have := hdQ2b b e
        rcases hb with h | h | h
        · subst h; cxx_omega
        · have := hdcb b h; cxx_omega
        · have := hdrb b h; cxx_omega
      refine ⟨zs2, rs,
        vectorAt_congr hc8 hdcv (fun b hb => by simp [Ptr.block] at hb; subst hb; exact hokC _ (Or.inl rfl))
          (fun b hb => hokC b (Or.inr (Or.inl hb))),
        vectorAt_congr hm8 hdr8 (fun b hb => by simp [Ptr.block] at hb; subst hb; exact hokC _ (Or.inl rfl))
          (fun b hb => hokC b (Or.inr (Or.inr hb))),
        ?_, hrlt2, hw6.1, hwf11, by cxx_omega, fun b hb hne => ?_, hrl2, fun d hd b hb => ?_, fun d hd b hb => ?_,
        fun d0 d1 h0 h1 b e0 e1 => ?_⟩
      · rw [hv6', hv4', hq1val]
        exact (unb_final _ _ _ _ _ _ _ hval hval2).symm
      · rw [hFin b (by cxx_omega) (by cxx_omega) (by cxx_omega) (fun e => by have := hdQ2b _ e; cxx_omega)
            (fun e => by have := hdAb _ e; cxx_omega), hf8 b (by cxx_omega) hne (by cxx_omega), hP7low b hb]
      · have hd8 : vectorData P8 (.loc rb (rp ++ [0])) d := vectorData_frame hd (fun b' hb' => by
          simp [Ptr.block] at hb'; subst hb'; exact (hokC _ (Or.inl rfl)).symm)
        have := hdc8 d hd8 b hb; cxx_omega
      · have hd8 : vectorData P8 (.loc rb (rp ++ [1])) d := vectorData_frame hd (fun b' hb' => by
          simp [Ptr.block] at hb'; subst hb'; exact (hokC _ (Or.inl rfl)).symm)
        rw [vectorData_unique hd8 hdr8] at hb; have := hdrb b hb; cxx_omega
      · have h08 : vectorData P8 (.loc rb (rp ++ [0])) d0 := vectorData_frame h0 (fun b' hb' => by
          simp [Ptr.block] at hb'; subst hb'; exact (hokC _ (Or.inl rfl)).symm)
        have h18 : vectorData P8 (.loc rb (rp ++ [1])) d1 := vectorData_frame h1 (fun b' hb' => by
          simp [Ptr.block] at hb'; subst hb'; exact (hokC _ (Or.inl rfl)).symm)
        rw [vectorData_unique h18 hdr8] at e1
        have := hdc8 d0 h08 b e0; have := hdrb b e1; cxx_omega
    -- One turn, `m > n`; `s = m - n`.
    have hgt : ys.length < mm := by
      simp only [BitVec.slt, hyi, hmv, decide_eq_false_iff_not, Decidable.not_not] at hgo; cxx_omega
    have hdM : ∀ b, b < m.next → M.val b = m.val b := hlowM
    obtain ⟨hovK, hKi⟩ := ssub_small (a := mv) (b := BitVec.ofNat 64 ys.length) (by cxx_omega) (by cxx_omega)
    have hK : (mv - BitVec.ofNat 64 ys.length).toNat = mm - ys.length := by
      have := toNat_of_toInt_nonneg (mv - BitVec.ofNat 64 ys.length) (by rw [hKi, hmv, hyi]; cxx_omega)
      rw [hKi, hmv, hyi] at this; cxx_omega
    generalize mv - BitVec.ofNat 64 ys.length = K at hK hKi ⊢
    obtain ⟨s, hs⟩ : ∃ s, s = mm - ys.length := ⟨_, rfl⟩
    rw [← hs] at hK
    have hAl63 : As.length < 2 ^ 63 := by cxx_omega
    have hAb : m.next < M.next := by cxx_omega
    refine wp_vector_begin hvA _ _ (fun dA hdA' => ?_)
    have hdAb : ∀ b, dA.block = some b → m.next < b ∧ b ≠ M1.next ∧ b < M.next := fun b hb =>
      ⟨(hdA dA hdA' b hb).1, (hdA dA hdA' b hb).2, vectorData_blk_lt hvA hdA' hwfM b hb⟩
    refine ⟨hovK, ?_⟩
    refine safe_advance_vector_correct _ dA As M hwfM hvA hdA' hAl63 (fun b hb => by simp [Ptr.block] at hb; cxx_omega)
      (fun b hb => (hdAb b hb).2.2) K (by cxx_omega) _ _ (fun M5 hwf5 hn5 hf5 => ?_)
    rw [hK]
    -- `A_split` at `M5.next`, `A_div` at `M5.next + 1`.
    have hM5a : ∀ b, b < M5.next → ((M5.allocate (Storable.toVal (dA.offset ↑(min s As.length)))).allocate SPN).val b =
        M5.val b := fun b hb => by rw [Mem.val_allocate_ne (by simp; cxx_omega), Mem.val_allocate_ne (Nat.ne_of_lt hb)]
    refine ⟨Storable.toVal (dA.offset ↑(min s As.length)), by simp [Mem.read_loc, Mem.val_allocate],
      dA.offset ↑(min s As.length), Storable.ofVal_toVal _, ?_⟩
    have hvA6 := vectorAt_frame hvA hwfM (fun b hb => by rw [hM5a b (by cxx_omega), hf5 b hb])
    have hdA6 := vectorData_frame hdA' (fun b hb => by
      simp [Ptr.block] at hb; subst hb; rw [hM5a _ (by cxx_omega), hf5 _ hAb])
    refine wp_vector_end hvA6 _ _ (fun d' hd' => ?_)
    rw [vectorData_unique hd' hdA6]
    simp only [List.length_map]
    refine vec_hi_span_correct _ dA As _ (Mem.wf_allocate (Mem.wf_allocate hwf5 _) _) hvA6 hdA6 (min s As.length)
      (by cxx_omega) (by cxx_omega) (M5.next + 1) [] SPN (by simp [Mem.read_loc, Mem.val_allocate])
      (fun e => by have := hdAb _ e; cxx_omega) _ _ (fun M7 hAd hwf7 hn7 hf7 => ?_)
    simp only [Mem.allocate_next] at hn7 hf7
    -- `auto [q, r] = div_unsigned_recursive(A_div, b)` into `arg` at `M7.next`.
    have hM7 : ∀ b, b < M.next → M7.val b = M.val b := fun b hb => by
      rw [hf7 b (by cxx_omega) (by cxx_omega), hM5a b (by cxx_omega), hf5 b hb]
    have hM7a : ∀ b, b < M.next → (M7.allocate PAIR).val b = M.val b := fun b hb => by
      rw [Mem.val_allocate_ne (by cxx_omega), hM7 b hb]
    have hlow7 : ∀ b, b < m.next → (M7.allocate PAIR).val b = m.val b := fun b hb => by
      rw [hM7a b (by cxx_omega), hdM b hb]
    have hAd8 : spanAt 64 (M7.allocate PAIR) (.loc (M5.next + 1) [])
        (if min s As.length = As.length then .null else dA.offset ↑(min s As.length)) (As.drop (min s As.length)) :=
      span_keep hAd (Mem.val_allocate_ne (by cxx_omega)) (fun hp b hbk => by
        have hne : min s As.length ≠ As.length := by intro e; simp [e] at hp
        rw [if_neg hne, block_offset] at hbk
        exact Mem.val_allocate_ne (by have := hdAb b hbk; cxx_omega))
    refine wp_consequence (fun _ M8 h8 => ?_) (fun _ _ h => h.elim)
      (div_unsigned_recursive_correct _ _ _ _ _ (As.drop (min s As.length)) ys M7.next [] _
        (Mem.wf_allocate hwf7 _) hAd8 (spanAt_frame hb hwf hlow7) (Nat.le_refl _)
        (by simp; cxx_omega) (by cxx_omega) hbne htop (by simp; cxx_omega) VEC VEC (by simp [Mem.read_loc, Mem.val_allocate]))
    obtain ⟨qs, rs, hq8, hr8, hval8, hrlt8, hnq8, hwf8, hn8, hf8, hrl8, hdq8, hdr8, hap8⟩ := h8
    simp only [Mem.allocate_next] at hn8 hf8 hdq8 hdr8
    have hM8 : ∀ b, b < M.next → M8.val b = M.val b := fun b hb => by
      rw [hf8 b (by cxx_omega) (by cxx_omega), hM7a b hb]
    obtain ⟨dq, hdqv⟩ := vectorAt_data hq8
    have hdqb : ∀ b, dq.block = some b → M7.next + 1 ≤ b ∧ b < M8.next := fun b hb =>
      ⟨hdq8 dq hdqv b hb, vectorData_blk_lt hq8 hdqv hwf8 b hb⟩
    obtain ⟨dr, hdrv⟩ := vectorAt_data hr8
    have hdrb : ∀ b, dr.block = some b → M7.next + 1 ≤ b ∧ b < M8.next := fun b hb =>
      ⟨hdr8 dr hdrv b hb, vectorData_blk_lt hr8 hdrv hwf8 b hb⟩
    -- `Q <<= digit_bit_size * n`.
    have hyv : 0 < value ys := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) (pow_le_val ys hnorm hbne)
    have hzl : zs.length ≤ xs.length :=
      unb_len zs hzn (value ys) (2 ^ (W * mm)) (value xs) xs.length hyv (Nat.two_pow_pos _) (by cxx_omega) (value_lt xs)
    have hQ8 : bigIntAt M8 M1.next [] zs 0 := bigIntAt_frame hQ hwfM hM8
    have hW64 : W ≤ 64 := by decide
    have hWn : W * ys.length < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hW64) (by cxx_omega)
    obtain ⟨dQ, hdQv⟩ := vectorAt_data hQ.1
    have hdQb : ∀ b, dQ.block = some b → m.next < b ∧ b ≠ M1.next ∧ b < M.next := fun b hb =>
      ⟨(hdQ dQ hdQv b hb).1, (hdQ dQ hdQv b hb).2, vectorData_blk_lt hQ.1 hdQv hwfM b hb⟩
    have hdQ8 := vectorData_frame' hdQv (by cxx_omega) hM8
    refine wp_consequence (fun _ M9 h9 => ?_) (fun _ _ h => h.elim)
      (ShiftProofs.shlAssignDigits_correct M1.next [] zs 0 _ ys.length
        (by rw [mul_lit_toNat _ _ (by decide) (by rw [toNat_ofNat_lt (by cxx_omega)]; exact hWn),
            toNat_ofNat_lt (by cxx_omega)])
        M8 hwf8 hQ8 (Or.inl rfl)
        (by rw [mul_lit_toNat _ _ (by decide) (by rw [toNat_ofNat_lt (by cxx_omega)]; exact hWn), toNat_ofNat_lt (by cxx_omega),
          Nat.mul_div_cancel_left _ W_pos]; cxx_omega))
    obtain ⟨-, zs1, sz1, hQ9, hw9, hv9, hwf9, hf9, hn9, hst9⟩ := h9
    have hsz1 : sz1 = 0 := sign_zero_of_nonneg zs1 sz1 hw9 (by
      rw [hv9, toInt_zero]; exact Int.mul_nonneg (Int.natCast_nonneg _) (Int.pow_nonneg (by decide)))
    subst hsz1
    have hv9' : value zs1 = value zs * 2 ^ (W * ys.length) := by
      rw [toInt_zero, toInt_zero] at hv9; exact_mod_cast hv9
    have hzl1 : zs1.length ≤ zs.length + ys.length := length_le_of_value_lt_pow zs1 hw9.1 _ (by
      rw [hv9', Nat.mul_add, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right (value_lt zs) (Nat.two_pow_pos _))
    have hM9 : ∀ b, b < M8.next → b ≠ M1.next → dQ.block ≠ some b → M9.val b = M8.val b := fun b h1 h2 h3 =>
      hf9 b h1 h2 (fun d hd e => by rw [vectorData_unique hd hdQ8] at e; exact h3 e)
    obtain ⟨dQ1, hdQ1v⟩ := vectorAt_data hQ9.1
    have hdQ1b : ∀ b, dQ1.block = some b → b < M9.next ∧ (M8.next ≤ b ∨ (m.next < b ∧ b ≠ M1.next ∧ b < M.next)) :=
      fun b hb => ⟨vectorData_blk_lt hQ9.1 hdQ1v hwf9 b hb, by
        by_cases hlt : b < M8.next
        · have := hst9 dQ1 b hdQ1v hb hlt; rw [vectorData_unique this hdQ8] at hb; exact Or.inr (hdQb b hb)
        · exact Or.inl (by cxx_omega)⟩
    -- `BigInt{std::move(q)}` at `M9.next`.
    have hM9a : ∀ b, b < M9.next → (M9.allocate BIG).val b = M9.val b := fun b hb => Mem.val_allocate_ne (Nat.ne_of_lt hb)
    have harg9 : M9.val M7.next = M8.val M7.next := hM9 _ (by cxx_omega) (by cxx_omega) (fun e => by have := hdQb _ e; cxx_omega)
    have hq9 : vectorAt 64 (M9.allocate BIG) (.loc M7.next ([] ++ [0])) (qs.map Storable.toVal) :=
      vectorAt_congr hq8 hdqv (fun b hb => by simp [Ptr.block] at hb; subst hb; rw [hM9a _ (by cxx_omega), harg9])
        (fun b hb => by
          have := hdqb b hb
          rw [hM9a _ (by cxx_omega), hM9 b (by cxx_omega) (by cxx_omega) (fun e => by have := hdQb _ e; cxx_omega)])
    have hdq9 : vectorData (M9.allocate BIG) (.loc M7.next ([] ++ [0])) dq := vectorData_frame hdqv (fun b hb => by
      simp [Ptr.block] at hb; subst hb; rw [hM9a _ (by cxx_omega), harg9])
    simp only [Ptr.field_loc]
    refine wp_consequence (fun _ M10 h10 => ?_) (fun _ _ h => h.elim)
      (ctor_vector_sign_paths M9.next [] M7.next ([] ++ [0]) qs 0#8 (M9.allocate BIG) (Mem.wf_allocate hwf9 _) VEC
        .indeterminate (by simp [Mem.read_loc, Mem.val_allocate]) hq9 (by cxx_omega)
        (fun d hd e => by rw [vectorData_unique hd hdq9] at e; have := hdqb _ e; cxx_omega))
    obtain ⟨q1, hq1v, hq1s, hq1val, hq1n, he10, hk10, hd10, hp10, -⟩ := h10
    have hwf10 := hk10.wf
    have hn10 := hk10.next_le
    have hf10 := OperatorPlusProofs.movedBlocks_val hk10
    simp only [Mem.allocate_next] at hn10 hf10
    have hq1s' : M10.read (.loc M9.next ([] ++ [1])) = some (.bv 8 0) := by rw [hq1s]; split <;> rfl
    have hdq10 := hd10 dq hdq9
    have hM10 : ∀ b, b < M9.next → b ≠ M7.next → dq.block ≠ some b → M10.val b = M9.val b := fun b h1 h2 h3 => by
      rw [hf10 b (by cxx_omega) (by cxx_omega) h2 (fun d hd e => by rw [vectorData_unique hd hdq9] at e; exact h3 e), hM9a b h1]
    have hQ1ok : ∀ b, dQ1.block = some b → M10.val b = M9.val b := fun b hb => by
      have := hdQ1b b hb
      exact hM10 b this.1 (by cxx_omega) (fun e => by have := hdqb _ e; cxx_omega)
    have hQ10 : bigIntAt M10 M1.next [] zs1 0 := bigIntAt_congr hQ9
      (hM10 _ (by cxx_omega) (by cxx_omega) (fun e => by have := hdqb _ e; cxx_omega))
      (fun d hd b hb => by rw [vectorData_unique hd hdQ1v] at hb; exact hQ1ok b hb)
    have hdQ1_10 : vectorData M10 (.loc M1.next ([] ++ [0])) dQ1 := vectorData_frame hdQ1v (fun b hb => by
      simp [Ptr.block] at hb; subst hb; exact hM10 _ (by cxx_omega) (by cxx_omega) (fun e => by have := hdqb _ e; cxx_omega))
    have hAdl : (As.drop (min s As.length)).length ≤ As.length := by simp
    have hq1l : q1.length ≤ As.length := by
      refine Nat.le_trans (length_le_of_value_lt_pow q1 hq1n _ ?_) hAdl
      rw [hq1val]
      refine Nat.lt_of_le_of_lt ?_ (value_lt (As.drop (min s As.length)))
      rw [hval8]
      exact Nat.le_add_right_of_le (Nat.le_mul_of_pos_right _ hyv)
    refine wp_consequence (fun _ M11 h11 => ?_) (fun _ _ h => h.elim)
      (add_assign_correct M1.next [] M9.next [] zs1 q1 0 0 M10 hwf10 hQ10 ⟨hq1v, hq1s'⟩ hw9
        ⟨hq1n, fun _ => rfl, Or.inl rfl⟩ (by cxx_omega) (by cxx_omega) (by cxx_omega)
        (fun d hd e => by rw [vectorData_unique hd hdQ1_10] at e; have := hdQ1b _ e; cxx_omega)
        (fun d hd e => by rw [vectorData_unique hd hdQ1_10] at e; have := hdQ1b _ e; cxx_omega)
        (fun d hd e => by rw [vectorData_unique hd hdq10] at e; have := hdqb _ e; cxx_omega)
        (fun dx dy hdx hdy b ex ey => by
          rw [vectorData_unique hdx hdQ1_10] at ex; rw [vectorData_unique hdy hdq10] at ey
          have := hdQ1b _ ex; have := hdqb _ ey; cxx_omega))
    obtain ⟨-, zs2, sz2, hQ11, hw11, hv11, hwf11, hn11, hf11, hd11, -⟩ := h11
    have hsz2 : sz2 = 0 := sign_zero_of_nonneg zs2 sz2 hw11 (by
      rw [hv11, toInt_zero, toInt_zero]; cxx_omega)
    subst hsz2
    have hv11' : value zs2 = value zs1 + value q1 := by rw [toInt_zero, toInt_zero, toInt_zero] at hv11; exact_mod_cast hv11
    have hM11 : ∀ b, b < M10.next → b ≠ M1.next → dQ1.block ≠ some b → M11.val b = M10.val b := fun b h1 h2 h3 =>
      hf11 b h1 h2 (fun d hd e => by rw [vectorData_unique hd hdQ1_10] at e; exact h3 e)
    have hdQ1e : ∀ b, dQ1.block = some b → b < M8.next → dQ.block = some b := fun b hb hlt => by
      have := hst9 dQ1 b hdQ1v hb hlt; rw [vectorData_unique this hdQ8] at hb; exact hb
    -- `~BigInt()` of `__t26` (at `M9.next`, storage `dq`), `free __t26`.
    have hq11 : bigIntAt M11 M9.next [] q1 0 := bigIntAt_congr ⟨hq1v, hq1s'⟩
      (hM11 _ (by cxx_omega) (by cxx_omega) (fun e => by have := hdQ1b _ e; cxx_omega))
      (fun d hd b hb => by
        rw [vectorData_unique hd hdq10] at hb; have := hdqb b hb
        exact hM11 b (by cxx_omega) (by cxx_omega)
            (fun e => by have := hdQ1b _ e; have := hdQb b (hdQ1e b e (by cxx_omega)); cxx_omega))
    have hdq11 : vectorData M11 (.loc M9.next ([] ++ [0])) dq := vectorData_frame hdq10 (fun b hb => by
      simp [Ptr.block] at hb; subst hb; exact hM11 _ (by cxx_omega) (by cxx_omega) (fun e => by have := hdQ1b _ e; cxx_omega))
    refine wp_consequence (fun _ m' h => ?_) (fun _ _ h => h) (dtor_free_temp hwf11 hq11
      (fun d hd e => by rw [vectorData_unique hd hdq11] at e; have := hdqb _ e; cxx_omega)
      (fun M' => M'.wf ∧ M'.next = M11.next ∧ ∀ b, b ≠ M9.next →
        (∀ d, vectorData M11 (.loc M9.next ([] ++ [0])) d → d.block ≠ some b) → M'.val b = M11.val b) _
      (fun M' h1 h2 h3 => ⟨h1, h2, h3⟩))
    obtain ⟨his12, hwf12, hn12, hf12⟩ := h
    refine ⟨his12, ?_⟩
    generalize m'.deallocate M9.next = R12 at hwf12 hn12 hf12 ⊢
    have hR12 : ∀ b, b ≠ M9.next → dq.block ≠ some b → R12.val b = M11.val b := fun b h1 h2 =>
      hf12 b h1 (fun d hd e => by rw [vectorData_unique hd hdq11] at e; exact h2 e)
    have hR12M8 : ∀ b, b < M8.next → b ≠ M1.next → b ≠ M7.next → dQ.block ≠ some b → dq.block ≠ some b →
        R12.val b = M8.val b := fun b h0 h1 h2 h4 h5 => by
      rw [hR12 b (by cxx_omega) h5, hM11 b (by cxx_omega) h1 (fun e => h4 (hdQ1e b e h0)), hM10 b (by cxx_omega) h2 h5,
        hM9 b h0 h1 h4]
    -- `R = shift_digits_left(r, m - n)` at `R12.next` (span `__t28` of `r` at `R12.next + 1`).
    have hM13 : ∀ b, b < R12.next → ((R12.allocate VEC).allocate SPN).val b = R12.val b := fun b hb => by
      rw [Mem.val_allocate_ne (by simp; cxx_omega), Mem.val_allocate_ne (Nat.ne_of_lt hb)]
    have hp8 : PathDisjoint ([] ++ [0]) ([] ++ [1]) := PathDisjoint.append_singleton (by decide)
    have hr13 : vectorAt 64 ((R12.allocate VEC).allocate SPN) (.loc M7.next ([] ++ [1])) (rs.map Storable.toVal) :=
      vectorAt_of_read_eq hr8 (by
        rw [Mem.read_of_val_eq (hM13 _ (by cxx_omega)), Mem.read_of_val_eq (hR12 _ (by cxx_omega)
            (fun e => by have := hdqb _ e; cxx_omega)),
          Mem.read_of_val_eq (hM11 _ (by cxx_omega) (by cxx_omega) (fun e => by have := hdQ1b _ e; cxx_omega)), hp10 _ hp8,
          Mem.read_of_val_eq (hM9a _ (by cxx_omega)), Mem.read_of_val_eq harg9])
        (fun d hd b hb => by
          rw [vectorData_unique hd hdrv] at hb; have := hdrb b hb
          rw [hM13 b (by cxx_omega), hR12M8 b (by cxx_omega) (by cxx_omega) (by cxx_omega) (fun e => by have := hdQb _ e; cxx_omega)
            (fun e => hap8 dq dr hdqv hdrv b e hb)])
    have hdr13 : vectorData ((R12.allocate VEC).allocate SPN) (.loc M7.next ([] ++ [1])) dr := by
      obtain ⟨d', hd'⟩ := vectorAt_data hr13
      have : vectorData M8 (.loc M7.next ([] ++ [1])) d' := by
        unfold vectorData at hd' ⊢; simp only [Ptr.field_loc] at hd' ⊢
        rw [Mem.read_of_val_eq (hM13 _ (by cxx_omega)), Mem.read_of_val_eq (hR12 _ (by cxx_omega)
            (fun e => by have := hdqb _ e; cxx_omega)),
          Mem.read_of_val_eq (hM11 _ (by cxx_omega) (by cxx_omega) (fun e => by have := hdQ1b _ e; cxx_omega)),
          hp10 _ (PathDisjoint.append_left hp8.symm 0).symm,
          Mem.read_of_val_eq (hM9a _ (by cxx_omega)), Mem.read_of_val_eq harg9] at hd'
        exact hd'
      rw [vectorData_unique this hdrv] at hd'; exact hd'
    refine wp_span_ctor_vector (R12.next + 1) [] _ rs _ hr13 SPN
      (by simp [Mem.read_loc, Mem.val_allocate]) (fun d hd e => by
        rw [vectorData_unique hd hdr13] at e; have := hdrb _ e; cxx_omega) _ _
      (fun m13 d13 hs13 hd13 hcm13 => ?_)
    have hf13 := hcm13.val_ne
    have hwf13 := hcm13.wf (Mem.wf_allocate (Mem.wf_allocate hwf12 _) _)
    have hn13 := hcm13.next_eq
    rw [vectorData_unique hd13 hdr13] at hs13
    simp only [Mem.allocate_next] at hn13
    refine ⟨hovK, ?_⟩
    refine wp_consequence (fun _ m14 h14 => ?_) (fun _ _ h => h.elim)
      (shift_digits_left_correct (.loc (R12.next + 1) []) dr rs K R12.next [] m13 hwf13 hs13 (by cxx_omega)
        (by rw [hK]; cxx_omega) VEC
        (by rw [Mem.read_of_val_eq (hf13 _ (by cxx_omega))]; simp [Mem.read_loc, Mem.val_allocate])
        (by simp [Ptr.block]) (fun _ e => by have := hdrb _ e; cxx_omega))
    obtain ⟨hv14, hwf14, hn14, hf14, hd14⟩ := h14
    rw [hK] at hv14
    obtain ⟨dR, hdRv⟩ := vectorAt_data hv14
    have hdRb : ∀ b, dR.block = some b → m13.next ≤ b ∧ b < m14.next := fun b hb =>
      ⟨hd14 dR hdRv b hb, vectorData_blk_lt hv14 hdRv hwf14 b hb⟩
    have hT14 : ∀ b, b < R12.next → m14.val b = R12.val b := fun b hb => by
      rw [hf14 b (by cxx_omega) (by cxx_omega), hf13 b (by cxx_omega), hM13 b hb]
    -- `free __t28`.
    simp only [Mem.allocate_next]
    refine ⟨by rw [hf14 _ (by cxx_omega) (by cxx_omega)]; exact Mem.val_isSome_of_read hs13.1, ?_⟩
    have hR15 : ∀ b, b ≠ R12.next + 1 → (m14.deallocate (R12.next + 1)).val b = m14.val b := fun b hb =>
      Mem.val_deallocate_ne hb
    have hwf15 : (m14.deallocate (R12.next + 1)).wf := Mem.wf_deallocate hwf14 (by cxx_omega)
    generalize hm15 : m14.deallocate (R12.next + 1) = m15 at hR15 hwf15 ⊢
    have hn15 : m15.next = m14.next := by rw [← hm15]; simp
    have hdR15 : vectorData m15 (.loc R12.next []) dR := vectorData_frame hdRv (fun b hb => by
      simp [Ptr.block] at hb; subst hb; exact hR15 _ (by cxx_omega))
    have hv15 : vectorAt 64 m15 (.loc R12.next []) ((List.replicate s 0#W ++ rs).map Storable.toVal) :=
      vectorAt_congr hv14 hdRv (fun b hb => by simp [Ptr.block] at hb; subst hb; exact hR15 _ (by cxx_omega))
        (fun b hb => hR15 b (by have := hdRb b hb; cxx_omega))
    -- `R.resize(std::max(R.size(), m - n) + 1)`.
    rw [wp_vector_size hv15]
    refine ⟨hovK, ?_⟩
    simp only [List.length_map, List.length_append, List.length_replicate]
    have hlR : s + rs.length < 2 ^ 60 := by cxx_omega
    have hRi : (BitVec.ofNat 64 (s + rs.length)).toInt = ((s + rs.length : Nat) : Int) := toInt_ofNat_small (by cxx_omega)
    rw [wp_max_lessS (x := BitVec.ofNat 64 (s + rs.length)) (y := K) (by simp [Mem.read_loc, Mem.val_allocate])
      (by simp [Mem.read_loc, Mem.val_allocate])]
    rw [ite_eq_right_iff.mpr (fun h => absurd h (by rw [hRi, hKi, hmv, hyi]; cxx_omega))]
    refine ⟨Storable.toVal (BitVec.ofNat 64 (s + rs.length)), by simp [Mem.read_loc, Mem.val_allocate],
      BitVec.ofNat 64 (s + rs.length), Storable.ofVal_toVal _, ?_⟩
    have hRp : (BitVec.ofNat 64 (s + rs.length) + 1#64).toNat = s + rs.length + 1 := by
      rw [BitVec.toNat_add, toNat_ofNat_lt (by cxx_omega)]; simp; cxx_omega
    refine ⟨by simp only [BitVec.saddOverflow, hRi]; simp; cxx_omega, ?_⟩
    have hM16 : ∀ b, b < m15.next → ((m15.allocate (Storable.toVal (BitVec.ofNat 64 (s + rs.length)))).allocate
        (Storable.toVal K)).val b = m15.val b := fun b hb => by rw [Mem.val_allocate_ne (by simp; cxx_omega), Mem.val_allocate_ne (Nat.ne_of_lt hb)]
    have hv16 := vectorAt_frame hv15 hwf15 hM16
    apply (wp_vector_checkResize hv16 _ _ _ (.inr (max_size_ok (by rw [hRp]; cxx_omega))) _ _).2
    refine wp_vector_resize_grow _ _ _ hv16 (Mem.wf_allocate (Mem.wf_allocate hwf15 _) _) _ (by rw [hRp]; simp)
      (by rw [hRp]; cxx_omega) _ _ (fun m17 hv17 hkm17 hdp17 hpath17 => ?_)
    have hwf17 := hkm17.wf
    have hn17 := hkm17.next_le
    have hfr17 := hkm17.val₂
    simp only [Mem.allocate_next] at hn17 hfr17 hdp17
    have hv17' : vectorAt 64 m17 (.loc R12.next []) ((List.replicate s 0#W ++ rs ++ [0#W]).map Storable.toVal) := by
      rw [hRp] at hv17
      simp only [List.length_map, List.length_append, List.length_replicate,
        show s + rs.length + 1 - (s + rs.length) = 1 by cxx_omega, List.replicate_one, List.map_append, List.map_cons,
        List.map_nil] at hv17 ⊢
      exact hv17
    have hdR16 : vectorData ((m15.allocate (Storable.toVal (BitVec.ofNat 64 (s + rs.length)))).allocate
        (Storable.toVal K)) (.loc R12.next []) dR := vectorData_frame hdR15 (fun b hb => by
      simp [Ptr.block] at hb; subst hb; exact hM16 _ (by cxx_omega))
    have hM17 : ∀ b, b < m15.next + 2 → b ≠ R12.next → (b < m13.next ∨ m14.next ≤ b) → m17.val b =
        ((m15.allocate (Storable.toVal (BitVec.ofNat 64 (s + rs.length)))).allocate (Storable.toVal K)).val b :=
      fun b h1 h2 h3 => hfr17 b h1 (by simp [Ptr.block]; cxx_omega) (fun d hd e => by
        rw [vectorData_unique hd hdR16] at e; have := hdRb _ e; cxx_omega)
    obtain ⟨dR', hdR'v⟩ := vectorAt_data hv17'
    have hdR'b : ∀ b, dR'.block = some b → m13.next ≤ b ∧ b < m17.next ∧ (b < m14.next ∨ m15.next + 2 ≤ b) :=
      fun b hb => by
        have hlt' := vectorData_blk_lt hv17' hdR'v hwf17 b hb
        by_cases hlt : b < m15.next + 2
        · have := hdp17 dR' b hdR'v hb hlt; rw [vectorData_unique this hdR16] at hb; have := hdRb b hb; cxx_omega
        · cxx_omega
    -- `free __t33`, `free __t31`.
    refine ⟨by rw [hM17 _ (by cxx_omega) (by cxx_omega) (by cxx_omega)]; simp [Mem.val_allocate], ?_⟩
    refine ⟨by rw [Mem.val_deallocate_ne (by cxx_omega), hM17 _ (by cxx_omega) (by cxx_omega) (by cxx_omega)]; simp [Mem.val_allocate], ?_⟩
    have hwf18 : ((m17.deallocate (m15.next + 1)).deallocate m15.next).wf :=
      Mem.wf_deallocate (Mem.wf_deallocate hwf17 (by cxx_omega)) (by simp; cxx_omega)
    have hR18 : ∀ b, b ≠ m15.next → b ≠ m15.next + 1 → ((m17.deallocate (m15.next + 1)).deallocate m15.next).val b =
        m17.val b := fun b h1 h2 => by rw [Mem.val_deallocate_ne h1, Mem.val_deallocate_ne h2]
    generalize hm18 : (m17.deallocate (m15.next + 1)).deallocate m15.next = m18 at hwf18 hR18 ⊢
    have hn18 : m18.next = m17.next := by rw [← hm18]; simp
    have hT18 : ∀ b, b < R12.next → m18.val b = R12.val b := fun b hb => by
      rw [hR18 b (by cxx_omega) (by cxx_omega), hM17 b (by cxx_omega) (by cxx_omega) (by cxx_omega), hM16 b (by cxx_omega),
        hR15 b (by cxx_omega), hT14 b hb]
    have hv18 : vectorAt 64 m18 (.loc R12.next []) ((List.replicate s 0#W ++ rs ++ [0#W]).map Storable.toVal) :=
      vectorAt_congr hv17' hdR'v (fun b hb => by simp [Ptr.block] at hb; subst hb; exact hR18 _ (by cxx_omega) (by cxx_omega))
        (fun b hb => by have := hdR'b b hb; exact hR18 _ (by cxx_omega) (by cxx_omega))
    have hdR18 : vectorData m18 (.loc R12.next []) dR' := vectorData_frame hdR'v (fun b hb => by
      simp [Ptr.block] at hb; subst hb; exact hR18 _ (by cxx_omega) (by cxx_omega))
    -- `A` as in `M`, the cell `A_split`.
    have hR12M : ∀ b, b < M.next → b ≠ M1.next → dQ.block ≠ some b → R12.val b = M.val b := fun b h1 h2 h3 => by
      rw [hR12M8 b (by cxx_omega) h2 (by cxx_omega) h3 (fun e => by have := hdqb _ e; cxx_omega), hM8 b h1]
    have hdAQ : ∀ b, dA.block = some b → dQ.block ≠ some b := fun b hb => hap dA dQ hdA' hdQv b hb
    have hM19 : ∀ b, b < m18.next → (m18.allocate SPN).val b = m18.val b := fun b hb => Mem.val_allocate_ne (Nat.ne_of_lt hb)
    have hA19 : vectorAt 64 (m18.allocate SPN) (.loc m.next []) (As.map Storable.toVal) :=
      vectorAt_congr hvA hdA' (fun b hb => by
          simp [Ptr.block] at hb; subst hb
          rw [hM19 _ (by cxx_omega), hT18 _ (by cxx_omega), hR12M _ (by cxx_omega) (by cxx_omega)
              (fun e => by have := hdQb _ e; cxx_omega)])
        (fun b hb => by
          have := hdAb b hb
          rw [hM19 _ (by cxx_omega), hT18 _ (by cxx_omega), hR12M _ (by cxx_omega) (by cxx_omega) (hdAQ b hb)])
    have hdA19 : vectorData (m18.allocate SPN) (.loc m.next []) dA := vectorData_frame hdA' (fun b hb => by
      simp [Ptr.block] at hb; subst hb
      rw [hM19 _ (by cxx_omega), hT18 _ (by cxx_omega), hR12M _ (by cxx_omega) (by cxx_omega) (fun e => by have := hdQb _ e; cxx_omega)])
    refine wp_vector_begin hA19 _ _ (fun d' hd' => ?_)
    rw [vectorData_unique hd' hdA19]
    have hsplit19 : (m18.allocate SPN).read (.loc M5.next []) =
        some (Storable.toVal (dA.offset ↑(min s As.length))) := by
      rw [Mem.read_of_val_eq (hM19 _ (by cxx_omega)), Mem.read_of_val_eq (hT18 _ (by cxx_omega)),
        Mem.read_of_val_eq (hR12M8 _ (by cxx_omega) (by cxx_omega) (by cxx_omega) (fun e => by have := hdQb _ e; cxx_omega)
          (fun e => by have := hdqb _ e; cxx_omega)),
        Mem.read_of_val_eq (hf8 _ (by cxx_omega) (by cxx_omega)), Mem.read_of_val_eq (Mem.val_allocate_ne (by cxx_omega)),
        Mem.read_of_val_eq (hf7 _ (by cxx_omega) (by cxx_omega))]
      simp [Mem.read_loc, Mem.val_allocate]
    refine ⟨_, hsplit19, _, Storable.ofVal_toVal _, ?_⟩
    rw [hn18]
    refine vec_lo_span_correct _ dA As _ (Mem.wf_allocate hwf18 _) hA19 hdA19 (min s As.length) (by cxx_omega) (by cxx_omega)
      m17.next [] SPN (by rw [← hn18]; simp [Mem.read_loc, Mem.val_allocate])
      (fun e => by have := hdAb _ e; cxx_omega) _ _ (fun m19 hlo hwf19 hn19 hf19 => ?_)
    simp only [Mem.allocate_next] at hn19 hf19
    -- `impl::inplace_plain_add(R, make_span(A.cbegin(), A_split))`.
    have hT19 : ∀ b, b < m17.next → m19.val b = m18.val b := fun b hb => by
      rw [hf19 b (by cxx_omega) (by cxx_omega), hM19 b (by cxx_omega)]
    have hR19 : vectorAt 64 m19 (.loc R12.next []) ((List.replicate s 0#W ++ rs ++ [0#W]).map Storable.toVal) :=
      vectorAt_frame hv18 hwf18 (fun b hb => hT19 b (by cxx_omega))
    have hdR19 : vectorData m19 (.loc R12.next []) dR' :=
        vectorData_frame' hdR18 (by cxx_omega) (fun b hb => hT19 b (by cxx_omega))
    refine wp_consequence (fun _ m20 h20 => ?_) (fun _ _ h => h.elim)
      (inplace_plain_add_correct R12.next [] (.loc m17.next []) _ (List.replicate s 0#W ++ rs ++ [0#W])
        (As.take (min s As.length)) m19 hwf19 hR19 hlo (by simp) (by simp; cxx_omega)
        (fun d hd hp b e1 e2 => by
          rw [vectorData_unique hd hdR19] at e1
          have hj : min s As.length ≠ 0 := by intro h0; simp [h0] at hp
          rw [if_neg hj] at e2
          have := hdR'b b e1; have := hdAb b e2; cxx_omega)
        (fun d hd e => by rw [vectorData_unique hd hdR19] at e; have := hdR'b _ e; cxx_omega))
    obtain ⟨-, zR, hzR, hzRv, hzRn, hzRl, hwf20, hn20, hf20, hpath20, hd20⟩ := h20
    have hdR20 := hd20 dR' hdR19
    have hM20 : ∀ b, b < m19.next → b ≠ R12.next → dR'.block ≠ some b → m20.val b = m19.val b := fun b h1 h2 h3 =>
      hf20 b h1 h2 (fun d hd e => by rw [vectorData_unique hd hdR19] at e; exact h3 e)
    -- `free __t41`.
    refine ⟨by rw [hM20 _ (by cxx_omega) (by cxx_omega)
        (fun e => by have := hdR'b _ e; cxx_omega)]; exact Mem.val_isSome_of_read hlo.1, ?_⟩
    have hwf21 : (m20.deallocate m17.next).wf := Mem.wf_deallocate hwf20 (by cxx_omega)
    have hR21 : ∀ b, b ≠ m17.next → (m20.deallocate m17.next).val b = m20.val b := fun b hb => Mem.val_deallocate_ne hb
    generalize hm21 : m20.deallocate m17.next = m21 at hwf21 hR21 ⊢
    have hn21 : m21.next = m20.next := by rw [← hm21]; simp
    have hT21 : ∀ b, b < m17.next → b ≠ R12.next → dR'.block ≠ some b → m21.val b = m18.val b := fun b h1 h2 h3 => by
      rw [hR21 b (by cxx_omega), hM20 b (by cxx_omega) h2 h3, hT19 b h1]
    have hzR21 : vectorAt 64 m21 (.loc R12.next []) (zR.map Storable.toVal) :=
      vectorAt_congr hzR hdR20 (fun b hb => by simp [Ptr.block] at hb; subst hb; exact hR21 _ (by cxx_omega))
        (fun b hb => hR21 b (by have := hdR'b b hb; cxx_omega))
    have hdR21 : vectorData m21 (.loc R12.next []) dR' := vectorData_frame hdR20 (fun b hb => by
      simp [Ptr.block] at hb; subst hb; exact hR21 _ (by cxx_omega))
    have hAM21 : ∀ b, b < M.next → b ≠ M1.next → dQ.block ≠ some b → m21.val b = M.val b := fun b h1 h2 h3 => by
      rw [hT21 b (by cxx_omega) (by cxx_omega) (fun e => by have := hdR'b _ e; cxx_omega), hT18 b (by cxx_omega), hR12M b h1 h2 h3]
    have hA21 : vectorAt 64 m21 (.loc m.next []) (As.map Storable.toVal) :=
      vectorAt_congr hvA hdA' (fun b hb => by
          simp [Ptr.block] at hb; subst hb; exact hAM21 _ (by cxx_omega) (by cxx_omega) (fun e => by have := hdQb _ e; cxx_omega))
        (fun b hb => by have := hdAb b hb; exact hAM21 _ (by cxx_omega) (by cxx_omega) (hdAQ b hb))
    have hdA21 : vectorData m21 (.loc m.next []) dA := vectorData_frame hdA' (fun b hb => by
      simp [Ptr.block] at hb; subst hb; exact hAM21 _ (by cxx_omega) (by cxx_omega) (fun e => by have := hdQb _ e; cxx_omega))
    -- `A = std::move(R)`.
    refine wp_vector_assign_move CxxTarget.stdImpl m.next [] R12.next [] _ _ m21 hwf21 hA21 hzR21 (by cxx_omega)
      (fun d hd e => by rw [vectorData_unique hd hdR21] at e; have := hdR'b _ e; cxx_omega)
      (fun d0 hd0 b hb => by
        rw [vectorData_unique hd0 hdA21] at hb; have := hdAb b hb
        exact ⟨by cxx_omega, fun d hd e => by rw [vectorData_unique hd hdR21] at e; have := hdR'b _ e; cxx_omega⟩) _ _
      (fun m22 hv22 he22 hd22 hk22 hn22 hp22 _ => ?_)
    have hf22 := fun b h1 h2 h3 => hk22.val_of_next_eq hwf21 hn22 b ⟨h1, h2, h3⟩
    have hwf22 := hk22.wf
    replace hp22 := hp22.loc
    refine ⟨hovK, ?_⟩
    -- `~vector()` of the moved-from `R`, `free R`.
    refine wp_consequence (fun _ m' h => ?_) (fun _ _ h => h)
      (vdtor_empty hwf22 he22 (fun M' => M'.wf ∧ M'.next = m22.next ∧ ∀ b, b ≠ R12.next → M'.val b = m22.val b) _
        (fun M' a b c => ⟨a, b, c⟩))
    obtain ⟨his23, hwf23, hn23, hf23⟩ := h
    refine ⟨his23, ?_⟩
    generalize hm23 : m'.deallocate R12.next = R23 at hwf23 hn23 hf23 ⊢
    have hR23 : ∀ b, b ≠ R12.next → R23.val b = m22.val b := hf23
    have hwf23' := hwf23
    have hn23' : R23.next = m22.next := hn23
    -- What is left of `arg`, `A_div`, `A_split`: blocks below `R12.next` other than `A` and its old storage.
    have hT23 : ∀ b, b < R12.next → b ≠ m.next → dA.block ≠ some b → R23.val b = R12.val b := fun b h1 h2 h3 => by
      rw [hR23 b (by cxx_omega),
          hf22 b h2 (by cxx_omega) (fun d0 hd0 e => by rw [vectorData_unique hd0 hdA21] at e; exact h3 e),
        hT21 b (by cxx_omega) (by cxx_omega) (fun e => by have := hdR'b _ e; cxx_omega), hT18 b h1]
    have hargR : R23.val M7.next = M10.val M7.next := by
      rw [hT23 _ (by cxx_omega) (by cxx_omega) (fun e => by have := hdAb _ e; cxx_omega),
        hR12 _ (by cxx_omega) (fun e => by have := hdqb _ e; cxx_omega),
        hM11 _ (by cxx_omega) (by cxx_omega) (fun e => by have := hdQ1b _ e; cxx_omega)]
    have he0R : R23.read (.loc M7.next ([] ++ [0])) = some (.struct [.ptr .null, .bv 64 0, .bv 64 0]) := by
      rw [Mem.read_of_val_eq hargR]; exact he10
    have hr23 : vectorAt 64 R23 (.loc M7.next ([] ++ [1])) (rs.map Storable.toVal) :=
      vectorAt_of_read_eq hr8 (by
          rw [Mem.read_of_val_eq hargR, hp10 _ hp8, Mem.read_of_val_eq (hM9a _ (by cxx_omega)), Mem.read_of_val_eq harg9])
        (fun d hd b hb => by
          rw [vectorData_unique hd hdrv] at hb; have := hdrb b hb
          rw [hT23 b (by cxx_omega) (by cxx_omega) (fun e => by have := hdAb _ e; cxx_omega),
            hR12M8 b (by cxx_omega) (by cxx_omega) (by cxx_omega) (fun e => by have := hdQb _ e; cxx_omega)
              (fun e => hap8 dq dr hdqv hdrv b e hb)])
    have hdr23 : vectorData R23 (.loc M7.next ([] ++ [1])) dr := by
      obtain ⟨d', hd'⟩ := vectorAt_data hr23
      have : vectorData M8 (.loc M7.next ([] ++ [1])) d' := by
        unfold vectorData at hd' ⊢; simp only [Ptr.field_loc] at hd' ⊢
        rw [Mem.read_of_val_eq hargR, hp10 _ (PathDisjoint.append_left hp8.symm 0).symm,
          Mem.read_of_val_eq (hM9a _ (by cxx_omega)), Mem.read_of_val_eq harg9] at hd'
        exact hd'
      rw [vectorData_unique this hdrv] at hd'; exact hd'
    -- `~pair()` of `arg` (its first vector moved from), `free arg`.
    refine wp_consequence (fun _ m' h => ?_) (fun _ _ h => h)
      (pair_dtor_free hwf23' (vectorAt_empty_of_read he0R) hr23
        (fun d0 d1 h0 h1 b hb e => by rw [vectorData_null_block he0R h0] at hb; simp at hb)
        (fun M'' => M''.wf ∧ M''.next = R23.next ∧ ∀ b, b ≠ M7.next → dr.block ≠ some b → M''.val b = R23.val b) _
        (fun M'' a b c => ⟨a, b, fun b h1 h2 => c b h1
          (fun d hd e => by rw [vectorData_null_block he0R hd] at e; simp at e)
          (fun d hd e => by rw [vectorData_unique hd hdr23] at e; exact h2 e)⟩))
    obtain ⟨his24, hwf24, hn24, hf24⟩ := h
    refine ⟨his24, ?_⟩
    generalize m'.deallocate M7.next = S24 at hwf24 hn24 hf24 ⊢
    -- `free A_div`, `free A_split`.
    have hS7 : ∀ b, M5.next ≤ b → b < M5.next + 2 → S24.val b = M7.val b := fun b hb0 hb => by
      rw [hf24 b (by cxx_omega) (fun e => by have := hdrb _ e; cxx_omega),
        hT23 b (by cxx_omega) (by cxx_omega) (fun e => by have := hdAb _ e; cxx_omega),
        hR12M8 b (by cxx_omega) (by cxx_omega) (by cxx_omega) (fun e => by have := hdQb _ e; cxx_omega)
          (fun e => by have := hdqb _ e; cxx_omega), hf8 b (by cxx_omega) (by cxx_omega), Mem.val_allocate_ne (by cxx_omega)]
    refine ⟨by rw [hS7 _ (by cxx_omega) (by cxx_omega)]; exact Mem.val_isSome_of_read hAd.1, ?_⟩
    refine ⟨by rw [Mem.val_deallocate_ne (by cxx_omega), hS7 _ (by cxx_omega) (by cxx_omega),
        hf7 _ (by cxx_omega) (by cxx_omega)]; simp [Mem.val_allocate],
      ?_⟩
    have hwfF : ((S24.deallocate (M5.next + 1)).deallocate M5.next).wf :=
      Mem.wf_deallocate (Mem.wf_deallocate hwf24 (by cxx_omega)) (by simp; cxx_omega)
    have hRF : ∀ b, b ≠ M5.next → b ≠ M5.next + 1 → ((S24.deallocate (M5.next + 1)).deallocate M5.next).val b =
        S24.val b := fun b h1 h2 => by rw [Mem.val_deallocate_ne h1, Mem.val_deallocate_ne h2]
    generalize hmF : (S24.deallocate (M5.next + 1)).deallocate M5.next = F at hwfF hRF ⊢
    have hnF : F.next = m22.next := by rw [← hmF]; simp [hn24, hn23']
    have hF : ∀ b, b ≠ M5.next → b ≠ M5.next + 1 → b ≠ M7.next → dr.block ≠ some b → b ≠ R12.next →
        F.val b = m22.val b := fun b h1 h2 h3 h4 h5 => by rw [hRF b h1 h2, hf24 b h3 h4, hR23 b h5]
    -- The invariant for `m - n`: `A` holds `zR` (storage `dR'`), `Q` holds `zs2`.
    have hdA22 := hd22 dR' hdR21
    have hFA : ∀ b, b = m.next ∨ m13.next ≤ b → F.val b = m22.val b := fun b hb =>
      hF b (by cxx_omega) (by cxx_omega) (by cxx_omega) (fun e => by have := hdrb _ e; cxx_omega) (by cxx_omega)
    have hvF : vectorAt 64 F (.loc m.next []) (zR.map Storable.toVal) :=
      vectorAt_congr hv22 hdA22 (fun b hb => by simp [Ptr.block] at hb; subst hb; exact hFA _ (Or.inl rfl))
        (fun b hb => hFA b (Or.inr (hdR'b b hb).1))
    have hdAF : vectorData F (.loc m.next []) dR' := vectorData_frame hdA22 (fun b hb => by
      simp [Ptr.block] at hb; subst hb; exact hFA _ (Or.inl rfl))
    -- `Q`: its storage `dQ2` is `dQ` or new after `M8.next`.
    obtain ⟨dQ2, hdQ2v⟩ := vectorAt_data hQ11.1
    have hdQ2b : ∀ b, dQ2.block = some b → b < M11.next ∧ m.next < b ∧ b ≠ M1.next ∧
        (b < M.next ∨ (M8.next ≤ b ∧ b ≠ M9.next)) :=
      fun b hb => by
        have hlt := vectorData_blk_lt hQ11.1 hdQ2v hwf11 b hb
        by_cases h10 : b < M10.next
        · have h' := hd11 dQ2 b hdQ2v hb h10
          rw [vectorData_unique h' hdQ1_10] at hb
          have := hdQ1b b hb; cxx_omega
        · cxx_omega
    have hdQ2e : ∀ b, dQ2.block = some b → b < M.next → dQ.block = some b := fun b hb hlt => by
      have h' := hd11 dQ2 b hdQ2v hb (by cxx_omega)
      rw [vectorData_unique h' hdQ1_10] at hb
      exact hdQ1e b hb (by cxx_omega)
    have hQF : ∀ b, b = M1.next ∨ dQ2.block = some b → F.val b = M11.val b := fun b hb => by
      have hbz : b < M11.next ∧ b ≠ m.next ∧ (b < M.next ∨ (M8.next ≤ b ∧ b ≠ M9.next)) := by
        rcases hb with h | h
        · subst h; exact ⟨by cxx_omega, by cxx_omega, Or.inl (by cxx_omega)⟩
        · have := hdQ2b b h; exact ⟨this.1, by cxx_omega, this.2.2.2⟩
      obtain ⟨hbl, hbm, hbo⟩ := hbz
      have hbA : dA.block ≠ some b := fun e => by
        have := hdAb _ e
        rcases hb with h | h
        · cxx_omega
        · rcases hbo with h' | h'
          · exact hdAQ b e (hdQ2e b h h')
          · cxx_omega
      have hbq : dq.block ≠ some b := fun e => by have := hdqb _ e; cxx_omega
      have hbr : dr.block ≠ some b := fun e => by have := hdrb _ e; cxx_omega
      rw [hF b (by cxx_omega) (by cxx_omega) (by cxx_omega) hbr (by cxx_omega),
        hf22 b (by cxx_omega) (by cxx_omega) (fun d0 hd0 e => by rw [vectorData_unique hd0 hdA21] at e; exact hbA e),
        hT21 b (by cxx_omega) (by cxx_omega) (fun e => by have := hdR'b _ e; cxx_omega), hT18 b (by cxx_omega), hR12 b (by cxx_omega) hbq]
    have hQF' : bigIntAt F M1.next [] zs2 0 := bigIntAt_congr hQ11 (hQF _ (Or.inl rfl))
      (fun d hd b hb => by rw [vectorData_unique hd hdQ2v] at hb; exact hQF b (Or.inr hb))
    have hdQF : vectorData F (.loc M1.next ([] ++ [0])) dQ2 := vectorData_frame hdQ2v (fun b hb => by
      simp [Ptr.block] at hb; subst hb; exact hQF _ (Or.inl rfl))
    -- Values.
    have hvR : value zR = 2 ^ (W * s) * value rs + value (As.take (min s As.length)) := by rw [hzRv, value_rep_app0]
    have hzRlen : zR.length ≤ s + ys.length := length_le_of_value_lt_pow zR hzRn _ (by
      rw [hvR, Nat.mul_add, Nat.pow_add]
      exact unb_bound _ _ _ _ _ hrlt8 (value_take_min_lt As s) (Nat.le_of_lt (value_lt ys)))
    have hvz2 : value zs2 = value zs * 2 ^ (W * ys.length) + value qs := by rw [hv11', hv9', hq1val]
    have hmm' : mm = s + ys.length := by cxx_omega
    have hstep := unb_step (value xs) (value zs) (value ys) (value As) (value (As.take (min s As.length)))
      (value (As.drop (min s As.length))) (value qs) (value rs) (2 ^ (W * s)) (2 ^ (W * ys.length))
      (by rw [← Nat.pow_add, ← Nat.mul_add, ← hmm']; exact hval) (value_split_min As s) hval8
    have hlowF : ∀ b, b < m.next → F.val b = m.val b := fun b hb => by
      rw [hF b (by cxx_omega) (by cxx_omega) (by cxx_omega) (fun e => by have := hdrb _ e; cxx_omega) (by cxx_omega),
        hf22 b (by cxx_omega) (by cxx_omega) (fun d0 hd0 e => by
          rw [vectorData_unique hd0 hdA21] at e; have := hdAb _ e; cxx_omega),
        hT21 b (by cxx_omega) (by cxx_omega) (fun e => by have := hdR'b _ e; cxx_omega), hT18 b (by cxx_omega),
        hR12M b (by cxx_omega) (by cxx_omega) (fun e => by have := hdQb _ e; cxx_omega), hdM b hb]
    refine ⟨⟨s, zR, zs2, by rw [hKi, hmv, hyi, hs]; cxx_omega, hvF, fun d hd b hb => ?_, hQF', hw11.1,
      fun d hd b hb => ?_, fun d0 d1 h0 h1 b e0 e1 => ?_, hzRlen, by rw [hvz2, hvR]; exact hstep,
      by cxx_omega, hwfF, by cxx_omega, hlowF⟩, ?_⟩
    · rw [vectorData_unique hd hdAF] at hb; have := hdR'b b hb; cxx_omega
    · rw [vectorData_unique hd hdQF] at hb; have := hdQ2b b hb; cxx_omega
    · rw [vectorData_unique h0 hdAF] at e0; rw [vectorData_unique h1 hdQF] at e1
      have := hdR'b b e0; have := hdQ2b b e1; cxx_omega
    · have h1 := toNat_of_toInt_nonneg K (by rw [hKi, hmv, hyi]; cxx_omega)
      have h2 := toNat_of_toInt_nonneg mv (by rw [hmv]; cxx_omega)
      rw [hKi, hmv, hyi] at h1; rw [hmv] at h2; cxx_omega

/-- **`div_unsigned(a, b)`** for any operand lengths: `div_unsigned_unbalanced` when both have more than
`recursive_div_threshold` limbs, `div_unsigned_basecase` otherwise; for a divisor whose top limb has its top bit set.
The pair in `ret` holds `q` (normalized) and `r` with `a = q b + r`, `r < b`. -/
theorem div_unsigned_correct (sa da sb db : Ptr)
    (xs ys : List (BitVec W)) (rb : Nat) (rp : List Nat) (m : Mem) (hwf : m.wf)
    (ha : spanAt 64 m sa da xs) (hb : spanAt 64 m sb db ys) (hxl : xs.length < 2 ^ 54) (hyl : ys.length < 2 ^ 54)
    (hbne : ys ≠ []) (htop : 2 ^ (W - 1) ≤ (ys.getLast hbne).toNat)
    (v0 v1 : Val) (hret : m.read (.loc rb rp) = some (.struct [v0, v1])) :
    wpOk (Cpp.yabil.bigint.arithmetic.div_unsigned sa sb (.loc rb rp)) (fun _ m' => DivPost xs ys rb rp m m') m := by
  have hpos : 0 < ys.length := List.length_pos_iff.mpr hbne
  have hlast : ys.getLast hbne = ys[ys.length - 1] := List.getLast_eq_getElem hbne
  have hbase := div_unsigned_basecase_correct sa da sb db xs ys rb rp m hwf ha hb (by cxx_omega) (by cxx_omega)
    hbne htop v0 v1 hret
  cxx_vcgen [Cpp.yabil.bigint.arithmetic.div_unsigned, span.empty, span.back,
    Cpp.yabil.utils.«GlobalInstance<yabil::bigint::BigIntConfig<true>>».«instance»]
  refine ⟨_, Mem.read_field _ _ _ 1 hb.1, _, Storable.ofVal_toVal _, fun hne => ?_, fun he => ?_⟩
  rotate_left
  · exfalso; apply he
    simp only [beq_eq_false_iff_ne, ne_eq]
    intro h0
    have := congrArg BitVec.toNat h0
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by cxx_omega)] at this
    have : ys.length = 0 := this.trans rfl
    cxx_omega
  rw [wp_span_fields hb]
  refine ⟨fun _ => ?_, fun h => absurd hpos h⟩
  have hoff : ((ys.length : Int) - 1) = ((ys.length - 1 : Nat) : Int) := by cxx_omega
  simp only [hoff]
  refine ⟨_, read_offset_arrayAt (hb.2.2 hpos) _ (by cxx_omega), _, Storable.ofVal_toVal _, ?_⟩
  refine ⟨fun _ => ?_, fun h => by rw [← hlast, countl_zero_top _ htop] at h; simp at h⟩
  rw [wp_span_size ha]
  refine ⟨fun _ => ?_, fun _ => hbase⟩
  rw [wp_span_size hb]
  refine ⟨fun _ => ?_, fun _ => hbase⟩
  exact div_unsigned_unbalanced_correct sa da sb db xs ys rb rp m hwf ha hb hxl hyl hbne htop v0 v1 hret

end DivUnbalancedProofs
