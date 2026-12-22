/-
Proofs about `BigInt::operator+=` and `BigInt::operator-=` (libs/bigint/src/BigIntArithmeticOperators.cpp:170-201), for
64- and 32-bit limbs: resize `this`'s vector, then `inplace_plain_add`, or `inplace_plain_sub` and `normalize()`. The two
operators share their branches (macros `add_assign_add_branch`, `add_assign_sub_branch`).
-/
import Gen.Bigint
import CxxTactic
import InplaceProofs

open Cxx CxxStd
namespace AddAssignProofs
open BigIntBasics InplaceProofs Limbs OperatorPlusProofs

theorem value_replicate_zero (k : Nat) : value (List.replicate k (0#W)) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ]; simp only [value] at ih ⊢; rw [ih]; simp

/-- The value of `x += y` (or `x -= y` with `sy` the flipped sign) in the branch of different signs: `c` tells whether
`|x| < |y|`, which gives the result `y`'s sign; zero is `Plus`. -/
theorem toInt_sub_assign (xs ys zs : List (BitVec W)) (sx sy : BitVec 8) (c : Bool) (hsx : sx = 0 ∨ sx = 1)
    (hsy : sy = 0 ∨ sy = 1) (hsxy : sx ≠ sy) (hz : zs = [] ↔ value zs = 0) (hc : c = true ↔ value xs < value ys)
    (hv : value zs = if c then value ys - value xs else value xs - value ys) :
    toInt zs (if zs = [] then 0 else if c then sy else sx) = toInt xs sx + toInt ys sy := by
  by_cases h0 : zs = []
  · have h1 := hz.1 h0
    simp only [h0, ↓reduceIte]
    rcases hsx with rfl | rfl <;> rcases hsy with rfl | rfl <;> simp at hsxy <;>
      cases c <;> simp at hc hv <;> simp [toInt, value] <;> cxx_omega
  · have h1 := mt hz.2 h0
    simp only [h0, ↓reduceIte]
    rcases hsx with rfl | rfl <;> rcases hsy with rfl | rfl <;> simp at hsxy <;>
      cases c <;> simp at hc hv <;> simp [toInt, hv] <;> cxx_omega

set_option hygiene false in
/-- The branch of `operator+=`/`operator-=` that adds the magnitudes into `this` and keeps its sign: proves all of the
postcondition except the value, left as the last goal (`hval' : value zs = value xs + value ys`). -/
macro "add_assign_add_branch" : tactic => `(tactic| (
    rw [wp_vector_size hvx, wp_vector_size (vectorAt_allocate hvy hwf _)]
    rw [wp_max_lessU (x := BitVec.ofNat 64 xs.length) (y := BitVec.ofNat 64 ys.length)
      (by simp [Mem.read_loc, Mem.val_allocate]) (by simp [Mem.read_loc, Mem.val_allocate])]
    simp only [List.length_map, toNat_ofNat_lt hxl', toNat_ofNat_lt hyl', Mem.allocate_next]
    refine ⟨.bv 64 (BitVec.ofNat 64 (max xs.length ys.length)), ?_, _,
      Storable.ofVal_toVal (BitVec.ofNat 64 (max xs.length ys.length)), ?_⟩
    · split
      · simp [Mem.read_loc, Mem.val_allocate, show max xs.length ys.length = ys.length by cxx_omega]
      · simp [Mem.read_loc, Mem.val_allocate, show max xs.length ys.length = xs.length by cxx_omega]
    have hN : (BitVec.ofNat 64 (max xs.length ys.length) + 1#64).toNat = max xs.length ys.length + 1 := by
      rw [BitVec.toNat_add, toNat_ofNat_lt (by cxx_omega)]
      have : (1#64).toNat = 1 := rfl
      rw [this]
      cxx_omega
    have hwfA := Mem.wf_allocate (Mem.wf_allocate hwf (Storable.toVal (BitVec.ofNat 64 xs.length)))
      (Storable.toVal (BitVec.ofNat 64 ys.length))
    apply (wp_vector_checkResize (vectorAt_allocate (vectorAt_allocate hvx hwf _) (Mem.wf_allocate hwf _) _) _ _ _
      (.inr (max_size_ok (by rw [hN]; cxx_omega))) _ _).2
    refine wp_vector_resize_grow _ _ _ (vectorAt_allocate (vectorAt_allocate hvx hwf _) (Mem.wf_allocate hwf _) _)
      hwfA _ (by rw [hN]; simp; cxx_omega) (by rw [hN]; cxx_omega) _ _ (fun m1 hv1 hkm1 hdp1 hpath1 => ?_)
    have hwf1 := hkm1.wf
    have hn1 := hkm1.next_le
    have hfr1 := hkm1.val₂
    simp only [Mem.allocate_next] at hn1 hfr1
    generalize hA : (m.allocate (Storable.toVal (BitVec.ofNat 64 xs.length))).allocate
      (Storable.toVal (BitVec.ofNat 64 ys.length)) = A at hv1 hfr1 hdp1 hpath1
    have hAm : ∀ b', b' < m.next → A.val b' = m.val b' := fun b' hb' => by
      rw [← hA]; simp [Mem.val_allocate, show b' ≠ m.next by cxx_omega, show b' ≠ m.next + 1 by cxx_omega]
    have hdxA : vectorData A (.loc tb (tp ++ [0])) dx := vectorData_frame hdx (fun b' hb' => by
      simp [Ptr.block] at hb'; subst hb'; exact hAm _ htb)
    obtain ⟨d1, hd1⟩ := vectorAt_data hv1
    have hd1l := vectorData_blk_lt hv1 hd1 hwf1
    -- the storage after the resize: the old one, or a block allocated by the resize
    have hd1c : ∀ b', d1.block = some b' → (d1 = dx ∧ b' < m.next) ∨ m.next + 1 + 1 ≤ b' := fun b' hb' => by
      rcases Nat.lt_or_ge b' (m.next + 1 + 1) with h | h
      · have := hdp1 d1 b' hd1 hb' (by rw [← hA]; simp; cxx_omega)
        have e := vectorData_unique this hdxA
        subst e; exact .inl ⟨rfl, hdxl _ hb'⟩
      · exact .inr h
    have hm1v : ∀ b', b' < m.next + 1 + 1 → b' ≠ tb → (dx.block ≠ some b') → m1.val b' = A.val b' :=
      fun b' hb' h1 h2 => hfr1 b' hb' (by simp [Ptr.block]; exact Ne.symm h1) (fun d hd => by
        rw [vectorData_unique hd hdxA]; exact h2)
    refine ⟨?_, ?_, ?_⟩
    · rw [hm1v _ (by cxx_omega) (by cxx_omega) (fun e => by have := hdxl _ e; cxx_omega), ← hA]; simp [Mem.val_allocate]
    · rw [Mem.val_deallocate, ite_eq_right (by cxx_omega), hm1v _ (by cxx_omega) (by cxx_omega)
        (fun e => by have := hdxl _ e; cxx_omega), ← hA]; simp [Mem.val_allocate]
    have hv1' : vectorAt 64 m1 (.loc tb (tp ++ [0]))
        ((xs ++ List.replicate (max xs.length ys.length + 1 - xs.length) (0#W)).map Storable.toVal) := by
      rw [hN] at hv1
      simp only [List.map_append, List.map_replicate, List.length_map] at hv1 ⊢
      exact hv1
    generalize hm2 : (m1.deallocate (m.next + 1)).deallocate m.next = m2
    have hm2v : ∀ b', b' ≠ m.next → b' ≠ m.next + 1 → m2.val b' = m1.val b' := fun b' h1 h2 => by
      rw [← hm2]; simp [Mem.val_deallocate, h1, h2]
    have hm2n : m2.next = m1.next := by rw [← hm2]; simp
    have hwf2 : m2.wf := hm2 ▸ Mem.wf_deallocate (Mem.wf_deallocate hwf1 (by cxx_omega)) (by simp; cxx_omega)
    have hm2m : ∀ b', b' < m.next → b' ≠ tb → dx.block ≠ some b' → m2.val b' = m.val b' := fun b' hb' h1 h2 => by
      rw [hm2v b' (by cxx_omega) (by cxx_omega), hm1v b' (by cxx_omega) h1 h2, hAm b' hb']
    have hdy2 : vectorData m2 (.loc ob (op ++ [0])) dy := vectorData_frame hdy (fun b hb => by
      simp [Ptr.block] at hb; subst hb; exact hm2m _ hob hot (hdxo dx hdx))
    have hvy2 : vectorAt 64 m2 (.loc ob (op ++ [0])) (ys.map Storable.toVal) := vectorAt_congr hvy hdy
      (fun b hb => by simp [Ptr.block] at hb; subst hb; exact hm2m _ hob hot (hdxo dx hdx))
      (fun b hb => hm2m b (hdyl b hb) (fun e => hdyt dy hdy (e ▸ hb)) (fun e => hdxy dx dy hdx hdy b e hb))
    refine wp_span_ctor_vector m2.next [] _ ys (m2.allocate _) (vectorAt_allocate hvy2 hwf2 _)
      _ (by simp [Mem.read_loc, Mem.val_allocate]; rfl) (fun d' hd' e => ?_) _ _ (fun m3 d3 hs3 hd3 hcm3 => ?_)
    · rw [vectorData_unique hd' (vectorData_allocate hvy2 hwf2 hdy2 _)] at e; have := hdyl _ e; cxx_omega
    have hf3 := hcm3.val_ne
    have hwf3 := hcm3.wf (Mem.wf_allocate hwf2 _)
    have hn3 := hcm3.next_eq
    have e3 : d3 = dy := vectorData_unique hd3 (vectorData_allocate hvy2 hwf2 hdy2 _)
    subst e3
    have hm3 : ∀ b', b' < m1.next → b' ≠ m.next → b' ≠ m.next + 1 → m3.val b' = m1.val b' := fun b' hb' h1 h2 => by
      rw [hf3 b' (by cxx_omega), Mem.val_allocate, ite_eq_right (by cxx_omega), hm2v b' h1 h2]
    have hd1ne : ∀ b', d1.block = some b' → b' ≠ m.next ∧ b' ≠ m.next + 1 := fun b' hb' => by
      rcases hd1c b' hb' with ⟨_, h⟩ | h <;> cxx_omega
    have hlast : (xs ++ List.replicate (max xs.length ys.length + 1 - xs.length) (0#W)).getLast? = some 0 := by
      obtain ⟨j, hj⟩ : ∃ j, max xs.length ys.length + 1 - xs.length = j + 1 :=
        ⟨max xs.length ys.length - xs.length, by cxx_omega⟩
      rw [hj, List.replicate_succ', ← List.append_assoc, List.getLast?_concat]; rfl
    have hvx3 : vectorAt 64 m3 (.loc tb (tp ++ [0]))
        ((xs ++ List.replicate (max xs.length ys.length + 1 - xs.length) (0#W)).map Storable.toVal) :=
      vectorAt_congr hv1' hd1 (fun b hb => by
        simp only [Ptr.block, Option.some.injEq] at hb; subst hb; exact hm3 _ (by cxx_omega) (by cxx_omega) (by cxx_omega))
        (fun b hb => hm3 b (hd1l b hb) (hd1ne b hb).1 (hd1ne b hb).2)
    have hd13 : vectorData m3 (.loc tb (tp ++ [0])) d1 := vectorData_frame hd1 (fun b hb => by
      simp only [Ptr.block, Option.some.injEq] at hb; subst hb; exact hm3 _ (by cxx_omega) (by cxx_omega) (by cxx_omega))
    refine wp_consequence (fun r m4 h => ?_) (fun _ _ h => h.elim)
      (inplace_plain_add_correct tb (tp ++ [0]) _ d3 _ ys m3 hwf3 hvx3 hs3 hlast (by simp; cxx_omega)
        (fun d hd h0 => by
          rw [vectorData_unique hd hd13]
          intro b hb hb2
          rcases hd1c b hb with ⟨rfl, _⟩ | h
          · exact hdxy _ _ hdx hdy b hb hb2
          · have := hdyl b hb2; cxx_omega)
        (fun d hd e => by
          rw [vectorData_unique hd hd13] at e
          rcases hd1c tb e with ⟨rfl, _⟩ | h
          · exact hdxt _ hdx e
          · cxx_omega))
    obtain ⟨-, zs, hz, hzv, hzn, hzl, hwf4, hn4, hfr4, hpath4, hvd4⟩ := h
    have hT3 : m3.next = m1.next + 1 := by rw [hn3]; simp [hm2n]
    have hm4v : ∀ b', b' < m3.next → b' ≠ tb → d1.block ≠ some b' → m4.val b' = m3.val b' := fun b' h1 h2 h3 =>
      hfr4 b' h1 h2 (fun d hd => by rw [vectorData_unique hd hd13]; exact h3)
    have hval' : value zs = value xs + value ys := by
      rw [hzv, value_append, value_replicate_zero]; simp
    refine ⟨by rw [hm4v _ (by cxx_omega) (by cxx_omega) (fun e => by have := hd1l _ e; cxx_omega)]; exact hsome hs3.1, zs, sx,
      ⟨?_, ?_⟩, ⟨hzn, fun h0 => ?_, hwx.2.2⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact vectorAt_congr hz (hvd4 d1 hd13)
        (fun b hb => by
          simp only [Ptr.block, Option.some.injEq] at hb; subst hb
          rw [Mem.val_deallocate, ite_eq_right (by cxx_omega)])
        (fun b hb => by rw [Mem.val_deallocate, ite_eq_right (by have := hd1l _ hb; cxx_omega)])
    · rw [Mem.read_deallocate_other (by cxx_omega), hpath4 _ hdis, Mem.read_of_val_eq (hm3 tb (by cxx_omega) (by cxx_omega) (by cxx_omega)),
        hpath1 tb (tp ++ [0]) rfl _ hdis, Mem.read_of_val_eq (hAm tb htb)]
      exact hsx
    · subst h0
      have : value xs = 0 := by simp [value] at hval'; cxx_omega
      exact hwx.2.1 ((eq_nil_iff_val_eq_zero xs hwx.1).2 this)
    rotate_left
    · exact Mem.wf_deallocate hwf4 (by cxx_omega)
    · simp only [Mem.deallocate_next]; cxx_omega
    · intro b' hb' h1 h2
      have h3 : d1.block ≠ some b' := fun e => by
        rcases hd1c b' e with ⟨rfl, _⟩ | h
        · exact h2 _ hdx e
        · cxx_omega
      rw [Mem.val_deallocate, ite_eq_right (by cxx_omega), hm4v b' (by cxx_omega) h1 h3,
        hm3 b' (by cxx_omega) (by cxx_omega) (by cxx_omega), hm1v b' (by cxx_omega) h1 (fun e => h2 _ hdx e), hAm b' hb']
    · intro d b' hd hb hlt
      have hd4 : vectorData m4 (.loc tb (tp ++ [0])) d := vectorData_frame hd (fun b hb => by
        simp only [Ptr.block, Option.some.injEq] at hb; subst hb
        rw [Mem.val_deallocate, ite_eq_right (by cxx_omega)])
      rw [vectorData_unique hd4 (hvd4 d1 hd13)] at hb ⊢
      rcases hd1c b' hb with ⟨rfl, _⟩ | h
      · exact hdx
      · cxx_omega
    · intro q hq
      rw [Mem.read_deallocate_other (by cxx_omega), hpath4 _ (hq.append_left 0),
        Mem.read_of_val_eq (hm3 tb (by cxx_omega) (by cxx_omega) (by cxx_omega)),
        hpath1 tb (tp ++ [0]) rfl _ (hq.append_left 0), Mem.read_of_val_eq (hAm tb htb)]))

set_option hygiene false in
/-- The branch of `operator+=`/`operator-=` that subtracts the magnitudes in place, with `sb` the sign passed for
`other`: proves all of the postcondition except the value, left as the last goal. -/
macro "add_assign_sub_branch" sb:term : tactic => `(tactic| (
    rw [wp_vector_size hvx, wp_vector_size (vectorAt_allocate hvy hwf _)]
    rw [wp_max_lessU (x := BitVec.ofNat 64 xs.length) (y := BitVec.ofNat 64 ys.length)
      (by simp [Mem.read_loc, Mem.val_allocate]) (by simp [Mem.read_loc, Mem.val_allocate])]
    simp only [List.length_map, toNat_ofNat_lt hxl', toNat_ofNat_lt hyl', Mem.allocate_next]
    refine ⟨.bv 64 (BitVec.ofNat 64 (max xs.length ys.length)), ?_, _,
      Storable.ofVal_toVal (BitVec.ofNat 64 (max xs.length ys.length)), ?_⟩
    · split
      · simp [Mem.read_loc, Mem.val_allocate, show max xs.length ys.length = ys.length by cxx_omega]
      · simp [Mem.read_loc, Mem.val_allocate, show max xs.length ys.length = xs.length by cxx_omega]
    have hN : (BitVec.ofNat 64 (max xs.length ys.length)).toNat = max xs.length ys.length := toNat_ofNat_lt (by cxx_omega)
    have hwfA := Mem.wf_allocate (Mem.wf_allocate hwf (Storable.toVal (BitVec.ofNat 64 xs.length)))
      (Storable.toVal (BitVec.ofNat 64 ys.length))
    apply (wp_vector_checkResize (vectorAt_allocate (vectorAt_allocate hvx hwf _) (Mem.wf_allocate hwf _) _) _ _ _
      (.inr (max_size_ok (by rw [hN]; cxx_omega))) _ _).2
    refine wp_vector_resize_ge _ _ _ (vectorAt_allocate (vectorAt_allocate hvx hwf _) (Mem.wf_allocate hwf _) _)
      hwfA _ (by rw [hN]; simp; cxx_omega) (by rw [hN]; cxx_omega) _ _ (fun m1 hv1 hwf1 hn1 hfr1 hdp1 hpath1 => ?_)
    simp only [Mem.allocate_next] at hn1 hfr1
    generalize hA : (m.allocate (Storable.toVal (BitVec.ofNat 64 xs.length))).allocate
      (Storable.toVal (BitVec.ofNat 64 ys.length)) = A at hv1 hfr1 hdp1 hpath1
    have hAm : ∀ b', b' < m.next → A.val b' = m.val b' := fun b' hb' => by
      rw [← hA]; simp [Mem.val_allocate, show b' ≠ m.next by cxx_omega, show b' ≠ m.next + 1 by cxx_omega]
    have hdxA : vectorData A (.loc tb (tp ++ [0])) dx := vectorData_frame hdx (fun b' hb' => by
      simp [Ptr.block] at hb'; subst hb'; exact hAm _ htb)
    obtain ⟨d1, hd1⟩ := vectorAt_data hv1
    have hd1l := vectorData_blk_lt hv1 hd1 hwf1
    have hd1c : ∀ b', d1.block = some b' → (d1 = dx ∧ b' < m.next) ∨ m.next + 1 + 1 ≤ b' := fun b' hb' => by
      rcases Nat.lt_or_ge b' (m.next + 1 + 1) with h | h
      · have := hdp1 d1 b' hd1 hb' (by rw [← hA]; simp; cxx_omega)
        have e := vectorData_unique this hdxA
        subst e; exact .inl ⟨rfl, hdxl _ hb'⟩
      · exact .inr h
    have hm1v : ∀ b', b' < m.next + 1 + 1 → b' ≠ tb → (dx.block ≠ some b') → m1.val b' = A.val b' :=
      fun b' hb' h1 h2 => hfr1 b' hb' (by simp [Ptr.block]; exact Ne.symm h1) (fun d hd => by
        rw [vectorData_unique hd hdxA]; exact h2)
    refine ⟨?_, ?_, ?_⟩
    · rw [hm1v _ (by cxx_omega) (by cxx_omega) (fun e => by have := hdxl _ e; cxx_omega), ← hA]; simp [Mem.val_allocate]
    · rw [Mem.val_deallocate, ite_eq_right (by cxx_omega), hm1v _ (by cxx_omega) (by cxx_omega)
        (fun e => by have := hdxl _ e; cxx_omega), ← hA]; simp [Mem.val_allocate]
    have hv1' : vectorAt 64 m1 (.loc tb (tp ++ [0]))
        ((xs ++ List.replicate (max xs.length ys.length - xs.length) (0#W)).map Storable.toVal) := by
      rw [hN] at hv1
      simp only [List.map_append, List.map_replicate, List.length_map] at hv1 ⊢
      exact hv1
    generalize hm2 : (m1.deallocate (m.next + 1)).deallocate m.next = m2
    have hm2v : ∀ b', b' ≠ m.next → b' ≠ m.next + 1 → m2.val b' = m1.val b' := fun b' h1 h2 => by
      rw [← hm2]; simp [Mem.val_deallocate, h1, h2]
    have hm2n : m2.next = m1.next := by rw [← hm2]; simp
    have hwf2 : m2.wf := hm2 ▸ Mem.wf_deallocate (Mem.wf_deallocate hwf1 (by cxx_omega)) (by simp; cxx_omega)
    have hm2m : ∀ b', b' < m.next → b' ≠ tb → dx.block ≠ some b' → m2.val b' = m.val b' := fun b' hb' h1 h2 => by
      rw [hm2v b' (by cxx_omega) (by cxx_omega), hm1v b' (by cxx_omega) h1 h2, hAm b' hb']
    cxx_unfold_classes
    simp only [List.nil_append]
    obtain ⟨W1, hW1⟩ := Mem.write_exists (m2.allocate (.struct [.indeterminate, .indeterminate])) m2.next [0]
      (Storable.toVal Cpp.std.ignore) .indeterminate (by rw [Mem.read_loc, Mem.val_allocate, ite_eq_left rfl]; rfl)
    have hW1r : W1.read (.loc m2.next [1]) = some .indeterminate := by
      rw [Mem.read_write_other _ _ _ _ _ _ _ hW1 (.inr (PathDisjoint.of_ne_head [] [] (by decide))),
        Mem.read_loc, Mem.val_allocate, ite_eq_left rfl]; rfl
    obtain ⟨W2, hW2⟩ := Mem.write_exists W1 m2.next [1] (Storable.toVal (Ptr.loc tb (tp ++ [1]))) _ hW1r
    refine ⟨W1, hW1, W2, hW2, ?_⟩
    have hW2n : W2.next = m2.next + 1 := by
      rw [Mem.write_next _ _ _ _ hW2, Mem.write_next _ _ _ _ hW1]; simp
    have hW2v : ∀ b', b' ≠ m2.next → W2.val b' = m2.val b' := fun b' h => by
      rw [Mem.val_write_other _ _ _ _ _ _ hW2 (Ne.symm h), Mem.val_write_other _ _ _ _ _ _ hW1 (Ne.symm h),
        Mem.val_allocate, ite_eq_right h]
    have hW2wf : W2.wf := Mem.wf_write (Mem.wf_write (Mem.wf_allocate hwf2 _) hW1) hW2
    have hT0 : W2.read (.loc m2.next [0]) = some (Storable.toVal Cpp.std.ignore) := by
      rw [Mem.read_write_other _ _ _ _ _ _ _ hW2 (.inr (PathDisjoint.of_ne_head [] [] (by decide)))]
      exact Mem.read_write_same _ _ _ _ _ hW1
    have hT1 : W2.read (.loc m2.next [1]) = some (Storable.toVal (Ptr.loc tb (tp ++ [1]))) :=
      Mem.read_write_same _ _ _ _ _ hW2
    have hW2m : ∀ b', b' < m.next → b' ≠ tb → dx.block ≠ some b' → W2.val b' = m.val b' := fun b' hb' h1 h2 => by
      rw [hW2v b' (by cxx_omega), hm2m b' hb' h1 h2]
    have hdyW : vectorData W2 (.loc ob (op ++ [0])) dy := vectorData_frame hdy (fun b hb => by
      simp only [Ptr.block, Option.some.injEq] at hb; subst hb; exact hW2m _ hob hot (hdxo dx hdx))
    have hvyW : vectorAt 64 W2 (.loc ob (op ++ [0])) (ys.map Storable.toVal) := vectorAt_congr hvy hdy
      (fun b hb => by
        simp only [Ptr.block, Option.some.injEq] at hb; subst hb; exact hW2m _ hob hot (hdxo dx hdx))
      (fun b hb => hW2m b (hdyl b hb) (fun e => hdyt dy hdy (e ▸ hb)) (fun e => hdxy dx dy hdx hdy b e hb))
    have hvyW2 := vectorAt_allocate hvyW hW2wf
    refine wp_span_ctor_vector (W2.next + 1) [] _ ys _
      (vectorAt_allocate (hvyW2 _) (Mem.wf_allocate hW2wf _) _) _ (by simp [Mem.read_loc, Mem.val_allocate]; rfl)
      (fun d' hd' e => ?_) _ _ (fun m5 d5 hs5 hd5 hcm5 => ?_)
    · rw [vectorData_unique hd' (vectorData_allocate (hvyW2 _) (Mem.wf_allocate hW2wf _)
        (vectorData_allocate hvyW hW2wf hdyW _) _)] at e
      have := hdyl _ e; cxx_omega
    have hf5 := hcm5.val_ne
    have hwf5 := hcm5.wf (Mem.wf_allocate (Mem.wf_allocate hW2wf _) _)
    have hn5 := hcm5.next_eq
    have e5 : d5 = dy := vectorData_unique hd5 (vectorData_allocate (hvyW2 _) (Mem.wf_allocate hW2wf _)
        (vectorData_allocate hvyW hW2wf hdyW _) _)
    subst e5
    simp only [Mem.allocate_next] at hn5 hf5
    have hm5 : ∀ b', b' < W2.next → m5.val b' = W2.val b' := fun b' hb' => by
      rw [hf5 b' (by cxx_omega)]; simp only [Mem.val_allocate, Mem.allocate_next]
      rw [ite_eq_right (by cxx_omega), ite_eq_right (by cxx_omega)]
    obtain ⟨v0, hr0⟩ : ∃ v0, m5.read (.loc W2.next ([] ++ [0])) = some v0 :=
      ⟨_, by
        rw [List.nil_append, Mem.read_loc, hf5 _ (by cxx_omega)]; simp only [Mem.val_allocate, Mem.allocate_next]
        rw [ite_eq_right (by cxx_omega), ite_eq_left_of_eq_true _ _ rfl]; rfl⟩
    obtain ⟨v1, hr1⟩ : ∃ v1, m5.read (.loc W2.next ([] ++ [1])) = some v1 :=
      ⟨_, by
        rw [List.nil_append, Mem.read_loc, hf5 _ (by cxx_omega)]; simp only [Mem.val_allocate, Mem.allocate_next]
        rw [ite_eq_right (by cxx_omega), ite_eq_left_of_eq_true _ _ rfl]; rfl⟩
    have hm51 : ∀ b', b' < m1.next → b' ≠ m.next → b' ≠ m.next + 1 → m5.val b' = m1.val b' := fun b' h0 h1 h2 => by
      rw [hm5 b' (by cxx_omega), hW2v b' (by cxx_omega), hm2v b' h1 h2]
    have hsx5 : m5.read (.loc tb (tp ++ [1])) = some (.bv 8 sx) := by
      rw [Mem.read_of_val_eq (hm51 tb (by cxx_omega) (by cxx_omega) (by cxx_omega)), hpath1 tb (tp ++ [0]) rfl _ hdis,
        Mem.read_of_val_eq (hAm tb htb)]
      exact hsx
    have hsy5 : m5.read (.loc ob (op ++ [1])) = some (.bv 8 sy) := by
      rw [Mem.read_of_val_eq (hm5 ob (by cxx_omega)), Mem.read_of_val_eq (hW2m ob hob hot (hdxo dx hdx))]
      exact hsy
    have hd1ne : ∀ b', d1.block = some b' → b' ≠ m.next ∧ b' ≠ m.next + 1 := fun b' hb' => by
      rcases hd1c b' hb' with ⟨_, h⟩ | h <;> cxx_omega
    have hvx5 : vectorAt 64 m5 (.loc tb (tp ++ [0]))
        ((xs ++ List.replicate (max xs.length ys.length - xs.length) (0#W)).map Storable.toVal) :=
      vectorAt_congr hv1' hd1 (fun b hb => by
        simp only [Ptr.block, Option.some.injEq] at hb; subst hb; exact hm51 _ (by cxx_omega) (by cxx_omega) (by cxx_omega))
        (fun b hb => hm51 b (hd1l b hb) (hd1ne b hb).1 (hd1ne b hb).2)
    have hd15 : vectorData m5 (.loc tb (tp ++ [0])) d1 := vectorData_frame hd1 (fun b hb => by
      simp only [Ptr.block, Option.some.injEq] at hb; subst hb; exact hm51 _ (by cxx_omega) (by cxx_omega) (by cxx_omega))
    refine ⟨_, hsx5, _, Storable.ofVal_toVal sx, _, hsy5, _, Storable.ofVal_toVal sy, ?_⟩
    refine wp_consequence (fun _ m6 h => ?_) (fun _ _ h => h.elim)
      (inplace_plain_sub_correct tb (tp ++ [0]) _ d5 _ ys sx $sb W2.next [] v0 v1 m5 hwf5 hvx5 hs5 (by simp; cxx_omega)
        (fun h => by
          have : max xs.length ys.length - xs.length = 0 := by simp at h; cxx_omega
          rw [this, List.replicate_zero, List.append_nil]; exact hwx.1)
        (.inl fun d hd h0 => by
          rw [vectorData_unique hd hd15]
          intro b hb hb2
          rcases hd1c b hb with ⟨rfl, _⟩ | h
          · exact hdxy _ _ hdx hdy b hb hb2
          · have := hdyl b hb2; cxx_omega)
        (fun d hd e => by
          rw [vectorData_unique hd hd15] at e
          rcases hd1c tb e with ⟨rfl, _⟩ | h
          · exact hdxt _ hdx e
          · cxx_omega)
        hr0 hr1 (by cxx_omega)
        (fun d hd e => by rw [vectorData_unique hd hd15] at e; have := hd1l _ e; cxx_omega))
    obtain ⟨zs, hz, hzv, hzn, hzl, hs6, hwf6, hn6, hfr6, hpath6, hvd6⟩ := h
    simp only [List.nil_append] at hs6
    have hm65 : ∀ b', b' < m5.next → b' ≠ tb → b' ≠ W2.next → d1.block ≠ some b' → m6.val b' = m5.val b' :=
      fun b' h0 h1 h2 h3 => hfr6 b' h0 h1 h2 (fun d hd => by rw [vectorData_unique hd hd15]; exact h3)
    have hT5 : m6.val m2.next = W2.val m2.next := by
      rw [hm65 _ (by cxx_omega) (by cxx_omega) (by cxx_omega) (fun e => by have := hd1l _ e; cxx_omega), hm5 _ (by cxx_omega)]
    obtain ⟨M7, hM7⟩ := Mem.write_exists m6 tb (tp ++ [1])
      (Storable.toVal (if absLowerB (xs ++ List.replicate (max xs.length ys.length - xs.length) (0#W)) ys
        then $sb else sx)) _ (by rw [hpath6 _ hdis]; exact hsx5)
    refine ⟨_, by rw [Mem.read_of_val_eq hT5]; exact hT0, _, Storable.ofVal_toVal _,
      _, by rw [Mem.read_of_val_eq hT5]; exact hT1, _, Storable.ofVal_toVal _, _, hs6, _, Storable.ofVal_toVal _,
      M7, hM7, ?_⟩
    have hM7v : ∀ b', b' ≠ tb → M7.val b' = m6.val b' := fun b' h => Mem.val_write_other _ _ _ _ _ _ hM7 (Ne.symm h)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hM7v _ (by cxx_omega)]; exact hsome hs6
    · rw [Mem.val_deallocate, ite_eq_right (by cxx_omega), hM7v _ (by cxx_omega),
        hm65 _ (by cxx_omega) (by cxx_omega) (by cxx_omega) (fun e => by have := hd1l _ e; cxx_omega)]
      exact hsome hs5.1
    · rw [Mem.val_deallocate, ite_eq_right (by cxx_omega), Mem.val_deallocate, ite_eq_right (by cxx_omega),
        hM7v _ (by cxx_omega), hT5]
      exact hsome hT0
    generalize hc : absLowerB (xs ++ List.replicate (max xs.length ys.length - xs.length) (0#W)) ys = c at hM7 hzv
    have hd17 := vectorData_write_disjoint (hvd6 d1 hd15) hM7 hdis
    have hv7 := vectorAt_write_disjoint hz hM7 hdis
    have hM7n : M7.next = m6.next := Mem.write_next _ _ _ _ hM7
    have hdl7 := vectorData_blk_lt hv7 hd17 (Mem.wf_write hwf6 hM7)
    generalize hM8 : ((M7.deallocate W2.next).deallocate (W2.next + 1)).deallocate m2.next = M8
    have hM8v : ∀ b', b' ≠ W2.next → b' ≠ W2.next + 1 → b' ≠ m2.next → M8.val b' = M7.val b' := fun b' h1 h2 h3 => by
      rw [← hM8]; simp [Mem.val_deallocate, h1, h2, h3]
    have hd1n : ∀ b', d1.block = some b' → b' < m1.next := hd1l
    have hv8 : vectorAt 64 M8 (.loc tb (tp ++ [0])) (zs.map Storable.toVal) := vectorAt_congr hv7 hd17
      (fun b hb => by simp only [Ptr.block, Option.some.injEq] at hb; subst hb; exact hM8v _ (by cxx_omega) (by cxx_omega) (by cxx_omega))
      (fun b hb => by have := hd1n b hb; exact hM8v _ (by cxx_omega) (by cxx_omega) (by cxx_omega))
    have hd18 : vectorData M8 (.loc tb (tp ++ [0])) d1 := vectorData_frame hd17
      (fun b hb => by simp only [Ptr.block, Option.some.injEq] at hb; subst hb; exact hM8v _ (by cxx_omega) (by cxx_omega) (by cxx_omega))
    have hs8 : M8.read (.loc tb (tp ++ [1])) = some (.bv 8 (if c then $sb else sx)) := by
      rw [Mem.read_of_val_eq (hM8v _ (by cxx_omega) (by cxx_omega) (by cxx_omega)), Mem.read_write_same _ _ _ _ _ hM7, toVal_bv]
    have hwf8 : M8.wf := hM8 ▸ Mem.wf_deallocate (Mem.wf_deallocate (Mem.wf_deallocate (Mem.wf_write hwf6 hM7)
      (by cxx_omega)) (by simp only [Mem.deallocate_next]; cxx_omega)) (by simp only [Mem.deallocate_next]; cxx_omega)
    have hM8n : M8.next = M7.next := by rw [← hM8]; simp
    refine wp_consequence (fun _ m9 h => ?_) (fun _ _ h => h.elim) (normalize_paths tb tp zs _ M8 hwf8 hv8 hs8)
    obtain ⟨zs', hv9, hs9, hval9, hn9, hl9, hk9, hvd9, hp9⟩ := h
    have hwf9 := hk9.wf
    have hnx9 := hk9.next_le
    have hfr9 := objectBlocks_val hk9
    have hxs' : value (xs ++ List.replicate (max xs.length ys.length - xs.length) (0#W)) = value xs := by
      rw [value_append, value_replicate_zero]; simp
    have hnorm' : ys.length < (xs ++ List.replicate (max xs.length ys.length - xs.length) (0#W)).length →
        Normalized (xs ++ List.replicate (max xs.length ys.length - xs.length) (0#W)) := fun h => by
      have : max xs.length ys.length - xs.length = 0 := by simp at h; cxx_omega
      rw [this, List.replicate_zero, List.append_nil]; exact hwx.1
    have hiff := absLowerB_iff_of_le _ ys (by simp; cxx_omega) hnorm'
    rw [hc, hxs'] at hiff
    rw [hxs'] at hzv
    refine ⟨zs', _, ⟨hv9, hs9⟩, ⟨hn9, fun h => by simp [h], ?_⟩, ?_, hwf9, by cxx_omega, ?_, ?_, ?_⟩
    · split
      · exact .inl rfl
      · split
        · first | exact hwy.2.2 | (split <;> simp)
        · exact hwx.2.2
    rotate_left
    · intro b' hb' h1 h2
      have h3 : d1.block ≠ some b' := fun e => by
        rcases hd1c b' e with ⟨rfl, _⟩ | h
        · exact h2 _ hdx e
        · cxx_omega
      rw [hfr9 b' (by cxx_omega) h1 (fun d hd => by rw [vectorData_unique hd hd18]; exact h3),
        hM8v _ (by cxx_omega) (by cxx_omega) (by cxx_omega), hM7v _ h1, hm65 b' (by cxx_omega) h1 (by cxx_omega) h3,
        hm51 b' (by cxx_omega) (by cxx_omega) (by cxx_omega), hm1v b' (by cxx_omega) h1 (fun e => h2 _ hdx e), hAm b' hb']
    · intro d b' hd hb hlt
      rw [vectorData_unique hd (hvd9 d1 hd18)] at hb ⊢
      rcases hd1c b' hb with ⟨rfl, _⟩ | h
      · exact hdx
      · cxx_omega
    · intro q hq
      rw [hp9 q hq, Mem.read_of_val_eq (hM8v _ (by cxx_omega) (by cxx_omega) (by cxx_omega)),
        Mem.read_write_other _ _ _ _ _ _ _ hM7 (Or.inr (hq.append_left 1)), hpath6 _ (hq.append_left 0),
        Mem.read_of_val_eq (hm51 tb (by cxx_omega) (by cxx_omega) (by cxx_omega)),
        hpath1 tb (tp ++ [0]) rfl _ (hq.append_left 0), Mem.read_of_val_eq (hAm tb htb)]))

/-- **`BigInt::operator+=(other)`** on `BigInt` objects `x` (`this`) and `y` in canonical form, in different blocks, with
storage apart from each other and from both objects: `x` holds `x + y` in canonical form. Only `x`'s block and its old
storage change below `m.next`, storage of `x` below `m.next` is its old one, and the rest of `x`'s block (the paths
disjoint from `tp`) reads the same. -/
theorem add_assign_correct (tb : Nat) (tp : List Nat) (ob : Nat) (op : List Nat) (xs ys : List (BitVec W))
    (sx sy : BitVec 8) (m : Mem) (hwf : m.wf)
    (hx : bigIntAt m tb tp xs sx) (hy : bigIntAt m ob op ys sy) (hwx : WellFormed xs sx) (hwy : WellFormed ys sy)
    (hxl : xs.length < 2 ^ 59) (hyl : ys.length < 2 ^ 59) (hot : ob ≠ tb)
    (hdxt : ∀ d, vectorData m (.loc tb (tp ++ [0])) d → d.block ≠ some tb)
    (hdxo : ∀ d, vectorData m (.loc tb (tp ++ [0])) d → d.block ≠ some ob)
    (hdyt : ∀ d, vectorData m (.loc ob (op ++ [0])) d → d.block ≠ some tb)
    (hdxy : ∀ dx dy, vectorData m (.loc tb (tp ++ [0])) dx → vectorData m (.loc ob (op ++ [0])) dy → Apart dx dy) :
    wpOk (Cpp.yabil.bigint.BigInt.«operator+=» (.loc tb tp) (.loc ob op)) (fun r m' =>
      r = .loc tb tp ∧ ∃ zs : List (BitVec W), ∃ sz : BitVec 8, bigIntAt m' tb tp zs sz ∧ WellFormed zs sz ∧
        toInt zs sz = toInt xs sx + toInt ys sy ∧ m'.wf ∧ m.next ≤ m'.next ∧
        (∀ b', b' < m.next → b' ≠ tb → (∀ d, vectorData m (.loc tb (tp ++ [0])) d → d.block ≠ some b') →
          m'.val b' = m.val b') ∧
        (∀ d b', vectorData m' (.loc tb (tp ++ [0])) d → d.block = some b' → b' < m.next →
          vectorData m (.loc tb (tp ++ [0])) d) ∧
        (∀ q, PathDisjoint tp q → m'.read (.loc tb q) = m.read (.loc tb q))) m := by
  obtain ⟨hvx, hsx⟩ := hx
  obtain ⟨hvy, hsy⟩ := hy
  have hsome : ∀ {M' : Mem} {b' : Nat} {q : List Nat} {v : Val}, M'.read (.loc b' q) = some v →
      (M'.val b').isSome = true := fun {M'} {b'} {q} {v} h => by
    rw [Mem.read_loc] at h; cases e : M'.val b' <;> simp_all
  cxx_vcgen [Cpp.yabil.bigint.BigInt.«operator+=»]
  simp only [Ptr.field_loc]
  have hdis : PathDisjoint (tp ++ [0]) (tp ++ [1]) := PathDisjoint.append_singleton (by decide)
  obtain ⟨dx, hdx⟩ := vectorAt_data hvx
  obtain ⟨dy, hdy⟩ := vectorAt_data hvy
  have hdxl := vectorData_blk_lt hvx hdx hwf
  have hdyl := vectorData_blk_lt hvy hdy hwf
  have htb : tb < m.next := by obtain ⟨_, _, he, h⟩ := vectorAt_blk_lt hvx hwf; simp at he; cxx_omega
  have hob : ob < m.next := by obtain ⟨_, _, he, h⟩ := vectorAt_blk_lt hvy hwf; simp at he; cxx_omega
  have hxl' := vectorAt_length_lt hvx
  have hyl' := vectorAt_length_lt hvy
  simp only [List.length_map] at hxl' hyl'
  refine ⟨_, hsx, _, Storable.ofVal_toVal sx, _, hsy, _, Storable.ofVal_toVal sy, fun hss => ?_, fun hss => ?_⟩
  · add_assign_add_branch
    have hs : sx = sy := by simpa using hss
    subst hs
    simp only [toInt]; split <;> push_cast [hval'] <;> cxx_omega
  · add_assign_sub_branch sy
    exact toInt_sub_assign xs ys zs' sx sy c hwx.2.2 hwy.2.2 (by simpa using hss) (eq_nil_iff_val_eq_zero zs' hn9)
      hiff (by rw [hval9, hzv])

/-- **`BigInt::operator-=(other)`** on `BigInt` objects `x` (`this`) and `y` in canonical form, in different blocks, with
storage apart from each other and from both objects: `x` holds `x - y` in canonical form; the frame as for `+=`. -/
theorem sub_assign_correct (tb : Nat) (tp : List Nat) (ob : Nat) (op : List Nat) (xs ys : List (BitVec W))
    (sx sy : BitVec 8) (m : Mem) (hwf : m.wf)
    (hx : bigIntAt m tb tp xs sx) (hy : bigIntAt m ob op ys sy) (hwx : WellFormed xs sx) (hwy : WellFormed ys sy)
    (hxl : xs.length < 2 ^ 59) (hyl : ys.length < 2 ^ 59) (hot : ob ≠ tb)
    (hdxt : ∀ d, vectorData m (.loc tb (tp ++ [0])) d → d.block ≠ some tb)
    (hdxo : ∀ d, vectorData m (.loc tb (tp ++ [0])) d → d.block ≠ some ob)
    (hdyt : ∀ d, vectorData m (.loc ob (op ++ [0])) d → d.block ≠ some tb)
    (hdxy : ∀ dx dy, vectorData m (.loc tb (tp ++ [0])) dx → vectorData m (.loc ob (op ++ [0])) dy → Apart dx dy) :
    wpOk (Cpp.yabil.bigint.BigInt.«operator-=» (.loc tb tp) (.loc ob op)) (fun r m' =>
      r = .loc tb tp ∧ ∃ zs : List (BitVec W), ∃ sz : BitVec 8, bigIntAt m' tb tp zs sz ∧ WellFormed zs sz ∧
        toInt zs sz = toInt xs sx - toInt ys sy ∧ m'.wf ∧ m.next ≤ m'.next ∧
        (∀ b', b' < m.next → b' ≠ tb → (∀ d, vectorData m (.loc tb (tp ++ [0])) d → d.block ≠ some b') →
          m'.val b' = m.val b') ∧
        (∀ d b', vectorData m' (.loc tb (tp ++ [0])) d → d.block = some b' → b' < m.next →
          vectorData m (.loc tb (tp ++ [0])) d) ∧
        (∀ q, PathDisjoint tp q → m'.read (.loc tb q) = m.read (.loc tb q))) m := by
  obtain ⟨hvx, hsx⟩ := hx
  obtain ⟨hvy, hsy⟩ := hy
  have hsome : ∀ {M' : Mem} {b' : Nat} {q : List Nat} {v : Val}, M'.read (.loc b' q) = some v →
      (M'.val b').isSome = true := fun {M'} {b'} {q} {v} h => by
    rw [Mem.read_loc] at h; cases e : M'.val b' <;> simp_all
  cxx_vcgen [Cpp.yabil.bigint.BigInt.«operator-=»]
  simp only [Ptr.field_loc]
  have hdis : PathDisjoint (tp ++ [0]) (tp ++ [1]) := PathDisjoint.append_singleton (by decide)
  obtain ⟨dx, hdx⟩ := vectorAt_data hvx
  obtain ⟨dy, hdy⟩ := vectorAt_data hvy
  have hdxl := vectorData_blk_lt hvx hdx hwf
  have hdyl := vectorData_blk_lt hvy hdy hwf
  have htb : tb < m.next := by obtain ⟨_, _, he, h⟩ := vectorAt_blk_lt hvx hwf; simp at he; cxx_omega
  have hob : ob < m.next := by obtain ⟨_, _, he, h⟩ := vectorAt_blk_lt hvy hwf; simp at he; cxx_omega
  have hxl' := vectorAt_length_lt hvx
  have hyl' := vectorAt_length_lt hvy
  simp only [List.length_map] at hxl' hyl'
  refine ⟨_, hsx, _, Storable.ofVal_toVal sx, _, hsy, _, Storable.ofVal_toVal sy, fun hss => ?_, fun hss => ?_⟩
  · add_assign_add_branch
    have hs : sx ≠ sy := by simpa using hss
    rcases hwx.2.2 with rfl | rfl <;> rcases hwy.2.2 with rfl | rfl <;> simp at hs <;>
      simp only [toInt] <;> simp <;> push_cast [hval'] <;> cxx_omega
  · add_assign_sub_branch (if (sy == 0#8) = true then 1#8 else 0#8)
    have hs : sx = sy := by simpa using hss
    subst hs
    have hf : toInt ys (if (sx == 0#8) = true then 1#8 else 0#8) = -toInt ys sx := by
      rcases hwy.2.2 with h | h <;> subst h <;> simp [toInt]
    rw [toInt_sub_assign xs ys zs' sx _ c hwx.2.2 (by split <;> simp) (by rcases hwx.2.2 with h | h <;> subst h <;> simp)
      (eq_nil_iff_val_eq_zero zs' hn9) hiff (by rw [hval9, hzv]), hf]
    cxx_omega

/-! ## `x += x` and `x -= x` -/

/-- **`BigInt::operator+=(other)`** with `other` the object itself (`x += x`, both arguments the same pointer), on `x`
in canonical form with fewer than `2^59` limbs and storage outside its own block: `x` holds `2x` in canonical form.
Only `x`'s block and its old storage change among the existing blocks, new storage of `x`, if any, is fresh, and the
rest of `x`'s block (the paths disjoint from `tp`) reads the same. -/
theorem add_assign_self_correct (tb : Nat) (tp : List Nat) (xs : List (BitVec W)) (sx : BitVec 8) (m : Mem)
    (hwf : m.wf) (hx : bigIntAt m tb tp xs sx) (hwx : WellFormed xs sx) (hxl : xs.length < 2 ^ 59)
    (hdxt : ∀ d, vectorData m (.loc tb (tp ++ [0])) d → d.block ≠ some tb) :
    wpOk (Cpp.yabil.bigint.BigInt.«operator+=» (.loc tb tp) (.loc tb tp)) (fun r m' =>
      r = .loc tb tp ∧ ∃ zs : List (BitVec W), ∃ sz : BitVec 8, bigIntAt m' tb tp zs sz ∧ WellFormed zs sz ∧
        toInt zs sz = 2 * toInt xs sx ∧ m'.wf ∧ m.next ≤ m'.next ∧
        (∀ b', b' < m.next → b' ≠ tb → (∀ d, vectorData m (.loc tb (tp ++ [0])) d → d.block ≠ some b') →
          m'.val b' = m.val b') ∧
        (∀ d b', vectorData m' (.loc tb (tp ++ [0])) d → d.block = some b' → b' < m.next →
          vectorData m (.loc tb (tp ++ [0])) d) ∧
        (∀ q, PathDisjoint tp q → m'.read (.loc tb q) = m.read (.loc tb q))) m := by
  obtain ⟨hvx, hsx⟩ := hx
  have hsome : ∀ {M' : Mem} {b' : Nat} {q : List Nat} {v : Val}, M'.read (.loc b' q) = some v →
      (M'.val b').isSome = true := fun {M'} {b'} {q} {v} h => by
    rw [Mem.read_loc] at h; cases e : M'.val b' <;> simp_all
  cxx_vcgen [Cpp.yabil.bigint.BigInt.«operator+=»]
  simp only [Ptr.field_loc]
  have hdis : PathDisjoint (tp ++ [0]) (tp ++ [1]) := PathDisjoint.append_singleton (by decide)
  obtain ⟨dx, hdx⟩ := vectorAt_data hvx
  have hdxl := vectorData_blk_lt hvx hdx hwf
  have htb : tb < m.next := by obtain ⟨_, _, he, h⟩ := vectorAt_blk_lt hvx hwf; simp at he; cxx_omega
  have hxl' := vectorAt_length_lt hvx
  simp only [List.length_map] at hxl'
  refine ⟨_, hsx, _, Storable.ofVal_toVal sx, _, hsx, _, Storable.ofVal_toVal sx, fun _ => ?_, fun hss => by simp at hss⟩
  rw [wp_vector_size hvx, wp_vector_size (vectorAt_allocate hvx hwf _)]
  rw [wp_max_lessU (x := BitVec.ofNat 64 xs.length) (y := BitVec.ofNat 64 xs.length)
    (by simp [Mem.read_loc, Mem.val_allocate]) (by simp [Mem.read_loc, Mem.val_allocate])]
  simp only [List.length_map, toNat_ofNat_lt hxl', Mem.allocate_next]
  refine ⟨.bv 64 (BitVec.ofNat 64 (max xs.length xs.length)), ?_, _,
    Storable.ofVal_toVal (BitVec.ofNat 64 (max xs.length xs.length)), ?_⟩
  · split
    · simp [Mem.read_loc, Mem.val_allocate]
    · simp [Mem.read_loc, Mem.val_allocate]
  have hN : (BitVec.ofNat 64 (max xs.length xs.length) + 1#64).toNat = max xs.length xs.length + 1 := by
    rw [BitVec.toNat_add, toNat_ofNat_lt (by cxx_omega)]
    have : (1#64).toNat = 1 := rfl
    rw [this]
    cxx_omega
  have hwfA := Mem.wf_allocate (Mem.wf_allocate hwf (Storable.toVal (BitVec.ofNat 64 xs.length)))
    (Storable.toVal (BitVec.ofNat 64 xs.length))
  apply (wp_vector_checkResize (vectorAt_allocate (vectorAt_allocate hvx hwf _) (Mem.wf_allocate hwf _) _) _ _ _
    (.inr (max_size_ok (by rw [hN]; cxx_omega))) _ _).2
  refine wp_vector_resize_grow _ _ _ (vectorAt_allocate (vectorAt_allocate hvx hwf _) (Mem.wf_allocate hwf _) _)
    hwfA _ (by rw [hN]; simp <;> cxx_omega) (by rw [hN]; cxx_omega) _ _ (fun m1 hv1 hkm1 hdp1 hpath1 => ?_)
  have hwf1 := hkm1.wf
  have hn1 := hkm1.next_le
  have hfr1 := hkm1.val₂
  simp only [Mem.allocate_next] at hn1 hfr1
  generalize hA : (m.allocate (Storable.toVal (BitVec.ofNat 64 xs.length))).allocate
    (Storable.toVal (BitVec.ofNat 64 xs.length)) = A at hv1 hfr1 hdp1 hpath1
  have hAm : ∀ b', b' < m.next → A.val b' = m.val b' := fun b' hb' => by
    rw [← hA]; simp [Mem.val_allocate, show b' ≠ m.next by cxx_omega, show b' ≠ m.next + 1 by cxx_omega]
  have hdxA : vectorData A (.loc tb (tp ++ [0])) dx := vectorData_frame hdx (fun b' hb' => by
    simp [Ptr.block] at hb'; subst hb'; exact hAm _ htb)
  obtain ⟨d1, hd1⟩ := vectorAt_data hv1
  have hd1l := vectorData_blk_lt hv1 hd1 hwf1
  -- the storage after the resize: the old one, or a block allocated by the resize
  have hd1c : ∀ b', d1.block = some b' → (d1 = dx ∧ b' < m.next) ∨ m.next + 1 + 1 ≤ b' := fun b' hb' => by
    rcases Nat.lt_or_ge b' (m.next + 1 + 1) with h | h
    · have := hdp1 d1 b' hd1 hb' (by rw [← hA]; simp; cxx_omega)
      have e := vectorData_unique this hdxA
      subst e; exact .inl ⟨rfl, hdxl _ hb'⟩
    · exact .inr h
  have hm1v : ∀ b', b' < m.next + 1 + 1 → b' ≠ tb → (dx.block ≠ some b') → m1.val b' = A.val b' :=
    fun b' hb' h1 h2 => hfr1 b' hb' (by simp [Ptr.block]; exact Ne.symm h1) (fun d hd => by
      rw [vectorData_unique hd hdxA]; exact h2)
  refine ⟨?_, ?_, ?_⟩
  · rw [hm1v _ (by cxx_omega) (by cxx_omega) (fun e => by have := hdxl _ e; cxx_omega), ← hA]; simp [Mem.val_allocate]
  · rw [Mem.val_deallocate, ite_eq_right (by cxx_omega), hm1v _ (by cxx_omega) (by cxx_omega)
      (fun e => by have := hdxl _ e; cxx_omega), ← hA]; simp [Mem.val_allocate]
  have hv1' : vectorAt 64 m1 (.loc tb (tp ++ [0]))
      ((xs ++ List.replicate (max xs.length xs.length + 1 - xs.length) (0#W)).map Storable.toVal) := by
    rw [hN] at hv1
    simp only [List.map_append, List.map_replicate, List.length_map] at hv1 ⊢
    exact hv1
  generalize hP : xs ++ List.replicate (max xs.length xs.length + 1 - xs.length) (0#W) = P at hv1'
  generalize hm2 : (m1.deallocate (m.next + 1)).deallocate m.next = m2
  have hm2v : ∀ b', b' ≠ m.next → b' ≠ m.next + 1 → m2.val b' = m1.val b' := fun b' h1 h2 => by
    rw [← hm2]; simp [Mem.val_deallocate, h1, h2]
  have hm2n : m2.next = m1.next := by rw [← hm2]; simp
  have hwf2 : m2.wf := hm2 ▸ Mem.wf_deallocate (Mem.wf_deallocate hwf1 (by cxx_omega)) (by simp; cxx_omega)
  have hd1ne : ∀ b', d1.block = some b' → b' ≠ m.next ∧ b' ≠ m.next + 1 := fun b' hb' => by
    rcases hd1c b' hb' with ⟨_, h⟩ | h <;> cxx_omega
  have hvx2 : vectorAt 64 m2 (.loc tb (tp ++ [0])) (P.map Storable.toVal) :=
    vectorAt_congr hv1' hd1 (fun b hb => by
      simp only [Ptr.block, Option.some.injEq] at hb; subst hb; exact hm2v _ (by cxx_omega) (by cxx_omega))
      (fun b hb => hm2v b (hd1ne b hb).1 (hd1ne b hb).2)
  have hd12 : vectorData m2 (.loc tb (tp ++ [0])) d1 := vectorData_frame hd1 (fun b hb => by
    simp only [Ptr.block, Option.some.injEq] at hb; subst hb; exact hm2v _ (by cxx_omega) (by cxx_omega))
  refine wp_span_ctor_vector m2.next [] _ P (m2.allocate _) (vectorAt_allocate hvx2 hwf2 _)
    _ (by simp [Mem.read_loc, Mem.val_allocate]; rfl) (fun d' hd' e => ?_) _ _ (fun m3 d3 hs3 hd3 hcm3 => ?_)
  · rw [vectorData_unique hd' (vectorData_allocate hvx2 hwf2 hd12 _)] at e; have := hd1l _ e; cxx_omega
  have hf3 := hcm3.val_ne
  have hwf3 := hcm3.wf (Mem.wf_allocate hwf2 _)
  have hn3 := hcm3.next_eq
  have e3 : d3 = d1 := vectorData_unique hd3 (vectorData_allocate hvx2 hwf2 hd12 _)
  have hm3 : ∀ b', b' < m1.next → b' ≠ m.next → b' ≠ m.next + 1 → m3.val b' = m1.val b' := fun b' hb' h1 h2 => by
    rw [hf3 b' (by cxx_omega), Mem.val_allocate, ite_eq_right (by cxx_omega), hm2v b' h1 h2]
  have hlast : P.getLast? = some 0 := by
    rw [← hP]
    obtain ⟨j, hj⟩ : ∃ j, max xs.length xs.length + 1 - xs.length = j + 1 :=
      ⟨max xs.length xs.length - xs.length, by cxx_omega⟩
    rw [hj, List.replicate_succ', ← List.append_assoc, List.getLast?_concat]; rfl
  have hvx3 : vectorAt 64 m3 (.loc tb (tp ++ [0])) (P.map Storable.toVal) :=
    vectorAt_congr hv1' hd1 (fun b hb => by
      simp only [Ptr.block, Option.some.injEq] at hb; subst hb; exact hm3 _ (by cxx_omega) (by cxx_omega) (by cxx_omega))
      (fun b hb => hm3 b (hd1l b hb) (hd1ne b hb).1 (hd1ne b hb).2)
  have hd13 : vectorData m3 (.loc tb (tp ++ [0])) d1 := vectorData_frame hd1 (fun b hb => by
    simp only [Ptr.block, Option.some.injEq] at hb; subst hb; exact hm3 _ (by cxx_omega) (by cxx_omega) (by cxx_omega))
  have hd33 : vectorData m3 (.loc tb (tp ++ [0])) d3 := by rw [e3]; exact hd13
  refine wp_consequence (fun r m4 h => ?_) (fun _ _ h => h.elim)
    (inplace_plain_add_or_self_correct tb (tp ++ [0]) _ d3 P P m3 hwf3 hvx3 hs3 hlast (.inr ⟨rfl, hd33⟩)
      (fun d hd e => by
        rw [vectorData_unique hd hd13] at e
        rcases hd1c tb e with ⟨rfl, _⟩ | h
        · exact hdxt _ hdx e
        · cxx_omega))
  obtain ⟨-, zs, hz, hzv, hzn, hzl, hwf4, hn4, hfr4, hpath4, hvd4⟩ := h
  have hT3 : m3.next = m1.next + 1 := by rw [hn3]; simp [hm2n]
  have hm4v : ∀ b', b' < m3.next → b' ≠ tb → d1.block ≠ some b' → m4.val b' = m3.val b' := fun b' h1 h2 h3 =>
    hfr4 b' h1 h2 (fun d hd => by rw [vectorData_unique hd hd13]; exact h3)
  have hval' : value zs = value xs + value xs := by
    rw [hzv, ← hP, value_append, value_replicate_zero]; simp
  refine ⟨by rw [hm4v _ (by cxx_omega) (by cxx_omega) (fun e => by have := hd1l _ e; cxx_omega)]; exact hsome hs3.1, zs, sx,
    ⟨?_, ?_⟩, ⟨hzn, fun h0 => ?_, hwx.2.2⟩, ?_, ?_, ?_, ?_, ?_, fun q hq => ?_⟩
  · exact vectorAt_congr hz (hvd4 d1 hd13)
      (fun b hb => by
        simp only [Ptr.block, Option.some.injEq] at hb; subst hb
        rw [Mem.val_deallocate, ite_eq_right (by cxx_omega)])
      (fun b hb => by rw [Mem.val_deallocate, ite_eq_right (by have := hd1l _ hb; cxx_omega)])
  · rw [Mem.read_deallocate_other (by cxx_omega), hpath4 _ hdis, Mem.read_of_val_eq (hm3 tb (by cxx_omega) (by cxx_omega) (by cxx_omega)),
      hpath1 tb (tp ++ [0]) rfl _ hdis, Mem.read_of_val_eq (hAm tb htb)]
    exact hsx
  · subst h0
    have : value xs = 0 := by simp [value] at hval'; cxx_omega
    exact hwx.2.1 ((eq_nil_iff_val_eq_zero xs hwx.1).2 this)
  · simp only [toInt]; split <;> push_cast [hval'] <;> cxx_omega
  · exact Mem.wf_deallocate hwf4 (by cxx_omega)
  · simp only [Mem.deallocate_next]; cxx_omega
  · intro b' hb' h1 h2
    have h3 : d1.block ≠ some b' := fun e => by
      rcases hd1c b' e with ⟨rfl, _⟩ | h
      · exact h2 _ hdx e
      · cxx_omega
    rw [Mem.val_deallocate, ite_eq_right (by cxx_omega), hm4v b' (by cxx_omega) h1 h3,
      hm3 b' (by cxx_omega) (by cxx_omega) (by cxx_omega), hm1v b' (by cxx_omega) h1 (fun e => h2 _ hdx e), hAm b' hb']
  · intro d b' hd hb hlt
    have hd4 : vectorData m4 (.loc tb (tp ++ [0])) d := vectorData_frame hd (fun b hb => by
      simp only [Ptr.block, Option.some.injEq] at hb; subst hb
      rw [Mem.val_deallocate, ite_eq_right (by cxx_omega)])
    rw [vectorData_unique hd4 (hvd4 d1 hd13)] at hb ⊢
    rcases hd1c b' hb with ⟨rfl, _⟩ | h
    · exact hdx
    · cxx_omega
  · rw [Mem.read_deallocate_other (by cxx_omega), hpath4 _ (hq.append_left 0),
      Mem.read_of_val_eq (hm3 tb (by cxx_omega) (by cxx_omega) (by cxx_omega)), hpath1 tb (tp ++ [0]) rfl _ (hq.append_left 0),
      Mem.read_of_val_eq (hAm tb htb)]

/-- **`BigInt::operator-=(other)`** with `other` the object itself (`x -= x`, both arguments the same pointer), on `x`
in canonical form with fewer than `2^59` limbs and storage outside its own block: `x` holds 0 in canonical form.
Only `x`'s block and its old storage change among the existing blocks, new storage of `x`, if any, is fresh, and the
rest of `x`'s block (the paths disjoint from `tp`) reads the same. -/
theorem sub_assign_self_correct (tb : Nat) (tp : List Nat) (xs : List (BitVec W)) (sx : BitVec 8) (m : Mem)
    (hwf : m.wf) (hx : bigIntAt m tb tp xs sx) (hwx : WellFormed xs sx) (hxl : xs.length < 2 ^ 59)
    (hdxt : ∀ d, vectorData m (.loc tb (tp ++ [0])) d → d.block ≠ some tb) :
    wpOk (Cpp.yabil.bigint.BigInt.«operator-=» (.loc tb tp) (.loc tb tp)) (fun r m' =>
      r = .loc tb tp ∧ ∃ zs : List (BitVec W), ∃ sz : BitVec 8, bigIntAt m' tb tp zs sz ∧ WellFormed zs sz ∧
        toInt zs sz = 0 ∧ m'.wf ∧ m.next ≤ m'.next ∧
        (∀ b', b' < m.next → b' ≠ tb → (∀ d, vectorData m (.loc tb (tp ++ [0])) d → d.block ≠ some b') →
          m'.val b' = m.val b') ∧
        (∀ d b', vectorData m' (.loc tb (tp ++ [0])) d → d.block = some b' → b' < m.next →
          vectorData m (.loc tb (tp ++ [0])) d) ∧
        (∀ q, PathDisjoint tp q → m'.read (.loc tb q) = m.read (.loc tb q))) m := by
  obtain ⟨hvx, hsx⟩ := hx
  have hsome : ∀ {M' : Mem} {b' : Nat} {q : List Nat} {v : Val}, M'.read (.loc b' q) = some v →
      (M'.val b').isSome = true := fun {M'} {b'} {q} {v} h => by
    rw [Mem.read_loc] at h; cases e : M'.val b' <;> simp_all
  cxx_vcgen [Cpp.yabil.bigint.BigInt.«operator-=»]
  simp only [Ptr.field_loc]
  have hdis : PathDisjoint (tp ++ [0]) (tp ++ [1]) := PathDisjoint.append_singleton (by decide)
  obtain ⟨dx, hdx⟩ := vectorAt_data hvx
  have hdxl := vectorData_blk_lt hvx hdx hwf
  have htb : tb < m.next := by obtain ⟨_, _, he, h⟩ := vectorAt_blk_lt hvx hwf; simp at he; cxx_omega
  have hxl' := vectorAt_length_lt hvx
  simp only [List.length_map] at hxl'
  refine ⟨_, hsx, _, Storable.ofVal_toVal sx, _, hsx, _, Storable.ofVal_toVal sx, fun hss => by simp at hss, fun _ => ?_⟩
  rw [wp_vector_size hvx, wp_vector_size (vectorAt_allocate hvx hwf _)]
  rw [wp_max_lessU (x := BitVec.ofNat 64 xs.length) (y := BitVec.ofNat 64 xs.length)
    (by simp [Mem.read_loc, Mem.val_allocate]) (by simp [Mem.read_loc, Mem.val_allocate])]
  simp only [List.length_map, toNat_ofNat_lt hxl', Mem.allocate_next]
  refine ⟨.bv 64 (BitVec.ofNat 64 (max xs.length xs.length)), ?_, _,
    Storable.ofVal_toVal (BitVec.ofNat 64 (max xs.length xs.length)), ?_⟩
  · split
    · simp [Mem.read_loc, Mem.val_allocate]
    · simp [Mem.read_loc, Mem.val_allocate]
  have hN : (BitVec.ofNat 64 (max xs.length xs.length)).toNat = max xs.length xs.length := toNat_ofNat_lt (by cxx_omega)
  have hwfA := Mem.wf_allocate (Mem.wf_allocate hwf (Storable.toVal (BitVec.ofNat 64 xs.length)))
    (Storable.toVal (BitVec.ofNat 64 xs.length))
  apply (wp_vector_checkResize (vectorAt_allocate (vectorAt_allocate hvx hwf _) (Mem.wf_allocate hwf _) _) _ _ _
    (.inr (max_size_ok (by rw [hN]; cxx_omega))) _ _).2
  refine wp_vector_resize_ge _ _ _ (vectorAt_allocate (vectorAt_allocate hvx hwf _) (Mem.wf_allocate hwf _) _)
    hwfA _ (by rw [hN]; simp <;> cxx_omega) (by rw [hN]; cxx_omega) _ _ (fun m1 hv1 hwf1 hn1 hfr1 hdp1 hpath1 => ?_)
  simp only [Mem.allocate_next] at hn1 hfr1
  generalize hA : (m.allocate (Storable.toVal (BitVec.ofNat 64 xs.length))).allocate
    (Storable.toVal (BitVec.ofNat 64 xs.length)) = A at hv1 hfr1 hdp1 hpath1
  have hAm : ∀ b', b' < m.next → A.val b' = m.val b' := fun b' hb' => by
    rw [← hA]; simp [Mem.val_allocate, show b' ≠ m.next by cxx_omega, show b' ≠ m.next + 1 by cxx_omega]
  have hdxA : vectorData A (.loc tb (tp ++ [0])) dx := vectorData_frame hdx (fun b' hb' => by
    simp [Ptr.block] at hb'; subst hb'; exact hAm _ htb)
  obtain ⟨d1, hd1⟩ := vectorAt_data hv1
  have hd1l := vectorData_blk_lt hv1 hd1 hwf1
  have hd1c : ∀ b', d1.block = some b' → (d1 = dx ∧ b' < m.next) ∨ m.next + 1 + 1 ≤ b' := fun b' hb' => by
    rcases Nat.lt_or_ge b' (m.next + 1 + 1) with h | h
    · have := hdp1 d1 b' hd1 hb' (by rw [← hA]; simp; cxx_omega)
      have e := vectorData_unique this hdxA
      subst e; exact .inl ⟨rfl, hdxl _ hb'⟩
    · exact .inr h
  have hm1v : ∀ b', b' < m.next + 1 + 1 → b' ≠ tb → (dx.block ≠ some b') → m1.val b' = A.val b' :=
    fun b' hb' h1 h2 => hfr1 b' hb' (by simp [Ptr.block]; exact Ne.symm h1) (fun d hd => by
      rw [vectorData_unique hd hdxA]; exact h2)
  refine ⟨?_, ?_, ?_⟩
  · rw [hm1v _ (by cxx_omega) (by cxx_omega) (fun e => by have := hdxl _ e; cxx_omega), ← hA]; simp [Mem.val_allocate]
  · rw [Mem.val_deallocate, ite_eq_right (by cxx_omega), hm1v _ (by cxx_omega) (by cxx_omega)
      (fun e => by have := hdxl _ e; cxx_omega), ← hA]; simp [Mem.val_allocate]
  have hv1' : vectorAt 64 m1 (.loc tb (tp ++ [0]))
      ((xs ++ List.replicate (max xs.length xs.length - xs.length) (0#W)).map Storable.toVal) := by
    rw [hN] at hv1
    simp only [List.map_append, List.map_replicate, List.length_map] at hv1 ⊢
    exact hv1
  have hPx : xs ++ List.replicate (max xs.length xs.length - xs.length) (0#W) = xs := by
    rw [show max xs.length xs.length - xs.length = 0 by cxx_omega]; simp
  rw [hPx] at hv1'
  generalize hm2 : (m1.deallocate (m.next + 1)).deallocate m.next = m2
  have hm2v : ∀ b', b' ≠ m.next → b' ≠ m.next + 1 → m2.val b' = m1.val b' := fun b' h1 h2 => by
    rw [← hm2]; simp [Mem.val_deallocate, h1, h2]
  have hm2n : m2.next = m1.next := by rw [← hm2]; simp
  have hwf2 : m2.wf := hm2 ▸ Mem.wf_deallocate (Mem.wf_deallocate hwf1 (by cxx_omega)) (by simp; cxx_omega)
  have hd1ne : ∀ b', d1.block = some b' → b' ≠ m.next ∧ b' ≠ m.next + 1 := fun b' hb' => by
    rcases hd1c b' hb' with ⟨_, h⟩ | h <;> cxx_omega
  cxx_unfold_classes
  simp only [List.nil_append]
  obtain ⟨W1, hW1⟩ := Mem.write_exists (m2.allocate (.struct [.indeterminate, .indeterminate])) m2.next [0]
    (Storable.toVal Cpp.std.ignore) .indeterminate (by rw [Mem.read_loc, Mem.val_allocate, ite_eq_left rfl]; rfl)
  have hW1r : W1.read (.loc m2.next [1]) = some .indeterminate := by
    rw [Mem.read_write_other _ _ _ _ _ _ _ hW1 (.inr (PathDisjoint.of_ne_head [] [] (by decide))),
      Mem.read_loc, Mem.val_allocate, ite_eq_left rfl]; rfl
  obtain ⟨W2, hW2⟩ := Mem.write_exists W1 m2.next [1] (Storable.toVal (Ptr.loc tb (tp ++ [1]))) _ hW1r
  refine ⟨W1, hW1, W2, hW2, ?_⟩
  have hW2n : W2.next = m2.next + 1 := by
    rw [Mem.write_next _ _ _ _ hW2, Mem.write_next _ _ _ _ hW1]; simp
  have hW2v : ∀ b', b' ≠ m2.next → W2.val b' = m2.val b' := fun b' h => by
    rw [Mem.val_write_other _ _ _ _ _ _ hW2 (Ne.symm h), Mem.val_write_other _ _ _ _ _ _ hW1 (Ne.symm h),
      Mem.val_allocate, ite_eq_right h]
  have hW2wf : W2.wf := Mem.wf_write (Mem.wf_write (Mem.wf_allocate hwf2 _) hW1) hW2
  have hT0 : W2.read (.loc m2.next [0]) = some (Storable.toVal Cpp.std.ignore) := by
    rw [Mem.read_write_other _ _ _ _ _ _ _ hW2 (.inr (PathDisjoint.of_ne_head [] [] (by decide)))]
    exact Mem.read_write_same _ _ _ _ _ hW1
  have hT1 : W2.read (.loc m2.next [1]) = some (Storable.toVal (Ptr.loc tb (tp ++ [1]))) :=
    Mem.read_write_same _ _ _ _ _ hW2
  have hW21 : ∀ b', b' < m1.next → b' ≠ m.next → b' ≠ m.next + 1 → W2.val b' = m1.val b' := fun b' h0 h1 h2 => by
    rw [hW2v b' (by cxx_omega), hm2v b' h1 h2]
  have hvxW : vectorAt 64 W2 (.loc tb (tp ++ [0])) (xs.map Storable.toVal) :=
    vectorAt_congr hv1' hd1 (fun b hb => by
      simp only [Ptr.block, Option.some.injEq] at hb; subst hb; exact hW21 _ (by cxx_omega) (by cxx_omega) (by cxx_omega))
      (fun b hb => hW21 b (hd1l b hb) (hd1ne b hb).1 (hd1ne b hb).2)
  have hd1W : vectorData W2 (.loc tb (tp ++ [0])) d1 := vectorData_frame hd1 (fun b hb => by
    simp only [Ptr.block, Option.some.injEq] at hb; subst hb; exact hW21 _ (by cxx_omega) (by cxx_omega) (by cxx_omega))
  have hvxW2 := vectorAt_allocate hvxW hW2wf
  refine wp_span_ctor_vector (W2.next + 1) [] _ xs _
    (vectorAt_allocate (hvxW2 _) (Mem.wf_allocate hW2wf _) _) _ (by simp [Mem.read_loc, Mem.val_allocate]; rfl)
    (fun d' hd' e => ?_) _ _ (fun m5 d5 hs5 hd5 hcm5 => ?_)
  · rw [vectorData_unique hd' (vectorData_allocate (hvxW2 _) (Mem.wf_allocate hW2wf _)
      (vectorData_allocate hvxW hW2wf hd1W _) _)] at e
    have := hd1l _ e; cxx_omega
  have hf5 := hcm5.val_ne
  have hwf5 := hcm5.wf (Mem.wf_allocate (Mem.wf_allocate hW2wf _) _)
  have hn5 := hcm5.next_eq
  have e5 : d5 = d1 := vectorData_unique hd5 (vectorData_allocate (hvxW2 _) (Mem.wf_allocate hW2wf _)
      (vectorData_allocate hvxW hW2wf hd1W _) _)
  simp only [Mem.allocate_next] at hn5 hf5
  have hm5 : ∀ b', b' < W2.next → m5.val b' = W2.val b' := fun b' hb' => by
    rw [hf5 b' (by cxx_omega)]; simp only [Mem.val_allocate, Mem.allocate_next]
    rw [ite_eq_right (by cxx_omega), ite_eq_right (by cxx_omega)]
  obtain ⟨v0, hr0⟩ : ∃ v0, m5.read (.loc W2.next ([] ++ [0])) = some v0 :=
    ⟨_, by
      rw [List.nil_append, Mem.read_loc, hf5 _ (by cxx_omega)]; simp only [Mem.val_allocate, Mem.allocate_next]
      rw [ite_eq_right (by cxx_omega), ite_eq_left_of_eq_true _ _ rfl]; rfl⟩
  obtain ⟨v1, hr1⟩ : ∃ v1, m5.read (.loc W2.next ([] ++ [1])) = some v1 :=
    ⟨_, by
      rw [List.nil_append, Mem.read_loc, hf5 _ (by cxx_omega)]; simp only [Mem.val_allocate, Mem.allocate_next]
      rw [ite_eq_right (by cxx_omega), ite_eq_left_of_eq_true _ _ rfl]; rfl⟩
  have hm51 : ∀ b', b' < m1.next → b' ≠ m.next → b' ≠ m.next + 1 → m5.val b' = m1.val b' := fun b' h0 h1 h2 => by
    rw [hm5 b' (by cxx_omega), hW2v b' (by cxx_omega), hm2v b' h1 h2]
  have hsx5 : m5.read (.loc tb (tp ++ [1])) = some (.bv 8 sx) := by
    rw [Mem.read_of_val_eq (hm51 tb (by cxx_omega) (by cxx_omega) (by cxx_omega)), hpath1 tb (tp ++ [0]) rfl _ hdis,
      Mem.read_of_val_eq (hAm tb htb)]
    exact hsx
  have hvx5 : vectorAt 64 m5 (.loc tb (tp ++ [0])) (xs.map Storable.toVal) :=
    vectorAt_congr hv1' hd1 (fun b hb => by
      simp only [Ptr.block, Option.some.injEq] at hb; subst hb; exact hm51 _ (by cxx_omega) (by cxx_omega) (by cxx_omega))
      (fun b hb => hm51 b (hd1l b hb) (hd1ne b hb).1 (hd1ne b hb).2)
  have hd15 : vectorData m5 (.loc tb (tp ++ [0])) d1 := vectorData_frame hd1 (fun b hb => by
    simp only [Ptr.block, Option.some.injEq] at hb; subst hb; exact hm51 _ (by cxx_omega) (by cxx_omega) (by cxx_omega))
  have hd55 : vectorData m5 (.loc tb (tp ++ [0])) d5 := by rw [e5]; exact hd15
  refine ⟨_, hsx5, _, Storable.ofVal_toVal sx, _, hsx5, _, Storable.ofVal_toVal sx, ?_⟩
  refine wp_consequence (fun _ m6 h => ?_) (fun _ _ h => h.elim)
    (inplace_plain_sub_correct tb (tp ++ [0]) _ d5 xs xs sx (if (sx == 0#8) = true then 1#8 else 0#8) W2.next [] v0 v1
      m5 hwf5 hvx5 hs5 (Nat.le_refl _) (fun h => absurd h (Nat.lt_irrefl _)) (.inr ⟨rfl, hd55⟩)
      (fun d hd e => by
        rw [vectorData_unique hd hd15] at e
        rcases hd1c tb e with ⟨rfl, _⟩ | h
        · exact hdxt _ hdx e
        · cxx_omega)
      hr0 hr1 (by cxx_omega)
      (fun d hd e => by rw [vectorData_unique hd hd15] at e; have := hd1l _ e; cxx_omega))
  obtain ⟨zs, hz, hzv, hzn, hzl, hs6, hwf6, hn6, hfr6, hpath6, hvd6⟩ := h
  simp only [List.nil_append] at hs6
  have hm65 : ∀ b', b' < m5.next → b' ≠ tb → b' ≠ W2.next → d1.block ≠ some b' → m6.val b' = m5.val b' :=
    fun b' h0 h1 h2 h3 => hfr6 b' h0 h1 h2 (fun d hd => by rw [vectorData_unique hd hd15]; exact h3)
  have hT5 : m6.val m2.next = W2.val m2.next := by
    rw [hm65 _ (by cxx_omega) (by cxx_omega) (by cxx_omega) (fun e => by have := hd1l _ e; cxx_omega), hm5 _ (by cxx_omega)]
  obtain ⟨M7, hM7⟩ := Mem.write_exists m6 tb (tp ++ [1])
    (Storable.toVal (if absLowerB xs xs then (if (sx == 0#8) = true then 1#8 else 0#8) else sx)) _
    (by rw [hpath6 _ hdis]; exact hsx5)
  refine ⟨_, by rw [Mem.read_of_val_eq hT5]; exact hT0, _, Storable.ofVal_toVal _,
    _, by rw [Mem.read_of_val_eq hT5]; exact hT1, _, Storable.ofVal_toVal _, _, hs6, _, Storable.ofVal_toVal _,
    M7, hM7, ?_⟩
  have hM7v : ∀ b', b' ≠ tb → M7.val b' = m6.val b' := fun b' h => Mem.val_write_other _ _ _ _ _ _ hM7 (Ne.symm h)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hM7v _ (by cxx_omega)]; exact hsome hs6
  · rw [Mem.val_deallocate, ite_eq_right (by cxx_omega), hM7v _ (by cxx_omega),
      hm65 _ (by cxx_omega) (by cxx_omega) (by cxx_omega) (fun e => by have := hd1l _ e; cxx_omega)]
    exact hsome hs5.1
  · rw [Mem.val_deallocate, ite_eq_right (by cxx_omega), Mem.val_deallocate, ite_eq_right (by cxx_omega),
      hM7v _ (by cxx_omega), hT5]
    exact hsome hT0
  generalize hc : absLowerB xs xs = c at hM7 hzv
  have hd17 := vectorData_write_disjoint (hvd6 d1 hd15) hM7 hdis
  have hv7 := vectorAt_write_disjoint hz hM7 hdis
  have hM7n : M7.next = m6.next := Mem.write_next _ _ _ _ hM7
  generalize hM8 : ((M7.deallocate W2.next).deallocate (W2.next + 1)).deallocate m2.next = M8
  have hM8v : ∀ b', b' ≠ W2.next → b' ≠ W2.next + 1 → b' ≠ m2.next → M8.val b' = M7.val b' := fun b' h1 h2 h3 => by
    rw [← hM8]; simp [Mem.val_deallocate, h1, h2, h3]
  have hd1n : ∀ b', d1.block = some b' → b' < m1.next := hd1l
  have hv8 : vectorAt 64 M8 (.loc tb (tp ++ [0])) (zs.map Storable.toVal) := vectorAt_congr hv7 hd17
    (fun b hb => by simp only [Ptr.block, Option.some.injEq] at hb; subst hb; exact hM8v _ (by cxx_omega) (by cxx_omega) (by cxx_omega))
    (fun b hb => by have := hd1n b hb; exact hM8v _ (by cxx_omega) (by cxx_omega) (by cxx_omega))
  have hd18 : vectorData M8 (.loc tb (tp ++ [0])) d1 := vectorData_frame hd17
    (fun b hb => by simp only [Ptr.block, Option.some.injEq] at hb; subst hb; exact hM8v _ (by cxx_omega) (by cxx_omega) (by cxx_omega))
  have hs8 : M8.read (.loc tb (tp ++ [1])) =
      some (.bv 8 (if c then (if (sx == 0#8) = true then 1#8 else 0#8) else sx)) := by
    rw [Mem.read_of_val_eq (hM8v _ (by cxx_omega) (by cxx_omega) (by cxx_omega)), Mem.read_write_same _ _ _ _ _ hM7, toVal_bv]
  have hwf8 : M8.wf := hM8 ▸ Mem.wf_deallocate (Mem.wf_deallocate (Mem.wf_deallocate (Mem.wf_write hwf6 hM7)
    (by cxx_omega)) (by simp only [Mem.deallocate_next]; cxx_omega)) (by simp only [Mem.deallocate_next]; cxx_omega)
  have hM8n : M8.next = M7.next := by rw [← hM8]; simp
  refine wp_consequence (fun _ m9 h => ?_) (fun _ _ h => h.elim) (normalize_paths tb tp zs _ M8 hwf8 hv8 hs8)
  obtain ⟨zs', hv9, hs9, hval9, hn9, hl9, hk9, hvd9, hp9⟩ := h
  have hwf9 := hk9.wf
  have hnx9 := hk9.next_le
  have hfr9 := objectBlocks_val hk9
  have hz0 : value zs' = 0 := by rw [hval9, hzv]; split <;> simp
  have hz' : zs' = [] := (eq_nil_iff_val_eq_zero zs' hn9).2 hz0
  refine ⟨zs', _, ⟨hv9, hs9⟩, ⟨hn9, fun h => by simp [h], by simp [hz']⟩, by simp [toInt, hz0], hwf9, by cxx_omega, ?_, ?_,
    fun q hq => ?_⟩
  · intro b' hb' h1 h2
    have h3 : d1.block ≠ some b' := fun e => by
      rcases hd1c b' e with ⟨rfl, _⟩ | h
      · exact h2 _ hdx e
      · cxx_omega
    rw [hfr9 b' (by cxx_omega) h1 (fun d hd => by rw [vectorData_unique hd hd18]; exact h3),
      hM8v _ (by cxx_omega) (by cxx_omega) (by cxx_omega), hM7v _ h1, hm65 b' (by cxx_omega) h1 (by cxx_omega) h3,
      hm51 b' (by cxx_omega) (by cxx_omega) (by cxx_omega), hm1v b' (by cxx_omega) h1 (fun e => h2 _ hdx e), hAm b' hb']
  · intro d b' hd hb hlt
    rw [vectorData_unique hd (hvd9 d1 hd18)] at hb ⊢
    rcases hd1c b' hb with ⟨rfl, _⟩ | h
    · exact hdx
    · cxx_omega
  · rw [hp9 q hq, Mem.read_of_val_eq (hM8v _ (by cxx_omega) (by cxx_omega) (by cxx_omega)),
      Mem.read_write_other _ _ _ _ _ _ _ hM7 (Or.inr (hq.append_left 1)), hpath6 _ (hq.append_left 0),
      Mem.read_of_val_eq (hm51 tb (by cxx_omega) (by cxx_omega) (by cxx_omega)), hpath1 tb (tp ++ [0]) rfl _ (hq.append_left 0),
      Mem.read_of_val_eq (hAm tb htb)]

end AddAssignProofs
