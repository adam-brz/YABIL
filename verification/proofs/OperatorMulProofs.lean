/-
Proofs about `BigInt::operator*` and `BigInt::operator*=` (libs/bigint/src/BigIntArithmeticOperators.cpp), for 64-
and 32-bit limbs.
-/
import Gen.Bigint
import CxxTactic
import KaratsubaProofs

open Cxx CxxStd
namespace OperatorMulProofs

open BigIntBasics KaratsubaProofs Limbs OperatorPlusProofs

/-- The sign arithmetic of `operator*`. -/
theorem toInt_mul_sign (xs ys zs : List (BitVec W)) (sx sy : BitVec 8) (hsx : sx = 0 ∨ sx = 1) (hsy : sy = 0 ∨ sy = 1)
    (hz : zs = [] ↔ value zs = 0) (hv : value zs = value xs * value ys) :
    toInt zs (if zs = [] then 0 else if sx = sy then 0 else 1) = toInt xs sx * toInt ys sy := by
  by_cases h0 : zs = []
  · have : value xs * value ys = 0 := by rw [← hv]; exact hz.1 h0
    rcases Nat.mul_eq_zero.1 this with h | h <;>
      rcases hsx with rfl | rfl <;> rcases hsy with rfl | rfl <;> simp [toInt, h0, h, value]
  · rcases hsx with rfl | rfl <;> rcases hsy with rfl | rfl <;> simp [toInt, h0, hv, Int.mul_neg, Int.neg_mul]

/-- **`BigInt::operator*`**: for canonical `x` (`this`) and `y` (`other`) of fewer than `2^56`
limbs, `x * y`, constructed in the return slot `ret`, is canonical and stands for the integer product; `x` and
`y` are unchanged, only `ret`'s block changes below `m.next`, the limbs are in fresh storage, and the rest of `ret`'s
block (the paths disjoint from `rp`) reads the same. -/
theorem operator_mul_correct (tb : Nat) (tp : List Nat) (ob : Nat)
    (op : List Nat) (rb : Nat) (rp : List Nat) (xs ys : List (BitVec W)) (sx sy : BitVec 8) (m : Mem) (hwf : m.wf)
    (hx : bigIntAt m tb tp xs sx) (hy : bigIntAt m ob op ys sy) (hsx01 : sx = 0 ∨ sx = 1) (hsy01 : sy = 0 ∨ sy = 1)
    (hxl : xs.length < 2 ^ 56) (hyl : ys.length < 2 ^ 56)
    (v0 v1 : Val) (hret : m.read (.loc rb rp) = some (.struct [v0, v1])) (hrt : rb ≠ tb) (hro : rb ≠ ob)
    (hrsx : ∀ d, vectorData m (.loc tb (tp ++ [0])) d → d.block ≠ some rb)
    (hrsy : ∀ d, vectorData m (.loc ob (op ++ [0])) d → d.block ≠ some rb) :
    wpOk (Cpp.yabil.bigint.BigInt.«operator*» (.loc tb tp) (.loc ob op) (.loc rb rp)) (fun _ m' =>
      ∃ zs : List (BitVec W), ∃ sz : BitVec 8, bigIntAt m' rb rp zs sz ∧ WellFormed zs sz ∧
        toInt zs sz = toInt xs sx * toInt ys sy ∧ bigIntAt m' tb tp xs sx ∧ bigIntAt m' ob op ys sy ∧ m'.wf ∧
        m.next ≤ m'.next ∧ (∀ b', b' < m.next → b' ≠ rb → m'.val b' = m.val b') ∧
        (∀ d, vectorData m' (.loc rb (rp ++ [0])) d → ∀ b', d.block = some b' → m.next ≤ b') ∧
        (∀ q, PathDisjoint rp q → m'.read (.loc rb q) = m.read (.loc rb q))) m := by
  obtain ⟨hvx, hsx⟩ := hx
  obtain ⟨hvy, hsy⟩ := hy
  cxx_vcgen [Cpp.yabil.bigint.BigInt.«operator*»]
  simp only [Ptr.field_loc, Mem.allocate_next]
  obtain ⟨dx, hdx⟩ := vectorAt_data hvx
  obtain ⟨dy, hdy⟩ := vectorAt_data hvy
  have hdxl := vectorData_blk_lt hvx hdx hwf
  have hdyl := vectorData_blk_lt hvy hdy hwf
  have htb : tb < m.next := by obtain ⟨_, _, he, h⟩ := vectorAt_blk_lt hvx hwf; simp at he; cxx_omega
  have hob : ob < m.next := by obtain ⟨_, _, he, h⟩ := vectorAt_blk_lt hvy hwf; simp at he; cxx_omega
  have hrb : rb < m.next := Mem.blk_lt_of_read hwf hret
  have hrx : dx.block ≠ some rb := hrsx dx hdx
  have hry : dy.block ≠ some rb := hrsy dy hdy
  -- The operands survive any memory that keeps the blocks below `m.next` other than `rb`.
  have hkeep : ∀ (M : Mem) (zb : Nat) (zp : List Nat) (l : List (BitVec W)) (sl : BitVec 8) (dl : Ptr),
      bigIntAt m zb zp l sl → vectorData m (.loc zb (zp ++ [0])) dl → zb < m.next → zb ≠ rb →
      (∀ b, dl.block = some b → b < m.next) → dl.block ≠ some rb →
      (∀ b, b < m.next → b ≠ rb → M.val b = m.val b) → bigIntAt M zb zp l sl ∧ vectorData M (.loc zb (zp ++ [0])) dl :=
    fun M zb zp l sl dl h hd hzb hzr hdlt hdr hf => ⟨bigIntAt_congr h (hf _ hzb hzr) (fun d hd' b hb => by
      rw [vectorData_unique hd' hd] at hb; exact hf b (hdlt b hb) (fun e => hdr (e ▸ hb))), vd_keeps hd (hf _ hzb hzr)⟩
  have hA : ∀ (v : Val) (M : Mem) b, b < M.next → (M.allocate v).val b = M.val b := by
    intro v M b hb; simp [Mem.val_allocate, show b ≠ M.next by cxx_omega]
  refine wp_span_ctor_vector (m.next + 1) [] _ xs _
    (vectorAt_frame hvx hwf (fun b hb => by rw [hA _ _ b (by simp; cxx_omega), hA _ _ b hb])) _
    (by simp [Mem.read_loc]; rfl) (fun d hd e => ?_) _ _ ?_
  · rw [vectorData_unique hd (vectorData_frame hdx (fun b hb => by
      simp [Ptr.block] at hb; subst hb; rw [hA _ _ _ (by simp; cxx_omega), hA _ _ _ htb]))] at e
    have := hdxl _ e; cxx_omega
  intro m1 d1 hs1 hd1 hcm1
  have hf1 := hcm1.val_ne
  have hwf1 := hcm1.wf (by cxx_wf)
  have hn1 := hcm1.next_eq
  have K1 : Keeps m m1 := by cxx_kept
  simp only [Mem.allocate_next] at hn1
  have hf1' : ∀ b, b < m.next → m1.val b = m.val b := fun b hb => by
    rw [hf1 b (by cxx_omega)]; simp [Mem.val_allocate, show b ≠ m.next by cxx_omega, show b ≠ m.next + 1 by cxx_omega]
  obtain ⟨hy1, hdy1⟩ := hkeep m1 ob op ys sy dy ⟨hvy, hsy⟩ hdy hob (Ne.symm hro) hdyl hry (fun b hb _ => hf1' b hb)
  refine wp_span_ctor_vector m1.next [] _ ys _ (vectorAt_allocate hy1.1 hwf1 _) _
    (by simp [Mem.read_loc]; rfl) (fun d hd e => ?_) _ _ ?_
  · rw [vectorData_unique hd (vectorData_allocate hy1.1 hwf1 hdy1 _)] at e
    have := hdyl _ e; cxx_omega
  intro m2 d2 hs2 hd2 hcm2
  have hf2 := hcm2.val_ne
  have hwf2 := hcm2.wf (by cxx_wf)
  have hn2 := hcm2.next_eq
  have K2 : Keeps m m2 := by cxx_kept
  simp only [Mem.allocate_next] at hn2
  have hf2' : ∀ b, b < m1.next → m2.val b = m1.val b := fun b hb => by
    rw [hf2 b (by cxx_omega)]; simp [Mem.val_allocate, show b ≠ m1.next by cxx_omega]
  have hs1' : spanAt 64 m2 (.loc (m.next + 1) []) d1 xs := spanAt_congr hs1
    (fun b hb => by simp [Ptr.block] at hb; subst hb; exact hf2' _ (by cxx_omega))
    (fun hpos b hb => hf2' b (by have := arrayAt_blk_lt (hs1.2.2 hpos) hwf1 b hb; cxx_omega))
  have hdx1 : d1 = dx := vectorData_unique hd1 (vectorData_frame hdx (fun b hb => by
    simp [Ptr.block] at hb; subst hb; simp [Mem.val_allocate, show tb ≠ m.next by cxx_omega,
      show tb ≠ m.next + 1 by cxx_omega]))
  have hdy2 : d2 = dy := vectorData_unique hd2 (vectorData_allocate hy1.1 hwf1 hdy1 _)
  subst hdx1 hdy2
  obtain ⟨old2, hret2⟩ : ∃ v, m2.read (.loc m.next []) = some v := ⟨_, by
    rw [Mem.read_of_val_eq (hf2' _ (by cxx_omega)), Mem.read_of_val_eq (hf1 _ (by cxx_omega))]
    simp [Mem.read_loc]; rfl⟩
  refine wp_consequence (fun _ m3 h => ?_) (fun _ _ h => h.elim)
    (mul_unsigned_karatsuba_spec _ _ d1 d2 xs ys m.next [] m2 hwf2 hs1' hs2 hxl hyl _
      hret2 (by simp [Ptr.block]) (by simp [Ptr.block]; cxx_omega) (fun _ e => by have := hdxl _ e; cxx_omega)
      (fun _ e => by have := hdyl _ e; cxx_omega))
  obtain ⟨zs, hvz, -, hzv, hk3, hfr3, -⟩ := h
  have hwf3 := hk3.wf
  have hn3 := hk3.next_le
  have hf3 := hk3.val
  have hf3' : ∀ b, b < m.next → m3.val b = m.val b := fun b hb => by rw [hf3 b (by cxx_omega) (by cxx_omega), K2.val b hb]
  have hsx3 : m3.read (.loc tb (tp ++ [1])) = some (.bv 8 sx) := by rw [Mem.read_of_val_eq (hf3' _ htb)]; exact hsx
  have hsy3 : m3.read (.loc ob (op ++ [1])) = some (.bv 8 sy) := by rw [Mem.read_of_val_eq (hf3' _ hob)]; exact hsy
  refine ⟨_, hsx3, sx, by simp, _, hsy3, sy, by simp, ?_⟩
  have hret3 : m3.read (.loc rb rp) = some (.struct [v0, v1]) := by rw [Mem.read_of_val_eq (hf3' _ hrb)]; exact hret
  refine wp_consequence (fun _ m4 h => ?_) (fun _ _ h => h.elim)
    (ctor_vector_sign_paths rb rp m.next [] zs _ m3 hwf3 v0 v1 hret3 hvz (by cxx_omega)
      (fun d hd e => by have := hfr3 d hd rb e; cxx_omega))
  obtain ⟨zs', hvz4, hsz4, hzv', hnz', hraw4, hk4, hvd4, -, hp4⟩ := h
  have hwf4 := hk4.wf
  have hn4 := hk4.next_le
  have hk4m : KeepsExcept (· = rb) m m4 := by cxx_kept
  apply wp_vector_dtor hwf4 (vectorAt_empty_of_read hraw4)
  intro m5 hkm5 hn5 _
  have hf5 := hkm5.val_of_next_eq hwf4 hn5
  have hwf5 := hkm5.wf
  have hm5 : ∀ b, m5.val b = m4.val b := fun b => hf5 b (fun d hd => by
    unfold vectorData at hd; rw [Mem.read_field m4 _ _ 0 hraw4] at hd
    simp at hd; subst hd; simp [Ptr.block])
  have hkeep4 : KeepsExcept (fun b => b = m.next ∨ b = rb) m2 m4 := by cxx_kept
  have hv1s : ∃ fs, m4.val (m.next + 1) = some (.struct fs) := ⟨_, by
    rw [hkeep4.val _ (by cxx_omega) (by cxx_omega)]; exact val_of_read_nil hs1'.1⟩
  have hv2s : ∃ fs, m4.val m1.next = some (.struct fs) := ⟨_, by
    rw [hkeep4.val _ (by cxx_omega) (by cxx_omega)]; exact val_of_read_nil hs2.1⟩
  have hv0s : m4.val m.next = some (.struct [.ptr .null, .bv 64 0, .bv 64 0]) := val_of_read_nil hraw4
  obtain ⟨fs1, hfs1⟩ := hv1s
  obtain ⟨fs2, hfs2⟩ := hv2s
  have hM : ∀ b, b < m.next → (((m5.deallocate m.next).deallocate m1.next).deallocate (m.next + 1)).val b =
      m4.val b := fun b hb => by
    simp [Mem.val_deallocate, show b ≠ m.next by cxx_omega, show b ≠ m1.next by cxx_omega,
      show b ≠ m.next + 1 by cxx_omega, hm5]
  have hMrb : (((m5.deallocate m.next).deallocate m1.next).deallocate (m.next + 1)).val rb = m4.val rb := hM rb hrb
  obtain ⟨dz, hdz⟩ := vectorAt_data hvz
  refine ⟨by rw [hm5, hv0s]; rfl, by simp [Mem.val_deallocate, show m1.next ≠ m.next by cxx_omega, hm5, hfs2],
    by simp [Mem.val_deallocate, show m.next + 1 ≠ m1.next by cxx_omega, show m.next + 1 ≠ m.next by cxx_omega, hm5, hfs1],
    zs', if zs' = [] then 0 else (if (sx == sy) = true then 0#8 else 1#8), ⟨?_, ?_⟩, ⟨hnz', fun h => by simp [h], ?_⟩, ?_,
    (hkeep _ tb tp xs sx d1 ⟨hvx, hsx⟩ hdx htb (Ne.symm hrt) hdxl hrx (fun b hb hne => by rw [hM b hb, hk4m.val b hb hne])).1,
    (hkeep _ ob op ys sy d2 ⟨hvy, hsy⟩ hdy hob (Ne.symm hro) hdyl hry (fun b hb hne => by rw [hM b hb, hk4m.val b hb hne])).1,
    by cxx_wf, by simp; cxx_omega, fun b hb hne => by rw [hM b hb, hk4m.val b hb hne], fun d hd b' hb' => ?_,
    fun q hq => by rw [Mem.read_of_val_eq hMrb, hp4 q hq, Mem.read_of_val_eq (hf3' rb hrb)]⟩
  · have h5 : vectorAt 64 m5 (.loc rb (rp ++ [0])) (zs'.map Storable.toVal) :=
      vectorAt_frame hvz4 hwf4 (fun b _ => hm5 b)
    refine vectorAt_deallocate_struct (vectorAt_deallocate_struct (vectorAt_deallocate_struct h5
      (by rw [hm5]; exact hv0s) (by simp [Ptr.block]; cxx_omega)) (fs := fs2) ?_ (by simp [Ptr.block]; cxx_omega))
      (fs := fs1) ?_ (by simp [Ptr.block]; cxx_omega)
    · simp [Mem.val_deallocate, show m1.next ≠ m.next by cxx_omega, hm5, hfs2]
    · simp [Mem.val_deallocate, show m.next + 1 ≠ m1.next by cxx_omega, show m.next + 1 ≠ m.next by cxx_omega, hm5, hfs1]
  · rw [Mem.read_deallocate_other (by cxx_omega), Mem.read_deallocate_other (by cxx_omega), Mem.read_deallocate_other (by cxx_omega),
      Mem.read_of_val_eq (hm5 rb), hsz4]
  · by_cases hz : zs' = [] <;> by_cases hs : sx = sy <;> simp [hz, hs]
  · have := toInt_mul_sign xs ys zs' sx sy hsx01 hsy01 (eq_nil_iff_val_eq_zero zs' hnz') (by rw [hzv', hzv])
    by_cases hs : sx = sy <;> simp only [hs, beq_self_eq_true, ite_true, ite_false] at this ⊢
    · exact this
    · have : (sx == sy) = false := by simp [hs]
      simp only [this, Bool.false_eq_true, ite_false]; assumption
  · have hdm : vectorData m4 (.loc rb (rp ++ [0])) d := vectorData_frame hd (fun b hb => by
      simp [Ptr.block] at hb; subst hb; rw [hMrb])
    rw [vectorData_unique hdm (hvd4 dz hdz)] at hb'
    have := hfr3 dz hdz b' hb'; cxx_omega

/-- What `*this = *this op other` leaves (`operator*=`, `/=`, `%=`): it returns `this`, canonical for `n`; only the block
of `this` and its old storage change below `m.next`, the new limbs are in fresh storage, and the rest of the block of
`this` (the paths disjoint from `tp`) reads the same. -/
abbrev AssignPost (m : Mem) (tb : Nat) (tp : List Nat) (n : Int) (r : Ptr) (m' : Mem) : Prop :=
  r = .loc tb tp ∧ ∃ zs : List (BitVec W), ∃ sz : BitVec 8, bigIntAt m' tb tp zs sz ∧ WellFormed zs sz ∧
    toInt zs sz = n ∧ m'.wf ∧ m.next ≤ m'.next ∧
    (∀ b', b' < m.next → b' ≠ tb → (∀ d₀, vectorData m (.loc tb (tp ++ [0])) d₀ → d₀.block ≠ some b') →
      m'.val b' = m.val b') ∧
    (∀ d, vectorData m' (.loc tb (tp ++ [0])) d → ∀ b', d.block = some b' → m.next ≤ b') ∧
    (∀ q, PathDisjoint tp q → m'.read (.loc tb q) = m.read (.loc tb q))

/-- The end of `*this = *this op other`: the temporary at `m.next` (allocated after `m`, canonical for `n` in fresh
storage in `M1`) is moved into `this` (vector, then sign), and the emptied temporary is destroyed. -/
theorem assign_tail (tb : Nat) (tp : List Nat) (xs : List (BitVec W)) (sx : BitVec 8) (m : Mem) (hwf : m.wf)
    (hx : bigIntAt m tb tp xs sx) (n : Int) (M1 : Mem) (zs : List (BitVec W)) (sz : BitVec 8)
    (hz : bigIntAt M1 m.next [] zs sz) (hwfz : WellFormed zs sz) (hval : toInt zs sz = n) (hwf1 : M1.wf)
    (hn1 : m.next + 1 ≤ M1.next)
    (hfr1 : ∀ b', b' < m.next + 1 → b' ≠ m.next →
      M1.val b' = (m.allocate CppClass.yabil.bigint.BigInt.indeterminate).val b')
    (hfresh1 : ∀ d, vectorData M1 (.loc m.next ([] ++ [0])) d → ∀ b', d.block = some b' → m.next + 1 ≤ b') :
    wp (cxx_fn% yabil.bigint.BigInt.«operator=» "&&" (.loc tb tp) (.loc m.next [])) (fun r m2 =>
      wp (Cpp.yabil.bigint.BigInt.dtor (.loc m.next [])) (fun _ m3 =>
        (m3.val m.next).isSome = true ∧ AssignPost m tb tp n r (m3.deallocate m.next)) (fun _ _ => False) m2)
      (fun _ _ => False) M1 := by
  cxx_vcgen [cxx_fn% yabil.bigint.BigInt.«operator=» "&&", Cpp.yabil.bigint.BigInt.dtor]
  simp only [Ptr.field_loc]
  obtain ⟨hvx, hsx⟩ := hx
  obtain ⟨dx, hdx⟩ := vectorAt_data hvx
  have hdxl := vectorData_blk_lt hvx hdx hwf
  have htb : tb < m.next := by obtain ⟨_, _, he, h⟩ := vectorAt_blk_lt hvx hwf; simp at he; cxx_omega
  have hdis : PathDisjoint (tp ++ [0]) (tp ++ [1]) := PathDisjoint.append_singleton (by decide)
  have hdis0 : PathDisjoint ([] ++ [0]) ([] ++ [1]) := PathDisjoint.append_singleton (by decide)
  have hA0 : ∀ b, b < m.next → (m.allocate CppClass.yabil.bigint.BigInt.indeterminate).val b = m.val b := by
    intro b hb; simp [Mem.val_allocate, show b ≠ m.next by cxx_omega]
  have hM1 : ∀ b, b < m.next → M1.val b = m.val b := fun b hb => by rw [hfr1 b (by cxx_omega) (by cxx_omega), hA0 b hb]
  have hx1 : bigIntAt M1 tb tp xs sx := bigIntAt_congr ⟨hvx, hsx⟩ (hM1 _ htb)
    (fun d hd b hb => by rw [vectorData_unique hd hdx] at hb; exact hM1 b (hdxl b hb))
  have hdx1 : vectorData M1 (.loc tb (tp ++ [0])) dx :=
    vectorData_frame hdx (fun b hb => by simp [Ptr.block] at hb; subst hb; exact hM1 _ htb)
  obtain ⟨dz, hdz⟩ := vectorAt_data hz.1
  have hdzf := hfresh1 dz hdz
  have htz : tb ≠ m.next := by cxx_omega
  rw [wp_ptrEq_objects (bigIntAt_obj hx1) (bigIntAt_obj hz) (Or.inl htz)]
  refine ⟨fun _ => ?_, fun h => absurd (by simp [htz] : (Ptr.loc tb tp == Ptr.loc m.next []) = false) h⟩
  -- `*this = std::move(tmp)`: the vector, `tmp.data.clear()`, then the signs.
  refine wp_vector_assign_move _ tb (tp ++ [0]) m.next ([] ++ [0]) _ _ M1 hwf1 hx1.1 hz.1 (by cxx_omega)
    (fun d hd e => by rw [vectorData_unique hd hdz] at e; have := hdzf _ e; cxx_omega)
    (fun d₀ hd₀ b e => by
      rw [vectorData_unique hd₀ hdx1] at e
      have := hdxl _ e
      exact ⟨by cxx_omega, fun d hd e' => by rw [vectorData_unique hd hdz] at e'; have := hdzf _ e'; cxx_omega⟩) _ _
    (fun m2a hv2a hro2a hdat2a hk2 hn2a hpath2a hpathO2a => ?_)
  have hnull : vectorData m2a (.loc m.next ([] ++ [0])) .null := vectorData_of_read hro2a
  refine wp_vector_clear _ (vectorAt_empty_of_read hro2a) hk2.wf _ _ (fun m2 hv2e hkc hd2 hnc hpc => ?_)
  have hro2 := read_of_vectorAt_nil hv2e (hd2 _ hnull)
  have hc2 := changesOnly_of_clear hk2.wf hnull hkc hnc hpc
  have hc2tb : m2.val tb = m2a.val tb := hc2.val tb (fun e => htz (by simpa [Ptr.block] using e.symm))
  have hc2d : ∀ b, dz.block = some b → m2.val b = m2a.val b := fun b hb => hc2.val b (fun e => by
    have := hdzf b hb; simp [Ptr.block] at e; cxx_omega)
  have hv2 := vectorAt_congr hv2a (hdat2a dz hdz) (fun b hb => by simp [Ptr.block] at hb; subst hb; exact hc2tb) hc2d
  have hdat2 : ∀ d, vectorData M1 (.loc m.next ([] ++ [0])) d → vectorData m2 (.loc tb (tp ++ [0])) d :=
    fun d hd => vectorData_frame (hdat2a d hd) (fun b hb => by simp [Ptr.block] at hb; subst hb; exact hc2tb)
  have hfr2 : ∀ b, b ≠ tb → b ≠ m.next → (∀ d₀, vectorData M1 (.loc tb (tp ++ [0])) d₀ → d₀.block ≠ some b) →
      m2.val b = M1.val b := fun b h1 h2 h3 => by
    rw [hc2.val b (fun e => h2 (by simpa [Ptr.block] using e.symm)), hk2.val_of_next_eq hwf1 hn2a b ⟨h1, h2, h3⟩]
  have hwf2 := hc2.wf hk2.wf
  have hn2 : m2.next = M1.next := hc2.next_eq.trans hn2a
  have hpath2 : ∀ q, PathDisjoint (tp ++ [0]) q → m2.read (.loc tb q) = M1.read (.loc tb q) := fun q hq => by
    rw [Mem.read_of_val_eq hc2tb]; exact hpath2a.loc q hq
  have hpathO2 : ∀ q, PathDisjoint ([] ++ [0]) q → m2.read (.loc m.next q) = M1.read (.loc m.next q) :=
    fun q hq => by rw [hc2.paths.loc q hq]; exact hpathO2a.loc q hq
  have hs2 : m2.read (.loc m.next ([] ++ [1])) = some (.bv 8 sz) := by rw [hpathO2 _ hdis0]; exact hz.2
  have hsx2 : m2.read (.loc tb (tp ++ [1])) = some (.bv 8 sx) := by rw [hpath2 _ hdis]; exact hx1.2
  obtain ⟨m3a, hw3a⟩ := Mem.write_exists m2 tb (tp ++ [1]) (Storable.toVal sz) _ hsx2
  have hs3a : m3a.read (.loc m.next ([] ++ [1])) = some (.bv 8 sz) := by
    rw [Mem.read_write_other _ _ _ _ _ _ _ hw3a (Or.inl htz)]; exact hs2
  obtain ⟨m3, hw3⟩ := Mem.write_exists m3a m.next ([] ++ [1]) (Storable.toVal (0#8)) _ hs3a
  refine ⟨_, hs2, _, Storable.ofVal_toVal _, m3a, hw3a, m3, hw3, ?_⟩
  have hwf3 := Mem.wf_write (Mem.wf_write hwf2 hw3a) hw3
  have h3tb : m3.val tb = m3a.val tb := Mem.val_write_other _ _ _ _ _ _ hw3 (Ne.symm htz)
  have hf3 : ∀ b, b ≠ tb → b ≠ m.next → m3.val b = m2.val b := fun b hb hb' => by
    rw [Mem.val_write_other _ _ _ _ _ _ hw3 (Ne.symm hb'), Mem.val_write_other _ _ _ _ _ _ hw3a (Ne.symm hb)]
  have hro3 : m3.read (.loc m.next ([] ++ [0])) = some (.struct [.ptr .null, .bv 64 0, .bv 64 0]) := by
    rw [Mem.read_write_other _ _ _ _ _ _ _ hw3 (Or.inr hdis0.symm), Mem.read_write_other _ _ _ _ _ _ _ hw3a (Or.inl htz)]
    exact hro2
  have hdz3a : vectorData m3a (.loc tb (tp ++ [0])) dz := vectorData_write_disjoint (hdat2 dz hdz) hw3a hdis
  have hv3 := vectorAt_congr (vectorAt_write_disjoint hv2 hw3a hdis) hdz3a
    (fun b hb => by simp [Ptr.block] at hb; subst hb; exact h3tb)
    (fun b hb => Mem.val_write_other _ _ _ _ _ _ hw3 (fun e => by subst e; have := hdzf _ hb; cxx_omega))
  have hdz3 : vectorData m3 (.loc tb (tp ++ [0])) dz :=
    vectorData_frame hdz3a (fun b hb => by simp [Ptr.block] at hb; subst hb; exact h3tb)
  -- The moved-from temporary is empty: its destructor frees nothing.
  refine wp_vector_dtor hwf3 (vectorAt_empty_of_read hro3) _ _ (fun m4 hkm4 hn4 _ => ?_)
  have hfr4 := hkm4.val_of_next_eq hwf3 hn4
  have hwf4 := hkm4.wf
  have hm4 : ∀ b, m4.val b = m3.val b := fun b => hfr4 b (fun d hd e => by
    unfold vectorData at hd; rw [Mem.read_field _ _ _ 0 hro3] at hd
    simp at hd; subst hd; simp [Ptr.block] at e)
  have hF : ∀ b, b ≠ m.next → (m4.deallocate m.next).val b = m3.val b := fun b hb => by
    simp [Mem.val_deallocate, hb, hm4]
  have hn3 : m3.next = M1.next := by rw [Mem.write_next _ _ _ _ hw3, Mem.write_next _ _ _ _ hw3a, hn2]
  refine ⟨by rw [hm4]; exact Mem.val_isSome_of_read hro3, rfl, zs, sz,
    bigIntAt_congr ⟨hv3, by rw [Mem.read_of_val_eq h3tb]; exact Mem.read_write_same _ _ _ _ _ hw3a⟩ (hF tb (by cxx_omega))
      (fun d hd b hb => by rw [vectorData_unique hd hdz3] at hb; exact hF b (by have := hdzf _ hb; cxx_omega)),
    hwfz, hval, Mem.wf_deallocate hwf4 (by cxx_omega), by simp; cxx_omega, fun b hb hne hold => ?_,
    fun d hd b hb => ?_, fun q hq => ?_⟩
  · rw [hF b (by cxx_omega), hf3 b hne (by cxx_omega), hfr2 b hne (by cxx_omega) (fun d₀ hd₀ e => by
      rw [vectorData_unique hd₀ hdx1] at e; exact hold dx hdx e),
      hfr1 b (by cxx_omega) (by cxx_omega), hA0 b hb]
  · have hd3 : vectorData m3 (.loc tb (tp ++ [0])) d :=
      vectorData_frame hd (fun b' hb' => by simp [Ptr.block] at hb'; subst hb'; exact (hF _ (by cxx_omega)).symm)
    rw [vectorData_unique hd3 hdz3] at hb
    have := hdzf _ hb; cxx_omega
  · rw [Mem.read_of_val_eq (hF tb (by cxx_omega)), Mem.read_of_val_eq h3tb,
      Mem.read_write_other _ _ _ _ _ _ _ hw3a (Or.inr (hq.append_left 1)), hpath2 q (hq.append_left 0),
      Mem.read_of_val_eq (hM1 tb htb)]

/-- **`BigInt::operator*=`** (`*this = *this * other`): the product is built in a temporary, moved into
`this` (vector, then sign), and the emptied temporary is destroyed. Under `operator*`'s premises, `this` ends canonical
and stands for the integer product; only the block of `this` and its old storage change below `m.next`, the new
limbs are in fresh storage, and the rest of the block of `this` (the paths disjoint from `tp`) reads the same. -/
theorem mulAssign_correct (tb : Nat) (tp : List Nat) (ob : Nat)
    (op : List Nat) (xs ys : List (BitVec W)) (sx sy : BitVec 8) (m : Mem) (hwf : m.wf)
    (hx : bigIntAt m tb tp xs sx) (hy : bigIntAt m ob op ys sy) (hsx01 : sx = 0 ∨ sx = 1) (hsy01 : sy = 0 ∨ sy = 1)
    (hxl : xs.length < 2 ^ 56) (hyl : ys.length < 2 ^ 56) :
    wpOk (Cpp.yabil.bigint.BigInt.«operator*=» (.loc tb tp) (.loc ob op)) (fun r m' =>
      r = .loc tb tp ∧ ∃ zs : List (BitVec W), ∃ sz : BitVec 8, bigIntAt m' tb tp zs sz ∧ WellFormed zs sz ∧
        toInt zs sz = toInt xs sx * toInt ys sy ∧ m'.wf ∧ m.next ≤ m'.next ∧
        (∀ b', b' < m.next → b' ≠ tb → (∀ d₀, vectorData m (.loc tb (tp ++ [0])) d₀ → d₀.block ≠ some b') →
          m'.val b' = m.val b') ∧
        (∀ d, vectorData m' (.loc tb (tp ++ [0])) d → ∀ b', d.block = some b' → m.next ≤ b') ∧
        (∀ q, PathDisjoint tp q → m'.read (.loc tb q) = m.read (.loc tb q))) m := by
  cxx_vcgen [Cpp.yabil.bigint.BigInt.«operator*=»]
  obtain ⟨hvx, hsx⟩ := hx
  obtain ⟨hvy, hsy⟩ := hy
  obtain ⟨dx, hdx⟩ := vectorAt_data hvx
  obtain ⟨dy, hdy⟩ := vectorAt_data hvy
  have hdxl := vectorData_blk_lt hvx hdx hwf
  have hdyl := vectorData_blk_lt hvy hdy hwf
  have htb : tb < m.next := by obtain ⟨_, _, he, h⟩ := vectorAt_blk_lt hvx hwf; simp at he; cxx_omega
  have hob : ob < m.next := by obtain ⟨_, _, he, h⟩ := vectorAt_blk_lt hvy hwf; simp at he; cxx_omega
  -- The temporary `*this * other` lives in a fresh block `m.next`.
  have hA0 : ∀ b, b < m.next → (m.allocate CppClass.yabil.bigint.BigInt.indeterminate).val b = m.val b := by
    intro b hb; simp [Mem.val_allocate, show b ≠ m.next by cxx_omega]
  have hwf0 := Mem.wf_allocate hwf CppClass.yabil.bigint.BigInt.indeterminate
  have hkeep0 : ∀ zb zp (l : List (BitVec W)) sl dl, bigIntAt m zb zp l sl → vectorData m (.loc zb (zp ++ [0])) dl →
      zb < m.next → (∀ b, dl.block = some b → b < m.next) →
      bigIntAt (m.allocate CppClass.yabil.bigint.BigInt.indeterminate) zb zp l sl := fun zb zp l sl dl h hd hzb hdl =>
    bigIntAt_congr h (hA0 _ hzb) (fun d hd' b hb => by rw [vectorData_unique hd' hd] at hb; exact hA0 b (hdl b hb))
  obtain ⟨v0, v1, hret⟩ : ∃ v0 v1, (m.allocate CppClass.yabil.bigint.BigInt.indeterminate).read (.loc m.next []) =
      some (.struct [v0, v1]) := ⟨_, _, by simp [Mem.read_loc, CppClass.yabil.bigint.BigInt.indeterminate]; exact ⟨rfl, rfl⟩⟩
  have hdx0 : vectorData (m.allocate CppClass.yabil.bigint.BigInt.indeterminate) (.loc tb (tp ++ [0])) dx :=
    vectorData_frame hdx (fun b hb => by simp [Ptr.block] at hb; subst hb; exact hA0 _ htb)
  have hdy0 : vectorData (m.allocate CppClass.yabil.bigint.BigInt.indeterminate) (.loc ob (op ++ [0])) dy :=
    vectorData_frame hdy (fun b hb => by simp [Ptr.block] at hb; subst hb; exact hA0 _ hob)
  refine wp_consequence (fun _ M1 h => ?_) (fun _ _ h => h.elim)
    (operator_mul_correct tb tp ob op m.next [] xs ys sx sy _ hwf0 (hkeep0 _ _ _ _ _ ⟨hvx, hsx⟩ hdx htb hdxl)
      (hkeep0 _ _ _ _ _ ⟨hvy, hsy⟩ hdy hob hdyl) hsx01 hsy01 hxl hyl _ _ hret (by cxx_omega) (by cxx_omega)
      (fun d hd e => by rw [vectorData_unique hd hdx0] at e; have := hdxl _ e; cxx_omega)
      (fun d hd e => by rw [vectorData_unique hd hdy0] at e; have := hdyl _ e; cxx_omega))
  obtain ⟨zs, sz, hz, hwfz, hval, -, -, hwf1, hn1, hfr1, hfresh1, -⟩ := h
  simp only [Mem.allocate_next] at hn1 hfr1 hfresh1
  exact assign_tail tb tp xs sx m hwf ⟨hvx, hsx⟩ _ M1 zs sz hz hwfz hval hwf1 hn1 hfr1 hfresh1

end OperatorMulProofs
