/-
`BigInt::operator%(bigint_base_t) const` (libs/bigint/src/BigIntArithmeticOperators.cpp:101), for 64- and 32-bit limbs:
the remainder of the absolute value by one limb (the sign is ignored), by Horner's rule over the limbs from the most
significant one (a const reverse iterator). A divisor above `2^(W/2)` takes the double-width loop; a smaller one takes
two half-limb steps per limb.
-/
import Gen.Bigint
import CxxTactic
import Limbs
import ThrowProofs

open Cxx CxxStd
namespace ModDigitProofs
open Limbs ThrowProofs

theorem setWidth_ne_zero {v w : Nat} (hvw : w ≤ v) (x : BitVec w) (hx : 0 < x.toNat) : BitVec.setWidth v x ≠ 0 := by
  intro h
  have := congrArg BitVec.toNat h
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) hvw))] at this
  simp at this; cxx_omega

theorem le_of_not_ult {w : Nat} (c o : BitVec w) (h : ¬ c.ult o = true) : o.toNat ≤ c.toNat := by
  simp [BitVec.ult] at h; cxx_omega

/-- The limbs from `k - 1` on: limb `k - 1`, then the limbs from `k` on. -/
theorem value_drop_pred (xs : List (BitVec W)) (k : Nat) (hk0 : 0 < k) (hk : k ≤ xs.length) :
    value (xs.drop (k - 1)) = (xs[k - 1]'(by cxx_omega)).toNat + 2 ^ W * value (xs.drop k) := by
  rw [List.drop_eq_getElem_cons (by cxx_omega : k - 1 < xs.length)]
  simp only [value]
  rw [Nat.sub_add_cancel hk0]

theorem horner_mod (a x o B : Nat) : (x + B * a) % o = ((a % o) * B + x) % o := by
  conv => lhs; rw [← Nat.mod_add_div a o]
  rw [Nat.mul_add, Nat.mul_left_comm, ← Nat.add_assoc, Nat.add_mul_mod_self_left, Nat.mul_comm B, Nat.add_comm x]

/-- One step of the wide loop: `((st << w) | x) % o` in double width. -/
theorem wide_step {v w : Nat} (hv : v = 2 * w) (st : BitVec v) (x o : BitVec w) (hst : st.toNat < o.toNat) :
    (((st <<< w) ||| BitVec.setWidth v x) % BitVec.setWidth v o).toNat = (st.toNat * 2 ^ w + x.toNat) % o.toNat ∧
    (((st <<< w) ||| BitVec.setWidth v x) % BitVec.setWidth v o).toNat < o.toNat := by
  have ho := o.isLt
  have hx := x.isLt
  have hwv : 2 ^ w ≤ 2 ^ v := Nat.pow_le_pow_right (by decide) (by cxx_omega)
  have hsh : (st <<< w).toNat = st.toNat * 2 ^ w := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    refine Nat.mod_eq_of_lt ?_
    have : st.toNat * 2 ^ w < 2 ^ w * 2 ^ w := Nat.mul_lt_mul_of_pos_right (by cxx_omega) (Nat.two_pow_pos w)
    have h2 : 2 ^ v = 2 ^ w * 2 ^ w := by rw [hv, Nat.two_mul, Nat.pow_add]
    rw [h2]; exact this
  have hor : ((st <<< w) ||| BitVec.setWidth v x).toNat = st.toNat * 2 ^ w + x.toNat := by
    rw [BitVec.toNat_or, hsh, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (show x.toNat < 2 ^ v by cxx_omega), ← Nat.shiftLeft_eq,
      ← Nat.shiftLeft_add_eq_or_of_lt hx]
  rw [BitVec.toNat_umod, hor, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (show o.toNat < 2 ^ v by cxx_omega)]
  exact ⟨rfl, Nat.mod_lt _ (by cxx_omega)⟩

/-- Half a limb shifted in: `((r << h) | y) % o` with `r < o ≤ 2^h`, `y < 2^h`. -/
theorem half_step {w h : Nat} (hw : w = 2 * h) (r y o : BitVec w) (hr : r.toNat < o.toNat) (ho : o.toNat ≤ 2 ^ h)
    (hy : y.toNat < 2 ^ h) :
    (((r <<< h) ||| y) % o).toNat = (r.toNat * 2 ^ h + y.toNat) % o.toNat ∧ (((r <<< h) ||| y) % o).toNat < o.toNat := by
  have hsh : (r <<< h).toNat = r.toNat * 2 ^ h := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    refine Nat.mod_eq_of_lt ?_
    have : r.toNat * 2 ^ h < 2 ^ h * 2 ^ h := Nat.mul_lt_mul_of_pos_right (by cxx_omega) (Nat.two_pow_pos h)
    have h2 : 2 ^ w = 2 ^ h * 2 ^ h := by rw [hw, Nat.two_mul, Nat.pow_add]
    rw [h2]; exact this
  have hor : ((r <<< h) ||| y).toNat = r.toNat * 2 ^ h + y.toNat := by
    rw [BitVec.toNat_or, hsh, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt hy]
  rw [BitVec.toNat_umod, hor]
  exact ⟨rfl, Nat.mod_lt _ (by cxx_omega)⟩

theorem high_half {w h : Nat} (hw : w = 2 * h) (x mk : BitVec w) (hmk : mk.toNat = 2 ^ h - 1) :
    ((x >>> h) &&& mk).toNat = x.toNat / 2 ^ h ∧ x.toNat / 2 ^ h < 2 ^ h := by
  have hx := x.isLt
  have hlt : x.toNat / 2 ^ h < 2 ^ h := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos h), ← Nat.pow_add, ← Nat.two_mul, ← hw]; exact hx
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, hmk, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt hlt]
  exact ⟨rfl, hlt⟩

theorem low_half {w : Nat} (h : Nat) (x mk : BitVec w) (hmk : mk.toNat = 2 ^ h - 1) :
    (x &&& mk).toNat = x.toNat % 2 ^ h ∧ x.toNat % 2 ^ h < 2 ^ h := by
  rw [BitVec.toNat_and, hmk, Nat.and_two_pow_sub_one_eq_mod]
  exact ⟨rfl, Nat.mod_lt _ (Nat.two_pow_pos h)⟩

/-- The two half steps of the narrow loop make one limb step. -/
theorem two_halves (r x o h : Nat) :
    ((((r * 2 ^ h + x / 2 ^ h) % o) * 2 ^ h + x % 2 ^ h) % o) = (r * 2 ^ (2 * h) + x) % o := by
  rw [← horner_mod]
  congr 1
  have := Nat.mod_add_div x (2 ^ h)
  have e1 : 2 ^ h * (r * 2 ^ h) = r * 2 ^ (2 * h) := by
    rw [Nat.two_mul, Nat.pow_add, Nat.mul_comm (2 ^ h) (r * 2 ^ h), Nat.mul_assoc]
  rw [Nat.mul_add, e1]
  cxx_omega

/-- One limb of the narrow loop: two half-limb steps. -/
theorem narrow_step {w h : Nat} (hw : w = 2 * h) (r x o mk : BitVec w) (hmk : mk.toNat = 2 ^ h - 1)
    (hr : r.toNat < o.toNat) (ho : o.toNat ≤ 2 ^ h) :
    ((((r <<< h ||| x >>> h &&& mk) % o) <<< h ||| x &&& mk) % o).toNat = (r.toNat * 2 ^ w + x.toNat) % o.toNat := by
  obtain ⟨hh1, hh2⟩ := high_half hw x mk hmk
  obtain ⟨hl1, hl2⟩ := low_half h x mk hmk
  obtain ⟨a1, a2⟩ := half_step hw r _ o hr ho (by rw [hh1]; exact hh2)
  obtain ⟨b1, -⟩ := half_step hw _ _ o a2 ho (by rw [hl1]; exact hl2)
  rw [b1, a1, hh1, hl1, two_halves, ← hw]

/-- The first field of a struct value read whole. -/
theorem read_field0 {m : Mem} {b : Nat} {p : List Nat} {v : Val} {vs : List Val}
    (h : m.read (.loc b p) = some (.struct (v :: vs))) : m.read (.loc b (p ++ [0])) = some v := by
  have := Mem.read_field m (.loc b p) _ 0 h
  simpa [Ptr.field_loc] using this

/-- The test `it != v.crend()` of a loop over a const reverse iterator in the cell `c` (base `d.offset k`): a
temporary `crend()` (base `v.begin()`) in a fresh cell, compared, freed. The result is `k ≠ 0`; the memory is kept
(`Keeps`), and `next` grows by one. -/
theorem iter_test {β : Type} {V : Val} {pb : Nat} {pp : List Nat} {l : List (BitVec W)} {d : Ptr} {c k : Nat}
    {mc : Mem} (hwf : mc.wf) (hv : vectorAt 64 mc (.loc pb pp) (l.map Storable.toVal))
    (hd : vectorData mc (.loc pb pp) d) (hk : k ≤ l.length) (hc : mc.read (.loc c [0]) = some (.ptr (d.offset k)))
    (K : Bool → CxxM β) (Q : β → Mem → Prop) (E : Exn → Mem → Prop)
    (hK : ∀ M : Mem, M.next = mc.next + 1 → Keeps mc M → wp (K (decide (k ≠ 0))) Q E M) :
    wp (do
      let t ← alloc V
      let t5 ← vector.begin_ 64 (.loc pb pp)
      reverse_iterator.ctor t t5
      let t6 ← reverse_iterator.ne (.loc c []) t
      free t
      K t6) Q E mc := by
  have hcl : c < mc.next := Mem.blk_lt_of_read hwf hc
  simp only [wp_bind, wp_alloc]
  refine wp_vector_begin (vectorAt_allocate hv hwf _) _ _ (fun d' hd' => ?_)
  rw [← vectorData_unique (vectorData_allocate hv hwf hd _) hd']
  simp only [reverse_iterator.ctor, reverse_iterator.ne, reverse_iterator.eq, reverse_iterator.base, wp_storeVal,
    wp_bind, wp_load, wp_pure, Ptr.field_loc]
  refine exists_write_fresh (fun M2 hw2 => ?_)
  have hr2 := Mem.read_write_same _ _ _ _ _ hw2
  have hc2 : M2.read (.loc c [0]) = some (.ptr (d.offset k)) := by
    rw [Mem.read_write_other _ _ _ _ _ _ _ hw2 (Or.inl (by cxx_omega)), Mem.read_of_val_eq (m := mc) (by simp [Mem.val_allocate, show c ≠ mc.next by cxx_omega])]
    exact hc
  refine ⟨_, hc2, _, rfl, _, read_field0 hr2, _, rfl, ?_⟩
  -- The vector's array is not in the fresh cell `mc.next`, the only one written.
  have hA2 : 0 < l.length → arrayAt M2 d l := fun hpos => by
    have hA := vectorAt_arrayAt hv hd hpos
    exact arrayAt_write_other_block (arrayAt_allocate hA hwf V) _ _ _ hw2
      (fun hb => by have := arrayAt_blk_lt hA hwf _ hb; cxx_omega)
  rw [wp_ptrEq_offset_base hA2 k hk, wp_free_loc]
  refine ⟨Mem.val_isSome_of_read hr2, ?_⟩
  have hb : (!decide (k = 0)) = decide (k ≠ 0) := by simp
  rw [hb]
  exact hK _ (by rw [Mem.deallocate_next, Mem.write_next _ _ _ _ hw2]; simp) (by cxx_kept)

/-- `iter_test` as libstdc++'s headers have it: the temporary `crend()` is stored directly and `it != v.crend()` is
`!(it == v.crend())`, so the comparison gives `k = 0`. -/
theorem iter_test_eq {β : Type} {V : Val} {pb : Nat} {pp : List Nat} {l : List (BitVec W)} {d : Ptr} {c k : Nat}
    {mc : Mem} (hwf : mc.wf) (hv : vectorAt 64 mc (.loc pb pp) (l.map Storable.toVal))
    (hd : vectorData mc (.loc pb pp) d) (hk : k ≤ l.length) (hc : mc.read (.loc c [0]) = some (.ptr (d.offset k)))
    (K : Bool → CxxM β) (Q : β → Mem → Prop) (E : Exn → Mem → Prop)
    (hK : ∀ M : Mem, M.next = mc.next + 1 → Keeps mc M → wp (K (decide (k = 0))) Q E M) :
    wp (do
      let t ← alloc V
      let t5 ← vector.begin_ 64 (.loc pb pp)
      storeVal t (Val.struct [Val.ptr t5])
      let t6 ← reverse_iterator.eq (.loc c []) t
      free t
      K t6) Q E mc := by
  have hb : (!decide (k ≠ 0)) = decide (k = 0) := by simp
  have h := iter_test (V := V) hwf hv hd hk hc (fun b => K (!b)) Q E (fun M hn hkp => by
    show wp (K (!decide (k ≠ 0))) Q E M; rw [hb]; exact hK M hn hkp)
  simp only [reverse_iterator.ctor, reverse_iterator.ne, bind_assoc, pure_bind, Bool.not_not] at h
  exact h

/-- **`x % other`** for a limb `other ≠ 0` (`BigInt::operator%(bigint_base_t) const`), on the object `this` whose limb
vector holds `xs` (normalized or not): the remainder of the absolute value, `value xs % other`; the sign of `x` is
ignored (`BigInt(-7) % 3` is 1). The iterator cells it allocates are freed; no existing block changes. -/
theorem mod_digit_correct (tb : Nat) (tp : List Nat) (xs : List (BitVec W)) (other : BitVec W) (m : Mem)
    (hwf : m.wf) (hx : vectorAt 64 m (.loc tb (tp ++ [0])) (xs.map Storable.toVal)) (h0 : other ≠ 0) :
    wpOk (Cpp.yabil.bigint.BigInt.«operator%(bigint_base_t) const» (.loc tb tp) other)
      (fun r m' => r.toNat = value xs % other.toNat ∧ Keeps m m') m := by
  obtain ⟨d, hd⟩ := vectorAt_data hx
  have hdl := vectorData_blk_lt hx hd hwf
  have htb : tb < m.next := by obtain ⟨_, _, he, h⟩ := vectorAt_blk_lt hx hwf; simp at he; cxx_omega
  have hopos : 0 < other.toNat := by
    rcases Nat.eq_zero_or_pos other.toNat with h | h
    · exact absurd (BitVec.eq_of_toNat_eq (by simpa using h)) h0
    · exact h
  have hbeq : ∀ k, k ≤ xs.length → (d.offset (k : Int) == d) = decide (k = 0) := by
    intro k hk
    by_cases hn : xs.length = 0
    · have : k = 0 := by cxx_omega
      subst this; simp
    · obtain ⟨b, pre, j, es, hde, -⟩ := vectorAt_arrayAt hx hd (Nat.pos_of_ne_zero hn)
      rw [hde, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]; simp [Ptr.offset_elem]; cxx_omega
  unfold Cpp.yabil.bigint.BigInt.«operator%(bigint_base_t) const»
  cxx_vcgen
  refine ⟨fun h => absurd (beq_iff_eq.mp h) h0, fun _ => ⟨fun hwide => ?_, fun hnarrow => ?_⟩⟩
  · simp only [Ptr.field_loc]
    refine wp_vector_end (vectorAt_allocate hx hwf _) _ _ (fun d' hd' => ?_)
    rw [← vectorData_unique (vectorData_allocate hx hwf hd _) hd']
    simp only [reverse_iterator.ctor, wp_storeVal]
    refine exists_write_fresh (fun m1 hw1 => ?_)
    simp only [List.length_map] at hw1 ⊢
    have hr1 := Mem.read_write_same _ _ _ _ _ hw1
    have hk1 : Keeps m m1 := by cxx_kept
    apply wp_forever_rel (KeepsExcept (· = m.next)) (fun h₁ h₂ => h₁.trans h₂ fun _ _ h => h) _ _ (fun ⟨st⟩ mc => ∃ k, k ≤ xs.length ∧ st.toNat = value (xs.drop k) % other.toNat ∧
        mc.read (.loc m.next [0]) = some (.ptr (d.offset (k : Int))) ∧ (mc.val m.next).isSome ∧
        m.next + 1 ≤ mc.next)
      (fun _ mc => match mc.read (.loc m.next [0]) with
        | some (.ptr p) => p.lastIndex
        | _ => 0) _ _ _ (KeepsExcept.refl _ hk1.wf)
    · refine ⟨xs.length, Nat.le_refl _, by simp [value], read_field0 hr1, Mem.val_isSome_of_read hr1, ?_⟩
      rw [Mem.write_next _ _ _ _ hw1]; simp
    rintro ⟨st⟩ mc ⟨k, hkl, hst, hit, hcs, hnc⟩ hR
    have hkc : Keeps m mc := by cxx_kept
    have hfr := hkc.val
    have hwfc := hkc.wf
    have hvc := vectorAt_frame hx hwf hfr
    have hdc : vectorData mc (.loc tb (tp ++ [0])) d :=
      vectorData_frame hd (fun b hb => by simp [Ptr.block] at hb; subst hb; exact hfr _ htb)
    first
      | refine iter_test hwfc hvc hdc (by simpa using hkl) hit _ _ _ (fun M hnM hkMc => ?_)
      | refine iter_test_eq hwfc hvc hdc (by simpa using hkl) hit _ _ _ (fun M hnM hkMc => ?_)
    have hkM : Keeps m M := by cxx_kept
    have hMm := hkM.val
    by_cases hk0 : k = 0
    · subst hk0
      simp only [ne_eq, not_true_eq_false, decide_false, decide_true, Bool.not_true, ite_true]
      cxx_vcgen
      have hlt : st.toNat < 2 ^ W := by rw [hst]; exact Nat.lt_trans (Nat.mod_lt _ hopos) other.isLt
      refine ⟨by cxx_kept, fun _ => ⟨by rw [hkMc.val _ (by cxx_omega)]; exact hcs, ?_, hkM.deallocate (Nat.le_refl _) (by cxx_omega)⟩⟩
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hlt, hst, List.drop_zero]
    · simp only [ne_eq, hk0, not_false_eq_true, decide_true, decide_false, Bool.not_false]
      cxx_vcgen [reverse_iterator.deref, reverse_iterator.increment, reverse_iterator.inc, reverse_iterator.base]
      simp only [Ptr.field_loc, List.nil_append]
      have hitM : M.read (.loc m.next [0]) = some (.ptr (d.offset (k : Int))) := by
        rw [Mem.read_of_val_eq (hkMc.val _ (by cxx_omega))]; exact hit
      have hA : arrayAt M d xs := vectorAt_arrayAt (vectorAt_frame hx hwf hMm)
        (vectorData_frame hd (fun b hb => by simp [Ptr.block] at hb; subst hb; exact hMm _ htb)) (by cxx_omega)
      have hj : ((k : Int) + -1) = ((k - 1 : Nat) : Int) := by cxx_omega
      have hxr := read_offset_arrayAt hA (k - 1) (by cxx_omega)
      refine ⟨by simp, by decide, _, hitM, _, rfl, ?_⟩
      rw [wp_ptrAdd_offset_arrayAt hA k (-1) (by cxx_omega) (by cxx_omega), hj]
      refine ⟨_, hxr, _, Storable.ofVal_toVal _, setWidth_ne_zero (by decide) other hopos, _, hitM, _, rfl, ?_⟩
      rw [wp_ptrAdd_offset_arrayAt hA k (-1) (by cxx_omega) (by cxx_omega), hj]
      obtain ⟨m', hw⟩ := Mem.write_exists M m.next [0] (Storable.toVal (d.offset ((k - 1 : Nat) : Int))) _ hitM
      have hr' := Mem.read_write_same _ _ _ _ _ hw
      have hlt : st.toNat < other.toNat := by rw [hst]; exact Nat.mod_lt _ hopos
      refine ⟨m', hw, by cxx_kept, ⟨k - 1, by cxx_omega, ?_, hr', Mem.val_isSome_of_read hr',
        by rw [Mem.write_next _ _ _ _ hw]; cxx_omega⟩, ?_⟩
      · refine (wide_step (w := W) (by decide) st _ other hlt).1.trans ?_
        rw [value_drop_pred xs k (by cxx_omega) hkl, horner_mod, hst]
      · rw [hr', hit]
        obtain ⟨b, pre, j, es, hde, -⟩ := hA
        show (d.offset ((k - 1 : Nat) : Int)).lastIndex < (d.offset (k : Int)).lastIndex
        rw [hde, Ptr.offset_elem, Ptr.offset_elem]
        simp [Ptr.lastIndex]
        cxx_omega
  · simp only [Ptr.field_loc]
    refine wp_vector_end (vectorAt_allocate hx hwf _) _ _ (fun d' hd' => ?_)
    rw [← vectorData_unique (vectorData_allocate hx hwf hd _) hd']
    simp only [reverse_iterator.ctor, wp_storeVal]
    refine exists_write_fresh (fun m1 hw1 => ?_)
    simp only [List.length_map] at hw1 ⊢
    have hr1 := Mem.read_write_same _ _ _ _ _ hw1
    have hk1 : Keeps m m1 := by cxx_kept
    apply wp_forever_rel (KeepsExcept (· = m.next)) (fun h₁ h₂ => h₁.trans h₂ fun _ _ h => h) _ _ (fun ⟨st⟩ mc => ∃ k, k ≤ xs.length ∧ st.toNat = value (xs.drop k) % other.toNat ∧
        mc.read (.loc m.next [0]) = some (.ptr (d.offset (k : Int))) ∧ (mc.val m.next).isSome ∧
        m.next + 1 ≤ mc.next)
      (fun _ mc => match mc.read (.loc m.next [0]) with
        | some (.ptr p) => p.lastIndex
        | _ => 0) _ _ _ (KeepsExcept.refl _ hk1.wf)
    · refine ⟨xs.length, Nat.le_refl _, by simp [value], read_field0 hr1, Mem.val_isSome_of_read hr1, ?_⟩
      rw [Mem.write_next _ _ _ _ hw1]; simp
    rintro ⟨st⟩ mc ⟨k, hkl, hst, hit, hcs, hnc⟩ hR
    have hkc : Keeps m mc := by cxx_kept
    have hfr := hkc.val
    have hwfc := hkc.wf
    have hvc := vectorAt_frame hx hwf hfr
    have hdc : vectorData mc (.loc tb (tp ++ [0])) d :=
      vectorData_frame hd (fun b hb => by simp [Ptr.block] at hb; subst hb; exact hfr _ htb)
    first
      | refine iter_test hwfc hvc hdc (by simpa using hkl) hit _ _ _ (fun M hnM hkMc => ?_)
      | refine iter_test_eq hwfc hvc hdc (by simpa using hkl) hit _ _ _ (fun M hnM hkMc => ?_)
    have hkM : Keeps m M := by cxx_kept
    have hMm := hkM.val
    by_cases hk0 : k = 0
    · subst hk0
      simp only [ne_eq, not_true_eq_false, decide_false, decide_true, Bool.not_true, ite_true]
      cxx_vcgen
      refine ⟨by cxx_kept, fun _ => ⟨by rw [hkMc.val _ (by cxx_omega)]; exact hcs, ?_, hkM.deallocate (Nat.le_refl _) (by cxx_omega)⟩⟩
      rw [hst, List.drop_zero]
    · simp only [ne_eq, hk0, not_false_eq_true, decide_true, decide_false, Bool.not_false]
      cxx_vcgen [reverse_iterator.deref, reverse_iterator.increment, reverse_iterator.inc, reverse_iterator.base]
      simp only [Ptr.field_loc, List.nil_append]
      have hitM : M.read (.loc m.next [0]) = some (.ptr (d.offset (k : Int))) := by
        rw [Mem.read_of_val_eq (hkMc.val _ (by cxx_omega))]; exact hit
      have hA : arrayAt M d xs := vectorAt_arrayAt (vectorAt_frame hx hwf hMm)
        (vectorData_frame hd (fun b hb => by simp [Ptr.block] at hb; subst hb; exact hMm _ htb)) (by cxx_omega)
      have hj : ((k : Int) + -1) = ((k - 1 : Nat) : Int) := by cxx_omega
      have hxr := read_offset_arrayAt hA (k - 1) (by cxx_omega)
      refine ⟨_, hitM, _, rfl, ?_⟩
      rw [wp_ptrAdd_offset_arrayAt hA k (-1) (by cxx_omega) (by cxx_omega), hj]
      refine ⟨_, hxr, _, Storable.ofVal_toVal _, by simp, by decide, by simp, by decide, h0, by simp, by decide, h0,
        _, hitM, _, rfl, ?_⟩
      rw [wp_ptrAdd_offset_arrayAt hA k (-1) (by cxx_omega) (by cxx_omega), hj]
      obtain ⟨m', hw⟩ := Mem.write_exists M m.next [0] (Storable.toVal (d.offset ((k - 1 : Nat) : Int))) _ hitM
      have hr' := Mem.read_write_same _ _ _ _ _ hw
      have hlt : st.toNat < other.toNat := by rw [hst]; exact Nat.mod_lt _ hopos
      refine ⟨m', hw, by cxx_kept, ⟨k - 1, by cxx_omega, ?_, hr', Mem.val_isSome_of_read hr',
        by rw [Mem.write_next _ _ _ _ hw]; cxx_omega⟩, ?_⟩
      · refine (narrow_step (w := W) (by decide) st _ other _ (by decide) hlt (Nat.le_trans (le_of_not_ult _ _ hnarrow)
          (by decide))).trans ?_
        rw [value_drop_pred xs k (by cxx_omega) hkl, horner_mod, hst]
      · rw [hr', hit]
        obtain ⟨b, pre, j, es, hde, -⟩ := hA
        show (d.offset ((k - 1 : Nat) : Int)).lastIndex < (d.offset (k : Int)).lastIndex
        rw [hde, Ptr.offset_elem, Ptr.offset_elem]
        simp [Ptr.lastIndex]
        cxx_omega

/-- **`x % other`** for `other = 0`: throws `std::invalid_argument`: the exception object is the only new block and
no existing block changes. -/
theorem mod_digit_throws_zero (tb : Nat) (tp : List Nat) (m : Mem) (hwf : m.wf) (Q : BitVec W → Mem → Prop)
    (E : Exn → Mem → Prop)
    (hE : ∀ e m', e.type = "std::invalid_argument" → m'.wf → m'.next = m.next + 1 →
      (∀ b, b < m.next → m'.val b = m.val b) → E e m') :
    wp (Cpp.yabil.bigint.BigInt.«operator%(bigint_base_t) const» (.loc tb tp) 0) Q E m := by
  unfold Cpp.yabil.bigint.BigInt.«operator%(bigint_base_t) const»
  simp only [beq_self_eq_true, ite_true]
  exact wp_throw_invalid_argument_frame _ _ _ _ _ hwf hE

end ModDigitProofs
