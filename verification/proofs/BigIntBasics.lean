/-
What the proofs about `BigInt` share: normalized limb arrays, the comparison `abs_lower` (proved on
the real `impl::abs_lower` and `BigInt::abs_lower`), and a `BigInt` object in memory with the
integer it stands for, with the frames that keep such objects (`bigIntAt_frame`, `StoreIn`, `ObjIn`) and the facts
about the number of limbs a value needs.
-/
import Gen.Bigint
import CxxTactic
import Limbs

open Cxx CxxStd

namespace BigIntBasics

open Limbs

theorem toNat_ofNat_lt {w n : Nat} (h : n < 2 ^ w) : (BitVec.ofNat w n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

/-! ## Normalized arrays -/

/-- The class invariant: no zero most significant limb. -/
def Normalized (l : List (BitVec W)) : Prop := l.getLast? ≠ some 0

theorem value_append {w : Nat} (p q : List (BitVec w)) : value (p ++ q) = value p + 2 ^ (w * p.length) * value q := by
  induction p with
  | nil => simp [value]
  | cons x p ih =>
    simp only [List.cons_append, value, ih, List.length_cons]
    rw [Nat.mul_succ, Nat.pow_add, Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm (2 ^ w) (2 ^ (w * p.length))]
    cxx_omega

theorem value_eq_zero_of_all_zero {w : Nat} (l : List (BitVec w)) (h : ∀ x ∈ l, x = 0) : value l = 0 := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [value, h x (by simp), ih (fun y hy => h y (by simp [hy]))]
    simp

/-! ## `abs_lower`

Comparing numbers stored as limbs: by length, then by `CxxStd.lexLt` on the most significant limbs first. -/

theorem value_singleton {w : Nat} (x : BitVec w) : value [x] = x.toNat := by simp [value]

/-- A normalized, non-empty array is worth at least `2^(W·(length - 1))`. -/
theorem pow_le_val (l : List (BitVec W)) (hn : Normalized l) (hne : l ≠ []) :
    2 ^ (W * (l.length - 1)) ≤ value l := by
  have hl := List.dropLast_concat_getLast hne
  have hlast : l.getLast hne ≠ 0 := by
    intro h; apply hn; rw [List.getLast?_eq_some_getLast hne, h]
  have hpos : 0 < (l.getLast hne).toNat := by
    rcases Nat.eq_zero_or_pos (l.getLast hne).toNat with h | h
    · exact absurd (BitVec.toNat_inj.mp (by simpa using h)) hlast
    · exact h
  have hlen : l.dropLast.length = l.length - 1 := List.length_dropLast
  conv => rhs; rw [← hl]
  rw [value_append, value_singleton, hlen]
  have := Nat.le_mul_of_pos_right (2 ^ (W * (l.length - 1))) hpos
  cxx_omega

/-- A shorter array is worth less than a longer normalized one. -/
theorem value_lt_of_length_lt (a b : List (BitVec W)) (hb : Normalized b) (h : a.length < b.length) :
    value a < value b := by
  have hne : b ≠ [] := by intro e; simp [e] at h
  have h1 := value_lt a
  have h2 := pow_le_val b hb hne
  have h3 : 2 ^ (W * a.length) ≤ 2 ^ (W * (b.length - 1)) :=
    Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by cxx_omega))
  cxx_omega

theorem value_reverse_cons (x : BitVec W) (xs : List (BitVec W)) :
    value (x :: xs).reverse = value xs.reverse + 2 ^ (W * xs.length) * x.toNat := by
  rw [List.reverse_cons, value_append, value_singleton, List.length_reverse]

/-- Comparing two numbers by their most significant digit first. -/
theorem lt_iff_msd {P s t x y : Nat} (hs : s < P) (ht : t < P) :
    s + P * x < t + P * y ↔ x < y ∨ (x = y ∧ s < t) := by
  constructor
  · intro h
    rcases Nat.lt_trichotomy x y with hxy | hxy | hxy
    · exact Or.inl hxy
    · subst hxy; exact Or.inr ⟨rfl, by cxx_omega⟩
    · have : P * (y + 1) ≤ P * x := Nat.mul_le_mul_left _ hxy
      rw [Nat.mul_succ] at this
      cxx_omega
  · rintro (hxy | ⟨rfl, hst⟩)
    · have : P * (x + 1) ≤ P * y := Nat.mul_le_mul_left _ hxy
      rw [Nat.mul_succ] at this
      cxx_omega
    · cxx_omega

/-- `std::lexicographical_compare` with `<` on the reversed (most significant first) limbs of two
arrays of equal length is `<` on their values. -/
theorem lex_iff_val_lt (p q : List (BitVec W)) (h : p.length = q.length) :
    lexLt (fun x y => BitVec.ult x y) p q = true ↔ value p.reverse < value q.reverse := by
  induction p generalizing q with
  | nil =>
    cases q with
    | nil => simp [lexLt, value]
    | cons _ _ => simp at h
  | cons x xs ih =>
    cases q with
    | nil => simp at h
    | cons y ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      rw [value_reverse_cons, value_reverse_cons, h, Nat.add_comm (value xs.reverse), Nat.add_comm (value ys.reverse)]
      have hs := value_lt xs.reverse
      have ht := value_lt ys.reverse
      rw [List.length_reverse, h] at hs
      rw [List.length_reverse] at ht
      rw [Nat.add_comm, Nat.add_comm (2 ^ (W * ys.length) * y.toNat), lt_iff_msd hs ht, ← ih ys h]
      simp only [lexLt, BitVec.ult, decide_eq_true_eq]
      by_cases hxy : x.toNat < y.toNat
      · simp [hxy]
      · by_cases hyx : y.toNat < x.toNat
        · simp [hxy, hyx]; cxx_omega
        · have : x = y := BitVec.toNat_inj.mp (by cxx_omega)
          subst this
          simp

/-- The value `impl::abs_lower(a, b)` returns: `a.size() < b.size()`, or the sizes are equal and
`std::lexicographical_compare` of the reversed limbs. -/
def absLowerB (xs ys : List (BitVec W)) : Bool :=
  decide (xs.length < ys.length) || (decide (xs.length = ys.length) &&
    lexLt (fun x y => BitVec.ult x y) xs.reverse ys.reverse)

/-- `abs_lower` is `<` on values for normalized arrays. -/
theorem absLowerB_iff (a b : List (BitVec W)) (ha : Normalized a) (hb : Normalized b) :
    absLowerB a b = true ↔ value a < value b := by
  unfold absLowerB
  rcases Nat.lt_trichotomy a.length b.length with h | h | h
  · simp [h, value_lt_of_length_lt a b hb h]
  · have e := lex_iff_val_lt a.reverse b.reverse (by simp [h])
    simp only [List.reverse_reverse] at e
    simp [h, e]
  · have := value_lt_of_length_lt b a ha h
    simp only [decide_eq_true_eq, Bool.or_eq_true, Bool.and_eq_true]
    constructor
    · rintro (h' | ⟨h', _⟩) <;> cxx_omega
    · intro h'; cxx_omega

/-- **`impl::abs_lower(a, b)`** for spans `a` and `b`: returns `absLowerB`. The memory it allocates
(four reverse iterators) is freed; no existing block changes. -/
theorem impl_abs_lower_correct (a b da db : Ptr) (xs ys : List (BitVec W)) (m : Mem) (hwf : m.wf)
    (ha : spanAt 64 m a da xs) (hb : spanAt 64 m b db ys) :
    wpOk (Cpp.yabil.bigint.impl.abs_lower a b) (fun r m' => r = absLowerB xs ys ∧ Keeps m m') m := by
  cxx_vcgen [Cpp.yabil.bigint.impl.abs_lower, CxxStd.reverse_iterator.ctor, CxxStd.reverse_iterator.base]
  rw [wp_span_size ha, wp_span_size hb]
  have hxl := ha.2.1
  have hyl := hb.2.1
  have hult : (BitVec.ofNat 64 xs.length).ult (BitVec.ofNat 64 ys.length) = decide (xs.length < ys.length) := by
    simp only [BitVec.ult, toNat_ofNat_lt hxl, toNat_ofNat_lt hyl]
  have heq : (BitVec.ofNat 64 xs.length == BitVec.ofNat 64 ys.length) = decide (xs.length = ys.length) := by
    by_cases h : xs.length = ys.length
    · simp [h]
    · have : BitVec.ofNat 64 xs.length ≠ BitVec.ofNat 64 ys.length := fun e => h (by
        have := congrArg BitVec.toNat e; rwa [toNat_ofNat_lt hxl, toNat_ofNat_lt hyl] at this)
      simp [h, this]
  rw [hult]
  rcases Nat.lt_or_ge xs.length ys.length with hlt | hge
  · simp only [hlt, decide_true, Bool.true_eq_false, false_implies, true_and, true_implies]
    simp [absLowerB, hlt, Keeps.refl hwf]
  · simp only [show ¬ xs.length < ys.length by cxx_omega, decide_false, true_implies, Bool.false_eq_true,
      false_implies, and_true]
    rw [wp_span_size ha, wp_span_size hb, heq]
    by_cases he : xs.length = ys.length
    · simp only [he, decide_true, true_implies, Bool.true_eq_false, false_implies, and_true]
      refine ⟨⟨?_, by simp⟩, by simp⟩
      refine (wp_span_end (spanAt_frame ha hwf (fun b hb => ?_)) _ _).mpr ?_
      · cxx_frame
      cxx_mem
      refine (wp_span_begin (spanAt_frame ha hwf (fun b hb => ?_)) _ _).mpr ?_
      · cxx_frame
      cxx_mem
      refine (wp_span_end (spanAt_frame hb hwf (fun b hb => ?_)) _ _).mpr ?_
      · cxx_frame
      cxx_mem
      refine (wp_span_begin (spanAt_frame hb hwf (fun b hb => ?_)) _ _).mpr ?_
      · cxx_frame
      cxx_mem
      refine wp_lexicographical_compare_rev (fun x y : BitVec W => BitVec.ult x y) _ da db xs ys _
        (fun hpos => arrayAt_congr (ha.2.2 hpos) (fun b hb => ?_))
        (fun hpos => arrayAt_congr (hb.2.2 hpos) (fun b hb' => ?_)) (fun i j hi hj => ?_) (fun i j hi hj => ?_) ?_
        _ _ ?_
      · have := arrayAt_blk_lt (ha.2.2 hpos) hwf b hb; cxx_frame
      · have := arrayAt_blk_lt (hb.2.2 hpos) hwf b hb'; cxx_frame
      · cxx_vcgen [CxxStd.algorithm.lessU]
        refine ⟨_, read_offset_arrayAt (arrayAt_congr (ha.2.2 (by cxx_omega)) (fun b hb => ?_)) i hi, xs[i], by simp, _,
          read_offset_arrayAt (arrayAt_congr (hb.2.2 (by cxx_omega)) (fun b hb' => ?_)) j hj, ys[j], by simp, rfl⟩
        · have := arrayAt_blk_lt (ha.2.2 (by cxx_omega)) hwf b hb; cxx_frame
        · have := arrayAt_blk_lt (hb.2.2 (by cxx_omega)) hwf b hb'; cxx_frame
      · cxx_vcgen [CxxStd.algorithm.lessU]
        refine ⟨_, read_offset_arrayAt (arrayAt_congr (hb.2.2 (by cxx_omega)) (fun b hb' => ?_)) j hj, ys[j], by simp, _,
          read_offset_arrayAt (arrayAt_congr (ha.2.2 (by cxx_omega)) (fun b hb => ?_)) i hi, xs[i], by simp, rfl⟩
        · have := arrayAt_blk_lt (hb.2.2 (by cxx_omega)) hwf b hb'; cxx_frame
        · have := arrayAt_blk_lt (ha.2.2 (by cxx_omega)) hwf b hb; cxx_frame
      · refine ok_checkStrictWeakOrderAt_lessU_rev da db xs ys _
          (fun hpos => arrayAt_congr (ha.2.2 hpos) (fun b hb => ?_))
          (fun hpos => arrayAt_congr (hb.2.2 hpos) (fun b hb' => ?_))
        · have := arrayAt_blk_lt (ha.2.2 hpos) hwf b hb; cxx_frame
        · have := arrayAt_blk_lt (hb.2.2 hpos) hwf b hb'; cxx_frame
      · refine ⟨by simp, by simp, by simp, by simp, by simp [absLowerB, he], by cxx_wf, by simp; cxx_omega,
          fun b' hb' => ?_, fun _ _ => rfl, rfl, rfl, rfl⟩
        have h0 : b' ≠ m.next := by cxx_omega
        have h1' : b' ≠ m.next + 1 := by cxx_omega
        have h2' : b' ≠ m.next + 1 + 1 := by cxx_omega
        have h3 : b' ≠ m.next + 1 + 1 + 1 := by cxx_omega
        simp [h0, h1', h2', h3, Mem.val_setVal, Mem.val_allocate]
    · simp only [he, decide_false, Bool.false_eq_true, false_implies, true_implies, true_and]
      simp [absLowerB, he, show ¬ xs.length < ys.length by cxx_omega, Keeps.refl hwf]

/-- The body of `BigInt::abs_lower` and `BigInt::abs_greater`: make spans of the two objects'
limb vectors (`S`, the span class value, in fresh blocks), call `f` on them, free the spans. -/
theorem spans_call_correct (S : Val)
    (f : Ptr → Ptr → CxxM Bool) (F : List (BitVec W) → List (BitVec W) → Bool)
    (hf : ∀ a b da db xs ys m, m.wf → spanAt 64 m a da xs → spanAt 64 m b db ys →
      wpOk (f a b) (fun r m' => r = F xs ys ∧ Keeps m m') m)
    (tb : Nat) (tp : List Nat) (ob : Nat) (op : List Nat) (xs ys : List (BitVec W))
    (m : Mem) (hwf : m.wf) (hx : vectorAt 64 m (.loc tb (tp ++ [0])) (xs.map Storable.toVal))
    (hy : vectorAt 64 m (.loc ob (op ++ [0])) (ys.map Storable.toVal)) :
    wpOk (do
      let t1 ← alloc S
      span.ctor_vector 64 t1 (Ptr.field (.loc tb tp) 0)
      let t3 ← alloc S
      span.ctor_vector 64 t3 (Ptr.field (.loc ob op) 0)
      let t4 ← f t1 t3
      free t3
      free t1
      return t4) (fun r m' => r = F xs ys ∧ Keeps m m') m := by
  cxx_vcgen
  simp only [Ptr.field_loc]
  obtain ⟨dx, hdx⟩ := vectorAt_data hx
  obtain ⟨dy, hdy⟩ := vectorAt_data hy
  have hdxl := vectorData_blk_lt hx hdx hwf
  have hdyl := vectorData_blk_lt hy hdy hwf
  have htb : tb < m.next := by obtain ⟨_, _, he, h⟩ := vectorAt_blk_lt hx hwf; simp at he; cxx_omega
  have hob : ob < m.next := by obtain ⟨_, _, he, h⟩ := vectorAt_blk_lt hy hwf; simp at he; cxx_omega
  refine wp_span_ctor_vector m.next [] _ xs _ (vectorAt_allocate hx hwf _) _
    (by simp [Mem.read_loc]; rfl) (fun d hd e => ?_) _ _ ?_
  · rw [vectorData_unique hd (vectorData_allocate hx hwf hdx _)] at e
    have := hdxl _ e; cxx_omega
  intro m1 d1 hs1 hd1 hc1
  have hf1 := hc1.val_ne
  have hwf1 := hc1.wf (Mem.wf_allocate hwf _)
  have hn1 := hc1.next_eq
  have k1 : Keeps m m1 := by cxx_kept
  have hf1' : ∀ b, b < m.next → m1.val b = m.val b := fun b hb => by
    rw [hf1 b (by cxx_omega)]; simp [Mem.val_allocate, show b ≠ m.next by cxx_omega]
  have hy1 := vectorAt_frame hy hwf hf1'
  have hdy1 := vectorData_frame hdy (fun b hb => by simp [Ptr.block] at hb; subst hb; exact hf1' _ hob)
  simp only [Mem.allocate_next] at hn1
  refine wp_span_ctor_vector m1.next [] _ ys _ (vectorAt_allocate hy1 hwf1 _) _
    (by simp [Mem.read_loc]; rfl) (fun d hd e => ?_) _ _ ?_
  · rw [vectorData_unique hd (vectorData_allocate hy1 hwf1 hdy1 _)] at e
    have := hdyl _ e; cxx_omega
  intro m2 d2 hs2 hd2 hc2
  have hf2 := hc2.val_ne
  have hwf2 := hc2.wf (Mem.wf_allocate hwf1 _)
  have hn2 := hc2.next_eq
  have k2 : Keeps m m2 := by cxx_kept
  simp only [Mem.allocate_next] at hn2
  have hs1' : spanAt 64 m2 (.loc m.next []) d1 xs := spanAt_congr hs1
    (fun b hb => by simp [Ptr.block] at hb; subst hb; rw [hf2 _ (by cxx_omega)]; simp [Mem.val_allocate]; cxx_omega)
    (fun hpos b hb => by
      have := arrayAt_blk_lt (hs1.2.2 hpos) hwf1 b hb
      rw [hf2 _ (by cxx_omega)]; simp [Mem.val_allocate]; cxx_omega)
  refine wp_consequence (fun r m3 h => ?_) (fun _ _ h => h.elim)
    (hf _ _ d1 d2 xs ys m2 hwf2 hs1' hs2)
  obtain ⟨hr, k3⟩ := h
  have hn3 := k3.next_le
  refine ⟨?_, ?_, hr, ((k2.trans k3).deallocate (by cxx_omega) (by cxx_omega)).deallocate (by cxx_omega) (by simp; cxx_omega)⟩
  · rw [k3.val _ (by cxx_omega)]; exact Mem.val_isSome_of_read hs2.1
  · simp only [Mem.val_deallocate, show m.next ≠ m1.next by cxx_omega, ite_false]
    rw [k3.val _ (by cxx_omega), hf2 _ (by cxx_omega)]
    simp only [Mem.val_allocate, show m.next ≠ m1.next by cxx_omega, ite_false]
    exact Mem.val_isSome_of_read hs1.1

/-- **`BigInt::abs_lower(other)`** on objects whose vectors hold `xs` and `ys`: returns `absLowerB`.
The two spans it makes are freed; no existing block changes. -/
theorem abs_lower_correct (tb : Nat) (tp : List Nat) (ob : Nat) (op : List Nat) (xs ys : List (BitVec W))
    (m : Mem) (hwf : m.wf) (hx : vectorAt 64 m (.loc tb (tp ++ [0])) (xs.map Storable.toVal))
    (hy : vectorAt 64 m (.loc ob (op ++ [0])) (ys.map Storable.toVal)) :
    wpOk (Cpp.yabil.bigint.BigInt.abs_lower (.loc tb tp) (.loc ob op)) (fun r m' => r = absLowerB xs ys ∧
      Keeps m m') m := by
  unfold Cpp.yabil.bigint.BigInt.abs_lower
  exact spans_call_correct _ _ absLowerB impl_abs_lower_correct tb tp ob op xs ys m hwf hx hy

/-! ## The `BigInt` object -/

/-- The integer a `BigInt` with limbs `xs` and sign byte `s` stands for (`Sign::Plus` is 0,
`Sign::Minus` is 1). -/
def toInt (xs : List (BitVec W)) (s : BitVec 8) : Int := if s = 1 then -(value xs : Int) else value xs

/-- The canonical form `normalize()` produces: no zero most
significant limb, zero is `Plus`, and the sign is one of the two enumerators. -/
def WellFormed (xs : List (BitVec W)) (s : BitVec 8) : Prop :=
  Normalized xs ∧ (xs = [] → s = 0) ∧ (s = 0 ∨ s = 1)

/-- The `BigInt` object at `(b, p)` holds the limbs `xs` and the sign byte `s`. -/
def bigIntAt (m : Mem) (b : Nat) (p : List Nat) (xs : List (BitVec W)) (s : BitVec 8) : Prop :=
  vectorAt 64 m (.loc b (p ++ [0])) (xs.map Storable.toVal) ∧ m.read (.loc b (p ++ [1])) = some (.bv 8 s)

theorem toInt_ofSign (xs : List (BitVec W)) (s : BitVec 8) (hs : s = 0 ∨ s = 1) :
    toInt xs s = if s = 0 then (value xs : Int) else -(value xs : Int) := by
  rcases hs with rfl | rfl <;> simp [toInt]

theorem val_of_read_nil {m : Mem} {b : Nat} {v : Val} (h : m.read (.loc b []) = some v) : m.val b = some v := by
  rw [Mem.read_loc] at h
  cases hv : m.val b <;> simp_all [Val.get]

/-- A normalized array is empty exactly when its value is 0. -/
theorem eq_nil_iff_val_eq_zero (l : List (BitVec W)) (hn : Normalized l) : l = [] ↔ value l = 0 := by
  refine ⟨fun h => by simp [h, value], fun h => Classical.byContradiction fun hne => ?_⟩
  have := pow_le_val l hn hne
  have := Nat.two_pow_pos (W * (l.length - 1))
  cxx_omega

/-- An object holds a value when one of its subobjects does (for `checkObject` before member calls). -/
theorem read_of_read_append {m : Mem} {b : Nat} {p q : List Nat} {v : Val} (h : m.read (.loc b (p ++ q)) = some v) :
    ∃ v', m.read (.loc b p) = some v' := by
  rw [Mem.read_loc, Option.bind_eq_some_iff] at h
  obtain ⟨vb, hvb, hg⟩ := h
  rw [Val.get_append, Option.bind_eq_some_iff] at hg
  obtain ⟨v', hv', _⟩ := hg
  exact ⟨v', by rw [Mem.read_loc, hvb]; exact hv'⟩

/-- A `BigInt` object is an object (`checkObject` before its member calls). -/
theorem bigIntAt_obj {m : Mem} {b : Nat} {p : List Nat} {xs : List (BitVec W)} {s : BitVec 8}
    (h : bigIntAt m b p xs s) : ∃ v, m.read (.loc b p) = some v :=
  read_of_read_append h.2

/-- The object holding a vector member at field 0 is an object. -/
theorem vectorAt_obj {w : Nat} {m : Mem} {b : Nat} {p : List Nat} {l : List Val}
    (h : vectorAt w m (.loc b (p ++ [0])) l) : ∃ v, m.read (.loc b p) = some v := by
  obtain ⟨_, _, hr, _⟩ := h
  exact read_of_read_append hr

/-- A path along which a value reads does not step past the end of an array. -/
theorem passesEnd_of_get : ∀ (u : Val) (x : List Nat) {v : Val}, u.get x = some v → u.passesEnd x = false
  | _, [], _, _ => Val.passesEnd_nil _
  | .struct fs, i :: x, v, h => by
    simp only [Val.get] at h
    simp only [Val.passesEnd]
    cases hi : fs[i]? with
    | none => rfl
    | some f => rw [hi] at h; exact passesEnd_of_get f x h
  | .array es, i :: x, v, h => by
    simp only [Val.get] at h
    simp only [Val.passesEnd]
    cases hi : es[i]? with
    | none => rw [hi] at h; exact absurd h (by simp)
    | some e => rw [hi] at h; exact passesEnd_of_get e x h
  | .union a u, i :: x, v, h => by
    simp only [Val.get] at h
    simp only [Val.passesEnd]
    split
    · rename_i hia; rw [if_pos hia] at h; exact passesEnd_of_get u x h
    · rfl
  | .bv _ _, _ :: _, _, h => by simp [Val.get] at h
  | .ptr _, _ :: _, _, h => by simp [Val.get] at h
  | .indeterminate, _ :: _, _, h => by simp [Val.get] at h

/-- `p == q` for two objects that are in different blocks or are the same object. -/
theorem wp_ptrEq_objects {m : Mem} {b c : Nat} {x y : List Nat} (hu : ∃ u, m.read (.loc b x) = some u)
    (hv : ∃ v, m.read (.loc c y) = some v) (h : b ≠ c ∨ x = y) (Q : Bool → Mem → Prop) (E : Exn → Mem → Prop) :
    wp (Cxx.ptrEq (.loc b x) (.loc c y)) Q E m ↔ Q (Ptr.loc b x == Ptr.loc c y) m := by
  by_cases he : b = c ∧ x = y
  · obtain ⟨rfl, rfl⟩ := he
    simp
  · have hbc : b ≠ c := by
      rcases h with h | h
      · exact h
      · exact fun e => he ⟨e, h⟩
    obtain ⟨u, hu⟩ := hu
    obtain ⟨v, hv⟩ := hv
    obtain ⟨U, hU, hgu⟩ := Mem.read_nil_of_read hu
    obtain ⟨V, hV, hgv⟩ := Mem.read_nil_of_read hv
    have hne : Ptr.loc b x ≠ Ptr.loc c y := fun e => by cases e; exact hbc rfl
    unfold wp Cxx.ptrEq
    simp only [hne, ite_false, hU, hV, ne_eq, hbc, not_false_eq_true, ite_true, passesEnd_of_get U x hgu,
      passesEnd_of_get V y hgv, Bool.or_false, Bool.false_eq_true]
    have : (Ptr.loc b x == Ptr.loc c y) = false := by simp [hbc]
    rw [this]

/-- `v.clear()` of an empty vector without storage at `(b, p)`: it reads the same afterwards, and only the object
changes. -/
theorem wp_vector_clear_empty {M : Mem} {b : Nat} {p : List Nat}
    (hr : M.read (.loc b p) = some (.struct [.ptr .null, .bv 64 0, .bv 64 0])) (Q : Unit → Mem → Prop)
    (E : Exn → Mem → Prop)
    (hq : ∀ M', M'.read (.loc b p) = some (.struct [.ptr .null, .bv 64 0, .bv 64 0]) →
      ChangesOnly (.loc b p) M M' → Q () M') :
    wp (vector.clear 64 Val.indeterminate (.loc b p)) Q E M := by
  unfold vector.clear
  rw [wp_bind]
  refine wp_vector_fields (vectorAt_empty_of_read hr) _ _ (fun d c hr' _ _ _ => ?_)
  rw [hr] at hr'
  obtain rfl : d = .null := by simp at hr'; exact hr'.1.symm
  unfold vector.truncate
  exact wp_vector_setSize 0 hr Q E hq

/-- `d + i == d + j` for two positions of a range at `d` (each an element or one past the last; any `d`
for an empty range, as the null data pointer of an empty vector), as a range-for loop compares its iterators. -/
theorem wp_ptrEq_range {α : Type} [Storable α] {m : Mem} {d : Ptr} {l : List α} (h : 0 < l.length → arrayAt m d l)
    (i j : Nat) (hi : i ≤ l.length) (hj : j ≤ l.length) (Q : Bool → Mem → Prop) (E : Exn → Mem → Prop) :
    wp (Cxx.ptrEq (d.offset (i : Int)) (d.offset (j : Int))) Q E m ↔ Q (decide (i = j)) m := by
  by_cases hl : 0 < l.length
  · exact wp_ptrEq_offset_arrayAt (h hl) i j hi hj Q E
  · obtain rfl : i = 0 := by cxx_omega
    obtain rfl : j = 0 := by cxx_omega
    simp

/-- A `BigInt` object survives a memory change that keeps its block and its storage. -/
theorem bigIntAt_congr {M M' : Mem} {zb : Nat} {p : List Nat} {zs : List (BitVec W)} {s : BitVec 8}
    (h : bigIntAt M zb p zs s) (hb : M'.val zb = M.val zb)
    (hd : ∀ d, vectorData M (.loc zb (p ++ [0])) d → ∀ b, d.block = some b → M'.val b = M.val b) :
    bigIntAt M' zb p zs s := by
  obtain ⟨d, hdd⟩ := vectorAt_data h.1
  refine ⟨vectorAt_congr h.1 hdd (fun b hb' => ?_) (hd d hdd), ?_⟩
  · simp [Ptr.block] at hb'; subst hb'; exact hb
  · rw [Mem.read_of_val_eq hb]; exact h.2

/-- A `BigInt` object of `m` is the same in a memory that has the blocks of `m` unchanged. -/
theorem bigIntAt_frame {m m' : Mem} {b : Nat} {p : List Nat} {xs : List (BitVec W)} {s : BitVec 8}
    (h : bigIntAt m b p xs s) (hwf : m.wf) (hf : ∀ b', b' < m.next → m'.val b' = m.val b') :
    bigIntAt m' b p xs s :=
  ⟨vectorAt_frame h.1 hwf hf, by rw [Mem.read_of_val_eq (hf b (Mem.blk_lt_of_read hwf h.2))]; exact h.2⟩

/-- A `BigInt` object of `m` is the same in a memory that keeps `m`. -/
@[cxx_keep] theorem bigIntAt_keeps {m m' : Mem} {b : Nat} {p : List Nat} {xs : List (BitVec W)} {s : BitVec 8}
    (h : bigIntAt m b p xs s) (hwf : m.wf) (hk : Keeps m m') : bigIntAt m' b p xs s :=
  bigIntAt_frame h hwf hk.val

theorem alloc_val (M : Mem) (v : Val) : ∀ b, b < M.next → (M.allocate v).val b = M.val b := fun b hb => by
  simp [Mem.val_allocate, show b ≠ M.next by cxx_omega]

theorem alloc_read_old (M : Mem) (v : Val) {b : Nat} (p : List Nat) (hb : b < M.next) :
    (M.allocate v).read (.loc b p) = M.read (.loc b p) := Mem.read_of_val_eq (alloc_val M v b hb)

theorem alloc_bigint_read (M : Mem) : ∃ v0 v1, (M.allocate CppClass.yabil.bigint.BigInt.indeterminate).read
    (.loc M.next []) = some (.struct [v0, v1]) :=
  ⟨_, _, by simp [Mem.read_loc, CppClass.yabil.bigint.BigInt.indeterminate]; exact ⟨rfl, rfl⟩⟩

theorem bigint_ind_eq : ∃ v s, CppClass.yabil.bigint.BigInt.indeterminate = .struct [v, s] := ⟨_, _, rfl⟩

theorem bigint_zero_eq : ∃ v s, CppClass.yabil.bigint.BigInt.zero = .struct [v, s] := ⟨_, _, rfl⟩

theorem vectorData_iff {M M' : Mem} {tb : Nat} (hk : M'.val tb = M.val tb) (p : List Nat) (d : Ptr) :
    vectorData M' (.loc tb p) d ↔ vectorData M (.loc tb p) d :=
  ⟨fun h => vectorData_frame h (fun b e => by simp [Ptr.block] at e; subst e; exact hk.symm),
    fun h => vectorData_frame h (fun b e => by simp [Ptr.block] at e; subst e; exact hk)⟩

/-- The data pointer of a vector object in an existing block survives a memory that keeps the existing blocks. -/
theorem vectorData_frame' {M M' : Mem} {b0 : Nat} {p : List Nat} {d : Ptr} (h : vectorData M (.loc b0 p) d)
    (hb0 : b0 < M.next) (hf : ∀ b, b < M.next → M'.val b = M.val b) : vectorData M' (.loc b0 p) d :=
  vectorData_frame h (fun b hb => by simp [Ptr.block] at hb; subst hb; exact hf _ hb0)

/-- Block `b` holds the storage of the limbs of the object in block `ob`. -/
def StoreIn (M : Mem) (ob b : Nat) : Prop := ∃ d, vectorData M (.loc ob ([] ++ [0])) d ∧ d.block = some b

theorem StoreIn_congr {M M' : Mem} {ob : Nat} (h : M'.val ob = M.val ob) (b : Nat) :
    StoreIn M' ob b ↔ StoreIn M ob b := by
  constructor
  · rintro ⟨d, hd, hb⟩
    exact ⟨d, vectorData_frame hd (fun b' e => by simp [Ptr.block] at e; subst e; exact h.symm), hb⟩
  · rintro ⟨d, hd, hb⟩
    exact ⟨d, vectorData_frame hd (fun b' e => by simp [Ptr.block] at e; subst e; exact h), hb⟩

/-- A `BigInt` object at `(b, [])` whose storage is in `[lo, hi)`. -/
def ObjIn (M : Mem) (b : Nat) (zs : List (BitVec W)) (s : BitVec 8) (lo hi : Nat) : Prop :=
  bigIntAt M b [] zs s ∧ ∀ d, vectorData M (.loc b ([] ++ [0])) d → ∀ c, d.block = some c → lo ≤ c ∧ c < hi

theorem ObjIn.keep {M M' : Mem} {b : Nat} {zs : List (BitVec W)} {s : BitVec 8} {lo hi : Nat}
    (h : ObjIn M b zs s lo hi) (hf : ∀ c, (c = b ∨ (lo ≤ c ∧ c < hi)) → M'.val c = M.val c) : ObjIn M' b zs s lo hi :=
  ⟨bigIntAt_congr h.1 (hf b (Or.inl rfl)) (fun d hd c hc => hf c (Or.inr (h.2 d hd c hc))),
    fun d hd => h.2 d ((vectorData_iff (hf b (Or.inl rfl)) _ d).1 hd)⟩

theorem keep_obj {M M' : Mem} {b : Nat} {zs : List (BitVec W)} {s : BitVec 8} (h : bigIntAt M b [] zs s)
    (hf : ∀ c, (c = b ∨ StoreIn M b c) → M'.val c = M.val c) : bigIntAt M' b [] zs s :=
  bigIntAt_congr h (hf b (Or.inl rfl)) (fun d hd c hc => hf c (Or.inr ⟨d, hd, hc⟩))

open Classical in
/-- The `other` of the Euclid loop, read from the memory (for the loop's measure). -/
noncomputable def otherVal (ob : Nat) (mc : Mem) : Nat :=
  if h : ∃ B : List (BitVec W), bigIntAt mc ob [] B 0 then value (Classical.choose h) else 0

theorem otherVal_eq {ob : Nat} {mc : Mem} {B : List (BitVec W)} (h : bigIntAt mc ob [] B 0) :
    otherVal ob mc = value B := by
  have he : ∃ B : List (BitVec W), bigIntAt mc ob [] B 0 := ⟨B, h⟩
  unfold otherVal
  rw [dif_pos he, vectorAt_unique_of (Classical.choose_spec he).1 h.1]

theorem sign_zero_of_nonneg (zs : List (BitVec W)) (sz : BitVec 8) (hw : WellFormed zs sz)
    (h : 0 ≤ toInt zs sz) : sz = 0 := by
  rcases hw.2.2 with rfl | rfl
  · rfl
  · have hv : value zs = 0 := by simp [toInt] at h; cxx_omega
    exact hw.2.1 ((eq_nil_iff_val_eq_zero zs hw.1).mpr hv)

theorem toInt_zero (zs : List (BitVec W)) : toInt zs 0 = (value zs : Int) := by simp [toInt]

theorem length_le_of_value_lt (a b : List (BitVec W)) (ha : Normalized a) (h : value a < value b) :
    a.length ≤ b.length := by
  exact Nat.le_of_not_lt fun hc => by have := value_lt_of_length_lt b a ha hc; cxx_omega

theorem length_le_of_value_le (a b : List (BitVec W)) (ha : Normalized a) (h : value a ≤ value b) :
    a.length ≤ b.length :=
  Nat.le_of_not_lt fun hc => by have := value_lt_of_length_lt b a ha hc; cxx_omega

theorem length_le_of_value_lt_pow (zs : List (BitVec W)) (hn : Normalized zs) (k : Nat) (h : value zs < 2 ^ (W * k)) :
    zs.length ≤ k := by
  refine Classical.byContradiction fun hlt => ?_
  have hne : zs ≠ [] := fun e => by simp [e] at hlt
  have h1 := pow_le_val zs hn hne
  have h2 : 2 ^ (W * k) ≤ 2 ^ (W * (zs.length - 1)) := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by cxx_omega))
  cxx_omega

/-- The magnitude of a number is its absolute value. -/
theorem natAbs_toInt (xs : List (BitVec W)) (s : BitVec 8) : (toInt xs s).natAbs = value xs := by
  unfold toInt; split <;> simp

/-- `⌊log₂⌋` of a number in limbs: the bits below the top limb, plus `⌊log₂⌋` of that limb. -/
theorem log2_val (xs : List (BitVec W)) (hn : Normalized xs) (hne : xs ≠ []) :
    (value xs).log2 = W * (xs.length - 1) + (xs.getLast hne).toNat.log2 := by
  have hl := List.dropLast_concat_getLast hne
  have hlast : xs.getLast hne ≠ 0 := by
    intro h; apply hn; rw [List.getLast?_eq_some_getLast hne, h]
  have hb : (xs.getLast hne).toNat ≠ 0 := fun h => hlast (BitVec.eq_of_toNat_eq (by simpa using h))
  have hlen : xs.dropLast.length = xs.length - 1 := List.length_dropLast
  have hlo := value_lt xs.dropLast
  rw [hlen] at hlo
  have hv : value xs = value xs.dropLast + 2 ^ (W * (xs.length - 1)) * (xs.getLast hne).toNat := by
    conv => lhs; rw [← hl]
    rw [value_append_single, hlen]
  rw [hv]
  generalize value xs.dropLast = a at hlo ⊢
  generalize (xs.getLast hne).toNat = b at hb ⊢
  generalize W * (xs.length - 1) = k at hlo ⊢
  have h1 := Nat.log2_self_le hb
  have h2 := Nat.lt_log2_self (n := b)
  rw [Nat.log2_eq_iff (by have := Nat.two_pow_pos k; have := Nat.mul_le_mul_left (2 ^ k) (Nat.one_le_iff_ne_zero.mpr hb); cxx_omega)]
  constructor
  · rw [Nat.pow_add]
    have := Nat.mul_le_mul_left (2 ^ k) h1
    cxx_omega
  · rw [show k + b.log2 + 1 = k + (b.log2 + 1) by cxx_omega, Nat.pow_add]
    have := Nat.mul_le_mul_left (2 ^ k) (Nat.succ_le_of_lt h2)
    rw [Nat.mul_succ] at this
    cxx_omega

/-- A number whose `toInt` is a natural `v` has the value `v`. -/
theorem value_eq_of_toInt {xs : List (BitVec W)} {s : BitVec 8} {v : Nat} (h : toInt xs s = v) : value xs = v := by
  unfold toInt at h; split at h <;> cxx_omega

/-! ## The 64-bit integer instances

`std::int64_t` and `std::uint64_t` are `long long` and `unsigned long long` with libc++, `long` and `unsigned long`
with libstdc++. instances.cpp instantiates `BigInt(T)`, `to<T>()` and `is<T>()` for all four types, and the
theorems about a 64-bit instance hold for both types of its signedness: a theorem takes the instance `f` with one of
these hypotheses, which its default argument proves for the instance the goal names. Each instance is selected by
its C++ signature (`cxx_fn%` with a string), which is the same with both libraries. -/

/-- `f` is `BigInt(T, Sign)` for a 64-bit unsigned `T`. -/
abbrev CtorU64 (f : Ptr → BitVec 64 → BitVec 8 → CxxM Unit) : Prop :=
  f = cxx_fn% yabil.bigint.BigInt.ctor "BigInt<unsigned long>(" ∨
    f = cxx_fn% yabil.bigint.BigInt.ctor "BigInt<unsigned long long>("

/-- `f` is `BigInt(T)` for a 64-bit signed `T`. -/
abbrev CtorI64 (f : Ptr → BitVec 64 → CxxM Unit) : Prop :=
  f = cxx_fn% yabil.bigint.BigInt.ctor "BigInt<long>(" ∨ f = cxx_fn% yabil.bigint.BigInt.ctor "BigInt<long long>("

/-- `f` is `to<T>()` for a 64-bit unsigned `T`. -/
abbrev ToU64 (f : Ptr → CxxM (BitVec 64)) : Prop :=
  f = cxx_fn% yabil.bigint.BigInt.to "to<unsigned long>(" ∨ f = cxx_fn% yabil.bigint.BigInt.to "to<unsigned long long>("

/-- `f` is `to<T>()` for a 64-bit signed `T`. -/
abbrev ToI64 (f : Ptr → CxxM (BitVec 64)) : Prop :=
  f = cxx_fn% yabil.bigint.BigInt.to "to<long>(" ∨ f = cxx_fn% yabil.bigint.BigInt.to "to<long long>("

/-- `f` is `is<T>()` for a 64-bit unsigned `T`. -/
abbrev IsU64 (f : Ptr → CxxM Bool) : Prop :=
  f = cxx_fn% yabil.bigint.BigInt.is "is<unsigned long>(" ∨ f = cxx_fn% yabil.bigint.BigInt.is "is<unsigned long long>("

/-- `f` is `is<T>()` for a 64-bit signed `T`. -/
abbrev IsI64 (f : Ptr → CxxM Bool) : Prop :=
  f = cxx_fn% yabil.bigint.BigInt.is "is<long>(" ∨ f = cxx_fn% yabil.bigint.BigInt.is "is<long long>("

end BigIntBasics
