/-
Proofs about the bitwise operators of `BigInt` (libs/bigint/src/BigIntBinaryOperators.cpp:14-66 `operator&`, `|`,
`^`; 127-174 `operator~`, `&=`, `|=`, `^=`) and `BigInt::set_bit` (libs/bigint/src/BigInt.cpp:130-147), for 64- and
32-bit limbs. The operators work on the magnitude, with a sign rule of their own (not two's complement): `&` is
negative only if both operands are, `|` if either is, `^` if exactly one is, and `~` complements every limb and flips
the sign; a zero result is `Plus`.
-/
import Gen.Bigint
import CxxTactic
import OperatorPlusProofs

open Cxx CxxStd

namespace BitwiseProofs

open BigIntBasics Limbs OperatorPlusProofs

/-! ## Bits of a number stored as limbs -/

/-- The bits of `a + 2^w * b` for `a < 2^w`: those of `a`, then those of `b`. -/
theorem testBit_add_mul {w : Nat} (a b i : Nat) (ha : a < 2 ^ w) :
    (a + 2 ^ w * b).testBit i = if i < w then a.testBit i else b.testBit (i - w) := by
  split
  · have h1 : (a + 2 ^ w * b) % 2 ^ w = a := by
      rw [Nat.add_mul_mod_self_left]; exact Nat.mod_eq_of_lt ha
    rw [← h1, Nat.testBit_mod_two_pow]; simp [*]
  · have h1 : (a + 2 ^ w * b) / 2 ^ w = b := by
      rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos w), Nat.div_eq_of_lt ha]; simp
    have h2 := Nat.testBit_div_two_pow (n := w) (a + 2 ^ w * b) (i - w)
    rw [h1] at h2; rw [h2]; congr 1; cxx_omega

/-- Bit `i` of a number stored as limbs is bit `i % w` of limb `i / w` (0 past the last limb). -/
theorem value_testBit {w : Nat} (hw : 0 < w) (l : List (BitVec w)) (i : Nat) :
    (value l).testBit i = (l.getD (i / w) 0).getLsbD (i % w) := by
  induction l generalizing i with
  | nil => simp [value]
  | cons x xs ih =>
    simp only [value]
    rw [testBit_add_mul _ _ _ x.isLt]
    split
    · rw [Nat.div_eq_of_lt (by assumption), Nat.mod_eq_of_lt (by assumption)]
      simp [BitVec.testBit_toNat]
    · rw [Nat.div_eq_sub_div hw (by cxx_omega), Nat.mod_eq_sub_mod (by cxx_omega), List.getD_cons_succ, ih]

theorem getD_map_range {α : Type} (n : Nat) (f : Nat → α) (k : Nat) (d : α) :
    ((List.range n).map f).getD k d = if k < n then f k else d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  split <;> simp [*]

theorem value_map_range_testBit {w : Nat} (hw : 0 < w) (n : Nat) (f : Nat → BitVec w) (i : Nat) :
    (value ((List.range n).map f)).testBit i = (decide (i / w < n) && (f (i / w)).getLsbD (i % w)) := by
  rw [value_testBit hw, getD_map_range]
  split <;> simp [*]

theorem getLsbD_getD_of_le {w : Nat} {l : List (BitVec w)} {k : Nat} (h : l.length ≤ k) (j : Nat) :
    (l.getD k 0).getLsbD j = false := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]; simp

/-- The limbs of `&`: limb `k` of both, for the limbs both have. -/
theorem value_and {w : Nat} (hw : 0 < w) (xs ys : List (BitVec w)) :
    value ((List.range (min xs.length ys.length)).map (fun k => xs.getD k 0 &&& ys.getD k 0)) = value xs &&& value ys := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [value_map_range_testBit hw, Nat.testBit_and, value_testBit hw, value_testBit hw, BitVec.getLsbD_and]
  by_cases h : i / w < min xs.length ys.length
  · simp [h]
  · rw [decide_eq_false h, Bool.false_and]
    rcases Nat.le_total xs.length ys.length with hl | hl
    · rw [getLsbD_getD_of_le (by cxx_omega), Bool.false_and]
    · rw [getLsbD_getD_of_le (l := ys) (by cxx_omega), Bool.and_false]

/-- The limbs of `|`: limb `k` of both (0 past the last), for the limbs either has. -/
theorem value_or {w : Nat} (hw : 0 < w) (xs ys : List (BitVec w)) :
    value ((List.range (max xs.length ys.length)).map (fun k => xs.getD k 0 ||| ys.getD k 0)) = value xs ||| value ys := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [value_map_range_testBit hw, Nat.testBit_or, value_testBit hw, value_testBit hw, BitVec.getLsbD_or]
  by_cases h : i / w < max xs.length ys.length
  · simp [h]
  · rw [decide_eq_false h, Bool.false_and, getLsbD_getD_of_le (by cxx_omega), getLsbD_getD_of_le (l := ys) (by cxx_omega)]
    rfl

/-- The limbs of `^`: limb `k` of both (0 past the last), for the limbs either has. -/
theorem value_xor {w : Nat} (hw : 0 < w) (xs ys : List (BitVec w)) :
    value ((List.range (max xs.length ys.length)).map (fun k => xs.getD k 0 ^^^ ys.getD k 0)) = value xs ^^^ value ys := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [value_map_range_testBit hw, Nat.testBit_xor, value_testBit hw, value_testBit hw, BitVec.getLsbD_xor]
  by_cases h : i / w < max xs.length ys.length
  · simp [h]
  · rw [decide_eq_false h, Bool.false_and, getLsbD_getD_of_le (by cxx_omega), getLsbD_getD_of_le (l := ys) (by cxx_omega)]
    rfl

/-- The limbs of `~`: every limb complemented. -/
theorem value_map_not {w : Nat} (l : List (BitVec w)) :
    value (l.map (fun v => ~~~v)) = 2 ^ (w * l.length) - 1 - value l := by
  induction l with
  | nil => simp [value]
  | cons x xs ih =>
    simp only [List.map_cons, value, List.length_cons, ih, BitVec.toNat_not]
    have hv := value_lt xs
    have hx := x.isLt
    have hP := Nat.two_pow_pos w
    rw [Nat.mul_succ, Nat.pow_add]
    generalize 2 ^ (w * xs.length) = Q at hv ⊢
    generalize 2 ^ w = P at hx hP ⊢
    generalize value xs = v at hv ⊢
    generalize x.toNat = a at hx ⊢
    have h1 : P * (Q - 1 - v) = P * Q - P - P * v := by
      rw [Nat.mul_sub, Nat.mul_sub, Nat.mul_one]
    have h2 : P * (v + 1) ≤ P * Q := Nat.mul_le_mul_left P hv
    rw [Nat.mul_add, Nat.mul_one] at h2
    rw [h1, Nat.mul_comm Q P]
    cxx_omega

/-! ## Memory -/

/-- A cell just allocated holds its value. -/
theorem read_allocate_next (M : Mem) (v : Val) : (M.allocate v).read (.loc M.next []) = some v := by
  simp [Mem.read_loc, Mem.val_allocate]

/-- A write into an element of an array, which the generated code makes. -/
theorem arrayAt_exists_write {α : Type} [Storable α] {m : Mem} {p : Ptr} {l : List α} (h : arrayAt m p l) {k : Nat}
    (hk : k < l.length) {x : Val} {P : Mem → Prop} (hP : ∀ m', m.write (p.offset k) x = some m' → P m') :
    ∃ m', m.write (p.offset k) x = some m' ∧ P m' := by
  obtain ⟨m', hw⟩ := arrayAt_write_exists h k hk x
  exact ⟨m', hw, hP m' hw⟩

/-! ## The result vector

The operators `&`, `|`, `^` and `~` fill a local vector `result_data` and move it into the result. -/

/-- The local vector in block `r` while the code fills it, compared with the memory `m` the operator starts in: it
holds `L`, the memory is well-formed, the blocks of `m` are unchanged, and the storage is fresh. -/
def Local (m : Mem) (r : Nat) (L : List (BitVec W)) (M : Mem) : Prop :=
  vectorAt 64 M (.loc r []) (L.map Storable.toVal) ∧ M.wf ∧ m.next ≤ r ∧ r < M.next ∧
    (∀ b, b < m.next → M.val b = m.val b) ∧ (∀ d, vectorData M (.loc r []) d → ∀ b, d.block = some b → m.next ≤ b)

/-- An allocation keeps the local vector. -/
theorem Local.allocate {m M : Mem} {r : Nat} {L : List (BitVec W)} (h : Local m r L M) (v : Val) :
    Local m r L (M.allocate v) := by
  obtain ⟨hv, hwfM, hmr, hrM, hfrM, hfreshM⟩ := h
  have hA : ∀ b, b < M.next → (M.allocate v).val b = M.val b := fun b hb => by
    simp [Mem.val_allocate, show b ≠ M.next by cxx_omega]
  refine ⟨vectorAt_frame hv hwfM hA, Mem.wf_allocate hwfM v, hmr, by simp; cxx_omega,
    fun b hb => by rw [hA b (by cxx_omega), hfrM b hb], fun d hd b hb => hfreshM d (vectorData_frame hd (fun b' hb' => by
      obtain rfl : r = b' := by simpa [Ptr.block] using hb'
      exact (hA _ hrM).symm)) b hb⟩

/-- Ending the lifetime of another block of the operator keeps the local vector. -/
theorem Local.deallocate {m M : Mem} {r : Nat} {L : List (BitVec W)} (h : Local m r L M) {b : Nat}
    (hb : m.next ≤ b) (hbr : b ≠ r) (hbn : b < M.next) (hd : ∀ d, vectorData M (.loc r []) d → d.block ≠ some b) :
    Local m r L (M.deallocate b) := by
  obtain ⟨hv, hwfM, hmr, hrM, hfrM, hfreshM⟩ := h
  obtain ⟨d, hdd⟩ := vectorAt_data hv
  have hvb : ∀ b', (Ptr.loc r []).block = some b' → (M.deallocate b).val b' = M.val b' := fun b' hb' => by
    obtain rfl : r = b' := by simpa [Ptr.block] using hb'
    rw [Mem.val_deallocate, ite_eq_right (Ne.symm hbr)]
  refine ⟨vectorAt_congr hv hdd hvb (fun b' hb' => by
      rw [Mem.val_deallocate, ite_eq_right (fun (e : b' = b) => hd d hdd (e ▸ hb'))]), Mem.wf_deallocate hwfM hbn, hmr,
    by simp; cxx_omega, fun b' hb' => by rw [Mem.val_deallocate, ite_eq_right (show b' ≠ b by cxx_omega), hfrM b' hb'],
    fun d' hd' => hfreshM d' (vectorData_frame hd' (fun b1 hb1 => (hvb b1 hb1).symm))⟩

/-- A write into another block of the operator keeps the local vector. -/
theorem Local.write {m M M' : Mem} {r : Nat} {L : List (BitVec W)} (h : Local m r L M) {b : Nat} {q : List Nat}
    {x : Val} (hw : M.write (.loc b q) x = some M') (hb : m.next ≤ b) (hbr : b ≠ r)
    (hd : ∀ d, vectorData M (.loc r []) d → d.block ≠ some b) : Local m r L M' := by
  obtain ⟨hv, hwfM, hmr, hrM, hfrM, hfreshM⟩ := h
  obtain ⟨d, hdd⟩ := vectorAt_data hv
  have hvb : ∀ b', (Ptr.loc r []).block = some b' → M'.val b' = M.val b' := fun b' hb' => by
    obtain rfl : r = b' := by simpa [Ptr.block] using hb'
    exact Mem.val_write_other _ _ _ _ _ _ hw hbr
  refine ⟨vectorAt_congr hv hdd hvb (fun b' hb' => Mem.val_write_other _ _ _ _ _ _ hw (fun e => hd d hdd (e ▸ hb'))),
    Mem.wf_write hwfM hw, hmr, by rw [Mem.write_next _ _ _ _ hw]; exact hrM,
    fun b' hb' => by rw [Mem.val_write_other _ _ _ _ _ _ hw (show b ≠ b' by cxx_omega), hfrM b' hb'],
    fun d' hd' => hfreshM d' (vectorData_frame hd' (fun b1 hb1 => (hvb b1 hb1).symm))⟩

/-- `result_data.push_back(a)`. Besides the vector object and its old storage, no block of `M` changes, and new
storage is fresh. -/
theorem local_push {m M : Mem} {r : Nat} {L : List (BitVec W)} (hL : Local m r L M) (hlen : L.length < 2 ^ 60)
    (a : BitVec W) (Q : Mem → Prop) (E : Exn → Mem → Prop)
    (hQ : ∀ M', Local m r (L ++ [a]) M' → M.next ≤ M'.next →
      (∀ b, b < M.next → b ≠ r → (∀ d, vectorData M (.loc r []) d → d.block ≠ some b) → M'.val b = M.val b) →
      (∀ d b, vectorData M' (.loc r []) d → d.block = some b → b < M.next → vectorData M (.loc r []) d) → Q M') :
    wp (vector.push_back 64 CxxTarget.stdImpl Val.indeterminate (.loc r []) (Storable.toVal a))
      (fun _ m' => Q m') E M := by
  obtain ⟨hv, hwfM, hmr, hrM, hfrM, hfreshM⟩ := hL
  have hgrow : CxxTarget.stdImpl.grow L.length L.length (L.length + 1) < 2 ^ 64 := by
    have := CxxTarget.stdImpl.grow_le L.length L.length (L.length + 1)
    have e : max (max L.length L.length) (L.length + 1) = L.length + 1 := by cxx_omega
    cxx_omega
  refine wp_vector_push_back _ _ hv hwfM (by simpa using hgrow) _ _ _ (fun m4 hv4 hkm4 hold4 _ => ?_)
  have hwf4 := hkm4.wf
  have hn4 := hkm4.next_le
  have hf4 := hkm4.val₂
  obtain ⟨d, hd⟩ := vectorAt_data hv4
  have hdc : ∀ b, d.block = some b → m.next ≤ b := fun b hb => by
    by_cases hlt : b < M.next
    · exact hfreshM d (hold4 d b hd hb hlt) b hb
    · cxx_omega
  refine hQ m4 ⟨by simpa using hv4, hwf4, hmr, by cxx_omega, fun b hb => ?_, fun d' hd' b' hb' => ?_⟩ hn4
    (fun b hb hne hnd => hf4 b hb (by simp [Ptr.block]; cxx_omega) hnd) hold4
  · rw [hf4 b (by cxx_omega) (by simp [Ptr.block]; cxx_omega) (fun d0 hd0 e => by have := hfreshM d0 hd0 b e; cxx_omega),
      hfrM b hb]
  · rw [vectorData_unique hd' hd] at hb'; exact hdc b' hb'

/-- `result_data.push_back(a)`, with `a` in a temporary cell (`M.next`) that is freed afterwards. Besides the vector
object and its old storage, no block of `M` changes, and new storage is fresh. -/
theorem local_push_cell {m M : Mem} {r : Nat} {L : List (BitVec W)} (hL : Local m r L M) (hlen : L.length < 2 ^ 60)
    (a : BitVec W) (Q : Mem → Prop) (E : Exn → Mem → Prop)
    (hQ : ∀ M', Local m r (L ++ [a]) (M'.deallocate M.next) → M.next ≤ M'.next →
      (∀ b, b < M.next → b ≠ r → (∀ d, vectorData M (.loc r []) d → d.block ≠ some b) →
        (M'.deallocate M.next).val b = M.val b) →
      (∀ d b, vectorData (M'.deallocate M.next) (.loc r []) d → d.block = some b → b < M.next →
        vectorData M (.loc r []) d) → Q M') :
    wp (vector.push_back 64 CxxTarget.stdImpl Val.indeterminate (.loc r []) (Storable.toVal a))
      (fun _ m' => (m'.val M.next).isSome = true ∧ Q m') E (M.allocate (Storable.toVal a)) := by
  have hrM := hL.2.2.2.1
  have hA : ∀ b, b < M.next → (M.allocate (Storable.toVal a)).val b = M.val b := fun b hb => by
    simp [Mem.val_allocate, show b ≠ M.next by cxx_omega]
  have hback : ∀ d0, vectorData (M.allocate (Storable.toVal a)) (.loc r []) d0 → vectorData M (.loc r []) d0 :=
    fun d0 hd0 => vectorData_frame hd0 (fun b hb => by
      obtain rfl : r = b := by simpa [Ptr.block] using hb
      exact (hA _ hrM).symm)
  have hst : ∀ d0, vectorData M (.loc r []) d0 → ∀ b, d0.block = some b → b < M.next :=
    fun d0 hd0 b hb => vectorData_blk_lt hL.1 hd0 hL.2.1 b hb
  refine local_push (hL.allocate _) hlen a _ E (fun M' hL' hn' hfr' hold' => ?_)
  simp only [Mem.allocate_next] at hn' hfr' hold'
  have hcell : M'.val M.next = some (Storable.toVal a) := by
    rw [hfr' _ (by cxx_omega) (by cxx_omega) (fun d0 hd0 e => by have := hst d0 (hback d0 hd0) _ e; cxx_omega)]
    simp [Mem.val_allocate]
  have hst' : ∀ d, vectorData M' (.loc r []) d → d.block ≠ some M.next := fun d hd e => by
    have := hst d (hback d (hold' d _ hd e (by cxx_omega))) _ e; cxx_omega
  have hvb : ∀ b', (Ptr.loc r []).block = some b' → (M'.deallocate M.next).val b' = M'.val b' := fun b' hb' => by
    obtain rfl : r = b' := by simpa [Ptr.block] using hb'
    rw [Mem.val_deallocate, ite_eq_right (show r ≠ M.next by cxx_omega)]
  refine ⟨by rw [hcell]; rfl, hQ M' ?_ (by cxx_omega) (fun b hb hne hnd => ?_) (fun d b hd hb hlt => ?_)⟩
  · exact hL'.deallocate (by have := hL.2.2.1; cxx_omega) (by cxx_omega) (by cxx_omega) hst'
  · rw [Mem.val_deallocate, ite_eq_right (show b ≠ M.next by cxx_omega), hfr' b (by cxx_omega) hne
      (fun d0 hd0 => hnd d0 (hback d0 hd0)), hA b hb]
  · exact hback d (hold' d b (vectorData_frame hd (fun b1 hb1 => (hvb b1 hb1).symm)) hb (by cxx_omega))

/-- `std::vector<bigint_base_t> result_data;` in a block `r` the operator allocated: an empty local vector. -/
theorem local_init {m M1 M2 : Mem} {r : Nat} (hwf1 : M1.wf) (hmr : m.next ≤ r) (hr : r < M1.next)
    (hfr : ∀ b, b < m.next → M1.val b = m.val b)
    (hv : vectorAt 64 M2 (.loc r []) []) (hd : vectorData M2 (.loc r []) .null) (hc : ChangesOnly (.loc r []) M1 M2) :
    Local m r [] M2 ∧ M2.read (.loc r []) = some (.struct [.ptr .null, .bv 64 0, .bv 64 0]) ∧
      M2.next = M1.next ∧ (∀ b, b ≠ r → M2.val b = M1.val b) := by
  have he := read_of_vectorAt_nil hv hd
  have hn := hc.next_eq
  have hfr2 : ∀ b, b ≠ r → M2.val b = M1.val b := fun b hb => hc.val b (by simp [Ptr.block]; exact Ne.symm hb)
  refine ⟨⟨hv, hc.wf hwf1, hmr, by cxx_omega, fun b hb => ?_, fun d hd b hb => ?_⟩, he, hn, hfr2⟩
  · rw [hfr2 b (by cxx_omega), hfr b hb]
  · rw [vectorData_of_empty he hd] at hb; simp [Ptr.block] at hb

/-- `result_data.reserve(n)` on the empty local vector: its size check passes, and the vector stays empty with fresh
storage. No other block of `M` changes. -/
theorem local_reserve {m M : Mem} {r : Nat} (hL : Local m r [] M)
    (he : M.read (.loc r []) = some (.struct [.ptr .null, .bv 64 0, .bv 64 0])) (size : Nat)
    (hs : 0 < size ∧ size ≤ 8) (n : BitVec 64) (hn : n.toNat < 2 ^ 60) (Q : Mem → Prop) (E : Exn → Mem → Prop)
    (hQ : ∀ M', Local m r [] M' → M.next ≤ M'.next → (∀ b, b < M.next → b ≠ r → M'.val b = M.val b) →
      (∀ d, vectorData M' (.loc r []) d → ∀ b, d.block = some b → M.next ≤ b) → Q M') :
    wp (vector.checkReserve 64 CxxTarget.stdImpl size (.loc r []) n)
      (fun _ m' => wp (vector.reserve 64 Val.indeterminate (.loc r []) n) (fun _ m' => Q m') E m') E M := by
  obtain ⟨hv, hwfM, hmr, hrM, hfrM, hfreshM⟩ := hL
  rw [wp_vector_checkReserve hv _ _ _ (.inr (max_size_ok hn hs))]
  refine wp_vector_reserve Val.indeterminate hv hwfM n _ _
    (fun M' d c hr _ hc hst hv' hwf' hnext hfr hold _ _ => ?_)
  have hnull : ∀ d0, vectorData M (.loc r []) d0 → d0 = .null := fun d0 hd0 => vectorData_of_empty he hd0
  have hfr' : ∀ b, b < M.next → b ≠ r → M'.val b = M.val b := fun b hb hne =>
    hfr b hb hne (fun d0 hd0 e => by rw [hnull d0 hd0] at e; simp [Ptr.block] at e)
  have hfresh : ∀ d', vectorData M' (.loc r []) d' → ∀ b, d'.block = some b → M.next ≤ b := by
    intro d' hd' b hb
    have hdd : d' = d := vectorData_unique hd' (by unfold vectorData; rw [Mem.read_field _ _ _ 0 hr]; rfl)
    subst hdd
    rcases hst with ⟨_, rfl⟩ | ⟨b0, rfl, -⟩
    · simp [Ptr.block] at hb
    · simp [Ptr.block] at hb; subst hb
      refine Nat.le_of_not_lt (fun hlt => ?_)
      have := hnull _ (hold b0 rfl hlt); simp at this
  exact hQ M' ⟨by simpa using hv', hwf', hmr, by cxx_omega, fun b hb => by rw [hfr' b (by cxx_omega) (by cxx_omega), hfrM b hb],
    fun d' hd' b hb => by have := hfresh d' hd' b hb; cxx_omega⟩ hnext hfr' hfresh

/-- What an operator leaves in the return slot `ret` (block `rb`, path `rp`), compared with the memory `m` it starts
in: the limbs of `L` without the trailing zeros and the sign `s` (`Plus` for zero), in fresh storage; among the blocks
of `m` only the block of `ret` changed, and the rest of that block (the paths disjoint from `rp`) reads the same. -/
def Result (m : Mem) (rb : Nat) (rp : List Nat) (L : List (BitVec W)) (s : BitVec 8) (M : Mem) : Prop :=
  ∃ zs : List (BitVec W), vectorAt 64 M (.loc rb (rp ++ [0])) (zs.map Storable.toVal) ∧
    M.read (.loc rb (rp ++ [1])) = some (.bv 8 (if zs = [] then 0 else s)) ∧ value zs = value L ∧ Normalized zs ∧
    M.wf ∧ m.next ≤ M.next ∧ (∀ b, b < m.next → b ≠ rb → M.val b = m.val b) ∧
    (∀ d, vectorData M (.loc rb (rp ++ [0])) d → ∀ b, d.block = some b → m.next ≤ b) ∧
    (∀ q, PathDisjoint rp q → M.read (.loc rb q) = m.read (.loc rb q))

/-- `BigInt(std::move(result_data), sign)` in `ret`: the result, and the local vector left empty. Besides `ret`, only
the local vector's block changes among those of `M`, and `ret`'s storage is the local vector's. -/
theorem local_ctor {m M : Mem} {r : Nat} {L : List (BitVec W)} (hL : Local m r L M) {rb : Nat} {rp : List Nat}
    {v0 v1 : Val} (hret : m.read (.loc rb rp) = some (.struct [v0, v1])) (hwf : m.wf) (s : BitVec 8)
    (K : Mem → Prop) (E : Exn → Mem → Prop)
    (hK : ∀ M', Result m rb rp L s M' → M'.read (.loc r []) = some (.struct [.ptr .null, .bv 64 0, .bv 64 0]) →
      M.next ≤ M'.next →
      (∀ b, m.next ≤ b → b < M.next → b ≠ r → (∀ d, vectorData M (.loc r []) d → d.block ≠ some b) →
        M'.val b = M.val b) →
      (∀ d, vectorData M' (.loc rb (rp ++ [0])) d → vectorData M (.loc r []) d) → K M') :
    wp (Cpp.yabil.bigint.BigInt.«ctor(std::vector<bigint_base_t> &&, Sign)» (.loc rb rp) (.loc r []) s)
      (fun _ m' => K m') E M := by
  obtain ⟨hv, hwfM, hmr, hrM, hfrM, hfreshM⟩ := hL
  have hrb : rb < m.next := Mem.blk_lt_of_read hwf hret
  have hretM : M.read (.loc rb rp) = some (.struct [v0, v1]) := by rw [Mem.read_of_val_eq (hfrM rb hrb)]; exact hret
  refine wp_consequence (fun _ m5 h => ?_) (fun _ _ h => h.elim)
    (ctor_vector_sign_paths rb rp r [] L s M hwfM v0 v1 hretM hv (by cxx_omega)
      (fun d hd e => by have := hfreshM d hd rb e; cxx_omega))
  obtain ⟨zs, hvz5, hsz5, hzv, hnz, hraw5, hk5, hvd5, -, hp5⟩ := h
  have hwf5 := hk5.wf
  have hn5 := hk5.next_le
  have hf5 := movedBlocks_val hk5
  obtain ⟨d0, hd0⟩ := vectorAt_data hv
  have hdata : ∀ d, vectorData m5 (.loc rb (rp ++ [0])) d → d = d0 := fun d hd => vectorData_unique hd (hvd5 d0 hd0)
  refine hK m5 ⟨zs, hvz5, hsz5, hzv, hnz, hwf5, by cxx_omega, fun b hb hne => ?_, fun d hd b hb => ?_,
    fun q hq => by rw [hp5 q hq, Mem.read_of_val_eq (hfrM rb hrb)]⟩ hraw5 hn5
    (fun b h1 h2 h3 h4 => hf5 b h2 (by cxx_omega) h3 h4) (fun d hd => by rw [hdata d hd]; exact hd0)
  · rw [hf5 b (by cxx_omega) hne (by cxx_omega) (fun d hd e => by have := hfreshM d hd b e; cxx_omega), hfrM b hb]
  · rw [hdata d hd] at hb; exact hfreshM d0 hd0 b hb

/-- The destructor of the moved-from local vector: it has no storage, so no block changes. -/
theorem local_dtor {M : Mem} {r : Nat} (hwf : M.wf)
    (he : M.read (.loc r []) = some (.struct [.ptr .null, .bv 64 0, .bv 64 0])) (K : Mem → Prop) (E : Exn → Mem → Prop)
    (hK : ∀ M', (∀ b, M'.val b = M.val b) → M'.wf → M'.next = M.next → K M') :
    wp (vector.dtor 64 (.loc r [])) (fun _ m' => (m'.val r).isSome = true ∧ K m') E M := by
  apply wp_vector_dtor hwf (vectorAt_empty_of_read he)
  intro m6 hkm6 hn6 _
  have hf6 := hkm6.val_of_next_eq hwf hn6
  have hwf6 := hkm6.wf
  have hm6 : ∀ b, m6.val b = M.val b := fun b => hf6 b (fun d hd => by
    rw [vectorData_of_empty he hd]; simp [Ptr.block])
  exact ⟨by rw [hm6, val_of_read_nil he]; rfl, hK m6 hm6 hwf6 hn6⟩

/-- A memory with the same blocks keeps the result. -/
theorem Result.congr {m M M' : Mem} {rb : Nat} {rp : List Nat} {L : List (BitVec W)} {s : BitVec 8}
    (h : Result m rb rp L s M) (hv : ∀ b, M'.val b = M.val b) (hwf' : M'.wf) (hn : M'.next = M.next) :
    Result m rb rp L s M' := by
  obtain ⟨zs, hvz, hs, hzv, hnz, _, hn0, hfr, hfresh, hpath⟩ := h
  obtain ⟨d, hd⟩ := vectorAt_data hvz
  exact ⟨zs, vectorAt_congr hvz hd (fun b _ => hv b) (fun b _ => hv b), by rw [Mem.read_of_val_eq (hv rb)]; exact hs,
    hzv, hnz, hwf', by cxx_omega, fun b hb hne => by rw [hv b, hfr b hb hne],
    fun d' hd' b hb => hfresh d' (vectorData_frame hd' (fun b _ => (hv b).symm)) b hb,
    fun q hq => by rw [Mem.read_of_val_eq (hv rb), hpath q hq]⟩

/-- Ending the lifetime of a block of the operator (not `ret`'s storage) keeps the result. -/
theorem Result.deallocate {m M : Mem} {rb : Nat} {rp : List Nat} {L : List (BitVec W)} {s : BitVec 8}
    (h : Result m rb rp L s M) (hrb : rb < m.next) {b : Nat} (hb : m.next ≤ b) (hbn : b < M.next)
    (hd : ∀ d, vectorData M (.loc rb (rp ++ [0])) d → d.block ≠ some b) : Result m rb rp L s (M.deallocate b) := by
  obtain ⟨zs, hv, hs, hzv, hnz, hwfM, hn, hfr, hfresh, hpath⟩ := h
  obtain ⟨d, hdd⟩ := vectorAt_data hv
  have hvb : ∀ b', (Ptr.loc rb (rp ++ [0])).block = some b' → (M.deallocate b).val b' = M.val b' := fun b' hb' => by
    obtain rfl : rb = b' := by simpa [Ptr.block] using hb'
    rw [Mem.val_deallocate, ite_eq_right (show rb ≠ b by cxx_omega)]
  refine ⟨zs, vectorAt_congr hv hdd hvb (fun b' hb' => ?_), by rw [Mem.read_deallocate_other (by cxx_omega)]; exact hs,
    hzv, hnz, Mem.wf_deallocate hwfM hbn, by simp; cxx_omega, fun b' hb' hne => ?_, fun d' hd' b' hb' => ?_,
    fun q hq => by rw [Mem.read_deallocate_other (by cxx_omega), hpath q hq]⟩
  · have : b' ≠ b := fun e => hd d hdd (e ▸ hb')
    simp only [Mem.val_deallocate, this, ite_false]
  · simp only [Mem.val_deallocate, show b' ≠ b by cxx_omega, ite_false]; exact hfr b' hb' hne
  · exact hfresh d' (vectorData_frame hd' (fun b1 hb1 => (hvb b1 hb1).symm)) b' hb'

/-- The end of `&` and `~`: the constructor of the result, then the destructor of the local vector and its end. -/
theorem local_tail {m M : Mem} {r : Nat} {L : List (BitVec W)} (hL : Local m r L M) {rb : Nat} {rp : List Nat}
    {v0 v1 : Val} (hret : m.read (.loc rb rp) = some (.struct [v0, v1])) (hwf : m.wf) (s : BitVec 8)
    (Q : Mem → Prop) (E : Exn → Mem → Prop) (hQ : ∀ M', Result m rb rp L s (M'.deallocate r) → Q M') :
    wp (Cpp.yabil.bigint.BigInt.«ctor(std::vector<bigint_base_t> &&, Sign)» (.loc rb rp) (.loc r []) s)
      (fun _ m' => wp (vector.dtor 64 (.loc r [])) (fun _ m' => (m'.val r).isSome = true ∧ Q m')
        (fun _ _ => False) m')
      E M := by
  have hrb : rb < m.next := Mem.blk_lt_of_read hwf hret
  refine local_ctor hL hret hwf s _ E (fun M5 hR he5 hn5 _ hd5 => ?_)
  have hwf5 : M5.wf := by obtain ⟨_, _, _, _, _, h, _⟩ := hR; exact h
  refine local_dtor hwf5 he5 _ _ (fun M6 hv6 hwf6 hn6 => hQ M6 ?_)
  have hR6 := hR.congr hv6 hwf6 hn6
  exact hR6.deallocate hrb hL.2.2.1 (by have := Mem.blk_lt_of_read hwf5 he5; cxx_omega) (fun d hd e =>
    vectorData_block_ne_self hL.1 (hd5 d (vectorData_frame hd (fun b _ => (hv6 b).symm))) e)

/-- The postcondition of the operators from their result, with sign `Minus` exactly when `c`. -/
theorem post_of_result {m m' : Mem} {rb : Nat} {rp : List Nat} {L : List (BitVec W)} (c : Prop) [Decidable c]
    (V : Nat) (h : Result m rb rp L (if c then 1#8 else 0#8) m') (hV : value L = V) :
    ∃ zs : List (BitVec W), ∃ sz : BitVec 8, bigIntAt m' rb rp zs sz ∧ WellFormed zs sz ∧
      toInt zs sz = (if c then -(V : Int) else V) ∧ m'.wf ∧ m.next ≤ m'.next ∧
      (∀ b', b' < m.next → b' ≠ rb → m'.val b' = m.val b') ∧
      (∀ d, vectorData m' (.loc rb (rp ++ [0])) d → ∀ b', d.block = some b' → m.next ≤ b') ∧
      (∀ q, PathDisjoint rp q → m'.read (.loc rb q) = m.read (.loc rb q)) := by
  obtain ⟨zs, hv, hs, hzv, hnz, hwf', hn, hfr, hfresh, hpath⟩ := h
  refine ⟨zs, _, ⟨hv, hs⟩, ⟨hnz, fun h => by simp [h], ?_⟩, ?_, hwf', hn, hfr, hfresh, hpath⟩
  · by_cases hz : zs = [] <;> by_cases hc : c <;> simp [hz, hc]
  · rw [← hV, ← hzv]
    by_cases hz : zs = []
    · simp [hz, toInt, value]
    · by_cases hc : c <;> simp [hz, hc, toInt]

/-- A `BigInt` object of the caller that the operator only reads keeps its value. -/
theorem bigIntAt_keep {m m' : Mem} {tb : Nat} {tp : List Nat} {xs : List (BitVec W)} {sx : BitVec 8} {rb : Nat}
    (hx : bigIntAt m tb tp xs sx) (hwf : m.wf) (hrt : rb ≠ tb)
    (hrsx : ∀ d, vectorData m (.loc tb (tp ++ [0])) d → d.block ≠ some rb)
    (hfr : ∀ b', b' < m.next → b' ≠ rb → m'.val b' = m.val b') : bigIntAt m' tb tp xs sx := by
  have htb : tb < m.next := by obtain ⟨_, _, he, h⟩ := vectorAt_blk_lt hx.1 hwf; simp at he; cxx_omega
  refine bigIntAt_congr hx (hfr tb htb (Ne.symm hrt)) (fun d hd b hb => ?_)
  exact hfr b (vectorData_blk_lt hx.1 hd hwf b hb) (fun e => hrsx d hd (e ▸ hb))

/-- The postcondition of `&`, `|` and `^` from their result: canonical, standing for `V` with sign `Minus` exactly when
`c`, and the operands unchanged. -/
theorem bin_post {m m' : Mem} {tb : Nat} {tp : List Nat} {ob : Nat} {op : List Nat} {rb : Nat} {rp : List Nat}
    {xs ys L : List (BitVec W)} {sx sy : BitVec 8} (hwf : m.wf) (hx : bigIntAt m tb tp xs sx)
    (hy : bigIntAt m ob op ys sy) (hrt : rb ≠ tb) (hro : rb ≠ ob)
    (hrsx : ∀ d, vectorData m (.loc tb (tp ++ [0])) d → d.block ≠ some rb)
    (hrsy : ∀ d, vectorData m (.loc ob (op ++ [0])) d → d.block ≠ some rb) (c : Prop) [Decidable c] (V : Nat)
    (s : BitVec 8) (hs : s = if c then 1#8 else 0#8) (hR : Result m rb rp L s m') (hV : value L = V) :
    ∃ zs : List (BitVec W), ∃ sz : BitVec 8, bigIntAt m' rb rp zs sz ∧ WellFormed zs sz ∧
      toInt zs sz = (if c then -(V : Int) else V) ∧ bigIntAt m' tb tp xs sx ∧ bigIntAt m' ob op ys sy ∧ m'.wf ∧
      m.next ≤ m'.next ∧ (∀ b', b' < m.next → b' ≠ rb → m'.val b' = m.val b') ∧
      (∀ d, vectorData m' (.loc rb (rp ++ [0])) d → ∀ b', d.block = some b' → m.next ≤ b') ∧
      (∀ q, PathDisjoint rp q → m'.read (.loc rb q) = m.read (.loc rb q)) := by
  rw [hs] at hR
  obtain ⟨zs, sz, h1, h2, h3, h4, h5, h6, h7, h8⟩ := post_of_result c V hR hV
  exact ⟨zs, sz, h1, h2, h3, bigIntAt_keep hx hwf hrt hrsx h6, bigIntAt_keep hy hwf hro hrsy h6, h4, h5, h6, h7, h8⟩

/-! ## `get_longer_shorter` -/

/-- The two stores of `get_longer_shorter` into its pair `pb` (each through a temporary), then the frees. -/
theorem pair_stores {m : Mem} (hwf : m.wf) {pb : Nat}
    (hpb : m.val pb = some (.struct [Val.indeterminate, Val.indeterminate])) (p q : Ptr) (Q : Mem → Prop)
    (hq : ∀ m', m'.read (.loc pb [0]) = some (.ptr p) → m'.read (.loc pb [1]) = some (.ptr q) → m'.wf →
      m.next ≤ m'.next → (∀ b', b' < m.next → b' ≠ pb → m'.val b' = m.val b') → Q m') :
    ∃ v, (m.allocate (Storable.toVal p)).read (Ptr.loc m.next []) = some v ∧ ∃ a : Ptr, Storable.ofVal v = some a ∧
      ∃ m', (m.allocate (Storable.toVal p)).write (Ptr.loc pb ([] ++ [0])) (Storable.toVal a) = some m' ∧
        ∃ v, (m'.allocate (Storable.toVal q)).read (Ptr.loc m'.next []) = some v ∧
          ∃ a : Ptr, Storable.ofVal v = some a ∧
          ∃ m'', (m'.allocate (Storable.toVal q)).write (Ptr.loc pb ([] ++ [1])) (Storable.toVal a) = some m'' ∧
            (m''.val m'.next).isSome = true ∧ ((m''.deallocate m'.next).val m.next).isSome = true ∧
              Q ((m''.deallocate m'.next).deallocate m.next) := by
  have hpbn : pb < m.next := Mem.blk_lt_of_val hwf hpb
  have hdis : PathDisjoint ([] ++ [0]) ([] ++ [1]) := PathDisjoint.append_singleton (by decide)
  have h0 : (m.allocate (Storable.toVal p)).read (.loc pb ([] ++ [0])) = some .indeterminate := by
    simp [Mem.read_loc, Mem.val_allocate, show pb ≠ m.next by cxx_omega, hpb]
  refine ⟨_, read_allocate_next _ _, p, Storable.ofVal_toVal _, exists_write h0 (fun m1 hw1 => ?_)⟩
  have hn1 : m1.next = m.next + 1 := by rw [Mem.write_next _ _ _ _ hw1]; simp
  have h1 : (m1.allocate (Storable.toVal q)).read (.loc pb ([] ++ [1])) = some .indeterminate := by
    rw [Mem.read_loc, Mem.val_allocate, ite_eq_right (show pb ≠ m1.next by cxx_omega), ← Mem.read_loc,
      Mem.read_write_other _ _ _ _ _ _ _ hw1 (Or.inr hdis)]
    simp [Mem.read_loc, Mem.val_allocate, show pb ≠ m.next by cxx_omega, hpb]
  refine ⟨_, read_allocate_next _ _, q, Storable.ofVal_toVal _, exists_write h1 (fun m3 hw3 => ?_)⟩
  have hv3 : ∀ b, b ≠ pb → m3.val b = (m1.allocate (Storable.toVal q)).val b := fun b hb =>
    Mem.val_write_other _ _ _ _ _ _ hw3 (Ne.symm hb)
  have hv1 : ∀ b, b ≠ pb → m1.val b = (m.allocate (Storable.toVal p)).val b := fun b hb =>
    Mem.val_write_other _ _ _ _ _ _ hw1 (Ne.symm hb)
  have hn3 : m3.next = m.next + 2 := by rw [Mem.write_next _ _ _ _ hw3]; simp; cxx_omega
  have hwf3 : m3.wf := Mem.wf_write (Mem.wf_allocate (Mem.wf_write (Mem.wf_allocate hwf _) hw1) _) hw3
  refine ⟨by rw [hv3 _ (by cxx_omega)]; simp [Mem.val_allocate], ?_, hq _ ?_ ?_ ?_ ?_ ?_⟩
  · rw [Mem.val_deallocate, ite_eq_right (show m.next ≠ m1.next by cxx_omega), hv3 _ (by cxx_omega), Mem.val_allocate,
      ite_eq_right (show m.next ≠ m1.next by cxx_omega), hv1 _ (by cxx_omega)]
    simp [Mem.val_allocate]
  · rw [Mem.read_deallocate_other (by cxx_omega), Mem.read_deallocate_other (by cxx_omega), ← List.nil_append [0],
      Mem.read_write_other _ _ _ _ _ _ _ hw3 (Or.inr hdis.symm), Mem.read_loc, Mem.val_allocate,
      ite_eq_right (show pb ≠ m1.next by cxx_omega), ← Mem.read_loc, Mem.read_write_same _ _ _ _ _ hw1]; rfl
  · rw [Mem.read_deallocate_other (by cxx_omega), Mem.read_deallocate_other (by cxx_omega), ← List.nil_append [1],
      Mem.read_write_same _ _ _ _ _ hw3]; rfl
  · exact Mem.wf_deallocate (Mem.wf_deallocate hwf3 (by cxx_omega)) (by simp; cxx_omega)
  · simp; cxx_omega
  · intro b' hb' hne
    rw [Mem.val_deallocate, ite_eq_right (show b' ≠ m.next by cxx_omega), Mem.val_deallocate,
      ite_eq_right (show b' ≠ m1.next by cxx_omega), hv3 _ hne, Mem.val_allocate, ite_eq_right (show b' ≠ m1.next by cxx_omega),
      hv1 _ hne, Mem.val_allocate, ite_eq_right (show b' ≠ m.next by cxx_omega)]

/-- **`impl::get_longer_shorter(a, b)`** on `BigInt` objects whose vectors hold `xs` and `ys`, returning its pair of
pointers in the live local `pair` object of block `pb`: the pointer to the longer object (`a` when they are as long),
then the other. No existing block other than `pb` changes. -/
theorem get_longer_shorter_objects (tb : Nat) (tp : List Nat) (ob : Nat) (op : List Nat) (xs ys : List (BitVec W))
    (pb : Nat) (m : Mem) (hwf : m.wf) (hx : vectorAt 64 m (.loc tb (tp ++ [0])) (xs.map Storable.toVal))
    (hy : vectorAt 64 m (.loc ob (op ++ [0])) (ys.map Storable.toVal))
    (hpb : m.val pb = some (.struct [Val.indeterminate, Val.indeterminate]))
    (Q : Unit → Mem → Prop) (E : Exn → Mem → Prop)
    (hq : ∀ m', m'.read (.loc pb [0]) = some (.ptr (if xs.length < ys.length then .loc ob op else .loc tb tp)) →
      m'.read (.loc pb [1]) = some (.ptr (if xs.length < ys.length then .loc tb tp else .loc ob op)) →
      m'.wf → m.next ≤ m'.next → (∀ b', b' < m.next → b' ≠ pb → m'.val b' = m.val b') → Q () m') :
    wp (Cpp.yabil.bigint.impl.«get_longer_shorter(const BigInt &, const BigInt &)» (.loc tb tp) (.loc ob op)
      (.loc pb [])) Q E m := by
  cxx_vcgen [Cpp.yabil.bigint.impl.«get_longer_shorter(const BigInt &, const BigInt &)»,
    Cpp.yabil.bigint.BigInt.raw_data]
  simp only [Ptr.field_loc]
  rw [wp_vector_size hx, wp_vector_size hy]
  have hxl := vectorAt_length_lt hx
  have hyl := vectorAt_length_lt hy
  simp only [List.length_map] at hxl hyl
  have hult : (BitVec.ofNat 64 (List.map Storable.toVal xs).length).ult
      (BitVec.ofNat 64 (List.map Storable.toVal ys).length) = decide (xs.length < ys.length) := by
    simp only [List.length_map, BitVec.ult, toNat_ofNat_lt hxl, toNat_ofNat_lt hyl]
  rw [hult]
  by_cases hlt : xs.length < ys.length
  · simp only [hlt, decide_true, true_implies, not_true_eq_false, false_implies, and_true, ite_true] at hq ⊢
    exact pair_stores hwf hpb _ _ _ (fun m' h0 h1 h2 h3 h4 => hq m' h0 h1 h2 h3 h4)
  · simp only [hlt, decide_false, Bool.false_eq_true, false_implies, not_false_eq_true, true_implies, true_and,
      ite_false] at hq ⊢
    exact pair_stores hwf hpb _ _ _ (fun m' h0 h1 h2 h3 h4 => hq m' h0 h1 h2 h3 h4)

/-! ## The loops of `|` and `^` -/

/-- The state of the loops of `|` and `^`: the local vector holds `g 0, …, g (i - 1)`, the counter `i` (block `ib`)
holds `i`, and the pair `arg` (block `ab`) the pointers to the longer and the shorter object. -/
def LoopState (m : Mem) (r ab ib : Nat) (lp sp : Ptr) (g : Nat → BitVec W) (i : Nat) (M : Mem) : Prop :=
  Local m r ((List.range i).map g) M ∧ M.read (.loc ib []) = some (.bv 64 (BitVec.ofNat 64 i)) ∧
    M.read (.loc ab [0]) = some (.ptr lp) ∧ M.read (.loc ab [1]) = some (.ptr sp) ∧
    m.next ≤ ab ∧ ab < M.next ∧ ab ≠ r ∧ m.next ≤ ib ∧ ib < M.next ∧ ib ≠ r ∧ ab ≠ ib ∧
    (∀ d, vectorData M (.loc r []) d → ∀ b, d.block = some b → b ≠ ab ∧ b ≠ ib)

/-- `++i` after a push: the counter in block `ib` goes from `i` to `i + 1`, and the loop state holds for `i + 1`. -/
theorem loopState_next {m M M' : Mem} {r ab ib : Nat} {lp sp : Ptr} {g : Nat → BitVec W} {i : Nat}
    (hS : LoopState m r ab ib lp sp g i M)
    (hL' : Local m r ((List.range i).map g ++ [g i]) M') (hn : M.next ≤ M'.next)
    (hfr : ∀ b, b < M.next → b ≠ r → (∀ d, vectorData M (.loc r []) d → d.block ≠ some b) → M'.val b = M.val b)
    (hold : ∀ d b, vectorData M' (.loc r []) d → d.block = some b → b < M.next → vectorData M (.loc r []) d)
    (P : Mem → Prop) (hP : ∀ M'', LoopState m r ab ib lp sp g (i + 1) M'' → P M'') :
    ∃ v, M'.read (.loc ib []) = some v ∧ ∃ a : BitVec 64, Storable.ofVal v = some a ∧
      ∃ M'', M'.write (.loc ib []) (Storable.toVal (a + 1#64)) = some M'' ∧ P M'' := by
  obtain ⟨_, hib, ha0, ha1, hab, hab', habr, hib0, hib', hibr, habib, hst⟩ := hS
  have hkeep : ∀ b, b < M.next → b ≠ r → b = ab ∨ b = ib → M'.val b = M.val b := fun b hb hne hb2 =>
    hfr b hb hne (fun d hd e => by have := hst d hd b e; cxx_omega)
  have hib2 : M'.read (.loc ib []) = some (.bv 64 (BitVec.ofNat 64 i)) := by
    rw [Mem.read_of_val_eq (hkeep ib hib' hibr (.inr rfl))]; exact hib
  refine ⟨_, hib2, _, Storable.ofVal_toVal _, exists_write hib2 (fun M'' hw => hP M'' ?_)⟩
  have hst' : ∀ d, vectorData M' (.loc r []) d → ∀ b, d.block = some b → b ≠ ab ∧ b ≠ ib := fun d hd b hb => by
    by_cases hlt : b < M.next
    · exact hst d (hold d b hd hb hlt) b hb
    · cxx_omega
  have hv : ∀ b, b ≠ ib → M''.val b = M'.val b := fun b hb => Mem.val_write_other _ _ _ _ _ _ hw (Ne.symm hb)
  have hn'' : M''.next = M'.next := Mem.write_next _ _ _ _ hw
  have hrange : (List.range (i + 1)).map g = (List.range i).map g ++ [g i] := by
    rw [List.range_succ, List.map_append]; rfl
  have hinc : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    cxx_omega
  refine ⟨by rw [hrange]; exact hL'.write hw hib0 hibr (fun d hd e => (hst' d hd ib e).2 rfl), ?_, ?_, ?_, hab,
    by cxx_omega, habr, hib0, by cxx_omega, hibr, habib, fun d hd b hb => hst' d (vectorData_frame hd (fun b' hb' => by
      obtain rfl : r = b' := by simpa [Ptr.block] using hb'
      exact (hv r (Ne.symm hibr)).symm)) b hb⟩
  · rw [Mem.read_write_same _ _ _ _ _ hw, hinc]; rfl
  · rw [Mem.read_of_val_eq (hv ab habib), Mem.read_of_val_eq (hkeep ab hab' habr (.inl rfl))]; exact ha0
  · rw [Mem.read_of_val_eq (hv ab habib), Mem.read_of_val_eq (hkeep ab hab' habr (.inl rfl))]; exact ha1

/-- The first loop of `|` and `^`: `result_data.push_back(f(longer->data[i], shorter->data[i]))` for the limbs of
the shorter object. -/
theorem loop_shorter (f : BitVec W → BitVec W → BitVec W) {m : Mem} (hwf : m.wf) {r ab ib lb sb : Nat}
    {lq sq : List Nat} {lg sh : List (BitVec W)} (hvl : vectorAt 64 m (.loc lb (lq ++ [0])) (lg.map Storable.toVal))
    (hvs : vectorAt 64 m (.loc sb (sq ++ [0])) (sh.map Storable.toVal)) (hls : sh.length ≤ lg.length)
    (hlg : lg.length < 2 ^ 60) (g : Nat → BitVec W) (hg : ∀ k, k < sh.length → g k = f (lg.getD k 0) (sh.getD k 0))
    (M0 : Mem) (hS0 : LoopState m r ab ib (.loc lb lq) (.loc sb sq) g 0 M0) {σ : Type} {s0 : σ} (Q : σ → Mem → Prop)
    (E : Exn → Mem → Prop) (hQ : ∀ M, LoopState m r ab ib (.loc lb lq) (.loc sb sq) g sh.length M → Q s0 M) :
    wp (forIn forever s0 fun _ _ => do
      let t5 : BitVec 64 ← load (Ptr.loc ib [])
      let t6 : Ptr ← load (Ptr.loc ab ([] ++ [1]))
      checkObject t6
      let t7 ← vector.size 64 (t6.field 0)
      if t5.ult t7 = false then pure (ForInStep.done s0)
        else do
          let t9 : Ptr ← load (Ptr.loc ab ([] ++ [0]))
          checkObject t9
          let t10 : BitVec 64 ← load (Ptr.loc ib [])
          let t11 ← vector.index 64 (t9.field 0) t10
          let t12 : BitVec W ← load t11
          let t13 : Ptr ← load (Ptr.loc ab ([] ++ [1]))
          checkObject t13
          let t14 : BitVec 64 ← load (Ptr.loc ib [])
          let t15 ← vector.index 64 (t13.field 0) t14
          let t16 : BitVec W ← load t15
          let t8 ← alloc (Storable.toVal (f t12 t16))
          let t17 : BitVec W ← load t8
          vector.push_back 64 CxxTarget.stdImpl Val.indeterminate (Ptr.loc r []) (Storable.toVal t17)
          free t8
          let t18 : BitVec 64 ← load (Ptr.loc ib [])
          store (Ptr.loc ib []) (t18 + 1#64)
          pure (ForInStep.yield s0)) Q E M0 := by
  apply wp_forever _ _ (fun _ M => ∃ i, i ≤ sh.length ∧ LoopState m r ab ib (.loc lb lq) (.loc sb sq) g i M)
    (fun _ M => sh.length - cnt M ib)
  · exact ⟨0, Nat.zero_le _, hS0⟩
  rintro _ M ⟨i, hi, hS⟩
  have hvlM := vectorAt_frame hvl hwf hS.1.2.2.2.2.1
  have hvsM := vectorAt_frame hvs hwf hS.1.2.2.2.2.1
  have hib := hS.2.1
  have ha0 := hS.2.2.1
  have ha1 := hS.2.2.2.1
  have hcnt : cnt M ib = i := by rw [cnt_eq hib, toNat_ofNat_lt (by cxx_omega)]
  cxx_vcgen
  refine ⟨_, hib, _, Storable.ofVal_toVal _, _, ha1, _, Storable.ofVal_toVal _, vectorAt_obj hvsM, ?_⟩
  rw [Ptr.field_loc, wp_vector_size hvsM]
  have hult : (BitVec.ofNat 64 i).ult (BitVec.ofNat 64 (List.map Storable.toVal sh).length) =
      decide (i < sh.length) := by
    simp only [BitVec.ult, List.length_map, toNat_ofNat_lt (show i < 2 ^ 64 by cxx_omega),
      toNat_ofNat_lt (show sh.length < 2 ^ 64 by cxx_omega)]
  rw [hult]
  refine ⟨fun hge => ?_, fun hlt => ?_⟩
  · obtain rfl : i = sh.length := by simp at hge; cxx_omega
    exact hQ M hS
  have hi' : i < sh.length := by simpa using hlt
  have hi64 : (BitVec.ofNat 64 i).toNat = i := toNat_ofNat_lt (by cxx_omega)
  refine ⟨_, ha0, _, Storable.ofVal_toVal _, vectorAt_obj hvlM, _, hib, _, Storable.ofVal_toVal _, ?_⟩
  rw [Ptr.field_loc]
  apply wp_vector_index hvlM _ (by rw [hi64]; simp; cxx_omega)
  intro d1 hd1
  rw [hi64]
  refine ⟨_, read_offset_arrayAt (vectorAt_arrayAt hvlM hd1 (by cxx_omega)) i (by cxx_omega), _, Storable.ofVal_toVal _, _,
    ha1, _, Storable.ofVal_toVal _, vectorAt_obj hvsM, _, hib, _, Storable.ofVal_toVal _, ?_⟩
  rw [Ptr.field_loc]
  apply wp_vector_index hvsM _ (by rw [hi64]; simp; cxx_omega)
  intro d2 hd2
  rw [hi64]
  refine ⟨_, read_offset_arrayAt (vectorAt_arrayAt hvsM hd2 (by cxx_omega)) i hi', _, Storable.ofVal_toVal _, _,
    read_allocate_next _ _, _, Storable.ofVal_toVal _, ?_⟩
  refine local_push_cell hS.1 (by simp; cxx_omega) _ _ _ ?_
  intro M' hL' hn' hfr' hold'
  have hgi : g i = f (lg[i]'(by cxx_omega)) (sh[i]'hi') := by
    rw [hg i hi', List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by cxx_omega),
      List.getElem?_eq_getElem hi']
    rfl
  rw [← hgi] at hL'
  refine loopState_next hS hL' (by simp; cxx_omega) hfr' hold' _ (fun M'' hS'' => ⟨⟨i + 1, by cxx_omega, hS''⟩, ?_⟩)
  rw [hcnt, cnt_eq hS''.2.1, toNat_ofNat_lt (by cxx_omega)]
  cxx_omega

/-- The second loop of `|` and `^`: `result_data.push_back(longer->data[i])` for the other limbs of the longer
object. -/
theorem loop_longer {m : Mem} (hwf : m.wf) {r ab ib lb sb : Nat}
    {lq sq : List Nat} {lg sh : List (BitVec W)} (hvl : vectorAt 64 m (.loc lb (lq ++ [0])) (lg.map Storable.toVal))
    (hls : sh.length ≤ lg.length) (hlg : lg.length < 2 ^ 60) (g : Nat → BitVec W)
    (hg : ∀ k, sh.length ≤ k → k < lg.length → g k = lg.getD k 0)
    (M0 : Mem) (hS0 : LoopState m r ab ib (.loc lb lq) (.loc sb sq) g sh.length M0) {σ : Type} {s0 : σ} (Q : σ → Mem → Prop)
    (E : Exn → Mem → Prop) (hQ : ∀ M, LoopState m r ab ib (.loc lb lq) (.loc sb sq) g lg.length M → Q s0 M) :
    wp (forIn forever s0 fun _ _ => do
      let t20 : BitVec 64 ← load (Ptr.loc ib [])
      let t21 : Ptr ← load (Ptr.loc ab ([] ++ [0]))
      checkObject t21
      let t22 ← vector.size 64 (t21.field 0)
      if t20.ult t22 = false then pure (ForInStep.done s0)
        else do
          let t23 : Ptr ← load (Ptr.loc ab ([] ++ [0]))
          checkObject t23
          let t24 : BitVec 64 ← load (Ptr.loc ib [])
          let t25 ← vector.index 64 (t23.field 0) t24
          let t26 : BitVec W ← load t25
          vector.push_back 64 CxxTarget.stdImpl Val.indeterminate (Ptr.loc r []) (Storable.toVal t26)
          let t18 : BitVec 64 ← load (Ptr.loc ib [])
          store (Ptr.loc ib []) (t18 + 1#64)
          pure (ForInStep.yield s0)) Q E M0 := by
  apply wp_forever _ _ (fun _ M => ∃ i, sh.length ≤ i ∧ i ≤ lg.length ∧
      LoopState m r ab ib (.loc lb lq) (.loc sb sq) g i M) (fun _ M => lg.length - cnt M ib)
  · exact ⟨sh.length, Nat.le_refl _, hls, hS0⟩
  rintro _ M ⟨i, hi0, hi, hS⟩
  have hvlM := vectorAt_frame hvl hwf hS.1.2.2.2.2.1
  have hib := hS.2.1
  have ha0 := hS.2.2.1
  have hcnt : cnt M ib = i := by rw [cnt_eq hib, toNat_ofNat_lt (by cxx_omega)]
  cxx_vcgen
  refine ⟨_, hib, _, Storable.ofVal_toVal _, _, ha0, _, Storable.ofVal_toVal _, vectorAt_obj hvlM, ?_⟩
  rw [Ptr.field_loc, wp_vector_size hvlM]
  have hult : (BitVec.ofNat 64 i).ult (BitVec.ofNat 64 (List.map Storable.toVal lg).length) =
      decide (i < lg.length) := by
    simp only [BitVec.ult, List.length_map, toNat_ofNat_lt (show i < 2 ^ 64 by cxx_omega),
      toNat_ofNat_lt (show lg.length < 2 ^ 64 by cxx_omega)]
  rw [hult]
  refine ⟨fun hge => ?_, fun hlt => ?_⟩
  · obtain rfl : i = lg.length := by simp at hge; cxx_omega
    exact hQ M hS
  have hi' : i < lg.length := by simpa using hlt
  have hi64 : (BitVec.ofNat 64 i).toNat = i := toNat_ofNat_lt (by cxx_omega)
  refine ⟨_, ha0, _, Storable.ofVal_toVal _, vectorAt_obj hvlM, _, hib, _, Storable.ofVal_toVal _, ?_⟩
  rw [Ptr.field_loc]
  apply wp_vector_index hvlM _ (by rw [hi64]; simp; cxx_omega)
  intro d1 hd1
  rw [hi64]
  refine ⟨_, read_offset_arrayAt (vectorAt_arrayAt hvlM hd1 (by cxx_omega)) i hi', _, Storable.ofVal_toVal _, ?_⟩
  refine local_push hS.1 (by simp; cxx_omega) _ _ _ ?_
  intro M' hL' hn' hfr' hold'
  have hgi : g i = lg[i]'hi' := by
    rw [hg i hi0 hi', List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
    rfl
  rw [← hgi] at hL'
  refine loopState_next hS hL' hn' hfr' hold' _ (fun M'' hS'' => ⟨⟨i + 1, by cxx_omega, by cxx_omega, hS''⟩, ?_⟩)
  rw [hcnt, cnt_eq hS''.2.1, toNat_ofNat_lt (by cxx_omega)]
  cxx_omega

/-- The end of `|` and `^`: the constructor of the result, the end of the counter `i`, the destructor of the local
vector and its end, and the end of the pair `arg`. -/
theorem pair_tail {m M : Mem} {r ab ib : Nat} {lp sp : Ptr} {g : Nat → BitVec W} {n : Nat}
    (hS : LoopState m r ab ib lp sp g n M) {rb : Nat} {rp : List Nat} {v0 v1 : Val}
    (hret : m.read (.loc rb rp) = some (.struct [v0, v1])) (hwf : m.wf) (s : BitVec 8) (K : Mem → Prop)
    (E E' : Exn → Mem → Prop)
    (hK : ∀ M', Result m rb rp ((List.range n).map g) s ((M'.deallocate r).deallocate ab) → K M') :
    wp (Cpp.yabil.bigint.BigInt.«ctor(std::vector<bigint_base_t> &&, Sign)» (.loc rb rp) (.loc r []) s)
      (fun _ m' => (m'.val ib).isSome = true ∧ wp (vector.dtor 64 (.loc r []))
        (fun _ m' => (m'.val r).isSome = true ∧ ((m'.deallocate r).val ab).isSome = true ∧ K m') E'
        (m'.deallocate ib)) E M := by
  obtain ⟨hL, hib, ha0, _, hab, hab', habr, hib0, hib', hibr, habib, hst⟩ := hS
  have hrb : rb < m.next := Mem.blk_lt_of_read hwf hret
  have hmr : m.next ≤ r := hL.2.2.1
  refine local_ctor hL hret hwf s _ E (fun M5 hR he5 hn5 hf5 hd5 => ?_)
  have hwf5 : M5.wf := by obtain ⟨_, _, _, _, _, h, _⟩ := hR; exact h
  have hst5 : ∀ d, vectorData M5 (.loc rb (rp ++ [0])) d → ∀ b, d.block = some b → b ≠ ab ∧ b ≠ ib ∧ b ≠ r :=
    fun d hd b hb => ⟨(hst d (hd5 d hd) b hb).1, (hst d (hd5 d hd) b hb).2,
      fun e => vectorData_block_ne_self hL.1 (hd5 d hd) (e ▸ hb)⟩
  have hib5 : M5.val ib = M.val ib := hf5 ib hib0 hib' hibr (fun d hd e => (hst d hd ib e).2 rfl)
  have hab5 : M5.val ab = M.val ab := hf5 ab hab hab' habr (fun d hd e => (hst d hd ab e).1 rfl)
  refine ⟨by rw [hib5]; exact Mem.val_isSome_of_read hib, ?_⟩
  have hR1 := hR.deallocate hrb hib0 (by cxx_omega) (fun d hd e => (hst5 d hd ib e).2.1 rfl)
  have hr5 : r < M5.next := Mem.blk_lt_of_read hwf5 he5
  refine local_dtor (Mem.wf_deallocate hwf5 (by cxx_omega)) (by rw [Mem.read_deallocate_other hibr.symm]; exact he5) _ E'
    (fun M6 hv6 hwf6 hn6 => ?_)
  have hR2 := hR1.congr hv6 hwf6 hn6
  have hd6 : ∀ d, vectorData M6 (.loc rb (rp ++ [0])) d → vectorData M5 (.loc rb (rp ++ [0])) d := fun d hd =>
    vectorData_frame hd (fun b hb => by
      obtain rfl : rb = b := by simpa [Ptr.block] using hb
      rw [hv6, Mem.val_deallocate, ite_eq_right (show rb ≠ ib by cxx_omega)])
  have hR3 := hR2.deallocate hrb hL.2.2.1 (by rw [hn6, Mem.deallocate_next]; exact hr5)
    (fun d hd e => (hst5 d (hd6 d hd) r e).2.2 rfl)
  have hab6 : (M6.deallocate r).val ab = M.val ab := by
    rw [Mem.val_deallocate, ite_eq_right (show ab ≠ r by cxx_omega), hv6, Mem.val_deallocate,
      ite_eq_right (show ab ≠ ib by cxx_omega), hab5]
  have hd7 : ∀ d, vectorData (M6.deallocate r) (.loc rb (rp ++ [0])) d → vectorData M5 (.loc rb (rp ++ [0])) d :=
    fun d hd => hd6 d (vectorData_frame hd (fun b hb => by
      obtain rfl : rb = b := by simpa [Ptr.block] using hb
      rw [Mem.val_deallocate, ite_eq_right (show rb ≠ r by cxx_omega)]))
  refine ⟨by rw [hab6]; exact Mem.val_isSome_of_read ha0,
    hK M6 (hR3.deallocate hrb hab (by rw [Mem.deallocate_next, hn6]; simp; cxx_omega)
      (fun d hd e => (hst5 d (hd7 d hd) ab e).1 rfl))⟩

/-! ## The sign rules -/

theorem sign_and_of_minus {sx sy : BitVec 8} (h : (sx == 1#8) = true) :
    (if (sy == 1#8) = true then 1#8 else 0#8) = if sx = 1 ∧ sy = 1 then 1#8 else 0#8 := by
  have : sx = 1#8 := by simpa using h
  subst this
  by_cases h2 : sy = 1#8 <;> simp [h2]

theorem sign_and_of_plus {sx sy : BitVec 8} (h : ¬(sx == 1#8) = true) :
    (0#8 : BitVec 8) = if sx = 1 ∧ sy = 1 then 1#8 else 0#8 := by
  have : sx ≠ 1#8 := by simpa using h
  simp [this]

theorem sign_or_of_plus {sx sy : BitVec 8} (h : (sx == 1#8) = false) :
    (if (sy == 1#8) = true then 1#8 else 0#8) = if sx = 1 ∨ sy = 1 then 1#8 else 0#8 := by
  have : sx ≠ 1#8 := by simpa using h
  by_cases h2 : sy = 1#8 <;> simp [this, h2]

theorem sign_or_of_minus {sx sy : BitVec 8} (h : ¬(sx == 1#8) = false) :
    (1#8 : BitVec 8) = if sx = 1 ∨ sy = 1 then 1#8 else 0#8 := by
  have : sx = 1#8 := by simpa using h
  simp [this]

theorem sign_xor (sx sy : BitVec 8) :
    (if (sx != sy) = true then 1#8 else 0#8) = if sx ≠ sy then 1#8 else 0#8 := by
  by_cases h : sx = sy <;> simp [h]

/-! ## `operator&` -/

/-- **`BigInt::operator&`**: for `BigInt` objects `x` (`this`) and `y` (`other`) with fewer than `2^60`
limbs, `x & y`, constructed in the return slot `ret`, is in canonical form, has magnitude `|x| & |y|` and is negative
exactly when both are; `x` and `y` are unchanged. Only the block of `ret` changes among the existing ones, the
result's storage is fresh, and the rest of `ret`'s block (the paths disjoint from `rp`) reads the same. -/
theorem and_correct (tb : Nat) (tp : List Nat) (ob : Nat) (op : List Nat) (rb : Nat) (rp : List Nat)
    (xs ys : List (BitVec W)) (sx sy : BitVec 8) (m : Mem) (hwf : m.wf)
    (hx : bigIntAt m tb tp xs sx) (hy : bigIntAt m ob op ys sy) (hxl : xs.length < 2 ^ 60) (hyl : ys.length < 2 ^ 60)
    (v0 v1 : Val) (hret : m.read (.loc rb rp) = some (.struct [v0, v1])) (hrt : rb ≠ tb) (hro : rb ≠ ob)
    (hrsx : ∀ d, vectorData m (.loc tb (tp ++ [0])) d → d.block ≠ some rb)
    (hrsy : ∀ d, vectorData m (.loc ob (op ++ [0])) d → d.block ≠ some rb) :
    wpOk (Cpp.yabil.bigint.BigInt.«operator&» (.loc tb tp) (.loc ob op) (.loc rb rp)) (fun _ m' =>
      ∃ zs : List (BitVec W), ∃ sz : BitVec 8, bigIntAt m' rb rp zs sz ∧ WellFormed zs sz ∧
        toInt zs sz = (if sx = 1 ∧ sy = 1 then -((value xs &&& value ys : Nat) : Int) else (value xs &&& value ys : Nat)) ∧
        bigIntAt m' tb tp xs sx ∧ bigIntAt m' ob op ys sy ∧ m'.wf ∧
        m.next ≤ m'.next ∧ (∀ b', b' < m.next → b' ≠ rb → m'.val b' = m.val b') ∧
        (∀ d, vectorData m' (.loc rb (rp ++ [0])) d → ∀ b', d.block = some b' → m.next ≤ b') ∧
        (∀ q, PathDisjoint rp q → m'.read (.loc rb q) = m.read (.loc rb q))) m := by
  obtain ⟨hvx, hsx⟩ := hx
  obtain ⟨hvy, hsy⟩ := hy
  cxx_vcgen [Cpp.yabil.bigint.BigInt.«operator&»]
  simp only [Ptr.field_loc]
  rw [wp_vector_size hvx]
  rw [wp_vector_size (vectorAt_allocate hvy hwf _)]
  simp only [Mem.allocate_next, List.length_map]
  rw [wp_min_lessU (x := BitVec.ofNat 64 xs.length) (y := BitVec.ofNat 64 ys.length)
    (by simp [Mem.read_loc, Mem.val_allocate]) (by simp [Mem.read_loc, Mem.val_allocate])]
  have hmin : ∀ M : Mem, M = ((m.allocate (Storable.toVal (BitVec.ofNat 64 xs.length))).allocate
      (Storable.toVal (BitVec.ofNat 64 ys.length))) →
      M.read (if (BitVec.ofNat 64 ys.length).toNat < (BitVec.ofNat 64 xs.length).toNat then Ptr.loc (m.next + 1) []
        else Ptr.loc m.next []) = some (.bv 64 (BitVec.ofNat 64 (min xs.length ys.length))) := by
    rintro M rfl
    rw [toNat_ofNat_lt (by cxx_omega), toNat_ofNat_lt (by cxx_omega)]
    split
    · rw [Nat.min_eq_right (by cxx_omega)]; simp [Mem.read_loc, Mem.val_allocate, Storable.toVal]
    · rw [Nat.min_eq_left (by cxx_omega)]; simp [Mem.read_loc, Mem.val_allocate, Storable.toVal]
  refine ⟨_, hmin _ rfl, _, Storable.ofVal_toVal _, by simp [Mem.val_allocate],
    by simp [Mem.val_allocate, Mem.val_deallocate], ?_⟩
  simp only [Mem.deallocate_next, Mem.allocate_next]
  refine wp_vector_ctor (by simp [Mem.read_loc, Mem.val_allocate]; rfl) _ _ (fun m2 hv2 hd2 hc2 => ?_)
  have hwfA : ∀ (a b : Val), (((m.allocate a).allocate b).deallocate (m.next + 1)).deallocate m.next |>.wf :=
    fun a b => Mem.wf_deallocate (Mem.wf_deallocate (Mem.wf_allocate (Mem.wf_allocate hwf _) _) (by simp))
      (by simp; cxx_omega)
  obtain ⟨hL2, he2, hn2, hf2⟩ := local_init (m := m) (Mem.wf_allocate (hwfA _ _) _)
    (show m.next ≤ m.next + 1 + 1 by cxx_omega) (by simp) (fun b hb => by
    simp [Mem.val_allocate, Mem.val_deallocate, show b ≠ m.next by cxx_omega, show b ≠ m.next + 1 by cxx_omega,
      show b ≠ m.next + 1 + 1 by cxx_omega]) hv2 hd2 hc2
  have hnl : (BitVec.ofNat 64 (min xs.length ys.length)).toNat = min xs.length ys.length :=
    toNat_ofNat_lt (by cxx_omega)
  refine local_reserve hL2 he2 _ (by decide) _ (by rw [hnl]; cxx_omega) _ _ (fun M3 hL3 hn3 hf3 _ => ?_)
  apply wp_forever _ _ (fun ⟨i⟩ M => i.toNat ≤ min xs.length ys.length ∧
      Local m (m.next + 1 + 1) ((List.range i.toNat).map (fun k => xs.getD k 0 &&& ys.getD k 0)) M)
    (fun ⟨i⟩ _ => min xs.length ys.length - i.toNat)
  · exact ⟨by simp, by simpa using hL3⟩
  have htb : tb < m.next := by obtain ⟨_, _, he, h⟩ := vectorAt_blk_lt hvx hwf; simp at he; cxx_omega
  have hob : ob < m.next := by obtain ⟨_, _, he, h⟩ := vectorAt_blk_lt hvy hwf; simp at he; cxx_omega
  rintro ⟨i⟩ M ⟨hi, hL⟩
  cxx_vcgen
  have hvxM := vectorAt_frame hvx hwf hL.2.2.2.2.1
  have hvyM := vectorAt_frame hvy hwf hL.2.2.2.2.1
  have hult : i.ult (BitVec.ofNat 64 (min xs.length ys.length)) = decide (i.toNat < min xs.length ys.length) := by
    simp [BitVec.ult, hnl]
  rw [hult]
  refine ⟨fun hge => ?_, fun hlt => ?_⟩
  · -- The end: `BigInt(std::move(result_data), sign)`.
    have hin : i.toNat = min xs.length ys.length := by simp at hge; cxx_omega
    rw [hin] at hL
    have hsxM : M.read (.loc tb (tp ++ [1])) = some (.bv 8 sx) := by
      rw [Mem.read_of_val_eq (hL.2.2.2.2.1 tb htb)]; exact hsx
    have hsyM : M.read (.loc ob (op ++ [1])) = some (.bv 8 sy) := by
      rw [Mem.read_of_val_eq (hL.2.2.2.2.1 ob hob)]; exact hsy
    refine ⟨_, hsxM, _, Storable.ofVal_toVal sx, fun h1 => ⟨_, hsyM, _, Storable.ofVal_toVal sy, ?_⟩, fun h1 => ?_⟩
    · exact local_tail hL hret hwf _ _ _ (fun M' hR => bin_post hwf ⟨hvx, hsx⟩ ⟨hvy, hsy⟩ hrt hro hrsx hrsy _ _ _
        (sign_and_of_minus h1) hR (value_and W_pos xs ys))
    · exact local_tail hL hret hwf _ _ _ (fun M' hR => bin_post hwf ⟨hvx, hsx⟩ ⟨hvy, hsy⟩ hrt hro hrsx hrsy _ _ _
        (sign_and_of_plus h1) hR (value_and W_pos xs ys))
  · -- Limb `i`: `result_data.push_back(data[i] & other.data[i])`.
    have hi' : i.toNat < min xs.length ys.length := by simpa using hlt
    have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
      rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by simp; cxx_omega)]; simp
    apply wp_vector_index hvxM i (by simp; cxx_omega)
    intro d1 hd1
    refine ⟨_, read_offset_arrayAt (vectorAt_arrayAt hvxM hd1 (by cxx_omega)) _ (by cxx_omega), _, Storable.ofVal_toVal _, ?_⟩
    apply wp_vector_index hvyM i (by simp; cxx_omega)
    intro d2 hd2
    refine ⟨_, read_offset_arrayAt (vectorAt_arrayAt hvyM hd2 (by cxx_omega)) _ (by cxx_omega), _, Storable.ofVal_toVal _, ?_⟩
    refine ⟨_, read_allocate_next _ _, _, Storable.ofVal_toVal _, ?_⟩
    refine local_push_cell hL (by simp; cxx_omega) _ _ _ ?_
    intro M' hL' _ _ _
    refine ⟨⟨by cxx_omega, ?_⟩, by cxx_omega⟩
    have e : (List.range (i + 1#64).toNat).map (fun k => xs.getD k 0 &&& ys.getD k 0) =
        (List.range i.toNat).map (fun k => xs.getD k 0 &&& ys.getD k 0) ++
          [xs[i.toNat]'(by cxx_omega) &&& ys[i.toNat]'(by cxx_omega)] := by
      rw [hi1, List.range_succ, List.map_append]
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i.toNat < xs.length by cxx_omega),
        List.getElem?_eq_getElem (show i.toNat < ys.length by cxx_omega)]
    rw [e]; exact hL'

set_option hygiene false in
/-- The common middle of the proofs of `|` and `^` (limb operation `f`, commutative by `comm`), after `cxx_vcgen`:
`get_longer_shorter`, the local vector, `reserve`, the counter `i` and both loops. Leaves the goal after the loops, in
the memory `M6` with `hS6 : LoopState …` for the limbs `f(x[k], y[k])` of the longer length `lg.length`
(`hmax : lg.length = max …`). -/
macro "pair_op_loops" f:term:max comm:term:max : tactic => `(tactic| (
  refine get_longer_shorter_objects tb tp ob op xs ys m.next _ (Mem.wf_allocate hwf _) (vectorAt_allocate hvx hwf _)
    (vectorAt_allocate hvy hwf _) (by simp [Mem.val_allocate]; rfl) _ _ (fun M1 h0 h1 hwf1 hn1 hf1 => ?_)
  simp only [Mem.allocate_next] at hn1 hf1
  have hfm1 : ∀ b, b < m.next → M1.val b = m.val b := fun b hb => by
    rw [hf1 b (by cxx_omega) (by cxx_omega)]; simp [Mem.val_allocate, show b ≠ m.next by cxx_omega]
  -- The longer and the shorter object.
  obtain ⟨lb, lq, sb, sq, lg, sh, hlp, hsp, hvl, hvs, hls, hmax, hor⟩ : ∃ lb lq sb sq, ∃ lg sh : List (BitVec W),
      (if xs.length < ys.length then Ptr.loc ob op else Ptr.loc tb tp) = .loc lb lq ∧
      (if xs.length < ys.length then Ptr.loc tb tp else Ptr.loc ob op) = .loc sb sq ∧
      vectorAt 64 m (.loc lb (lq ++ [0])) (lg.map Storable.toVal) ∧
      vectorAt 64 m (.loc sb (sq ++ [0])) (sh.map Storable.toVal) ∧ sh.length ≤ lg.length ∧
      lg.length = max xs.length ys.length ∧
      ∀ k, $f (lg.getD k 0) (sh.getD k 0) = $f (xs.getD k 0) (ys.getD k 0) := by
    by_cases hlt : xs.length < ys.length
    · exact ⟨ob, op, tb, tp, ys, xs, by simp [hlt], by simp [hlt], hvy, hvx, by cxx_omega, by cxx_omega,
        fun k => $comm _ _⟩
    · exact ⟨tb, tp, ob, op, xs, ys, by simp [hlt], by simp [hlt], hvx, hvy, by cxx_omega, by cxx_omega, fun k => rfl⟩
  rw [hlp] at h0
  rw [hsp] at h1
  have hlb : lb < m.next := by obtain ⟨_, _, he, h⟩ := vectorAt_blk_lt hvl hwf; simp at he; cxx_omega
  have hab1 : m.next < M1.next := Mem.blk_lt_of_read hwf1 h0
  refine wp_vector_ctor (by simp [Mem.read_loc, Mem.val_allocate]; rfl) _ _ (fun m2 hv2 hd2 hc2 => ?_)
  obtain ⟨hL2, he2, hn2, hf2⟩ := local_init (m := m) (Mem.wf_allocate hwf1 _) (show m.next ≤ M1.next by cxx_omega)
    (by simp) (fun b hb => by rw [Mem.val_allocate, ite_eq_right (show b ≠ M1.next by cxx_omega), hfm1 b hb]) hv2 hd2 hc2
  simp only [Mem.allocate_next] at hn2
  have hm2 : ∀ b, b < M1.next → m2.val b = M1.val b := fun b hb => by
    rw [hf2 b (by cxx_omega), Mem.val_allocate, ite_eq_right (show b ≠ M1.next by cxx_omega)]
  have hvl2 := vectorAt_frame hvl hwf hL2.2.2.2.2.1
  refine ⟨_, by rw [List.nil_append, Mem.read_of_val_eq (hm2 _ hab1)]; exact h0, _, Storable.ofVal_toVal _,
    vectorAt_obj hvl2, ?_⟩
  rw [Ptr.field_loc, wp_vector_size hvl2]
  refine local_reserve hL2 he2 _ (by decide) _ (by rw [List.length_map, toNat_ofNat_lt (by cxx_omega)]; cxx_omega) _ _
    (fun M3 hL3 hn3 hf3 hfr3 => ?_)
  refine exists_write (read_allocate_next _ _) (fun M4 hw4 => ?_)
  have hm3 : ∀ b, b < M1.next → M3.val b = M1.val b := fun b hb => by
    rw [hf3 b (by cxx_omega) (by cxx_omega), hm2 b hb]
  have hst3 : ∀ d, vectorData M3 (.loc M1.next []) d → ∀ b, d.block = some b → b < M3.next := fun d hd b hb =>
    vectorData_blk_lt hL3.1 hd hL3.2.1 b hb
  have hr3 : M1.next < M3.next := hL3.2.2.2.1
  have hv4 : ∀ b, b ≠ M3.next → M4.val b = M3.val b := fun b hb => by
    rw [Mem.val_write_other _ _ _ _ _ _ hw4 (Ne.symm hb), Mem.val_allocate, ite_eq_right hb]
  have hvd4 : ∀ d, vectorData M4 (.loc M1.next []) d → vectorData M3 (.loc M1.next []) d := fun d hd =>
    vectorData_frame hd (fun b hb => by
      obtain rfl : M1.next = b := by simpa [Ptr.block] using hb
      exact (hv4 _ (by cxx_omega)).symm)
  have hn4 : M4.next = M3.next + 1 := by rw [Mem.write_next _ _ _ _ hw4]; simp
  have hS0 : LoopState m M1.next m.next M3.next (.loc lb lq) (.loc sb sq) (fun k => $f (xs.getD k 0) (ys.getD k 0)) 0
      M4 := by
    refine ⟨?_, by rw [Mem.read_write_same _ _ _ _ _ hw4]; rfl, ?_, ?_, Nat.le_refl _, by cxx_omega, by cxx_omega, by cxx_omega,
      by cxx_omega, by cxx_omega, by cxx_omega, fun d hd b hb => ?_⟩
    · simpa using (hL3.allocate Val.indeterminate).write hw4 (by cxx_omega) (by cxx_omega) (fun d hd e => by
        have := hst3 d (vectorData_frame hd (fun b hb => by
          obtain rfl : M1.next = b := by simpa [Ptr.block] using hb
          rw [Mem.val_allocate, ite_eq_right (show M1.next ≠ M3.next by cxx_omega)])) _ e
        cxx_omega)
    · rw [Mem.read_of_val_eq (hv4 _ (by cxx_omega)), Mem.read_of_val_eq (hm3 _ hab1)]; exact h0
    · rw [Mem.read_of_val_eq (hv4 _ (by cxx_omega)), Mem.read_of_val_eq (hm3 _ hab1)]; exact h1
    · have h1' := hfr3 d (hvd4 d hd) b hb
      have h2' := hst3 d (hvd4 d hd) b hb
      cxx_omega
  refine loop_shorter $f hwf hvl hvs hls (by cxx_omega) _ (fun k _ => (hor k).symm) M4 hS0 _ _
    (fun M5 hS5 => ?_)
  refine loop_longer hwf hvl hls (by cxx_omega) _ (fun k hk1 hk2 => ?_) M5 hS5 _ _ (fun M6 hS6 => ?_)
  · have h0 : sh.getD k 0 = 0 := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hk1]; rfl
    rw [← hor k, h0]; simp))

/-! ## `operator|` -/

/-- **`BigInt::operator|`**, with the hypotheses of `and_correct`: `x | y` is in canonical form, has
magnitude `|x| | |y|` and is negative when either is. -/
theorem or_correct (tb : Nat) (tp : List Nat) (ob : Nat) (op : List Nat) (rb : Nat) (rp : List Nat)
    (xs ys : List (BitVec W)) (sx sy : BitVec 8) (m : Mem) (hwf : m.wf)
    (hx : bigIntAt m tb tp xs sx) (hy : bigIntAt m ob op ys sy) (hxl : xs.length < 2 ^ 60) (hyl : ys.length < 2 ^ 60)
    (v0 v1 : Val) (hret : m.read (.loc rb rp) = some (.struct [v0, v1])) (hrt : rb ≠ tb) (hro : rb ≠ ob)
    (hrsx : ∀ d, vectorData m (.loc tb (tp ++ [0])) d → d.block ≠ some rb)
    (hrsy : ∀ d, vectorData m (.loc ob (op ++ [0])) d → d.block ≠ some rb) :
    wpOk (Cpp.yabil.bigint.BigInt.«operator|» (.loc tb tp) (.loc ob op) (.loc rb rp)) (fun _ m' =>
      ∃ zs : List (BitVec W), ∃ sz : BitVec 8, bigIntAt m' rb rp zs sz ∧ WellFormed zs sz ∧
        toInt zs sz = (if sx = 1 ∨ sy = 1 then -((value xs ||| value ys : Nat) : Int) else (value xs ||| value ys : Nat)) ∧
        bigIntAt m' tb tp xs sx ∧ bigIntAt m' ob op ys sy ∧ m'.wf ∧
        m.next ≤ m'.next ∧ (∀ b', b' < m.next → b' ≠ rb → m'.val b' = m.val b') ∧
        (∀ d, vectorData m' (.loc rb (rp ++ [0])) d → ∀ b', d.block = some b' → m.next ≤ b') ∧
        (∀ q, PathDisjoint rp q → m'.read (.loc rb q) = m.read (.loc rb q))) m := by
  obtain ⟨hvx, hsx⟩ := hx
  obtain ⟨hvy, hsy⟩ := hy
  cxx_vcgen [Cpp.yabil.bigint.BigInt.«operator|»]
  simp only [Ptr.field_loc]
  pair_op_loops (fun a b => a ||| b) BitVec.or_comm
  have htb : tb < m.next := by obtain ⟨_, _, he, h⟩ := vectorAt_blk_lt hvx hwf; simp at he; cxx_omega
  have hob : ob < m.next := by obtain ⟨_, _, he, h⟩ := vectorAt_blk_lt hvy hwf; simp at he; cxx_omega
  have hsxM : M6.read (.loc tb (tp ++ [1])) = some (.bv 8 sx) := by
    rw [Mem.read_of_val_eq (hS6.1.2.2.2.2.1 tb htb)]; exact hsx
  have hsyM : M6.read (.loc ob (op ++ [1])) = some (.bv 8 sy) := by
    rw [Mem.read_of_val_eq (hS6.1.2.2.2.2.1 ob hob)]; exact hsy
  have hfin : ∀ s : BitVec 8, s = (if sx = 1 ∨ sy = 1 then 1#8 else 0#8) → ∀ M' : Mem, Result m rb rp
      ((List.range lg.length).map (fun k => xs.getD k 0 ||| ys.getD k 0)) s M' →
      ∃ zs sz, bigIntAt M' rb rp zs sz ∧ WellFormed zs sz ∧
        (toInt zs sz = if sx = 1 ∨ sy = 1 then -↑(value xs ||| value ys) else ↑(value xs ||| value ys)) ∧
        bigIntAt M' tb tp xs sx ∧ bigIntAt M' ob op ys sy ∧ M'.wf ∧ m.next ≤ M'.next ∧
        (∀ b', b' < m.next → b' ≠ rb → M'.val b' = m.val b') ∧
        (∀ d, vectorData M' (.loc rb (rp ++ [0])) d → ∀ b', d.block = some b' → m.next ≤ b') ∧
        ∀ q, PathDisjoint rp q → M'.read (.loc rb q) = m.read (.loc rb q) :=
    fun s hs M' hR => bin_post hwf ⟨hvx, hsx⟩ ⟨hvy, hsy⟩ hrt hro hrsx hrsy _ _ s hs hR
      (by rw [hmax]; exact value_or W_pos xs ys)
  refine ⟨_, hsxM, _, Storable.ofVal_toVal sx, fun h1 => ⟨_, hsyM, _, Storable.ofVal_toVal sy, ?_⟩, fun h1 => ?_⟩
  · exact pair_tail hS6 hret hwf _ _ _ _ (fun M' hR => hfin _ (sign_or_of_plus h1) _ hR)
  · exact pair_tail hS6 hret hwf _ _ _ _ (fun M' hR => hfin _ (sign_or_of_minus h1) _ hR)

/-! ## `operator^` -/

/-- **`BigInt::operator^`**, with the hypotheses of `and_correct`: `x ^ y` is in canonical form, has
magnitude `|x| ^ |y|` and is negative when the signs differ. -/
theorem xor_correct (tb : Nat) (tp : List Nat) (ob : Nat) (op : List Nat) (rb : Nat) (rp : List Nat)
    (xs ys : List (BitVec W)) (sx sy : BitVec 8) (m : Mem) (hwf : m.wf)
    (hx : bigIntAt m tb tp xs sx) (hy : bigIntAt m ob op ys sy) (hxl : xs.length < 2 ^ 60) (hyl : ys.length < 2 ^ 60)
    (v0 v1 : Val) (hret : m.read (.loc rb rp) = some (.struct [v0, v1])) (hrt : rb ≠ tb) (hro : rb ≠ ob)
    (hrsx : ∀ d, vectorData m (.loc tb (tp ++ [0])) d → d.block ≠ some rb)
    (hrsy : ∀ d, vectorData m (.loc ob (op ++ [0])) d → d.block ≠ some rb) :
    wpOk (Cpp.yabil.bigint.BigInt.«operator^» (.loc tb tp) (.loc ob op) (.loc rb rp)) (fun _ m' =>
      ∃ zs : List (BitVec W), ∃ sz : BitVec 8, bigIntAt m' rb rp zs sz ∧ WellFormed zs sz ∧
        toInt zs sz = (if sx ≠ sy then -((value xs ^^^ value ys : Nat) : Int) else (value xs ^^^ value ys : Nat)) ∧
        bigIntAt m' tb tp xs sx ∧ bigIntAt m' ob op ys sy ∧ m'.wf ∧
        m.next ≤ m'.next ∧ (∀ b', b' < m.next → b' ≠ rb → m'.val b' = m.val b') ∧
        (∀ d, vectorData m' (.loc rb (rp ++ [0])) d → ∀ b', d.block = some b' → m.next ≤ b') ∧
        (∀ q, PathDisjoint rp q → m'.read (.loc rb q) = m.read (.loc rb q))) m := by
  obtain ⟨hvx, hsx⟩ := hx
  obtain ⟨hvy, hsy⟩ := hy
  cxx_vcgen [Cpp.yabil.bigint.BigInt.«operator^»]
  simp only [Ptr.field_loc]
  pair_op_loops (fun a b => a ^^^ b) BitVec.xor_comm
  have htb : tb < m.next := by obtain ⟨_, _, he, h⟩ := vectorAt_blk_lt hvx hwf; simp at he; cxx_omega
  have hob : ob < m.next := by obtain ⟨_, _, he, h⟩ := vectorAt_blk_lt hvy hwf; simp at he; cxx_omega
  have hsxM : M6.read (.loc tb (tp ++ [1])) = some (.bv 8 sx) := by
    rw [Mem.read_of_val_eq (hS6.1.2.2.2.2.1 tb htb)]; exact hsx
  have hsyM : M6.read (.loc ob (op ++ [1])) = some (.bv 8 sy) := by
    rw [Mem.read_of_val_eq (hS6.1.2.2.2.2.1 ob hob)]; exact hsy
  have hfin : ∀ s : BitVec 8, s = (if sx ≠ sy then 1#8 else 0#8) → ∀ M' : Mem, Result m rb rp
      ((List.range lg.length).map (fun k => xs.getD k 0 ^^^ ys.getD k 0)) s M' →
      ∃ zs sz, bigIntAt M' rb rp zs sz ∧ WellFormed zs sz ∧
        (toInt zs sz = if sx ≠ sy then -↑(value xs ^^^ value ys) else ↑(value xs ^^^ value ys)) ∧
        bigIntAt M' tb tp xs sx ∧ bigIntAt M' ob op ys sy ∧ M'.wf ∧ m.next ≤ M'.next ∧
        (∀ b', b' < m.next → b' ≠ rb → M'.val b' = m.val b') ∧
        (∀ d, vectorData M' (.loc rb (rp ++ [0])) d → ∀ b', d.block = some b' → m.next ≤ b') ∧
        ∀ q, PathDisjoint rp q → M'.read (.loc rb q) = m.read (.loc rb q) :=
    fun s hs M' hR => bin_post hwf ⟨hvx, hsx⟩ ⟨hvy, hsy⟩ hrt hro hrsx hrsy _ _ s hs hR
      (by rw [hmax]; exact value_xor W_pos xs ys)
  refine ⟨_, hsxM, _, Storable.ofVal_toVal sx, _, hsyM, _, Storable.ofVal_toVal sy, ?_⟩
  exact pair_tail hS6 hret hwf _ _ _ _ (fun M' hR => hfin _ (sign_xor sx sy) _ hR)

/-! ## `operator~` -/

/-- A store through the data pointer `d` of the local vector, into element `k`: the vector holds the list with element
`k` replaced; only the storage's block changes. -/
theorem Local.store {m M M' : Mem} {r : Nat} {L : List (BitVec W)} (h : Local m r L M) {d : Ptr}
    (hd : vectorData M (.loc r []) d) {k : Nat} (hk : k < L.length) {x : BitVec W}
    (hw : M.write (d.offset k) (Storable.toVal x) = some M') :
    Local m r (L.set k x) M' ∧ vectorData M' (.loc r []) d ∧ (∀ b, d.block ≠ some b → M'.val b = M.val b) := by
  obtain ⟨hv, hwfM, hmr, hrM, hfrM, hfreshM⟩ := h
  obtain ⟨hv', hd', b, q, hq, hb⟩ := store_result hv hd (vectorData_block_ne_self hv hd) hk hw
  rw [hq] at hw
  have hfr : ∀ b', d.block ≠ some b' → M'.val b' = M.val b' := fun b' hb' =>
    Mem.val_write_other _ _ _ _ _ _ hw (fun e => hb' (e ▸ hb))
  refine ⟨⟨hv', Mem.wf_write hwfM hw, hmr, by rw [Mem.write_next _ _ _ _ hw]; exact hrM, fun b' hb' => ?_,
    fun d' hd'' => by rw [vectorData_unique hd'' hd']; exact hfreshM d hd⟩, hd', hfr⟩
  rw [hfr b' (fun e => by have := hfreshM d hd b' e; cxx_omega), hfrM b' hb']

/-- Setting the first element after a prefix of `k` elements. -/
theorem set_append_replicate {α : Type} (A : List α) (v z : α) (j : Nat) :
    (A ++ List.replicate (j + 1) z).set A.length v = A ++ [v] ++ List.replicate j z := by
  induction A with
  | nil => rfl
  | cons a A ih => simp [ih]

theorem sign_not (sx : BitVec 8) : (if (sx == 0#8) = true then 1#8 else 0#8) = if sx = 0 then 1#8 else 0#8 := by
  by_cases h : sx = 0 <;> simp [h]

/-- The pointer the cell of block `c` holds (`null` when it holds none). -/
def ptrIn (M : Mem) (c : Nat) : Ptr :=
  match M.read (.loc c []) with
  | some (.ptr p) => p
  | _ => .null

theorem ptrIn_eq {M : Mem} {c : Nat} {p : Ptr} (h : M.read (.loc c []) = some (.ptr p)) : ptrIn M c = p := by
  simp [ptrIn, h]

/-- **`BigInt::operator~`**: for a `BigInt` object `x` (`this`) with fewer than `2^60` limbs, `~x`,
constructed in the return slot `ret`, is in canonical form, has magnitude `2^(W·n) - 1 - |x|` (every one of the `n`
limbs complemented) and the opposite sign (`Minus` for a `Plus` `x`); `x` is unchanged. Only the block of `ret` changes
among the existing ones, the result's storage is fresh, and the rest of `ret`'s block (the paths disjoint from `rp`)
reads the same. -/
theorem not_correct (tb : Nat) (tp : List Nat) (rb : Nat) (rp : List Nat) (xs : List (BitVec W)) (sx : BitVec 8)
    (m : Mem) (hwf : m.wf) (hx : bigIntAt m tb tp xs sx) (hxl : xs.length < 2 ^ 60)
    (v0 v1 : Val) (hret : m.read (.loc rb rp) = some (.struct [v0, v1])) (hrt : rb ≠ tb)
    (hrsx : ∀ d, vectorData m (.loc tb (tp ++ [0])) d → d.block ≠ some rb) :
    wpOk (Cpp.yabil.bigint.BigInt.«operator~» (.loc tb tp) (.loc rb rp)) (fun _ m' =>
      ∃ zs : List (BitVec W), ∃ sz : BitVec 8, bigIntAt m' rb rp zs sz ∧ WellFormed zs sz ∧
        toInt zs sz = (if sx = 0 then -((2 ^ (W * xs.length) - 1 - value xs : Nat) : Int)
          else (2 ^ (W * xs.length) - 1 - value xs : Nat)) ∧
        bigIntAt m' tb tp xs sx ∧ m'.wf ∧ m.next ≤ m'.next ∧ (∀ b', b' < m.next → b' ≠ rb → m'.val b' = m.val b') ∧
        (∀ d, vectorData m' (.loc rb (rp ++ [0])) d → ∀ b', d.block = some b' → m.next ≤ b') ∧
        (∀ q, PathDisjoint rp q → m'.read (.loc rb q) = m.read (.loc rb q))) m := by
  obtain ⟨hvx, hsx⟩ := hx
  cxx_vcgen [Cpp.yabil.bigint.BigInt.«operator~», cxx_fn% std.transform : Ptr → Ptr → Ptr → Ptr → CxxM Ptr,
    cxx_fn% yabil.bigint.BigInt.«operator~».lambda_1.«operator()»]
  simp only [Ptr.field_loc]
  have htb : tb < m.next := by obtain ⟨_, _, he, h⟩ := vectorAt_blk_lt hvx hwf; simp at he; cxx_omega
  have hrb : rb < m.next := Mem.blk_lt_of_read hwf hret
  obtain ⟨dx, hdx⟩ := vectorAt_data hvx
  have hdxl := vectorData_blk_lt hvx hdx hwf
  rw [wp_vector_size (vectorAt_allocate hvx hwf _)]
  have hn64 : (BitVec.ofNat 64 (List.map Storable.toVal xs).length).toNat = xs.length := by
    rw [List.length_map, toNat_ofNat_lt (by cxx_omega)]
  rw [wp_vector_checkMaxSize _ _ _ (max_size_ok (by rw [hn64]; cxx_omega))]
  refine wp_vector_ctor_n 64 _ m.next [] _ _ (Mem.wf_allocate hwf _) _ (by simp [Mem.read_loc, Mem.val_allocate]; rfl)
    _ _ ?_
  intro m2 hv2 hkm2 hfresh2 _
  have hwf2 := hkm2.wf
  have hn2 := hkm2.next_le
  have hf2 := hkm2.val
  rw [hn64] at hv2
  simp only [Mem.allocate_next] at hn2 hf2 hfresh2
  have hk2 : ∀ b, b < m.next → m2.val b = m.val b := fun b hb => by
    rw [hf2 b (by cxx_omega) (by cxx_omega)]; simp [Mem.val_allocate, show b ≠ m.next by cxx_omega]
  have hvx2 := vectorAt_frame hvx hwf hk2
  refine wp_vector_begin hvx2 _ _ (fun d1 hd1 => ?_)
  rw [vectorData_unique hd1 (vectorData_frame hdx (fun b hb => by
    obtain rfl : tb = b := by simpa [Ptr.block] using hb
    exact hk2 _ htb))]
  refine wp_vector_end hvx2 _ _ (fun d1 hd1 => ?_)
  rw [vectorData_unique hd1 (vectorData_frame hdx (fun b hb => by
    obtain rfl : tb = b := by simpa [Ptr.block] using hb
    exact hk2 _ htb))]
  refine wp_vector_begin hv2 _ _ (fun dr hdr => ?_)
  simp only [List.length_map, Mem.allocate_next]
  have hdrl : ∀ b, dr.block = some b → m.next < b ∧ b < m2.next := fun b hb =>
    ⟨by have := hfresh2 dr hdr b hb; cxx_omega, vectorData_blk_lt hv2 hdr hwf2 b hb⟩
  apply wp_forever _ _ (fun _ M => ∃ k, k ≤ xs.length ∧
      M.read (.loc (m2.next + 1) []) = some (.ptr (dx.offset (k : Nat))) ∧
      M.read (.loc (m2.next + 1 + 1) []) = some (.ptr (dx.offset xs.length)) ∧
      M.read (.loc (m2.next + 1 + 1 + 1) []) = some (.ptr (dr.offset (k : Nat))) ∧
      Local m m.next ((xs.take k).map (fun v => ~~~v) ++ List.replicate (xs.length - k) 0) M ∧
      vectorData M (.loc m.next []) dr ∧ M.next = m2.next + 4 ∧ (M.val m2.next).isSome = true)
    (fun _ M => xs.length - ((ptrIn M (m2.next + 1)).lastIndex - dx.lastIndex))
  · have hv2' : vectorAt 64 m2 (.loc m.next []) ((List.replicate xs.length (0 : BitVec W)).map Storable.toVal) := by
      rw [List.map_replicate]; exact hv2
    have hL2 : Local m m.next (List.replicate xs.length 0) m2 :=
      ⟨hv2', hwf2, Nat.le_refl _, by cxx_omega, hk2, fun d hd b hb => by have := hfresh2 d hd b hb; cxx_omega⟩
    have hL3 := (((hL2.allocate CppClass.yabil.bigint.BigInt.«operator~».lambda_1.indeterminate).allocate
      (Storable.toVal dx)).allocate (Storable.toVal (dx.offset xs.length))).allocate (Storable.toVal dr)
    refine ⟨0, Nat.zero_le _, ?_, ?_, ?_, by simpa using hL3, ?_, by simp, by simp [Mem.val_allocate]⟩
    · simp [Mem.read_loc, Mem.val_allocate]
    · simp [Mem.read_loc, Mem.val_allocate]
    · simp [Mem.read_loc, Mem.val_allocate]
    · exact vectorData_frame hdr (fun b hb => by
        obtain rfl : m.next = b := by simpa [Ptr.block] using hb
        rw [Mem.val_allocate_ne (by simp; cxx_omega), Mem.val_allocate_ne (by simp; cxx_omega),
          Mem.val_allocate_ne (by simp; cxx_omega), Mem.val_allocate_ne (by cxx_omega)])
  rintro _ M ⟨k, hk, h1, h2, h3, hL, hd, hn, hlam⟩
  have hvxM := vectorAt_frame hvx hwf hL.2.2.2.2.1
  have hdxM : vectorData M (.loc tb (tp ++ [0])) dx := vectorData_frame hdx (fun b hb => by
    obtain rfl : tb = b := by simpa [Ptr.block] using hb
    exact hL.2.2.2.2.1 _ htb)
  have hAx : 0 < xs.length → arrayAt M dx xs := fun h => vectorAt_arrayAt hvxM hdxM h
  have hdrM : ∀ d, vectorData M (.loc m.next []) d → ∀ b, d.block = some b → m.next < b ∧ b < m2.next :=
    fun d hd' b hb => by rw [vectorData_unique hd' hd] at hb; have := hdrl b hb; cxx_omega
  have hcnt : ∀ j, 0 < xs.length → ptrIn M (m2.next + 1) = dx.offset (j : Nat) →
      (ptrIn M (m2.next + 1)).lastIndex - dx.lastIndex = j := fun j hpos h => by
    rw [h, arrayAt_lastIndex_offset (hAx hpos)]; cxx_omega
  cxx_vcgen
  refine ⟨_, h1, _, Storable.ofVal_toVal _, _, h2, _, Storable.ofVal_toVal _, ?_⟩
  rw [wp_ptrEq_range hAx k xs.length hk (Nat.le_refl _)]
  refine ⟨fun hdone => ?_, fun hcont => ?_⟩
  · -- The end of `transform`, then `BigInt(std::move(result_data), sign)`.
    have hkn : k = xs.length := by simpa using hdone
    rw [hkn, List.take_length, Nat.sub_self, List.replicate_zero, List.append_nil] at hL
    have hfree : ∀ b, m2.next ≤ b → ∀ M', Local m m.next (xs.map (fun v => ~~~v)) M' →
        vectorData M' (.loc m.next []) dr → b < M'.next →
        Local m m.next (xs.map (fun v => ~~~v)) (M'.deallocate b) ∧ vectorData (M'.deallocate b) (.loc m.next []) dr :=
      fun b hb M' hL' hd' hbn => ⟨hL'.deallocate (by cxx_omega) (by cxx_omega) hbn (fun d hd'' e => by
          rw [vectorData_unique hd'' hd'] at e; have := hdrl b e; cxx_omega),
        vectorData_frame hd' (fun b' hb' => by
          obtain rfl : m.next = b' := by simpa [Ptr.block] using hb'
          rw [Mem.val_deallocate, ite_eq_right (show m.next ≠ b by cxx_omega)])⟩
    have hc3 := hfree (m2.next + 1 + 1 + 1) (by cxx_omega) M hL hd (by cxx_omega)
    have hc2 := hfree (m2.next + 1 + 1) (by cxx_omega) _ hc3.1 hc3.2 (by simp; cxx_omega)
    have hc1 := hfree (m2.next + 1) (by cxx_omega) _ hc2.1 hc2.2 (by simp; cxx_omega)
    have hc0 := hfree m2.next (by cxx_omega) _ hc1.1 hc1.2 (by simp; cxx_omega)
    have hsx4 : ((((M.deallocate (m2.next + 1 + 1 + 1)).deallocate (m2.next + 1 + 1)).deallocate
        (m2.next + 1)).deallocate m2.next).read (.loc tb (tp ++ [1])) = some (.bv 8 sx) := by
      rw [Mem.read_deallocate_other (by cxx_omega), Mem.read_deallocate_other (by cxx_omega),
        Mem.read_deallocate_other (by cxx_omega), Mem.read_deallocate_other (by cxx_omega),
        Mem.read_of_val_eq (hL.2.2.2.2.1 tb htb)]
      exact hsx
    refine ⟨_, h3, _, Storable.ofVal_toVal _, Mem.val_isSome_of_read h3, ?_, ?_, ?_, _, hsx4, _, Storable.ofVal_toVal _,
      local_tail hc0.1 hret hwf _ _ _ (fun M' hR => ?_)⟩
    · rw [Mem.val_deallocate, ite_eq_right (by cxx_omega)]; exact Mem.val_isSome_of_read h2
    · rw [Mem.val_deallocate, ite_eq_right (by cxx_omega), Mem.val_deallocate, ite_eq_right (by cxx_omega)]
      exact Mem.val_isSome_of_read h1
    · rw [Mem.val_deallocate, ite_eq_right (by cxx_omega), Mem.val_deallocate, ite_eq_right (by cxx_omega),
        Mem.val_deallocate, ite_eq_right (by cxx_omega)]
      exact hlam
    rw [sign_not] at hR
    obtain ⟨zs, sz, h1, h2, h3, h4, h5, h6, h7, h8⟩ := post_of_result (sx = 0) _ hR (value_map_not xs)
    exact ⟨zs, sz, h1, h2, h3, bigIntAt_keep ⟨hvx, hsx⟩ hwf hrt hrsx h6, h4, h5, h6, h7, h8⟩
  · -- Element `k`: `*result = ~*first; ++first; ++result`.
    have hkn : k < xs.length := by have : ¬ k = xs.length := by simpa using hcont
                                   cxx_omega
    have hA := hAx (by cxx_omega)
    have hZl : ((xs.take k).map (fun v => ~~~v) ++ List.replicate (xs.length - k) 0).length = xs.length := by
      simp; cxx_omega
    refine ⟨_, h1, _, Storable.ofVal_toVal _, ⟨_, read_offset_arrayAt hA k hkn⟩, _, read_offset_arrayAt hA k hkn, _,
      Storable.ofVal_toVal _, _, h3, _, Storable.ofVal_toVal _, ?_⟩
    obtain ⟨M1, hw1⟩ := arrayAt_write_exists (vectorAt_arrayAt hL.1 hd (by rw [hZl]; cxx_omega)) k (by rw [hZl]; exact hkn)
      (Storable.toVal (~~~xs[k]))
    obtain ⟨hL1, hd1, hfr1⟩ := Local.store hL hd (by rw [hZl]; exact hkn) hw1
    refine ⟨M1, hw1, ?_⟩
    have hcell1 : ∀ b, m2.next ≤ b → M1.val b = M.val b := fun b hb =>
      hfr1 b (fun e => by have := hdrl b e; cxx_omega)
    have h1' : M1.read (.loc (m2.next + 1) []) = some (.ptr (dx.offset (k : Nat))) := by
      rw [Mem.read_of_val_eq (hcell1 _ (by cxx_omega))]; exact h1
    have hA1 : arrayAt M1 dx xs := arrayAt_congr hA (fun b hb => hfr1 b (fun e => by
      have h1b := vectorData_blk_lt hvx hdx hwf b hb
      have := hdrl b e; cxx_omega))
    refine ⟨_, h1', _, Storable.ofVal_toVal _, ?_⟩
    rw [wp_ptrAdd_offset_arrayAt hA1 k 1 (by cxx_omega) (by cxx_omega)]
    refine exists_write h1' (fun M2 hw2 => ?_)
    have hv2' : ∀ b, b ≠ m2.next + 1 → M2.val b = M1.val b := fun b hb =>
      Mem.val_write_other _ _ _ _ _ _ hw2 (Ne.symm hb)
    have hnd1 : ∀ c, m2.next ≤ c → ∀ d, vectorData M1 (.loc m.next []) d → d.block ≠ some c := fun c hc d hd' e => by
      rw [vectorData_unique hd' hd1] at e; have := hdrl c e; cxx_omega
    have hL2 := hL1.write hw2 (by cxx_omega) (by cxx_omega) (hnd1 _ (by cxx_omega))
    have hd2 : vectorData M2 (.loc m.next []) dr := vectorData_frame hd1 (fun b hb => by
      obtain rfl : m.next = b := by simpa [Ptr.block] using hb
      exact hv2' _ (by cxx_omega))
    have h3' : M2.read (.loc (m2.next + 1 + 1 + 1) []) = some (.ptr (dr.offset (k : Nat))) := by
      rw [Mem.read_of_val_eq (hv2' _ (by cxx_omega)), Mem.read_of_val_eq (hcell1 _ (by cxx_omega))]; exact h3
    refine ⟨_, h3', _, Storable.ofVal_toVal _, ?_⟩
    have hZl' : (((xs.take k).map (fun v => ~~~v) ++ List.replicate (xs.length - k) 0).set k (~~~xs[k])).length =
        xs.length := by rw [List.length_set, hZl]
    rw [wp_ptrAdd_offset_arrayAt (vectorAt_arrayAt hL2.1 hd2 (by rw [hZl']; cxx_omega)) k 1 (by cxx_omega)
      (by rw [hZl']; cxx_omega)]
    refine exists_write h3' (fun M3 hw3 => ?_)
    have hv3 : ∀ b, b ≠ m2.next + 1 + 1 + 1 → M3.val b = M2.val b := fun b hb =>
      Mem.val_write_other _ _ _ _ _ _ hw3 (Ne.symm hb)
    have hnd2 : ∀ d, vectorData M2 (.loc m.next []) d → d.block ≠ some (m2.next + 1 + 1 + 1) := fun d hd' e => by
      rw [vectorData_unique hd' hd2] at e; have := hdrl _ e; cxx_omega
    have hZ : ((xs.take k).map (fun v => ~~~v) ++ List.replicate (xs.length - k) 0).set k (~~~xs[k]) =
        (xs.take (k + 1)).map (fun v => ~~~v) ++ List.replicate (xs.length - (k + 1)) 0 := by
      have e1 : xs.length - k = (xs.length - (k + 1)) + 1 := by cxx_omega
      have e2 := set_append_replicate ((xs.take k).map (fun v => ~~~v)) (~~~xs[k]) 0 (xs.length - (k + 1))
      have e3 : ((xs.take k).map (fun v => ~~~v)).length = k := by simp; cxx_omega
      rw [e3] at e2
      rw [e1, e2, List.take_succ_eq_append_getElem hkn, List.map_append]
      rfl
    have h1'' : M3.read (.loc (m2.next + 1) []) = some (.ptr (dx.offset ((k + 1 : Nat) : Int))) := by
      rw [Mem.read_of_val_eq (hv3 _ (by cxx_omega)), Mem.read_write_same _ _ _ _ _ hw2]
      simp
    refine ⟨⟨k + 1, by cxx_omega, h1'', ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [Mem.read_of_val_eq (hv3 _ (by cxx_omega)), Mem.read_of_val_eq (hv2' _ (by cxx_omega)),
        Mem.read_of_val_eq (hcell1 _ (by cxx_omega))]
      exact h2
    · rw [Mem.read_write_same _ _ _ _ _ hw3]; simp
    · rw [← hZ]; exact hL2.write hw3 (by cxx_omega) (by cxx_omega) hnd2
    · exact vectorData_frame hd2 (fun b hb => by
        obtain rfl : m.next = b := by simpa [Ptr.block] using hb
        exact hv3 _ (by cxx_omega))
    · rw [Mem.write_next _ _ _ _ hw3, Mem.write_next _ _ _ _ hw2, Mem.write_next _ _ _ _ hw1]; exact hn
    · rw [hv3 _ (by cxx_omega), hv2' _ (by cxx_omega), hcell1 _ (Nat.le_refl _)]; exact hlam
    · rw [ptrIn_eq h1'', ptrIn_eq h1, arrayAt_lastIndex_offset hA, arrayAt_lastIndex_offset hA]
      cxx_omega

/-! ## The compound assignments -/

/-- The state of `x &= y`, `x |= y` and `x ^= y` after the resize, compared with the memory `m` they start in: the
limb vector of `x` (object at `(tb, tp)`) holds `L` in storage `dx`, its sign is still `sx`, `y` is unchanged and its
storage apart from `dx`, the blocks of `m` other than `x`'s and its old storage are unchanged, and the rest of `x`'s
block (the paths disjoint from `tp`) reads as in `m`. -/
def AssignState (m : Mem) (tb : Nat) (tp : List Nat) (ob : Nat) (op : List Nat) (ys : List (BitVec W))
    (sx sy : BitVec 8) (dx : Ptr) (L : List (BitVec W)) (M : Mem) : Prop :=
  vectorAt 64 M (.loc tb (tp ++ [0])) (L.map Storable.toVal) ∧ vectorData M (.loc tb (tp ++ [0])) dx ∧
    M.read (.loc tb (tp ++ [1])) = some (.bv 8 sx) ∧ bigIntAt M ob op ys sy ∧ M.wf ∧ m.next ≤ M.next ∧
    (∀ b, b < m.next → b ≠ tb → (∀ d, vectorData m (.loc tb (tp ++ [0])) d → d.block ≠ some b) → M.val b = m.val b) ∧
    (∀ b, dx.block = some b → b < m.next → vectorData m (.loc tb (tp ++ [0])) dx) ∧
    (∀ dy, vectorData M (.loc ob (op ++ [0])) dy → Apart dx dy ∧ dy.block ≠ some tb) ∧ dx.block ≠ some ob ∧
    dx.block ≠ some tb ∧ ob ≠ tb ∧ (∀ q, PathDisjoint tp q → M.read (.loc tb q) = m.read (.loc tb q))

/-- Setting element `i` after the first `i` done ones. -/
theorem set_map_range_drop {α : Type} (g : Nat → α) (D : List α) (i : Nat) (hi : i < D.length) :
    ((List.range i).map g ++ D.drop i).set i (g i) = (List.range (i + 1)).map g ++ D.drop (i + 1) := by
  rw [List.set_append_right _ _ (by simp), List.length_map, List.length_range, Nat.sub_self,
    List.drop_eq_getElem_cons hi, List.set_cons_zero, List.range_succ, List.map_append, List.append_assoc]
  rfl

/-- `x.data[i] = v`, through the vector's storage: the state holds with element `i` replaced. -/
theorem AssignState.store {m M M' : Mem} {tb : Nat} {tp : List Nat} {ob : Nat} {op : List Nat}
    {ys : List (BitVec W)} {sx sy : BitVec 8} {dx : Ptr} {L : List (BitVec W)}
    (h : AssignState m tb tp ob op ys sx sy dx L M) {i : Nat} (hi : i < L.length) {v : BitVec W}
    (hw : M.write (dx.offset i) (Storable.toVal v) = some M') :
    AssignState m tb tp ob op ys sx sy dx (L.set i v) M' := by
  obtain ⟨hv, hd, hs, ⟨hvy, hsy⟩, hwfM, hn, hfr, hold, hap, hdo, hdt, hot, hpM⟩ := h
  obtain ⟨hv', hd', b, q, hq, hb⟩ := store_result hv hd hdt hi hw
  rw [hq] at hw
  have hfrw : ∀ b', b ≠ b' → M'.val b' = M.val b' := fun b' hb' => Mem.val_write_other _ _ _ _ _ _ hw hb'
  obtain ⟨dy, hdy⟩ := vectorAt_data hvy
  have hob : b ≠ ob := fun e => hdo (e ▸ hb)
  have hvb : ∀ b', (Ptr.loc ob (op ++ [0])).block = some b' → M'.val b' = M.val b' := fun b' hb' => by
    obtain rfl : ob = b' := by simpa [Ptr.block] using hb'
    exact hfrw _ hob
  refine ⟨hv', hd', by rw [Mem.read_of_val_eq (hfrw tb (fun e => hdt (e ▸ hb)))]; exact hs,
    ⟨vectorAt_congr hvy hdy hvb (fun b' hb' => hfrw b' (fun e => (hap dy hdy).1 b hb (e ▸ hb'))),
      by rw [Mem.read_of_val_eq (hfrw ob hob)]; exact hsy⟩,
    Mem.wf_write hwfM hw, by rw [Mem.write_next _ _ _ _ hw]; exact hn, fun b' hb' hne hnd => ?_, hold,
    fun dy' hdy' => by rw [vectorData_unique hdy' (vectorData_frame hdy hvb)]; exact hap dy hdy, hdo, hdt, hot,
    fun q' hq' => by rw [Mem.read_of_val_eq (hfrw tb (fun e => hdt (e ▸ hb))), hpM q' hq']⟩
  by_cases hbb : b = b'
  · subst hbb; exact absurd hb (hnd dx (hold b hb hb'))
  · rw [hfrw b' hbb, hfr b' hb' hne hnd]

/-- The loop of `x &= y`, `x |= y` and `x ^= y`: `data[i] = f(data[i], other.data[i])` for `i` below the size of the
vector at `pn` (`x`'s or `y`'s), which is `n`. -/
theorem assign_loop (f : BitVec W → BitVec W → BitVec W) {m : Mem} {tb : Nat} {tp : List Nat} {ob : Nat}
    {op : List Nat} {ys : List (BitVec W)} {sx sy : BitVec 8} {dx : Ptr} (D : List (BitVec W)) (n : Nat)
    (hn : n ≤ D.length) (hny : n ≤ ys.length) (hlen : D.length < 2 ^ 60) (g : Nat → BitVec W)
    (hg : ∀ k, k < n → g k = f (D.getD k 0) (ys.getD k 0)) (pn : Ptr)
    (hpn : ∀ M L, AssignState m tb tp ob op ys sx sy dx L M → L.length = D.length →
      ∃ l : List Val, vectorAt 64 M pn l ∧ l.length = n)
    (M0 : Mem) (h0 : AssignState m tb tp ob op ys sx sy dx D M0) {σ : Type} {mk : BitVec 64 → σ} {get : σ → BitVec 64}
    (Q : σ → Mem → Prop) (E : Exn → Mem → Prop)
    (hQ : ∀ M, AssignState m tb tp ob op ys sx sy dx ((List.range n).map g ++ D.drop n) M →
      Q (mk (BitVec.ofNat 64 n)) M) (hget : ∀ x, get (mk x) = x := by intro; rfl) :
    wp (forIn forever (mk 0#64) fun _ s => do
      let t10 ← vector.size 64 pn
      if (get s).ult t10 = false then pure (ForInStep.done (mk (get s)))
        else do
          let t11 ← vector.index 64 (Ptr.loc ob (op ++ [0])) (get s)
          let t12 : BitVec W ← load t11
          let t14 ← vector.index 64 (Ptr.loc tb (tp ++ [0])) (get s)
          let t15 : BitVec W ← load t14
          store t14 (f t15 t12)
          pure (ForInStep.yield (mk (get s + 1#64)))) Q E M0 := by
  apply wp_forever _ _ (fun (s : σ) M => (get s).toNat ≤ n ∧
      AssignState m tb tp ob op ys sx sy dx ((List.range (get s).toNat).map g ++ D.drop (get s).toNat) M)
    (fun s _ => n - (get s).toNat)
  · exact ⟨by simp [hget], by simpa [hget] using h0⟩
  intro s M ⟨hi, hS⟩
  generalize get s = i at hi hS ⊢
  have hLl : ((List.range i.toNat).map g ++ D.drop i.toNat).length = D.length := by simp; cxx_omega
  obtain ⟨l, hvl, hll⟩ := hpn M _ hS hLl
  cxx_vcgen
  rw [wp_vector_size hvl]
  have hult : i.ult (BitVec.ofNat 64 l.length) = decide (i.toNat < n) := by
    simp [BitVec.ult, hll, toNat_ofNat_lt (show n < 2 ^ 64 by cxx_omega)]
  rw [hult]
  refine ⟨fun hge => ?_, fun hlt => ?_⟩
  · have hin : i.toNat = n := by simp at hge; cxx_omega
    have : i = BitVec.ofNat 64 n := by rw [← hin, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [this]; rw [hin] at hS; exact hQ M hS
  have hi' : i.toNat < n := by simpa using hlt
  have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by simp; cxx_omega)]; simp
  have hv := hS.1
  have hd := hS.2.1
  have hvy := hS.2.2.2.1.1
  apply wp_vector_index hvy i (by simp; cxx_omega)
  intro d1 hd1
  refine ⟨_, read_offset_arrayAt (vectorAt_arrayAt hvy hd1 (by cxx_omega)) _ (by cxx_omega), _, Storable.ofVal_toVal _, ?_⟩
  apply wp_vector_index hv i (by simp; cxx_omega)
  intro d2 hd2
  rw [vectorData_unique hd2 hd]
  have hA := vectorAt_arrayAt hv hd (by rw [hLl]; cxx_omega)
  refine ⟨_, read_offset_arrayAt hA _ (by rw [hLl]; cxx_omega), _, Storable.ofVal_toVal _, ?_⟩
  obtain ⟨M', hw⟩ := arrayAt_write_exists hA i.toNat (by rw [hLl]; cxx_omega)
    (Storable.toVal (f ((List.range i.toNat).map g ++ D.drop i.toNat)[i.toNat] ys[i.toNat]))
  have hle : (i + 1#64).toNat ≤ n := by rw [hi1]; cxx_omega
  have hlt' : n - (i + 1#64).toNat < n - i.toNat := by rw [hi1]; cxx_omega
  refine ⟨M', hw, ?_⟩
  simp only [hget]
  refine ⟨⟨hle, ?_⟩, hlt'⟩
  have hS' := AssignState.store hS (by rw [hLl]; cxx_omega) hw
  have hel : ((List.range i.toNat).map g ++ D.drop i.toNat)[i.toNat]'(by rw [hLl]; cxx_omega) = D[i.toNat]'(by cxx_omega) := by
    rw [List.getElem_append_right (by simp)]; simp
  have hgi : f ((List.range i.toNat).map g ++ D.drop i.toNat)[i.toNat] ys[i.toNat] = g i.toNat := by
    rw [hel, hg _ hi', List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by cxx_omega),
      List.getElem?_eq_getElem (by cxx_omega)]
    rfl
  rw [hgi, set_map_range_drop g D i.toNat (by cxx_omega), ← hi1] at hS'
  exact hS'

/-- The sign rule of the results: the canonical sign of `c` applied to the value `V`. -/
theorem toInt_sign (zs : List (BitVec W)) (c : Prop) [Decidable c] (V : Nat) (hzv : value zs = V) :
    toInt zs (if zs = [] then 0 else if c then 1#8 else 0#8) = if c then -(V : Int) else V := by
  rw [← hzv]
  by_cases hz : zs = []
  · simp [hz, toInt, value]
  · by_cases hc : c <;> simp [hz, hc, toInt]

/-- The end of `x &= y`, `x |= y` and `x ^= y`: `sign = s; normalize();`, with `s` the sign of `c`. Then `x` is
canonical and stands for `V` with sign `Minus` exactly when `c`, and `y` is unchanged. -/
theorem assign_tail {m M : Mem} {tb : Nat} {tp : List Nat} {ob : Nat} {op : List Nat} {ys : List (BitVec W)}
    {sx sy : BitVec 8} {dx : Ptr} {L : List (BitVec W)} (h : AssignState m tb tp ob op ys sx sy dx L M) (c : Prop)
    [Decidable c] (V : Nat) (hV : value L = V) (s : BitVec 8) (hs : s = if c then 1#8 else 0#8) :
    ∃ m5, M.write (.loc tb (tp ++ [1])) (Storable.toVal s) = some m5 ∧
      wp (Cpp.yabil.bigint.BigInt.normalize (.loc tb tp)) (fun _ m' =>
        ∃ zs : List (BitVec W), ∃ sz : BitVec 8, bigIntAt m' tb tp zs sz ∧ WellFormed zs sz ∧
          toInt zs sz = (if c then -(V : Int) else V) ∧ bigIntAt m' ob op ys sy ∧ m'.wf ∧ m.next ≤ m'.next ∧
          (∀ b', b' < m.next → b' ≠ tb → (∀ d, vectorData m (.loc tb (tp ++ [0])) d → d.block ≠ some b') →
            m'.val b' = m.val b') ∧
          (∀ d b', vectorData m' (.loc tb (tp ++ [0])) d → d.block = some b' → b' < m.next →
            vectorData m (.loc tb (tp ++ [0])) d) ∧
          (∀ q, PathDisjoint tp q → m'.read (.loc tb q) = m.read (.loc tb q))) (fun _ _ => False) m5 := by
  obtain ⟨hv, hd, hs0, ⟨hvy, hsy⟩, hwfM, hn, hfr, hold, hap, hdo, hdt, hot, hpM⟩ := h
  refine exists_write hs0 (fun m5 hw => ?_)
  have hdis : PathDisjoint (tp ++ [0]) (tp ++ [1]) := PathDisjoint.append_singleton (by decide)
  have hfr5 : ∀ b, b ≠ tb → m5.val b = M.val b := fun b hb => Mem.val_write_other _ _ _ _ _ _ hw (Ne.symm hb)
  have hd5 := vectorData_write_disjoint hd hw hdis
  refine wp_consequence (fun _ m6 h6 => ?_) (fun _ _ h => h)
    (normalize_paths tb tp L s m5 (Mem.wf_write hwfM hw) (vectorAt_write_disjoint hv hw hdis)
      (Mem.read_write_same _ _ _ _ _ hw))
  obtain ⟨zs, hv6, hs6, hval, hnorm, -, hk6, hvd6, hp6⟩ := h6
  have hwf6 := hk6.wf
  have hn6 := hk6.next_le
  have hfr6 := objectBlocks_val hk6
  have hn5 : m5.next = M.next := Mem.write_next _ _ _ _ hw
  have hkeep : ∀ b, b < M.next → b ≠ tb → dx.block ≠ some b → m6.val b = M.val b := fun b hb hne hnd => by
    rw [hfr6 b (by cxx_omega) hne (fun d hd' e => hnd (vectorData_unique hd' hd5 ▸ e)), hfr5 b hne]
  obtain ⟨dy, hdy⟩ := vectorAt_data hvy
  have hob : ob < M.next := by obtain ⟨_, _, he, h⟩ := vectorAt_blk_lt hvy hwfM; simp at he; cxx_omega
  have hvb : ∀ b, (Ptr.loc ob (op ++ [0])).block = some b → m6.val b = M.val b := fun b hb => by
    obtain rfl : ob = b := by simpa [Ptr.block] using hb
    exact hkeep ob hob hot hdo
  have hdata6 : ∀ d, vectorData m6 (.loc tb (tp ++ [0])) d → d = dx := fun d hd' =>
    vectorData_unique hd' (hvd6 dx hd5)
  rw [hs] at hs6
  refine ⟨zs, _, ⟨hv6, hs6⟩, ⟨hnorm, fun h => by simp [h], ?_⟩, toInt_sign zs c V (hval.trans hV),
    ⟨vectorAt_congr hvy hdy hvb (fun b hb => hkeep b (vectorData_blk_lt hvy hdy hwfM b hb)
      (fun e => (hap dy hdy).2 (e ▸ hb)) (fun e => (hap dy hdy).1 b e hb)),
      by rw [Mem.read_of_val_eq (hkeep ob hob hot hdo)]; exact hsy⟩, hwf6, by cxx_omega, fun b' hb' hne hnd => ?_,
    fun d b' hd' hb' hlt => by rw [hdata6 d hd'] at hb' ⊢; exact hold b' hb' hlt,
    fun q hq => by rw [hp6 q hq, Mem.read_write_other _ _ _ _ _ _ _ hw (Or.inr (hq.append_left 1)), hpM q hq]⟩
  · by_cases hz : zs = [] <;> by_cases hc : c <;> simp [hz, hc]
  · by_cases hdb : dx.block = some b'
    · exact absurd hdb (hnd dx (hold b' hdb hb'))
    · rw [hkeep b' (by cxx_omega) hne hdb, hfr b' hb' hne hnd]

/-- The cell `std::min` returns, of two cells holding sizes `a` and `b`. -/
theorem read_min_cell (m : Mem) (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    ((m.allocate (Storable.toVal (BitVec.ofNat 64 a))).allocate (Storable.toVal (BitVec.ofNat 64 b))).read
      (if (BitVec.ofNat 64 b).toNat < (BitVec.ofNat 64 a).toNat then Ptr.loc (m.next + 1) [] else Ptr.loc m.next []) =
      some (.bv 64 (BitVec.ofNat 64 (min a b))) := by
  rw [toNat_ofNat_lt ha, toNat_ofNat_lt hb]
  split
  · rw [Nat.min_eq_right (by cxx_omega)]; simp [Mem.read_loc, Mem.val_allocate, Storable.toVal]
  · rw [Nat.min_eq_left (by cxx_omega)]; simp [Mem.read_loc, Mem.val_allocate, Storable.toVal]

/-- The cell `std::max` returns, of two cells holding sizes `a` and `b`. -/
theorem read_max_cell (m : Mem) (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    ((m.allocate (Storable.toVal (BitVec.ofNat 64 a))).allocate (Storable.toVal (BitVec.ofNat 64 b))).read
      (if (BitVec.ofNat 64 a).toNat < (BitVec.ofNat 64 b).toNat then Ptr.loc (m.next + 1) [] else Ptr.loc m.next []) =
      some (.bv 64 (BitVec.ofNat 64 (max a b))) := by
  rw [toNat_ofNat_lt ha, toNat_ofNat_lt hb]
  split
  · rw [Nat.max_eq_right (by cxx_omega)]; simp [Mem.read_loc, Mem.val_allocate, Storable.toVal]
  · rw [Nat.max_eq_left (by cxx_omega)]; simp [Mem.read_loc, Mem.val_allocate, Storable.toVal]

/-- The start of `x &= y`, `x |= y` and `x ^= y`: after `data.resize(...)` (with the two size cells `m.next` and
`m.next + 1` of `std::min`/`std::max` still allocated), and after freeing the cells, the state holds with the resized
limbs `D`. -/
theorem assign_start {m m4 : Mem} {tb : Nat} {tp : List Nat} {ob : Nat} {op : List Nat} {xs ys D : List (BitVec W)}
    {sx sy : BitVec 8} (a b : Val) (hwf : m.wf) (hx : bigIntAt m tb tp xs sx) (hy : bigIntAt m ob op ys sy)
    (hot : ob ≠ tb) (hdxo : ∀ d, vectorData m (.loc tb (tp ++ [0])) d → d.block ≠ some ob)
    (hdyt : ∀ d, vectorData m (.loc ob (op ++ [0])) d → d.block ≠ some tb)
    (hdxy : ∀ dx dy, vectorData m (.loc tb (tp ++ [0])) dx → vectorData m (.loc ob (op ++ [0])) dy → Apart dx dy)
    (hv4 : vectorAt 64 m4 (.loc tb (tp ++ [0])) (D.map Storable.toVal)) (hwf4 : m4.wf) (hn4 : m.next + 2 ≤ m4.next)
    (hfr4 : ∀ b', b' < m.next + 2 → b' ≠ tb →
      (∀ d, vectorData ((m.allocate a).allocate b) (.loc tb (tp ++ [0])) d → d.block ≠ some b') →
      m4.val b' = ((m.allocate a).allocate b).val b')
    (hold4 : ∀ d b', vectorData m4 (.loc tb (tp ++ [0])) d → d.block = some b' → b' < m.next + 2 →
      vectorData ((m.allocate a).allocate b) (.loc tb (tp ++ [0])) d)
    (hpath4 : ∀ q, PathDisjoint (tp ++ [0]) q → m4.read (.loc tb q) = ((m.allocate a).allocate b).read (.loc tb q)) :
    (m4.val (m.next + 1)).isSome = true ∧ ((m4.deallocate (m.next + 1)).val m.next).isSome = true ∧
      ∃ dx, AssignState m tb tp ob op ys sx sy dx D ((m4.deallocate (m.next + 1)).deallocate m.next) := by
  obtain ⟨hvx, hsx⟩ := hx
  obtain ⟨hvy, hsy⟩ := hy
  have htb : tb < m.next := by obtain ⟨_, _, he, h⟩ := vectorAt_blk_lt hvx hwf; simp at he; cxx_omega
  have hob : ob < m.next := by obtain ⟨_, _, he, h⟩ := vectorAt_blk_lt hvy hwf; simp at he; cxx_omega
  obtain ⟨dx, hdx⟩ := vectorAt_data hvx
  obtain ⟨dy, hdy⟩ := vectorAt_data hvy
  have hdxl := vectorData_blk_lt hvx hdx hwf
  have hdyl := vectorData_blk_lt hvy hdy hwf
  have hA : ∀ b', b' < m.next → ((m.allocate a).allocate b).val b' = m.val b' := fun b' hb' => by
    rw [Mem.val_allocate_ne (by simp; cxx_omega), Mem.val_allocate_ne (Nat.ne_of_lt hb')]
  have hback : ∀ d, vectorData ((m.allocate a).allocate b) (.loc tb (tp ++ [0])) d → d = dx := fun d hd =>
    vectorData_unique (vectorData_frame hd (fun b' hb' => by
      obtain rfl : tb = b' := by simpa [Ptr.block] using hb'
      exact (hA _ htb).symm)) hdx
  obtain ⟨dx', hdx'⟩ := vectorAt_data hv4
  -- The storage after the resize: the old one, or a fresh block.
  have hst : ∀ b', dx'.block = some b' → (dx' = dx ∧ b' < m.next) ∨ m.next + 2 ≤ b' := fun b' hb' => by
    by_cases hlt : b' < m.next + 2
    · have := hback _ (hold4 dx' b' hdx' hb' hlt)
      exact .inl ⟨this, hdxl b' (this ▸ hb')⟩
    · exact .inr (by cxx_omega)
  have hkeep : ∀ b', b' < m.next + 2 → b' ≠ tb → dx.block ≠ some b' →
      m4.val b' = ((m.allocate a).allocate b).val b' := fun b' hb' hne hnd =>
    hfr4 b' hb' hne (fun d hd => by rw [hback d hd]; exact hnd)
  have hc1 : m4.val (m.next + 1) = some b := by
    rw [hkeep _ (by cxx_omega) (by cxx_omega) (fun e => by have := hdxl _ e; cxx_omega)]; simp [Mem.val_allocate]
  have hc0 : m4.val m.next = some a := by
    rw [hkeep _ (by cxx_omega) (by cxx_omega) (fun e => by have := hdxl _ e; cxx_omega)]; simp [Mem.val_allocate]
  have hM5 : ∀ b', b' < m.next → ((m4.deallocate (m.next + 1)).deallocate m.next).val b' = m4.val b' := fun b' hb' => by
    rw [Mem.val_deallocate, ite_eq_right (show b' ≠ m.next by cxx_omega), Mem.val_deallocate,
      ite_eq_right (show b' ≠ m.next + 1 by cxx_omega)]
  have hM5' : ∀ b', b' ≠ m.next → b' ≠ m.next + 1 →
      ((m4.deallocate (m.next + 1)).deallocate m.next).val b' = m4.val b' := fun b' h1 h2 => by
    rw [Mem.val_deallocate, ite_eq_right h1, Mem.val_deallocate, ite_eq_right h2]
  have hdx'c : ∀ b', dx'.block = some b' → b' ≠ m.next ∧ b' ≠ m.next + 1 := fun b' hb' => by
    rcases hst b' hb' with ⟨_, h⟩ | h <;> cxx_omega
  have hvtb : ∀ b', (Ptr.loc tb (tp ++ [0])).block = some b' →
      ((m4.deallocate (m.next + 1)).deallocate m.next).val b' = m4.val b' := fun b' hb' => by
    obtain rfl : tb = b' := by simpa [Ptr.block] using hb'
    exact hM5 _ htb
  have hob4 : m4.val ob = m.val ob := by rw [hkeep ob (by cxx_omega) hot (hdxo dx hdx), hA ob hob]
  have hvob : ∀ b', (Ptr.loc ob (op ++ [0])).block = some b' →
      ((m4.deallocate (m.next + 1)).deallocate m.next).val b' = m.val b' := fun b' hb' => by
    obtain rfl : ob = b' := by simpa [Ptr.block] using hb'
    rw [hM5 _ hob, hob4]
  have hdy5 : vectorData ((m4.deallocate (m.next + 1)).deallocate m.next) (.loc ob (op ++ [0])) dy :=
    vectorData_frame hdy hvob
  refine ⟨by rw [hc1]; rfl, by rw [Mem.val_deallocate, ite_eq_right (show m.next ≠ m.next + 1 by cxx_omega), hc0]; rfl,
    dx', vectorAt_congr hv4 hdx' hvtb (fun b' hb' => hM5' b' (hdx'c b' hb').1 (hdx'c b' hb').2),
    vectorData_frame hdx' hvtb, ?_, ⟨vectorAt_congr hvy hdy hvob (fun b' hb' => ?_), ?_⟩,
    Mem.wf_deallocate (Mem.wf_deallocate hwf4 (by cxx_omega)) (by simp; cxx_omega), by simp; cxx_omega,
    fun b' hb' hne hnd => ?_, fun b' hb' hlt => ?_, fun dy' hdy' => ?_, ?_, vectorData_block_ne_self hv4 hdx', hot,
    fun q hq => by rw [Mem.read_of_val_eq (hM5 _ htb), hpath4 _ (hq.append_left 0), Mem.read_of_val_eq (hA _ htb)]⟩
  · rw [Mem.read_of_val_eq (hM5 _ htb), hpath4 _ (PathDisjoint.append_singleton (by decide)),
      Mem.read_of_val_eq (hA _ htb)]
    exact hsx
  · rw [hM5 _ (hdyl b' hb'), hkeep b' (by have := hdyl b' hb'; cxx_omega) (fun e => hdyt dy hdy (e ▸ hb'))
      (fun e => hdxy dx dy hdx hdy b' e hb'), hA b' (hdyl b' hb')]
  · rw [Mem.read_of_val_eq (hM5 _ hob), Mem.read_of_val_eq hob4]; exact hsy
  · rw [hM5 _ hb', hkeep b' (by cxx_omega) hne (hnd dx hdx), hA b' hb']
  · rcases hst b' hb' with ⟨he, _⟩ | h
    · rw [he]; exact hdx
    · cxx_omega
  · rw [vectorData_unique hdy' hdy5]
    refine ⟨fun b' hb' e => ?_, hdyt dy hdy⟩
    rcases hst b' hb' with ⟨he, _⟩ | h
    · rw [he] at hb'; exact hdxy dx dy hdx hdy b' hb' e
    · have := hdyl b' e; cxx_omega
  · intro e
    rcases hst ob e with ⟨he, _⟩ | h
    · rw [he] at e; exact hdxo dx hdx e
    · cxx_omega

/-- Limbs padded with zeros have the same limb `k`. -/
theorem getD_pad (xs : List (BitVec W)) (j k : Nat) : (xs ++ List.replicate j 0).getD k 0 = xs.getD k 0 := by
  simp only [List.getD_eq_getElem?_getD]
  by_cases hk : k < xs.length
  · rw [List.getElem?_append_left hk]
  · rw [List.getElem?_append_right (by cxx_omega), List.getElem?_eq_none (l := xs) (by cxx_omega)]
    by_cases hj : k - xs.length < j
    · simp [hj]
    · rw [List.getElem?_eq_none (by simp; cxx_omega)]

/-- The limbs `x |= y` and `x ^= y` end with: `f` of both limbs for those of `y`, the padded limbs of `x` after them. -/
theorem range_append_drop_pad (f : BitVec W → BitVec W → BitVec W) (hf : ∀ a, f a 0 = a) (xs ys : List (BitVec W)) :
    (List.range ys.length).map (fun k => f (xs.getD k 0) (ys.getD k 0)) ++
      (xs ++ List.replicate (max xs.length ys.length - xs.length) 0).drop ys.length =
    (List.range (max xs.length ys.length)).map (fun k => f (xs.getD k 0) (ys.getD k 0)) := by
  apply List.ext_getElem (by simp; cxx_omega)
  intro k h1 h2
  by_cases hk : k < ys.length
  · rw [List.getElem_append_left (by simpa using hk)]; simp
  · have hk2 : k < max xs.length ys.length := by simpa using h2
    rw [List.getElem_append_right (by simp; cxx_omega)]
    simp only [List.getElem_drop, List.length_map, List.length_range, List.getElem_map, List.getElem_range]
    have e : ys.getD k 0 = 0 := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by cxx_omega)]; rfl
    rw [e, hf, ← getD_pad xs (max xs.length ys.length - xs.length) k, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simp; cxx_omega)]
    simp only [Option.getD_some]
    congr 1; cxx_omega

/-! ## `operator&=` -/

/-- **`BigInt::operator&=`**: for `BigInt` objects `x` (`this`) and `y` (`other`) with fewer than `2^60`
limbs, in different blocks, with storage apart from each other and from both objects, `x &= y` leaves `x` in canonical
form standing for `x & y` (as `and_correct` states it) and `y` unchanged. Only `x`'s block and its storage change
among the existing blocks, storage of `x` below `m.next` is its old one, and the rest of `x`'s block (the paths
disjoint from `tp`) reads the same. -/
theorem andAssign_correct (tb : Nat) (tp : List Nat) (ob : Nat) (op : List Nat) (xs ys : List (BitVec W))
    (sx sy : BitVec 8) (m : Mem) (hwf : m.wf) (hx : bigIntAt m tb tp xs sx) (hy : bigIntAt m ob op ys sy)
    (hxl : xs.length < 2 ^ 60) (hyl : ys.length < 2 ^ 60) (hot : ob ≠ tb)
    (hdxo : ∀ d, vectorData m (.loc tb (tp ++ [0])) d → d.block ≠ some ob)
    (hdyt : ∀ d, vectorData m (.loc ob (op ++ [0])) d → d.block ≠ some tb)
    (hdxy : ∀ dx dy, vectorData m (.loc tb (tp ++ [0])) dx → vectorData m (.loc ob (op ++ [0])) dy → Apart dx dy) :
    wpOk (Cpp.yabil.bigint.BigInt.«operator&=» (.loc tb tp) (.loc ob op)) (fun r m' =>
      r = .loc tb tp ∧ ∃ zs : List (BitVec W), ∃ sz : BitVec 8, bigIntAt m' tb tp zs sz ∧ WellFormed zs sz ∧
        toInt zs sz = (if sx = 1 ∧ sy = 1 then -((value xs &&& value ys : Nat) : Int) else (value xs &&& value ys : Nat)) ∧
        bigIntAt m' ob op ys sy ∧ m'.wf ∧ m.next ≤ m'.next ∧
        (∀ b', b' < m.next → b' ≠ tb → (∀ d, vectorData m (.loc tb (tp ++ [0])) d → d.block ≠ some b') →
          m'.val b' = m.val b') ∧
        (∀ d b', vectorData m' (.loc tb (tp ++ [0])) d → d.block = some b' → b' < m.next →
          vectorData m (.loc tb (tp ++ [0])) d) ∧
        (∀ q, PathDisjoint tp q → m'.read (.loc tb q) = m.read (.loc tb q))) m := by
  obtain ⟨hvx, hsx⟩ := hx
  obtain ⟨hvy, hsy⟩ := hy
  cxx_vcgen [Cpp.yabil.bigint.BigInt.«operator&=»]
  simp only [Ptr.field_loc]
  have htb : tb < m.next := by obtain ⟨_, _, he, h⟩ := vectorAt_blk_lt hvx hwf; simp at he; cxx_omega
  have hob : ob < m.next := by obtain ⟨_, _, he, h⟩ := vectorAt_blk_lt hvy hwf; simp at he; cxx_omega
  obtain ⟨dx, hdx⟩ := vectorAt_data hvx
  obtain ⟨dy, hdy⟩ := vectorAt_data hvy
  have hdxl := vectorData_blk_lt hvx hdx hwf
  have hdyl := vectorData_blk_lt hvy hdy hwf
  rw [wp_vector_size hvx, wp_vector_size (vectorAt_allocate hvy hwf _)]
  simp only [Mem.allocate_next, List.length_map]
  rw [wp_min_lessU (x := BitVec.ofNat 64 xs.length) (y := BitVec.ofNat 64 ys.length)
    (by simp [Mem.read_loc, Mem.val_allocate]) (by simp [Mem.read_loc, Mem.val_allocate])]
  refine ⟨_, read_min_cell m _ _ (by cxx_omega) (by cxx_omega), _, Storable.ofVal_toVal _, ?_⟩
  have hnl : (BitVec.ofNat 64 (min xs.length ys.length)).toNat = min xs.length ys.length :=
    toNat_ofNat_lt (by cxx_omega)
  have hA2 : ∀ b, b < m.next → ((m.allocate (Storable.toVal (BitVec.ofNat 64 xs.length))).allocate
      (Storable.toVal (BitVec.ofNat 64 ys.length))).val b = m.val b := fun b hb => by
    rw [Mem.val_allocate_ne (by simp; cxx_omega), Mem.val_allocate_ne (Nat.ne_of_lt hb)]
  have hwfA := Mem.wf_allocate (Mem.wf_allocate hwf (Storable.toVal (BitVec.ofNat 64 xs.length)))
    (Storable.toVal (BitVec.ofNat 64 ys.length))
  have hvxA := vectorAt_frame hvx hwf hA2
  rw [wp_vector_checkResize hvxA _ _ _ (.inl (by rw [hnl]; simp; cxx_omega))]
  refine wp_vector_resize_shrink _ _ _ hvxA hwfA _ (by rw [hnl]; simp; cxx_omega) _ _
    (fun m4 hv4 hk4 hvd4 hn4 hpath4 => ?_)
  have hfr4 := fun b h1 h2 => hk4.val_of_next_eq hwfA hn4 b ⟨h1, h2⟩
  obtain ⟨dM, hdM⟩ := vectorAt_data hvxA
  rw [hnl, ← List.map_take] at hv4
  obtain ⟨hc1, hc0, dx', hS⟩ := assign_start _ _ hwf ⟨hvx, hsx⟩ ⟨hvy, hsy⟩ hot hdxo hdyt hdxy hv4 hk4.wf
    (by rw [hn4]; simp)
    (fun b' _ hne hnd => hfr4 b' (by simp [Ptr.block]; cxx_omega) hnd)
    (fun d b' hd _ _ => by rw [vectorData_unique hd (hvd4 dM hdM)]; exact hdM)
    (fun q hq => hpath4 tb (tp ++ [0]) rfl q hq)
  refine ⟨hc1, hc0, ?_⟩
  refine assign_loop (fun a b => a &&& b) (xs.take (min xs.length ys.length)) (min xs.length ys.length)
    (by simp only [List.length_take]; cxx_omega) (by cxx_omega) (by simp only [List.length_take]; cxx_omega)
    (fun k => xs.getD k 0 &&& ys.getD k 0) (fun k hk => ?_) _
    (fun M L hS' hL => ⟨_, hS'.1, by simp only [List.length_map, hL, List.length_take]; cxx_omega⟩) _ hS _ _
    (fun M6 hS6 => ?_)
  · show _ = (xs.take _).getD k 0 &&& ys.getD k 0
    rw [List.getD_eq_getElem?_getD (l := xs.take _), List.getElem?_take_of_lt hk, ← List.getD_eq_getElem?_getD]
  have hV : value ((List.range (min xs.length ys.length)).map (fun k => xs.getD k 0 &&& ys.getD k 0) ++
      (xs.take (min xs.length ys.length)).drop (min xs.length ys.length)) = value xs &&& value ys := by
    rw [List.drop_eq_nil_of_le (by simp), List.append_nil, value_and W_pos]
  refine ⟨_, hS6.2.2.1, _, Storable.ofVal_toVal sx, fun h1 => ⟨_, hS6.2.2.2.1.2, _, Storable.ofVal_toVal sy, ?_⟩,
    fun h1 => ?_⟩
  · exact assign_tail hS6 _ _ hV _ (sign_and_of_minus h1)
  · exact assign_tail hS6 _ _ hV _ (sign_and_of_plus h1)

/-! ## `operator|=` -/

/-- **`BigInt::operator|=`**, with the hypotheses of `andAssign_correct`: `x` ends in canonical form
standing for `x | y` (as `or_correct` states it); `y` is unchanged; the frame as for `&=`. -/
theorem orAssign_correct (tb : Nat) (tp : List Nat) (ob : Nat) (op : List Nat) (xs ys : List (BitVec W))
    (sx sy : BitVec 8) (m : Mem) (hwf : m.wf) (hx : bigIntAt m tb tp xs sx) (hy : bigIntAt m ob op ys sy)
    (hxl : xs.length < 2 ^ 60) (hyl : ys.length < 2 ^ 60) (hot : ob ≠ tb)
    (hdxo : ∀ d, vectorData m (.loc tb (tp ++ [0])) d → d.block ≠ some ob)
    (hdyt : ∀ d, vectorData m (.loc ob (op ++ [0])) d → d.block ≠ some tb)
    (hdxy : ∀ dx dy, vectorData m (.loc tb (tp ++ [0])) dx → vectorData m (.loc ob (op ++ [0])) dy → Apart dx dy) :
    wpOk (Cpp.yabil.bigint.BigInt.«operator|=» (.loc tb tp) (.loc ob op)) (fun r m' =>
      r = .loc tb tp ∧ ∃ zs : List (BitVec W), ∃ sz : BitVec 8, bigIntAt m' tb tp zs sz ∧ WellFormed zs sz ∧
        toInt zs sz = (if sx = 1 ∨ sy = 1 then -((value xs ||| value ys : Nat) : Int) else (value xs ||| value ys : Nat)) ∧
        bigIntAt m' ob op ys sy ∧ m'.wf ∧ m.next ≤ m'.next ∧
        (∀ b', b' < m.next → b' ≠ tb → (∀ d, vectorData m (.loc tb (tp ++ [0])) d → d.block ≠ some b') →
          m'.val b' = m.val b') ∧
        (∀ d b', vectorData m' (.loc tb (tp ++ [0])) d → d.block = some b' → b' < m.next →
          vectorData m (.loc tb (tp ++ [0])) d) ∧
        (∀ q, PathDisjoint tp q → m'.read (.loc tb q) = m.read (.loc tb q))) m := by
  obtain ⟨hvx, hsx⟩ := hx
  obtain ⟨hvy, hsy⟩ := hy
  cxx_vcgen [Cpp.yabil.bigint.BigInt.«operator|=»]
  simp only [Ptr.field_loc]
  rw [wp_vector_size hvx, wp_vector_size (vectorAt_allocate hvy hwf _)]
  simp only [Mem.allocate_next, List.length_map]
  rw [wp_max_lessU (x := BitVec.ofNat 64 xs.length) (y := BitVec.ofNat 64 ys.length)
    (by simp [Mem.read_loc, Mem.val_allocate]) (by simp [Mem.read_loc, Mem.val_allocate])]
  refine ⟨_, read_max_cell m _ _ (by cxx_omega) (by cxx_omega), _, Storable.ofVal_toVal _, ?_⟩
  have hnl : (BitVec.ofNat 64 (max xs.length ys.length)).toNat = max xs.length ys.length :=
    toNat_ofNat_lt (by cxx_omega)
  have hA2 : ∀ b, b < m.next → ((m.allocate (Storable.toVal (BitVec.ofNat 64 xs.length))).allocate
      (Storable.toVal (BitVec.ofNat 64 ys.length))).val b = m.val b := fun b hb => by
    rw [Mem.val_allocate_ne (by simp; cxx_omega), Mem.val_allocate_ne (Nat.ne_of_lt hb)]
  have hwfA := Mem.wf_allocate (Mem.wf_allocate hwf (Storable.toVal (BitVec.ofNat 64 xs.length)))
    (Storable.toVal (BitVec.ofNat 64 ys.length))
  have hvxA := vectorAt_frame hvx hwf hA2
  rw [wp_vector_checkResize hvxA _ _ _ (.inr (max_size_ok (by rw [hnl]; cxx_omega)))]
  refine wp_vector_resize_ge _ _ _ hvxA hwfA _ (by rw [hnl, List.length_map]; cxx_omega) (by rw [hnl]; cxx_omega) _ _
    (fun m4 hv4 hwf4 hn4 hfr4 hold4 hpath4 => ?_)
  rw [hnl, List.length_map] at hv4
  have hv4' : vectorAt 64 m4 (.loc tb (tp ++ [0]))
      ((xs ++ List.replicate (max xs.length ys.length - xs.length) 0).map Storable.toVal) := by
    rw [List.map_append, List.map_replicate]; exact hv4
  obtain ⟨hc1, hc0, dx', hS⟩ := assign_start _ _ hwf ⟨hvx, hsx⟩ ⟨hvy, hsy⟩ hot hdxo hdyt hdxy hv4' hwf4
    (by simp at hn4; cxx_omega) (fun b' hb' hne hnd => hfr4 b' (by simpa using hb') (by simp [Ptr.block]; cxx_omega) hnd)
    (fun d b' hd hb hlt => hold4 d b' hd hb (by simpa using hlt)) (fun q hq => hpath4 tb (tp ++ [0]) rfl q hq)
  refine ⟨hc1, hc0, ?_⟩
  refine assign_loop (fun a b => a ||| b) (xs ++ List.replicate (max xs.length ys.length - xs.length) 0) ys.length
    (by simp; cxx_omega) (Nat.le_refl _) (by simp; cxx_omega) (fun k => xs.getD k 0 ||| ys.getD k 0)
    (fun k _ => by rw [getD_pad]) _ (fun M L hS' _ => ⟨_, hS'.2.2.2.1.1, by simp⟩) _ hS _ _ (fun M6 hS6 => ?_)
  have hV : value ((List.range ys.length).map (fun k => xs.getD k 0 ||| ys.getD k 0) ++
      (xs ++ List.replicate (max xs.length ys.length - xs.length) 0).drop ys.length) = value xs ||| value ys := by
    rw [range_append_drop_pad (fun a b => a ||| b) (fun a => BitVec.or_zero) xs ys, value_or W_pos]
  refine ⟨_, hS6.2.2.1, _, Storable.ofVal_toVal sx, fun h1 => ⟨_, hS6.2.2.2.1.2, _, Storable.ofVal_toVal sy, ?_⟩,
    fun h1 => ?_⟩
  · exact assign_tail hS6 _ _ hV _ (sign_or_of_plus h1)
  · exact assign_tail hS6 _ _ hV _ (sign_or_of_minus h1)

/-! ## `operator^=` -/

/-- **`BigInt::operator^=`**, with the hypotheses of `andAssign_correct`: `x` ends in canonical form
standing for `x ^ y` (as `xor_correct` states it); `y` is unchanged; the frame as for `&=`. -/
theorem xorAssign_correct (tb : Nat) (tp : List Nat) (ob : Nat) (op : List Nat) (xs ys : List (BitVec W))
    (sx sy : BitVec 8) (m : Mem) (hwf : m.wf) (hx : bigIntAt m tb tp xs sx) (hy : bigIntAt m ob op ys sy)
    (hxl : xs.length < 2 ^ 60) (hyl : ys.length < 2 ^ 60) (hot : ob ≠ tb)
    (hdxo : ∀ d, vectorData m (.loc tb (tp ++ [0])) d → d.block ≠ some ob)
    (hdyt : ∀ d, vectorData m (.loc ob (op ++ [0])) d → d.block ≠ some tb)
    (hdxy : ∀ dx dy, vectorData m (.loc tb (tp ++ [0])) dx → vectorData m (.loc ob (op ++ [0])) dy → Apart dx dy) :
    wpOk (Cpp.yabil.bigint.BigInt.«operator^=» (.loc tb tp) (.loc ob op)) (fun r m' =>
      r = .loc tb tp ∧ ∃ zs : List (BitVec W), ∃ sz : BitVec 8, bigIntAt m' tb tp zs sz ∧ WellFormed zs sz ∧
        toInt zs sz = (if sx ≠ sy then -((value xs ^^^ value ys : Nat) : Int) else (value xs ^^^ value ys : Nat)) ∧
        bigIntAt m' ob op ys sy ∧ m'.wf ∧ m.next ≤ m'.next ∧
        (∀ b', b' < m.next → b' ≠ tb → (∀ d, vectorData m (.loc tb (tp ++ [0])) d → d.block ≠ some b') →
          m'.val b' = m.val b') ∧
        (∀ d b', vectorData m' (.loc tb (tp ++ [0])) d → d.block = some b' → b' < m.next →
          vectorData m (.loc tb (tp ++ [0])) d) ∧
        (∀ q, PathDisjoint tp q → m'.read (.loc tb q) = m.read (.loc tb q))) m := by
  obtain ⟨hvx, hsx⟩ := hx
  obtain ⟨hvy, hsy⟩ := hy
  cxx_vcgen [Cpp.yabil.bigint.BigInt.«operator^=»]
  simp only [Ptr.field_loc]
  rw [wp_vector_size hvx, wp_vector_size (vectorAt_allocate hvy hwf _)]
  simp only [Mem.allocate_next, List.length_map]
  rw [wp_max_lessU (x := BitVec.ofNat 64 xs.length) (y := BitVec.ofNat 64 ys.length)
    (by simp [Mem.read_loc, Mem.val_allocate]) (by simp [Mem.read_loc, Mem.val_allocate])]
  refine ⟨_, read_max_cell m _ _ (by cxx_omega) (by cxx_omega), _, Storable.ofVal_toVal _, ?_⟩
  have hnl : (BitVec.ofNat 64 (max xs.length ys.length)).toNat = max xs.length ys.length :=
    toNat_ofNat_lt (by cxx_omega)
  have hA2 : ∀ b, b < m.next → ((m.allocate (Storable.toVal (BitVec.ofNat 64 xs.length))).allocate
      (Storable.toVal (BitVec.ofNat 64 ys.length))).val b = m.val b := fun b hb => by
    rw [Mem.val_allocate_ne (by simp; cxx_omega), Mem.val_allocate_ne (Nat.ne_of_lt hb)]
  have hwfA := Mem.wf_allocate (Mem.wf_allocate hwf (Storable.toVal (BitVec.ofNat 64 xs.length)))
    (Storable.toVal (BitVec.ofNat 64 ys.length))
  have hvxA := vectorAt_frame hvx hwf hA2
  rw [wp_vector_checkResize hvxA _ _ _ (.inr (max_size_ok (by rw [hnl]; cxx_omega)))]
  refine wp_vector_resize_ge _ _ _ hvxA hwfA _ (by rw [hnl, List.length_map]; cxx_omega) (by rw [hnl]; cxx_omega) _ _
    (fun m4 hv4 hwf4 hn4 hfr4 hold4 hpath4 => ?_)
  rw [hnl, List.length_map] at hv4
  have hv4' : vectorAt 64 m4 (.loc tb (tp ++ [0]))
      ((xs ++ List.replicate (max xs.length ys.length - xs.length) 0).map Storable.toVal) := by
    rw [List.map_append, List.map_replicate]; exact hv4
  obtain ⟨hc1, hc0, dx', hS⟩ := assign_start _ _ hwf ⟨hvx, hsx⟩ ⟨hvy, hsy⟩ hot hdxo hdyt hdxy hv4' hwf4
    (by simp at hn4; cxx_omega) (fun b' hb' hne hnd => hfr4 b' (by simpa using hb') (by simp [Ptr.block]; cxx_omega) hnd)
    (fun d b' hd hb hlt => hold4 d b' hd hb (by simpa using hlt)) (fun q hq => hpath4 tb (tp ++ [0]) rfl q hq)
  refine ⟨hc1, hc0, ?_⟩
  refine assign_loop (fun a b => a ^^^ b) (xs ++ List.replicate (max xs.length ys.length - xs.length) 0) ys.length
    (by simp; cxx_omega) (Nat.le_refl _) (by simp; cxx_omega) (fun k => xs.getD k 0 ^^^ ys.getD k 0)
    (fun k _ => by rw [getD_pad]) _ (fun M L hS' _ => ⟨_, hS'.2.2.2.1.1, by simp⟩) _ hS _ _ (fun M6 hS6 => ?_)
  have hV : value ((List.range ys.length).map (fun k => xs.getD k 0 ^^^ ys.getD k 0) ++
      (xs ++ List.replicate (max xs.length ys.length - xs.length) 0).drop ys.length) = value xs ^^^ value ys := by
    rw [range_append_drop_pad (fun a b => a ^^^ b) (fun a => BitVec.xor_zero) xs ys, value_xor W_pos]
  refine ⟨_, hS6.2.2.1, _, Storable.ofVal_toVal sx, _, hS6.2.2.2.1.2, _, Storable.ofVal_toVal sy, ?_⟩
  exact assign_tail hS6 _ _ hV _ (sign_xor sx sy)

/-! ## `x &= x`, `x |= x` and `x ^= x` -/

/-- The state of `x &= x`, `x |= x` and `x ^= x` (both arguments the same object) after the resize, compared with the
memory `m` they start in: the limb vector of `x` (object at `(tb, tp)`) holds `L` in storage `dx` outside `x`'s block,
its sign is still `sx`, the blocks of `m` other than `x`'s and its old storage are unchanged, and the rest of `x`'s
block (the paths disjoint from `tp`) reads as in `m`. -/
def AssignSelfState (m : Mem) (tb : Nat) (tp : List Nat) (sx : BitVec 8) (dx : Ptr) (L : List (BitVec W))
    (M : Mem) : Prop :=
  vectorAt 64 M (.loc tb (tp ++ [0])) (L.map Storable.toVal) ∧ vectorData M (.loc tb (tp ++ [0])) dx ∧
    M.read (.loc tb (tp ++ [1])) = some (.bv 8 sx) ∧ M.wf ∧ m.next ≤ M.next ∧
    (∀ b, b < m.next → b ≠ tb → (∀ d, vectorData m (.loc tb (tp ++ [0])) d → d.block ≠ some b) → M.val b = m.val b) ∧
    (∀ b, dx.block = some b → b < m.next → vectorData m (.loc tb (tp ++ [0])) dx) ∧ dx.block ≠ some tb ∧
    (∀ q, PathDisjoint tp q → M.read (.loc tb q) = m.read (.loc tb q))

/-- `x.data[i] = v`, through the vector's storage: the state holds with element `i` replaced. -/
theorem AssignSelfState.store {m M M' : Mem} {tb : Nat} {tp : List Nat} {sx : BitVec 8} {dx : Ptr}
    {L : List (BitVec W)} (h : AssignSelfState m tb tp sx dx L M) {i : Nat} (hi : i < L.length) {v : BitVec W}
    (hw : M.write (dx.offset i) (Storable.toVal v) = some M') :
    AssignSelfState m tb tp sx dx (L.set i v) M' := by
  obtain ⟨hv, hd, hs, hwfM, hn, hfr, hold, hdt, hpM⟩ := h
  obtain ⟨hv', hd', b, q, hq, hb⟩ := store_result hv hd hdt hi hw
  rw [hq] at hw
  have hfrw : ∀ b', b ≠ b' → M'.val b' = M.val b' := fun b' hb' => Mem.val_write_other _ _ _ _ _ _ hw hb'
  refine ⟨hv', hd', by rw [Mem.read_of_val_eq (hfrw tb (fun e => hdt (e ▸ hb)))]; exact hs,
    Mem.wf_write hwfM hw, by rw [Mem.write_next _ _ _ _ hw]; exact hn, fun b' hb' hne hnd => ?_, hold, hdt,
    fun q' hq' => by rw [Mem.read_of_val_eq (hfrw tb (fun e => hdt (e ▸ hb))), hpM q' hq']⟩
  by_cases hbb : b = b'
  · subst hbb; exact absurd hb (hnd dx (hold b hb hb'))
  · rw [hfrw b' hbb, hfr b' hb' hne hnd]

/-- The loop of `x &= x`, `x |= x` and `x ^= x`: `data[i] = f(data[i], data[i])` for every `i` below the size of the
vector, which holds `D`; each limb is read twice before it is written. -/
theorem assign_self_loop (f : BitVec W → BitVec W → BitVec W) {m : Mem} {tb : Nat} {tp : List Nat} {sx : BitVec 8}
    {dx : Ptr} (D : List (BitVec W)) (hlen : D.length < 2 ^ 60) (g : Nat → BitVec W)
    (hg : ∀ k, k < D.length → g k = f (D.getD k 0) (D.getD k 0))
    (M0 : Mem) (h0 : AssignSelfState m tb tp sx dx D M0) {σ : Type} {mk : BitVec 64 → σ} {get : σ → BitVec 64}
    (Q : σ → Mem → Prop) (E : Exn → Mem → Prop)
    (hQ : ∀ M, AssignSelfState m tb tp sx dx ((List.range D.length).map g ++ D.drop D.length) M →
      Q (mk (BitVec.ofNat 64 D.length)) M) (hget : ∀ x, get (mk x) = x := by intro; rfl) :
    wp (forIn forever (mk 0#64) fun _ s => do
      let t10 ← vector.size 64 (Ptr.loc tb (tp ++ [0]))
      if (get s).ult t10 = false then pure (ForInStep.done (mk (get s)))
        else do
          let t11 ← vector.index 64 (Ptr.loc tb (tp ++ [0])) (get s)
          let t12 : BitVec W ← load t11
          let t14 ← vector.index 64 (Ptr.loc tb (tp ++ [0])) (get s)
          let t15 : BitVec W ← load t14
          store t14 (f t15 t12)
          pure (ForInStep.yield (mk (get s + 1#64)))) Q E M0 := by
  apply wp_forever _ _ (fun (s : σ) M => (get s).toNat ≤ D.length ∧
      AssignSelfState m tb tp sx dx ((List.range (get s).toNat).map g ++ D.drop (get s).toNat) M)
    (fun s _ => D.length - (get s).toNat)
  · exact ⟨by simp [hget], by simpa [hget] using h0⟩
  intro s M ⟨hi, hS⟩
  generalize get s = i at hi hS ⊢
  have hLl : ((List.range i.toNat).map g ++ D.drop i.toNat).length = D.length := by simp; cxx_omega
  have hv := hS.1
  have hd := hS.2.1
  cxx_vcgen
  rw [wp_vector_size hv]
  have hult : i.ult (BitVec.ofNat 64 (((List.range i.toNat).map g ++ D.drop i.toNat).map Storable.toVal).length) =
      decide (i.toNat < D.length) := by
    simp only [List.length_map, hLl]
    simp [BitVec.ult, toNat_ofNat_lt (show D.length < 2 ^ 64 by cxx_omega)]
  rw [hult]
  refine ⟨fun hge => ?_, fun hlt => ?_⟩
  · have hin : i.toNat = D.length := by simp at hge; cxx_omega
    have : i = BitVec.ofNat 64 D.length := by rw [← hin, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [this]; rw [hin] at hS; exact hQ M hS
  have hi' : i.toNat < D.length := by simpa using hlt
  have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by simp; cxx_omega)]; simp
  have hA := vectorAt_arrayAt hv hd (by rw [hLl]; cxx_omega)
  apply wp_vector_index hv i (by simp; cxx_omega)
  intro d1 hd1
  rw [vectorData_unique hd1 hd]
  refine ⟨_, read_offset_arrayAt hA _ (by rw [hLl]; cxx_omega), _, Storable.ofVal_toVal _, ?_⟩
  apply wp_vector_index hv i (by simp; cxx_omega)
  intro d2 hd2
  rw [vectorData_unique hd2 hd]
  refine ⟨_, read_offset_arrayAt hA _ (by rw [hLl]; cxx_omega), _, Storable.ofVal_toVal _, ?_⟩
  obtain ⟨M', hw⟩ := arrayAt_write_exists hA i.toNat (by rw [hLl]; cxx_omega)
    (Storable.toVal (f ((List.range i.toNat).map g ++ D.drop i.toNat)[i.toNat]
      ((List.range i.toNat).map g ++ D.drop i.toNat)[i.toNat]))
  have hle : (i + 1#64).toNat ≤ D.length := by rw [hi1]; cxx_omega
  have hlt' : D.length - (i + 1#64).toNat < D.length - i.toNat := by rw [hi1]; cxx_omega
  refine ⟨M', hw, ?_⟩
  simp only [hget]
  refine ⟨⟨hle, ?_⟩, hlt'⟩
  have hS' := AssignSelfState.store hS (by rw [hLl]; cxx_omega) hw
  have hel : ((List.range i.toNat).map g ++ D.drop i.toNat)[i.toNat]'(by rw [hLl]; cxx_omega) = D[i.toNat]'(by cxx_omega) := by
    rw [List.getElem_append_right (by simp)]; simp
  have hgi : f ((List.range i.toNat).map g ++ D.drop i.toNat)[i.toNat]
      ((List.range i.toNat).map g ++ D.drop i.toNat)[i.toNat] = g i.toNat := by
    rw [hel, hg _ hi', List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by cxx_omega)]
    rfl
  rw [hgi, set_map_range_drop g D i.toNat (by cxx_omega), ← hi1] at hS'
  exact hS'

/-- The end of `x &= x`, `x |= x` and `x ^= x`: `sign = s; normalize();`, with `s` the sign of `c`. Then `x` is
canonical and stands for `T`, the value `V` with sign `Minus` exactly when `c`. -/
theorem assign_self_tail {m M : Mem} {tb : Nat} {tp : List Nat} {sx : BitVec 8} {dx : Ptr} {L : List (BitVec W)}
    (h : AssignSelfState m tb tp sx dx L M) (c : Prop) [Decidable c] (V : Nat) (hV : value L = V) (T : Int)
    (hT : (if c then -(V : Int) else V) = T) (s : BitVec 8) (hs : s = if c then 1#8 else 0#8) :
    ∃ m5, M.write (.loc tb (tp ++ [1])) (Storable.toVal s) = some m5 ∧
      wp (Cpp.yabil.bigint.BigInt.normalize (.loc tb tp)) (fun _ m' =>
        ∃ zs : List (BitVec W), ∃ sz : BitVec 8, bigIntAt m' tb tp zs sz ∧ WellFormed zs sz ∧ toInt zs sz = T ∧
          m'.wf ∧ m.next ≤ m'.next ∧
          (∀ b', b' < m.next → b' ≠ tb → (∀ d, vectorData m (.loc tb (tp ++ [0])) d → d.block ≠ some b') →
            m'.val b' = m.val b') ∧
          (∀ d b', vectorData m' (.loc tb (tp ++ [0])) d → d.block = some b' → b' < m.next →
            vectorData m (.loc tb (tp ++ [0])) d) ∧
          (∀ q, PathDisjoint tp q → m'.read (.loc tb q) = m.read (.loc tb q))) (fun _ _ => False) m5 := by
  obtain ⟨hv, hd, hs0, hwfM, hn, hfr, hold, hdt, hpM⟩ := h
  refine exists_write hs0 (fun m5 hw => ?_)
  have hdis : PathDisjoint (tp ++ [0]) (tp ++ [1]) := PathDisjoint.append_singleton (by decide)
  have hfr5 : ∀ b, b ≠ tb → m5.val b = M.val b := fun b hb => Mem.val_write_other _ _ _ _ _ _ hw (Ne.symm hb)
  have hd5 := vectorData_write_disjoint hd hw hdis
  refine wp_consequence (fun _ m6 h6 => ?_) (fun _ _ h => h)
    (normalize_paths tb tp L s m5 (Mem.wf_write hwfM hw) (vectorAt_write_disjoint hv hw hdis)
      (Mem.read_write_same _ _ _ _ _ hw))
  obtain ⟨zs, hv6, hs6, hval, hnorm, -, hk6, hvd6, hp6⟩ := h6
  have hwf6 := hk6.wf
  have hn6 := hk6.next_le
  have hfr6 := objectBlocks_val hk6
  have hn5 : m5.next = M.next := Mem.write_next _ _ _ _ hw
  have hkeep : ∀ b, b < M.next → b ≠ tb → dx.block ≠ some b → m6.val b = M.val b := fun b hb hne hnd => by
    rw [hfr6 b (by cxx_omega) hne (fun d hd' e => hnd (vectorData_unique hd' hd5 ▸ e)), hfr5 b hne]
  have hdata6 : ∀ d, vectorData m6 (.loc tb (tp ++ [0])) d → d = dx := fun d hd' =>
    vectorData_unique hd' (hvd6 dx hd5)
  rw [hs] at hs6
  refine ⟨zs, _, ⟨hv6, hs6⟩, ⟨hnorm, fun h => by simp [h], ?_⟩, (toInt_sign zs c V (hval.trans hV)).trans hT,
    hwf6, by cxx_omega, fun b' hb' hne hnd => ?_,
    fun d b' hd' hb' hlt => by rw [hdata6 d hd'] at hb' ⊢; exact hold b' hb' hlt,
    fun q hq => by rw [hp6 q hq, Mem.read_write_other _ _ _ _ _ _ _ hw (Or.inr (hq.append_left 1)), hpM q hq]⟩
  · by_cases hz : zs = [] <;> by_cases hc : c <;> simp [hz, hc]
  · by_cases hdb : dx.block = some b'
    · exact absurd hdb (hnd dx (hold b' hdb hb'))
    · rw [hkeep b' (by cxx_omega) hne hdb, hfr b' hb' hne hnd]

/-- The start of `x &= x`, `x |= x` and `x ^= x`: after `data.resize(...)` (with the two size cells `m.next` and
`m.next + 1` of `std::min`/`std::max` still allocated), and after freeing the cells, the state holds with the resized
limbs `D`. -/
theorem assign_self_start {m m4 : Mem} {tb : Nat} {tp : List Nat} {xs D : List (BitVec W)} {sx : BitVec 8}
    (a b : Val) (hwf : m.wf) (hx : bigIntAt m tb tp xs sx)
    (hv4 : vectorAt 64 m4 (.loc tb (tp ++ [0])) (D.map Storable.toVal)) (hwf4 : m4.wf) (hn4 : m.next + 2 ≤ m4.next)
    (hfr4 : ∀ b', b' < m.next + 2 → b' ≠ tb →
      (∀ d, vectorData ((m.allocate a).allocate b) (.loc tb (tp ++ [0])) d → d.block ≠ some b') →
      m4.val b' = ((m.allocate a).allocate b).val b')
    (hold4 : ∀ d b', vectorData m4 (.loc tb (tp ++ [0])) d → d.block = some b' → b' < m.next + 2 →
      vectorData ((m.allocate a).allocate b) (.loc tb (tp ++ [0])) d)
    (hpath4 : ∀ q, PathDisjoint (tp ++ [0]) q → m4.read (.loc tb q) = ((m.allocate a).allocate b).read (.loc tb q)) :
    (m4.val (m.next + 1)).isSome = true ∧ ((m4.deallocate (m.next + 1)).val m.next).isSome = true ∧
      ∃ dx, AssignSelfState m tb tp sx dx D ((m4.deallocate (m.next + 1)).deallocate m.next) := by
  obtain ⟨hvx, hsx⟩ := hx
  have htb : tb < m.next := by obtain ⟨_, _, he, h⟩ := vectorAt_blk_lt hvx hwf; simp at he; cxx_omega
  obtain ⟨dx, hdx⟩ := vectorAt_data hvx
  have hdxl := vectorData_blk_lt hvx hdx hwf
  have hA : ∀ b', b' < m.next → ((m.allocate a).allocate b).val b' = m.val b' := fun b' hb' => by
    rw [Mem.val_allocate_ne (by simp; cxx_omega), Mem.val_allocate_ne (Nat.ne_of_lt hb')]
  have hback : ∀ d, vectorData ((m.allocate a).allocate b) (.loc tb (tp ++ [0])) d → d = dx := fun d hd =>
    vectorData_unique (vectorData_frame hd (fun b' hb' => by
      obtain rfl : tb = b' := by simpa [Ptr.block] using hb'
      exact (hA _ htb).symm)) hdx
  obtain ⟨dx', hdx'⟩ := vectorAt_data hv4
  -- The storage after the resize: the old one, or a fresh block.
  have hst : ∀ b', dx'.block = some b' → (dx' = dx ∧ b' < m.next) ∨ m.next + 2 ≤ b' := fun b' hb' => by
    by_cases hlt : b' < m.next + 2
    · have := hback _ (hold4 dx' b' hdx' hb' hlt)
      exact .inl ⟨this, hdxl b' (this ▸ hb')⟩
    · exact .inr (by cxx_omega)
  have hkeep : ∀ b', b' < m.next + 2 → b' ≠ tb → dx.block ≠ some b' →
      m4.val b' = ((m.allocate a).allocate b).val b' := fun b' hb' hne hnd =>
    hfr4 b' hb' hne (fun d hd => by rw [hback d hd]; exact hnd)
  have hc1 : m4.val (m.next + 1) = some b := by
    rw [hkeep _ (by cxx_omega) (by cxx_omega) (fun e => by have := hdxl _ e; cxx_omega)]; simp [Mem.val_allocate]
  have hc0 : m4.val m.next = some a := by
    rw [hkeep _ (by cxx_omega) (by cxx_omega) (fun e => by have := hdxl _ e; cxx_omega)]; simp [Mem.val_allocate]
  have hM5 : ∀ b', b' < m.next → ((m4.deallocate (m.next + 1)).deallocate m.next).val b' = m4.val b' := fun b' hb' => by
    rw [Mem.val_deallocate, ite_eq_right (show b' ≠ m.next by cxx_omega), Mem.val_deallocate,
      ite_eq_right (show b' ≠ m.next + 1 by cxx_omega)]
  have hM5' : ∀ b', b' ≠ m.next → b' ≠ m.next + 1 →
      ((m4.deallocate (m.next + 1)).deallocate m.next).val b' = m4.val b' := fun b' h1 h2 => by
    rw [Mem.val_deallocate, ite_eq_right h1, Mem.val_deallocate, ite_eq_right h2]
  have hdx'c : ∀ b', dx'.block = some b' → b' ≠ m.next ∧ b' ≠ m.next + 1 := fun b' hb' => by
    rcases hst b' hb' with ⟨_, h⟩ | h <;> cxx_omega
  have hvtb : ∀ b', (Ptr.loc tb (tp ++ [0])).block = some b' →
      ((m4.deallocate (m.next + 1)).deallocate m.next).val b' = m4.val b' := fun b' hb' => by
    obtain rfl : tb = b' := by simpa [Ptr.block] using hb'
    exact hM5 _ htb
  refine ⟨by rw [hc1]; rfl, by rw [Mem.val_deallocate, ite_eq_right (show m.next ≠ m.next + 1 by cxx_omega), hc0]; rfl,
    dx', vectorAt_congr hv4 hdx' hvtb (fun b' hb' => hM5' b' (hdx'c b' hb').1 (hdx'c b' hb').2),
    vectorData_frame hdx' hvtb, ?_,
    Mem.wf_deallocate (Mem.wf_deallocate hwf4 (by cxx_omega)) (by simp; cxx_omega), by simp; cxx_omega,
    fun b' hb' hne hnd => ?_, fun b' hb' hlt => ?_, vectorData_block_ne_self hv4 hdx',
    fun q hq => by rw [Mem.read_of_val_eq (hM5 _ htb), hpath4 _ (hq.append_left 0), Mem.read_of_val_eq (hA _ htb)]⟩
  · rw [Mem.read_of_val_eq (hM5 _ htb), hpath4 _ (PathDisjoint.append_singleton (by decide)),
      Mem.read_of_val_eq (hA _ htb)]
    exact hsx
  · rw [hM5 _ hb', hkeep b' (by cxx_omega) hne (hnd dx hdx), hA b' hb']
  · rcases hst b' hb' with ⟨he, _⟩ | h
    · rw [he]; exact hdx
    · cxx_omega

/-- **`BigInt::operator&=`** with `other` the object itself (`x &= x`, both arguments the same pointer), for `x`
with fewer than `2^60` limbs: `x` ends in canonical form standing for `x` (`toInt` unchanged). Only `x`'s block and
its old storage change among the existing blocks, new storage of `x`, if any, is fresh, and the rest of `x`'s block
(the paths disjoint from `tp`) reads the same. -/
theorem andAssign_self_correct (tb : Nat) (tp : List Nat) (xs : List (BitVec W)) (sx : BitVec 8) (m : Mem)
    (hwf : m.wf) (hx : bigIntAt m tb tp xs sx) (hxl : xs.length < 2 ^ 60) :
    wpOk (Cpp.yabil.bigint.BigInt.«operator&=» (.loc tb tp) (.loc tb tp)) (fun r m' =>
      r = .loc tb tp ∧ ∃ zs : List (BitVec W), ∃ sz : BitVec 8, bigIntAt m' tb tp zs sz ∧ WellFormed zs sz ∧
        toInt zs sz = toInt xs sx ∧ m'.wf ∧ m.next ≤ m'.next ∧
        (∀ b', b' < m.next → b' ≠ tb → (∀ d, vectorData m (.loc tb (tp ++ [0])) d → d.block ≠ some b') →
          m'.val b' = m.val b') ∧
        (∀ d b', vectorData m' (.loc tb (tp ++ [0])) d → d.block = some b' → b' < m.next →
          vectorData m (.loc tb (tp ++ [0])) d) ∧
        (∀ q, PathDisjoint tp q → m'.read (.loc tb q) = m.read (.loc tb q))) m := by
  obtain ⟨hvx, hsx⟩ := hx
  cxx_vcgen [Cpp.yabil.bigint.BigInt.«operator&=»]
  simp only [Ptr.field_loc]
  rw [wp_vector_size hvx, wp_vector_size (vectorAt_allocate hvx hwf _)]
  simp only [Mem.allocate_next, List.length_map]
  rw [wp_min_lessU (x := BitVec.ofNat 64 xs.length) (y := BitVec.ofNat 64 xs.length)
    (by simp [Mem.read_loc, Mem.val_allocate]) (by simp [Mem.read_loc, Mem.val_allocate])]
  refine ⟨_, read_min_cell m _ _ (by cxx_omega) (by cxx_omega), _, Storable.ofVal_toVal _, ?_⟩
  have hnl : (BitVec.ofNat 64 (min xs.length xs.length)).toNat = min xs.length xs.length :=
    toNat_ofNat_lt (by cxx_omega)
  have hA2 : ∀ b, b < m.next → ((m.allocate (Storable.toVal (BitVec.ofNat 64 xs.length))).allocate
      (Storable.toVal (BitVec.ofNat 64 xs.length))).val b = m.val b := fun b hb => by
    rw [Mem.val_allocate_ne (by simp; cxx_omega), Mem.val_allocate_ne (Nat.ne_of_lt hb)]
  have hwfA := Mem.wf_allocate (Mem.wf_allocate hwf (Storable.toVal (BitVec.ofNat 64 xs.length)))
    (Storable.toVal (BitVec.ofNat 64 xs.length))
  have hvxA := vectorAt_frame hvx hwf hA2
  rw [wp_vector_checkResize hvxA _ _ _ (.inl (by rw [hnl]; simp))]
  refine wp_vector_resize_shrink _ _ _ hvxA hwfA _ (by rw [hnl]; simp) _ _
    (fun m4 hv4 hk4 hvd4 hn4 hpath4 => ?_)
  have hfr4 := fun b h1 h2 => hk4.val_of_next_eq hwfA hn4 b ⟨h1, h2⟩
  obtain ⟨dM, hdM⟩ := vectorAt_data hvxA
  rw [hnl, ← List.map_take, Nat.min_self, List.take_of_length_le (Nat.le_refl _)] at hv4
  obtain ⟨hc1, hc0, dx', hS⟩ := assign_self_start _ _ hwf ⟨hvx, hsx⟩ hv4 hk4.wf
    (by rw [hn4]; simp)
    (fun b' _ hne hnd => hfr4 b' (by simp [Ptr.block]; cxx_omega) hnd)
    (fun d b' hd _ _ => by rw [vectorData_unique hd (hvd4 dM hdM)]; exact hdM)
    (fun q hq => hpath4 tb (tp ++ [0]) rfl q hq)
  refine ⟨hc1, hc0, ?_⟩
  refine assign_self_loop (fun a b => a &&& b) xs hxl (fun k => xs.getD k 0 &&& xs.getD k 0) (fun k _ => rfl) _ hS _ _
    (fun M6 hS6 => ?_)
  have hV : value ((List.range xs.length).map (fun k => xs.getD k 0 &&& xs.getD k 0) ++ xs.drop xs.length) =
      value xs := by
    have h := value_and W_pos xs xs
    rw [Nat.min_self, Nat.and_self] at h
    rw [List.drop_eq_nil_of_le (Nat.le_refl _), List.append_nil, h]
  refine ⟨_, hS6.2.2.1, _, Storable.ofVal_toVal sx, fun h1 => ⟨_, hS6.2.2.1, _, Storable.ofVal_toVal sx, ?_⟩,
    fun h1 => ?_⟩
  · exact assign_self_tail hS6 (sx = 1) _ hV _ rfl _ (by rw [sign_and_of_minus (sy := sx) h1]; simp)
  · exact assign_self_tail hS6 (sx = 1) _ hV _ rfl _ (by rw [sign_and_of_plus (sy := sx) h1]; simp)

/-- **`BigInt::operator|=`** with `other` the object itself (`x |= x`), with the hypotheses of
`andAssign_self_correct`: `x` ends in canonical form standing for `x` (`toInt` unchanged), with the same frame. -/
theorem orAssign_self_correct (tb : Nat) (tp : List Nat) (xs : List (BitVec W)) (sx : BitVec 8) (m : Mem)
    (hwf : m.wf) (hx : bigIntAt m tb tp xs sx) (hxl : xs.length < 2 ^ 60) :
    wpOk (Cpp.yabil.bigint.BigInt.«operator|=» (.loc tb tp) (.loc tb tp)) (fun r m' =>
      r = .loc tb tp ∧ ∃ zs : List (BitVec W), ∃ sz : BitVec 8, bigIntAt m' tb tp zs sz ∧ WellFormed zs sz ∧
        toInt zs sz = toInt xs sx ∧ m'.wf ∧ m.next ≤ m'.next ∧
        (∀ b', b' < m.next → b' ≠ tb → (∀ d, vectorData m (.loc tb (tp ++ [0])) d → d.block ≠ some b') →
          m'.val b' = m.val b') ∧
        (∀ d b', vectorData m' (.loc tb (tp ++ [0])) d → d.block = some b' → b' < m.next →
          vectorData m (.loc tb (tp ++ [0])) d) ∧
        (∀ q, PathDisjoint tp q → m'.read (.loc tb q) = m.read (.loc tb q))) m := by
  obtain ⟨hvx, hsx⟩ := hx
  cxx_vcgen [Cpp.yabil.bigint.BigInt.«operator|=»]
  simp only [Ptr.field_loc]
  rw [wp_vector_size hvx, wp_vector_size (vectorAt_allocate hvx hwf _)]
  simp only [Mem.allocate_next, List.length_map]
  rw [wp_max_lessU (x := BitVec.ofNat 64 xs.length) (y := BitVec.ofNat 64 xs.length)
    (by simp [Mem.read_loc, Mem.val_allocate]) (by simp [Mem.read_loc, Mem.val_allocate])]
  refine ⟨_, read_max_cell m _ _ (by cxx_omega) (by cxx_omega), _, Storable.ofVal_toVal _, ?_⟩
  have hnl : (BitVec.ofNat 64 (max xs.length xs.length)).toNat = max xs.length xs.length :=
    toNat_ofNat_lt (by cxx_omega)
  have hA2 : ∀ b, b < m.next → ((m.allocate (Storable.toVal (BitVec.ofNat 64 xs.length))).allocate
      (Storable.toVal (BitVec.ofNat 64 xs.length))).val b = m.val b := fun b hb => by
    rw [Mem.val_allocate_ne (by simp; cxx_omega), Mem.val_allocate_ne (Nat.ne_of_lt hb)]
  have hwfA := Mem.wf_allocate (Mem.wf_allocate hwf (Storable.toVal (BitVec.ofNat 64 xs.length)))
    (Storable.toVal (BitVec.ofNat 64 xs.length))
  have hvxA := vectorAt_frame hvx hwf hA2
  rw [wp_vector_checkResize hvxA _ _ _ (.inr (max_size_ok (by rw [hnl]; cxx_omega)))]
  refine wp_vector_resize_ge _ _ _ hvxA hwfA _ (by rw [hnl, List.length_map]; cxx_omega) (by rw [hnl]; cxx_omega) _ _
    (fun m4 hv4 hwf4 hn4 hfr4 hold4 hpath4 => ?_)
  rw [hnl, List.length_map, Nat.max_self, Nat.sub_self, List.replicate_zero, List.append_nil] at hv4
  obtain ⟨hc1, hc0, dx', hS⟩ := assign_self_start _ _ hwf ⟨hvx, hsx⟩ hv4 hwf4
    (by simp at hn4; cxx_omega) (fun b' hb' hne hnd => hfr4 b' (by simpa using hb') (by simp [Ptr.block]; cxx_omega) hnd)
    (fun d b' hd hb hlt => hold4 d b' hd hb (by simpa using hlt)) (fun q hq => hpath4 tb (tp ++ [0]) rfl q hq)
  refine ⟨hc1, hc0, ?_⟩
  refine assign_self_loop (fun a b => a ||| b) xs hxl (fun k => xs.getD k 0 ||| xs.getD k 0) (fun k _ => rfl) _ hS _ _
    (fun M6 hS6 => ?_)
  have hV : value ((List.range xs.length).map (fun k => xs.getD k 0 ||| xs.getD k 0) ++ xs.drop xs.length) =
      value xs := by
    have h := value_or W_pos xs xs
    rw [Nat.max_self, Nat.or_self] at h
    rw [List.drop_eq_nil_of_le (Nat.le_refl _), List.append_nil, h]
  refine ⟨_, hS6.2.2.1, _, Storable.ofVal_toVal sx, fun h1 => ⟨_, hS6.2.2.1, _, Storable.ofVal_toVal sx, ?_⟩,
    fun h1 => ?_⟩
  · exact assign_self_tail hS6 (sx = 1) _ hV _ rfl _ (by rw [sign_or_of_plus (sy := sx) h1]; simp)
  · exact assign_self_tail hS6 (sx = 1) _ hV _ rfl _ (by rw [sign_or_of_minus (sy := sx) h1]; simp)

/-- **`BigInt::operator^=`** with `other` the object itself (`x ^= x`), with the hypotheses of
`andAssign_self_correct`: `x` ends in canonical form standing for 0, with the same frame. -/
theorem xorAssign_self_correct (tb : Nat) (tp : List Nat) (xs : List (BitVec W)) (sx : BitVec 8) (m : Mem)
    (hwf : m.wf) (hx : bigIntAt m tb tp xs sx) (hxl : xs.length < 2 ^ 60) :
    wpOk (Cpp.yabil.bigint.BigInt.«operator^=» (.loc tb tp) (.loc tb tp)) (fun r m' =>
      r = .loc tb tp ∧ ∃ zs : List (BitVec W), ∃ sz : BitVec 8, bigIntAt m' tb tp zs sz ∧ WellFormed zs sz ∧
        toInt zs sz = 0 ∧ m'.wf ∧ m.next ≤ m'.next ∧
        (∀ b', b' < m.next → b' ≠ tb → (∀ d, vectorData m (.loc tb (tp ++ [0])) d → d.block ≠ some b') →
          m'.val b' = m.val b') ∧
        (∀ d b', vectorData m' (.loc tb (tp ++ [0])) d → d.block = some b' → b' < m.next →
          vectorData m (.loc tb (tp ++ [0])) d) ∧
        (∀ q, PathDisjoint tp q → m'.read (.loc tb q) = m.read (.loc tb q))) m := by
  obtain ⟨hvx, hsx⟩ := hx
  cxx_vcgen [Cpp.yabil.bigint.BigInt.«operator^=»]
  simp only [Ptr.field_loc]
  rw [wp_vector_size hvx, wp_vector_size (vectorAt_allocate hvx hwf _)]
  simp only [Mem.allocate_next, List.length_map]
  rw [wp_max_lessU (x := BitVec.ofNat 64 xs.length) (y := BitVec.ofNat 64 xs.length)
    (by simp [Mem.read_loc, Mem.val_allocate]) (by simp [Mem.read_loc, Mem.val_allocate])]
  refine ⟨_, read_max_cell m _ _ (by cxx_omega) (by cxx_omega), _, Storable.ofVal_toVal _, ?_⟩
  have hnl : (BitVec.ofNat 64 (max xs.length xs.length)).toNat = max xs.length xs.length :=
    toNat_ofNat_lt (by cxx_omega)
  have hA2 : ∀ b, b < m.next → ((m.allocate (Storable.toVal (BitVec.ofNat 64 xs.length))).allocate
      (Storable.toVal (BitVec.ofNat 64 xs.length))).val b = m.val b := fun b hb => by
    rw [Mem.val_allocate_ne (by simp; cxx_omega), Mem.val_allocate_ne (Nat.ne_of_lt hb)]
  have hwfA := Mem.wf_allocate (Mem.wf_allocate hwf (Storable.toVal (BitVec.ofNat 64 xs.length)))
    (Storable.toVal (BitVec.ofNat 64 xs.length))
  have hvxA := vectorAt_frame hvx hwf hA2
  rw [wp_vector_checkResize hvxA _ _ _ (.inr (max_size_ok (by rw [hnl]; cxx_omega)))]
  refine wp_vector_resize_ge _ _ _ hvxA hwfA _ (by rw [hnl, List.length_map]; cxx_omega) (by rw [hnl]; cxx_omega) _ _
    (fun m4 hv4 hwf4 hn4 hfr4 hold4 hpath4 => ?_)
  rw [hnl, List.length_map, Nat.max_self, Nat.sub_self, List.replicate_zero, List.append_nil] at hv4
  obtain ⟨hc1, hc0, dx', hS⟩ := assign_self_start _ _ hwf ⟨hvx, hsx⟩ hv4 hwf4
    (by simp at hn4; cxx_omega) (fun b' hb' hne hnd => hfr4 b' (by simpa using hb') (by simp [Ptr.block]; cxx_omega) hnd)
    (fun d b' hd hb hlt => hold4 d b' hd hb (by simpa using hlt)) (fun q hq => hpath4 tb (tp ++ [0]) rfl q hq)
  refine ⟨hc1, hc0, ?_⟩
  refine assign_self_loop (fun a b => a ^^^ b) xs hxl (fun k => xs.getD k 0 ^^^ xs.getD k 0) (fun k _ => rfl) _ hS _ _
    (fun M6 hS6 => ?_)
  have hV : value ((List.range xs.length).map (fun k => xs.getD k 0 ^^^ xs.getD k 0) ++ xs.drop xs.length) = 0 := by
    have h := value_xor W_pos xs xs
    rw [Nat.max_self, Nat.xor_self] at h
    rw [List.drop_eq_nil_of_le (Nat.le_refl _), List.append_nil, h]
  refine ⟨_, hS6.2.2.1, _, Storable.ofVal_toVal sx, _, hS6.2.2.1, _, Storable.ofVal_toVal sx, ?_⟩
  exact assign_self_tail hS6 (sx ≠ sx) _ hV _ (by simp) _ (sign_xor sx sx)

/-! ## `set_bit` -/

/-- Bit `j` of a limb after `(v & ~(1 << r)) | (bit_value << r)`. -/
theorem getLsbD_setLimb {w : Nat} (v : BitVec w) (b : Bool) (r j : Nat) (hr : r < w) (hj : j < w) :
    ((v &&& ~~~(1#w <<< r)) ||| ((if b = true then 1#w else 0#w) <<< r)).getLsbD j =
      if j = r then b else v.getLsbD j := by
  by_cases hjr : j = r
  · subst hjr; cases b <;> simp [hj]
  · by_cases hlt : j < r
    · cases b <;> simp [hj, hjr, hlt]
    · cases b <;> simp [hj, hjr, hlt, show j - r ≠ 0 by cxx_omega]

/-- The bits of limbs `L` (those of `xs`, padded) after setting bit `n % w` of limb `n / w`: bit `n` is `b`, the
others those of `xs`. -/
theorem value_setBit_testBit {w : Nat} (hw : 0 < w) (L xs : List (BitVec w)) (hL : ∀ k, L.getD k 0 = xs.getD k 0)
    (n : Nat) (hq : n / w < L.length) (b : Bool) (i : Nat) :
    (value (L.set (n / w)
      ((L[n / w] &&& ~~~(1#w <<< (n % w))) ||| ((if b = true then 1#w else 0#w) <<< (n % w))))).testBit i =
      if i = n then b else (value xs).testBit i := by
  rw [value_testBit hw, value_testBit hw]
  have hi := Nat.mod_lt i hw
  have hn := Nat.mod_lt n hw
  by_cases hqi : i / w = n / w
  · rw [hqi, List.getD_eq_getElem?_getD, List.getElem?_set_self hq, Option.getD_some, getLsbD_setLimb _ _ _ _ hn hi]
    have hiff : i = n ↔ i % w = n % w :=
      ⟨fun h => h ▸ rfl, fun h => by rw [← Nat.div_add_mod i w, ← Nat.div_add_mod n w, h, hqi]⟩
    by_cases hin : i = n
    · simp [hin]
    · rw [ite_eq_right hin, ite_eq_right (fun h => hin (hiff.mpr h)), ← hL, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hq]
      rfl
  · have hin : i ≠ n := fun h => hqi (h ▸ rfl)
    rw [ite_eq_right hin, ← hL, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_set_ne (Ne.symm hqi)]

set_option hygiene false in
/-- The end of `set_bit`, from the limbs `L` (those of `xs`, padded, with limb `n / W`) in the memory of the goal:
`data[item_index] = (data[item_index] & ~(1 << bit_index)) | (bit_value << bit_index); normalize();`. Takes `hvL`,
`hsL`, `hwfL`, `hnL`, `hfrL`, `holdL`, `hpL`, `hLx`, `hqL` (and `hqK`, `hrK`, `hrW`, `hwx`) from the context. -/
macro "setbit_tail" : tactic => `(tactic| (
  apply wp_vector_index hvL _ (by rw [hqK]; simpa using hqL)
  intro d1 hd1
  rw [hqK]
  have hA := vectorAt_arrayAt hvL hd1 (by cxx_omega)
  refine ⟨_, read_offset_arrayAt hA _ hqL, _, Storable.ofVal_toVal _, by simp, by rw [hrK]; exact hrW, by simp,
    by rw [hrK]; exact hrW, ?_⟩
  apply wp_vector_index hvL _ (by rw [hqK]; simpa using hqL)
  intro d2 hd2
  rw [vectorData_unique hd2 hd1, hqK, hrK]
  refine arrayAt_exists_write hA hqL (fun M2 hw => ?_)
  have hdis : PathDisjoint (tp ++ [0]) (tp ++ [1]) := PathDisjoint.append_singleton (by decide)
  obtain ⟨hv2, hd2', b2, q2, hq2, hb2⟩ := store_result hvL hd1 (vectorData_block_ne_self hvL hd1) hqL hw
  rw [hq2] at hw
  have hfrw : ∀ b', b2 ≠ b' → M2.val b' = _ := fun b' hb' => Mem.val_write_other _ _ _ _ _ _ hw hb'
  have hs2 : M2.read (.loc tb (tp ++ [1])) = some (.bv 8 sx) := by
    rw [Mem.read_of_val_eq (hfrw tb (fun e => vectorData_block_ne_self hvL hd1 (e ▸ hb2)))]; exact hsL
  refine wp_consequence (fun _ m6 h6 => ?_) (fun _ _ h => h)
    (normalize_paths tb tp _ sx M2 (Mem.wf_write hwfL hw) hv2 hs2)
  obtain ⟨zs, hv6, hs6, hval, hnorm, -, hk6, hvd6, hp6⟩ := h6
  have hwf6 := hk6.wf
  have hn6 := hk6.next_le
  have hfr6 := objectBlocks_val hk6
  have hdata6 : ∀ d, vectorData m6 (.loc tb (tp ++ [0])) d → d = d1 := fun d hd =>
    vectorData_unique hd (hvd6 d1 hd2')
  refine ⟨zs, _, ⟨hv6, hs6⟩, ⟨hnorm, fun h => by simp [h], ?_⟩, ?_, fun i => ?_, hwf6,
    by rw [Mem.write_next _ _ _ _ hw] at hn6; cxx_omega, fun b' hb' hne hnd => ?_, fun d b' hd hb hlt => ?_,
    fun q hq => by
      rw [hp6 q hq, Mem.read_of_val_eq (hfrw tb (fun e => vectorData_block_ne_self hvL hd1 (e ▸ hb2))), hpL q hq]⟩
  · by_cases hz : zs = [] <;> rcases hwx.2.2 with h | h <;> simp [hz, h]
  · by_cases hz : zs = []
    · simp [hz, toInt, value]
    · simp [hz, toInt]
  · rw [hval]; exact value_setBit_testBit W_pos _ xs hLx n.toNat hqL _ i
  · have hb2' : b2 ≠ b' := fun e => by
      subst e
      exact hnd d1 (holdL d1 b2 hd1 hb2 hb') hb2
    rw [hfr6 b' (by rw [Mem.write_next _ _ _ _ hw]; cxx_omega) hne
      (fun d hd e => by rw [vectorData_unique hd hd2'] at e; exact hb2' (Option.some.inj (hb2.symm.trans e))),
      hfrw b' hb2', hfrL b' hb' hne hnd]
  · rw [hdata6 d hd] at hb ⊢; exact holdL d1 b' hd1 hb hlt))

/-- **`BigInt::set_bit(n, bit_value)`** on a `BigInt` object in canonical form, for `n < 2^60`: the object ends
canonical, keeps its sign (zero is `Plus`), and bit `n` of its magnitude is `bit_value`, the others unchanged. Only
the object's block and its storage change among the existing blocks, new storage is fresh, and the rest of the
object's block (the paths disjoint from `tp`) reads the same. -/
theorem setBit_correct (tb : Nat) (tp : List Nat) (xs : List (BitVec W)) (sx : BitVec 8) (m : Mem) (hwf : m.wf)
    (hx : bigIntAt m tb tp xs sx) (hwx : WellFormed xs sx) (n : BitVec 64) (hn : n.toNat < 2 ^ 60) (b : Bool) :
    wpOk (Cpp.yabil.bigint.BigInt.set_bit (.loc tb tp) n b) (fun _ m' =>
      ∃ zs : List (BitVec W), ∃ sz : BitVec 8, bigIntAt m' tb tp zs sz ∧ WellFormed zs sz ∧
        toInt zs sz = (if sx = 1 then -(value zs : Int) else value zs) ∧
        (∀ i, (value zs).testBit i = if i = n.toNat then b else (value xs).testBit i) ∧ m'.wf ∧ m.next ≤ m'.next ∧
        (∀ b', b' < m.next → b' ≠ tb → (∀ d, vectorData m (.loc tb (tp ++ [0])) d → d.block ≠ some b') →
          m'.val b' = m.val b') ∧
        (∀ d b', vectorData m' (.loc tb (tp ++ [0])) d → d.block = some b' → b' < m.next →
          vectorData m (.loc tb (tp ++ [0])) d) ∧
        (∀ q, PathDisjoint tp q → m'.read (.loc tb q) = m.read (.loc tb q))) m := by
  obtain ⟨hvx, hsx⟩ := hx
  cxx_vcgen [Cpp.yabil.bigint.BigInt.set_bit]
  simp only [Ptr.field_loc]
  -- The literal `digit_size_bits` (`64#64` or `32#64`) is `BitVec.ofNat 64 W`.
  have hK : (BitVec.ofNat 64 W).toNat = W := by decide
  have hqK : (n / BitVec.ofNat 64 W).toNat = n.toNat / W := by rw [BitVec.toNat_udiv, hK]
  have hrK : (n % BitVec.ofNat 64 W).toNat = n.toNat % W := by rw [BitVec.toNat_umod, hK]
  have hrW : n.toNat % W < W := Nat.mod_lt _ W_pos
  have hq2 : n.toNat / W < 2 ^ 59 := by
    have h1 : n.toNat / W ≤ n.toNat / 2 := Nat.div_le_div_left (by decide) (by decide)
    cxx_omega
  have hxl := vectorAt_length_lt hvx
  simp only [List.length_map] at hxl
  refine ⟨by decide, by decide, ?_⟩
  rw [wp_vector_size hvx]
  have hule : (BitVec.ofNat 64 (List.map Storable.toVal xs).length).ule (n / BitVec.ofNat 64 W) =
      decide (xs.length ≤ n.toNat / W) := by
    simp only [BitVec.ule, List.length_map, toNat_ofNat_lt hxl, hqK]
  rw [hule]
  refine ⟨fun hle => ⟨fun hb => ?_, fun hb => ?_⟩, fun hlt => ?_⟩
  · -- Past the last limb, clearing: nothing changes.
    subst hb
    have hle' : xs.length ≤ n.toNat / W := by simpa using hle
    refine ⟨xs, sx, ⟨hvx, hsx⟩, hwx, ?_, fun i => ?_, hwf, Nat.le_refl _, fun _ _ _ _ => rfl, fun d _ hd _ _ => hd,
      fun _ _ => rfl⟩
    · rcases hwx.2.2 with h | h <;> simp [toInt, h]
    · by_cases hi : i = n.toNat
      · subst hi; rw [value_testBit W_pos, getLsbD_getD_of_le hle']; simp
      · simp [hi]
  · -- Past the last limb, setting: `data.resize(item_index + 1, 0)` first.
    have hle' : xs.length ≤ n.toNat / W := by simpa using hle
    have hq1 : (n / BitVec.ofNat 64 W + 1#64).toNat = n.toNat / W + 1 := by
      rw [BitVec.toNat_add, hqK]; simp; cxx_omega
    rw [wp_vector_checkResize hvx _ _ _ (.inr (max_size_ok (by rw [hq1]; cxx_omega)))]
    refine ⟨_, read_allocate_next _ _, _, Storable.ofVal_toVal _, ?_⟩
    have htb : tb < m.next := by obtain ⟨_, _, he, h⟩ := vectorAt_blk_lt hvx hwf; simp at he; cxx_omega
    refine wp_vector_resize_grow _ _ _ (vectorAt_allocate hvx hwf _) (Mem.wf_allocate hwf _) _
      (by rw [hq1]; simp; cxx_omega) (by rw [hq1]; cxx_omega) _ _ (fun m4 hv4 hkm4 hold4 hpath4 => ?_)
    have hwf4 := hkm4.wf
    have hn4 := hkm4.next_le
    have hfr4 := hkm4.val₂
    simp only [Mem.allocate_next] at hn4 hfr4 hold4
    obtain ⟨dx, hdx⟩ := vectorAt_data hvx
    have hdxl := vectorData_blk_lt hvx hdx hwf
    have hback : ∀ d, vectorData (m.allocate (Storable.toVal (0 : BitVec W))) (.loc tb (tp ++ [0])) d →
        vectorData m (.loc tb (tp ++ [0])) d := fun d hd => vectorData_frame hd (fun b' hb' => by
      obtain rfl : tb = b' := by simpa [Ptr.block] using hb'
      exact (Mem.val_allocate_ne (Nat.ne_of_lt htb)).symm)
    have hcell : m4.val m.next = some (Storable.toVal (0 : BitVec W)) := by
      rw [hfr4 _ (by cxx_omega) (by simp [Ptr.block]; cxx_omega) (fun d hd e => by
        rw [vectorData_unique (hback d hd) hdx] at e; have := hdxl _ e; cxx_omega)]
      simp [Mem.val_allocate]
    refine ⟨by rw [hcell]; rfl, ?_⟩
    -- The state for the tail, in `m4` without the cell.
    have hst4 : ∀ d b', vectorData m4 (.loc tb (tp ++ [0])) d → d.block = some b' → b' ≠ m.next :=
      fun d b' hd hb e => by
      subst e
      have := hold4 d _ hd hb (by cxx_omega)
      rw [vectorData_unique (hback d this) hdx] at hb; have := hdxl _ hb; cxx_omega
    have hvb : ∀ b', (Ptr.loc tb (tp ++ [0])).block = some b' → (m4.deallocate m.next).val b' = m4.val b' :=
      fun b' hb' => by
        obtain rfl : tb = b' := by simpa [Ptr.block] using hb'
        rw [Mem.val_deallocate, ite_eq_right (show tb ≠ m.next by cxx_omega)]
    obtain ⟨d4, hd4⟩ := vectorAt_data hv4
    have hvL : vectorAt 64 (m4.deallocate m.next) (.loc tb (tp ++ [0]))
        ((xs ++ List.replicate (n.toNat / W + 1 - xs.length) 0).map Storable.toVal) := by
      rw [List.map_append, List.map_replicate]
      refine vectorAt_congr (by rw [hq1, List.length_map] at hv4; exact hv4) hd4 hvb (fun b' hb' => ?_)
      rw [Mem.val_deallocate, ite_eq_right (hst4 d4 b' hd4 hb')]
    have hsL : (m4.deallocate m.next).read (.loc tb (tp ++ [1])) = some (.bv 8 sx) := by
      rw [Mem.read_deallocate_other (by cxx_omega), hpath4 tb (tp ++ [0]) rfl _
        (PathDisjoint.append_singleton (by decide)), Mem.read_of_val_eq (Mem.val_allocate_ne (Nat.ne_of_lt htb))]
      exact hsx
    have hwfL : (m4.deallocate m.next).wf := Mem.wf_deallocate hwf4 (by cxx_omega)
    have hnL : m.next ≤ (m4.deallocate m.next).next := by simp; cxx_omega
    have hfrL : ∀ b', b' < m.next → b' ≠ tb → (∀ d, vectorData m (.loc tb (tp ++ [0])) d → d.block ≠ some b') →
        (m4.deallocate m.next).val b' = m.val b' := fun b' hb' hne hnd => by
      rw [Mem.val_deallocate, ite_eq_right (show b' ≠ m.next by cxx_omega),
        hfr4 b' (by cxx_omega) (by simp [Ptr.block]; cxx_omega) (fun d hd => hnd d (hback d hd)), Mem.val_allocate_ne (Nat.ne_of_lt hb')]
    have holdL : ∀ d b', vectorData (m4.deallocate m.next) (.loc tb (tp ++ [0])) d → d.block = some b' →
        b' < m.next → vectorData m (.loc tb (tp ++ [0])) d := fun d b' hd hb hlt =>
      hback d (hold4 d b' (vectorData_frame hd (fun b1 hb1 => (hvb b1 hb1).symm)) hb (by cxx_omega))
    have hpL : ∀ q, PathDisjoint tp q → (m4.deallocate m.next).read (.loc tb q) = m.read (.loc tb q) := fun q hq => by
      rw [Mem.read_deallocate_other (by cxx_omega), hpath4 tb (tp ++ [0]) rfl q (hq.append_left 0),
        Mem.read_of_val_eq (Mem.val_allocate_ne (Nat.ne_of_lt htb))]
    have hLx : ∀ k, (xs ++ List.replicate (n.toNat / W + 1 - xs.length) 0).getD k 0 = xs.getD k 0 :=
      fun k => getD_pad xs _ k
    have hqL : n.toNat / W < (xs ++ List.replicate (n.toNat / W + 1 - xs.length) 0).length := by simp; cxx_omega
    setbit_tail
  · -- Within the limbs.
    have hlt' : n.toNat / W < xs.length := by simpa using hlt
    have hvL := hvx
    have hsL := hsx
    have hwfL := hwf
    have hnL : m.next ≤ m.next := Nat.le_refl _
    have hfrL : ∀ b', b' < m.next → b' ≠ tb → (∀ d, vectorData m (.loc tb (tp ++ [0])) d → d.block ≠ some b') →
        m.val b' = m.val b' := fun _ _ _ _ => rfl
    have holdL : ∀ d b', vectorData m (.loc tb (tp ++ [0])) d → d.block = some b' → b' < m.next →
        vectorData m (.loc tb (tp ++ [0])) d := fun d _ hd _ _ => hd
    have hpL : ∀ q, PathDisjoint tp q → m.read (.loc tb q) = m.read (.loc tb q) := fun _ _ => rfl
    have hLx : ∀ k, xs.getD k 0 = xs.getD k 0 := fun _ => rfl
    have hqL : n.toNat / W < xs.length := hlt'
    setbit_tail

end BitwiseProofs
