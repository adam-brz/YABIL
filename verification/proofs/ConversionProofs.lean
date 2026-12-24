/-
Proofs about the members of `BigInt` that read its bits (libs/bigint/src/BigInt.cpp, BigIntImpl.h): `get_bit`,
`is_power_of_2`, `to<T>` for `uint32_t`, `int32_t`, `uint64_t` and `int64_t`, and `operator bool`, for 64- and 32-bit
limbs.
-/
import Gen.Bigint
import CxxTactic
import BigIntMembers

open Cxx CxxStd

namespace ConversionProofs

open BigIntBasics BigIntMembers Limbs

/-- Bit `i` of a number stored in limbs is bit `i % W` of limb `i / W` (zero past the end). -/
theorem testBit_val (l : List (BitVec W)) (i : Nat) :
    (value l).testBit i = (l.getD (i / W) 0).getLsbD (i % W) := by
  induction l generalizing i with
  | nil => simp [value]
  | cons x xs ih =>
    simp only [value]
    rw [Nat.add_comm, Nat.testBit_two_pow_mul_add _ x.isLt]
    by_cases hi : i < W
    · rw [ite_eq_left hi, Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi, List.getD_cons_zero]
      rfl
    · rw [ite_eq_right hi, ih]
      have hiW : i = (i - W) + W := by cxx_omega
      have hd : i / W = (i - W) / W + 1 := by rw [hiW, Nat.add_div_right _ W_pos]; simp
      have hm : i % W = (i - W) % W := by rw [hiW, Nat.add_mod_right]; simp
      rw [hd, hm, List.getD_cons_succ]

/-- `(x >> k) & 1`, as a C++ condition, is bit `k` of `x`. -/
theorem toBool_shr_and_one (x : BitVec W) (k : Nat) : Arith.toBool (x >>> k &&& 1#W) = x.getLsbD k := by
  have e1 : (x >>> k &&& 1#W).toNat = x.toNat / 2 ^ k % 2 := by
    rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (two_le_pow W_pos), Nat.and_one_is_mod]
  have hg : x.getLsbD k = (x.toNat / 2 ^ k % 2 == 1) := by
    simp [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow]
  rw [hg]
  generalize x >>> k &&& 1#W = y at e1
  rcases Nat.mod_two_eq_zero_or_one (x.toNat / 2 ^ k) with h | h
  · have hy : y = 0#W := BitVec.eq_of_toNat_eq (by rw [e1, h]; rfl)
    simp [Arith.toBool, hy, h]
  · have hy : y ≠ 0#W := fun e => by rw [e] at e1; simp at e1; cxx_omega
    simp [Arith.toBool, hy, h]

/-- **`x.get_bit(n)`**: bit `n` of the magnitude. -/
theorem get_bit_correct (tb : Nat) (tp : List Nat) (xs : List (BitVec W)) (s : BitVec 8) (m : Mem)
    (h : bigIntAt m tb tp xs s) (n : BitVec 64) (Q : Bool → Mem → Prop) (E : Exn → Mem → Prop)
    (hq : Q ((value xs).testBit n.toNat) m) :
    wp (Cpp.yabil.bigint.BigInt.get_bit (.loc tb tp) n) Q E m := by
  have hv := h.1
  have hl := vectorAt_length_lt hv
  simp only [List.length_map] at hl
  have hW : (BitVec.ofNat 64 W).toNat = W := toNat_ofNat_lt (by simp [W, CppType.yabil.bigint.bigint_base_t.width])
  have hW0 : BitVec.ofNat 64 W ≠ 0#64 := fun e => by
    have := congrArg BitVec.toNat e; rw [hW] at this; simp at this
  show wp (Cpp.yabil.bigint.BigInt.get_bit (.loc tb tp) n) Q E m
  unfold Cpp.yabil.bigint.BigInt.get_bit
  change wp (do
    let __t1 ← Arith.udiv n (BitVec.ofNat 64 W)
    let __t2 ← Arith.urem n (BitVec.ofNat 64 W)
    let __t3 ← CxxStd.vector.size 64 (Ptr.field (.loc tb tp) 0)
    if (BitVec.ule __t3 __t1) then
      return false
    let __t4 ← CxxStd.vector.index 64 (Ptr.field (.loc tb tp) 0) __t1
    let __t5 : BitVec W ← load __t4
    let __t6 ← Arith.ushr __t5 __t2 false
    return (Arith.toBool (__t6 &&& (1#W)))) Q E m
  simp only [wp_bind, wp_udiv, wp_urem, Ptr.field_loc]
  rw [wp_vector_size hv]
  have hdiv : (n / BitVec.ofNat 64 W).toNat = n.toNat / W := by rw [BitVec.toNat_udiv, hW]
  have hmod : (n % BitVec.ofNat 64 W).toNat = n.toNat % W := by rw [BitVec.toNat_umod, hW]
  have hlen : (BitVec.ofNat 64 (List.map Storable.toVal xs).length).toNat = xs.length := by
    simp only [List.length_map]; exact toNat_ofNat_lt hl
  rw [testBit_val] at hq
  by_cases hin : xs.length ≤ n.toNat / W
  · have hle : BitVec.ule (BitVec.ofNat 64 (List.map Storable.toVal xs).length) (n / BitVec.ofNat 64 W) = true := by
      rw [BitVec.ule_eq_decide, hlen, hdiv]; simpa using hin
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hin] at hq
    simp only [hle, ite_true, wp_pure]
    refine ⟨hW0, hW0, ?_⟩
    simpa using hq
  · have hle : BitVec.ule (BitVec.ofNat 64 (List.map Storable.toVal xs).length) (n / BitVec.ofNat 64 W) = false := by
      rw [BitVec.ule_eq_decide, hlen, hdiv]; simpa using hin
    simp only [hle, Bool.false_eq_true, ite_false]
    refine ⟨hW0, hW0, ?_⟩
    rw [wp_bind]
    refine wp_vector_index hv _ (by rw [hdiv]; simp; cxx_omega) _ _ (fun d hd => ?_)
    have hil : n.toNat / W < xs.length := by cxx_omega
    have hA := vectorAt_arrayAt hv hd
    rw [wp_bind, wp_load]
    refine ⟨Storable.toVal (xs[n.toNat / W]), ?_, xs[n.toNat / W], Storable.ofVal_toVal _, ?_⟩
    · rw [hdiv]; exact read_offset_arrayAt (hA (by cxx_omega)) _ hil
    · simp only [wp_bind, Arith.ushr, wp_shiftAmount, wp_pure]
      refine ⟨by simp, by rw [hmod]; exact Nat.mod_lt _ W_pos, ?_⟩
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hil, Option.getD_some] at hq
      rw [hmod, toBool_shr_and_one]; exact hq

/-- The number of set bits of all the limbs. -/
def bitCount {w : Nat} (xs : List (BitVec w)) : Nat := (xs.map fun x => (bit.popcount x).toNat).sum

theorem value_eq_zero_iff' {w : Nat} (xs : List (BitVec w)) : value xs = 0 ↔ ∀ x ∈ xs, x = 0 := by
  induction xs with
  | nil => simp [value]
  | cons x xs ih =>
    simp only [value, List.mem_cons, forall_eq_or_imp]
    have hp := Nat.two_pow_pos w
    constructor
    · intro h
      have h1 : x.toNat = 0 := by cxx_omega
      have h2 : value xs = 0 := by
        rcases Nat.eq_zero_or_pos (value xs) with h' | h'
        · exact h'
        · have := Nat.mul_pos hp h'; cxx_omega
      exact ⟨BitVec.eq_of_toNat_eq (by simpa using h1), ih.mp h2⟩
    · rintro ⟨rfl, h⟩
      simp [ih.mpr h]

theorem bitCount_eq_zero_iff {w : Nat} (hw : w < 2 ^ 32) (xs : List (BitVec w)) :
    bitCount xs = 0 ↔ value xs = 0 := by
  rw [value_eq_zero_iff']
  induction xs with
  | nil => simp [bitCount]
  | cons x xs ih =>
    simp only [bitCount, List.map_cons, List.sum_cons, List.mem_cons, forall_eq_or_imp] at ih ⊢
    rw [← ih, ← bit.popcount_eq_zero_iff x hw]
    cxx_omega

/-- The limbs hold a power of two exactly when one bit is set in all of them. -/
theorem bitCount_eq_one_iff {w : Nat} (hw : w < 2 ^ 32) (xs : List (BitVec w)) :
    bitCount xs = 1 ↔ ∃ k, value xs = 2 ^ k := by
  induction xs with
  | nil => simp [bitCount, value]; intro k; exact Nat.ne_of_lt (Nat.two_pow_pos k)
  | cons x xs ih =>
    have hx := x.isLt
    have hs : bitCount (x :: xs) = (bit.popcount x).toNat + bitCount xs := by simp [bitCount]
    rw [hs]
    simp only [value]
    constructor
    · intro h
      rcases Nat.eq_zero_or_pos (bit.popcount x).toNat with h0 | h0
      · have hx0 := (bit.popcount_eq_zero_iff x hw).mp h0
        obtain ⟨k, hk⟩ := ih.mp (by cxx_omega)
        exact ⟨w + k, by rw [hx0, hk, Nat.pow_add]; simp⟩
      · obtain ⟨j, _, hj⟩ := (bit.popcount_eq_one_iff x hw).mp (by cxx_omega)
        have hv := (bitCount_eq_zero_iff hw xs).mp (by cxx_omega)
        exact ⟨j, by rw [hj, hv]; simp⟩
    · rintro ⟨k, hk⟩
      by_cases hkw : k < w
      · -- The upper limbs are zero and `x` is `2^k`.
        have hlt : 2 ^ k < 2 ^ w := Nat.pow_lt_pow_right (by decide) hkw
        have hv : value xs = 0 := by
          rcases Nat.eq_zero_or_pos (value xs) with h' | h'
          · exact h'
          · have := Nat.le_mul_of_pos_right (2 ^ w) h'; cxx_omega
        have hxk : x.toNat = 2 ^ k := by rw [hv] at hk; simpa using hk
        have h1 := (bit.popcount_eq_one_iff x hw).mpr ⟨k, hkw, hxk⟩
        have h2 := (bitCount_eq_zero_iff hw xs).mpr hv
        cxx_omega
      · -- `x` is zero and the upper limbs hold `2^(k-w)`.
        have hk' : 2 ^ k = 2 ^ w * 2 ^ (k - w) := by rw [← Nat.pow_add]; congr 1; cxx_omega
        have hmod := congrArg (· % 2 ^ w) hk
        simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx, hk', Nat.mul_mod_right] at hmod
        have hx0 : x = 0 := BitVec.eq_of_toNat_eq (by simpa using hmod)
        have hv : value xs = 2 ^ (k - w) := by
          rw [hmod, Nat.zero_add, hk'] at hk
          exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos w) hk
        have h1 : (bit.popcount x).toNat = 0 := (bit.popcount_eq_zero_iff x hw).mpr hx0
        have h2 := ih.mpr ⟨_, hv⟩
        cxx_omega

theorem bitCount_take_succ {w : Nat} (xs : List (BitVec w)) (i : Nat) (hi : i < xs.length) :
    bitCount (xs.take (i + 1)) = bitCount (xs.take i) + (bit.popcount xs[i]).toNat := by
  unfold bitCount
  rw [List.take_succ_eq_append_getElem hi, List.map_append, List.sum_append]
  simp

theorem bitCount_take_le {w : Nat} (xs : List (BitVec w)) (i : Nat) : bitCount (xs.take i) ≤ bitCount xs := by
  have := congrArg (fun l => (l.map fun x => (bit.popcount x).toNat).sum) (List.take_append_drop i xs)
  simp only [List.map_append, List.sum_append] at this
  unfold bitCount
  cxx_omega

/-- **`x.is_power_of_2()`**: whether the magnitude is a power of two. -/
theorem is_power_of_2_correct (tb : Nat) (tp : List Nat) (xs : List (BitVec W)) (s : BitVec 8) (m : Mem)
    (h : bigIntAt m tb tp xs s) (hmwf : m.wf) (Q : Bool → Mem → Prop) (E : Exn → Mem → Prop)
    (hq : ∀ m' r, m'.wf → (∀ b, b < m.next → m'.val b = m.val b) → m.next ≤ m'.next → (r = true ↔ ∃ k, value xs = 2 ^ k) →
      Q r m') :
    wp (Cpp.yabil.bigint.BigInt.is_power_of_2 (.loc tb tp)) Q E m := by
  have hv := h.1
  have hW32 : W < 2 ^ 32 := by simp [W, CppType.yabil.bigint.bigint_base_t.width]
  have hW64 : W ≤ 64 := by simp [W, CppType.yabil.bigint.bigint_base_t.width]
  obtain ⟨pb, pp, hpe, hpb⟩ := vectorAt_blk_lt hv hmwf
  simp only [Ptr.loc.injEq] at hpe
  obtain ⟨rfl, -⟩ := hpe
  unfold Cpp.yabil.bigint.BigInt.is_power_of_2
  simp only [wp_bind, Ptr.field_loc]
  refine wp_vector_begin hv _ _ (fun d hd => ?_)
  cxx_vcgen
  refine wp_vector_end (vectorAt_allocate hv hmwf _) _ _ (fun d' hd' => ?_)
  rw [← vectorData_unique (vectorData_allocate hv hmwf hd _) hd']
  simp only [List.length_map, Mem.allocate_next]
  -- The two iterator cells: `begin` at `m.next`, `end` at `m.next + 1`.
  generalize hM2 : (m.allocate (Storable.toVal d)).allocate (Storable.toVal (d.offset (xs.length : Int))) = M2
  have hM2n : M2.next = m.next + 2 := by rw [← hM2]; simp
  have hM2v : ∀ b, b < m.next → M2.val b = m.val b := fun b hb => by
    rw [← hM2, Mem.val_allocate, Mem.val_allocate, ite_eq_right_iff.mpr (fun e => by simp at e; cxx_omega), ite_eq_right_iff.mpr (fun e => by cxx_omega)]
  have hM2wf : M2.wf := by rw [← hM2]; exact Mem.wf_allocate (Mem.wf_allocate hmwf _) _
  have hM2b : M2.read (.loc m.next []) = some (Storable.toVal d) := by
    rw [← hM2]; simp [Mem.read_loc, Mem.val_allocate]
  have hM2e : M2.read (.loc (m.next + 1) []) = some (Storable.toVal (d.offset (xs.length : Int))) := by
    rw [← hM2]; simp [Mem.read_loc, Mem.val_allocate]
  have hpc : ∀ x : BitVec W, (BitVec.signExtend 64 (bit.popcount x)).toNat = (bit.popcount x).toNat ∧
      (bit.popcount x).toNat ≤ W := by
    intro x
    have hle : (bit.popcount x).toNat ≤ W := by
      rw [bit.popcount_toNat x hW32]
      exact Nat.le_trans (List.length_filter_le _ _) (by simp)
    refine ⟨?_, hle⟩
    rw [BitVec.signExtend_eq_setWidth_of_msb_false (BitVec.msb_eq_false_iff_two_mul_lt.mpr (by cxx_omega)),
      BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (by cxx_omega)
  have hbeq : ∀ i, i ≤ xs.length → (d.offset (i : Int) == d.offset (xs.length : Int)) = decide (i = xs.length) := by
    intro i hi
    by_cases hn : xs.length = 0
    · have : i = 0 := by cxx_omega
      subst this; rw [hn]; simp
    · obtain ⟨b, pre, j, es, hde, -⟩ := vectorAt_arrayAt hv hd (by cxx_omega)
      rw [hde, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]; simp [Ptr.offset_elem]; cxx_omega
  have hfrA : ∀ mc : Mem, (∀ b, b < m.next → mc.val b = m.val b) → 0 < xs.length → arrayAt mc d xs := by
    intro mc hfr hn
    exact vectorAt_arrayAt (vectorAt_frame hv hmwf hfr) (vectorData_frame hd (fun b hb => by
      simp [Ptr.block] at hb; subst hb; exact hfr _ hpb)) hn
  apply wp_forever _ _ (fun (st : Cpp.yabil.bigint.BigInt.is_power_of_2.loop1.State) mc => ∃ i, i ≤ xs.length ∧ st.__ret = none ∧
      st.non_zero_bits.toNat = bitCount (xs.take i) ∧ st.non_zero_bits.toNat ≤ 1 ∧
      mc.read (.loc m.next []) = some (Storable.toVal (d.offset (i : Int))) ∧
      mc.read (.loc (m.next + 1) []) = some (Storable.toVal (d.offset (xs.length : Int))) ∧
      (∀ b, b < m.next → mc.val b = m.val b) ∧ mc.wf ∧ mc.next = m.next + 2)
    (fun _ mc => match mc.read (.loc m.next []) with
      | some (.ptr p) => (d.lastIndex + xs.length) - p.lastIndex
      | _ => 0)
  · exact ⟨0, by cxx_omega, rfl, by simp [bitCount], by simp, by simpa using hM2b, hM2e, hM2v, hM2wf, hM2n⟩
  rintro ⟨c, o⟩ mc ⟨i, hin, ho, hc, hc1, hrb, hre, hfr, hwf, hnx⟩
  simp only at ho hc hc1
  subst ho
  simp only [wp_bind, wp_load]
  refine ⟨_, hrb, _, Storable.ofVal_toVal _, _, hre, _, Storable.ofVal_toVal _, ?_⟩
  rw [wp_ptrEq_range (hfrA mc hfr) i xs.length hin (Nat.le_refl _)]
  have hs0 : (mc.val m.next).isSome = true := Mem.val_isSome_of_read hrb
  have hs1 : (mc.val (m.next + 1)).isSome = true := Mem.val_isSome_of_read hre
  have hs0' : ((mc.deallocate (m.next + 1)).val m.next).isSome = true := by
    rw [Mem.val_deallocate, ite_eq_right_iff.mpr (fun e => absurd e (by cxx_omega))]; exact hs0
  have hfr' : ∀ b, b < m.next → ((mc.deallocate (m.next + 1)).deallocate m.next).val b = m.val b := by
    intro b hb; rw [Mem.val_deallocate, Mem.val_deallocate, ite_eq_right_iff.mpr (fun e => absurd e (by cxx_omega)), ite_eq_right_iff.mpr (fun e => absurd e (by cxx_omega))]; exact hfr b hb
  have hwf' : ((mc.deallocate (m.next + 1)).deallocate m.next).wf :=
    Mem.wf_deallocate (Mem.wf_deallocate hwf (by cxx_omega)) (by simp; cxx_omega)
  by_cases hi : i = xs.length
  · subst hi
    simp only [decide_true, Bool.not_true, ite_true]
    cxx_vcgen
    have hiff : ((c == 1#64) = true ↔ ∃ k, value xs = 2 ^ k) := by
      rw [← bitCount_eq_one_iff hW32]
      rw [List.take_of_length_le (Nat.le_refl _)] at hc
      rw [← hc, beq_iff_eq, BitVec.toNat_eq]
      simp
    exact And.intro hs1 (And.intro hs0' (hq _ _ hwf' hfr' (by simp; cxx_omega) hiff))
  · have hil : i < xs.length := by cxx_omega
    have hA := hfrA mc hfr (by cxx_omega)
    simp only [hi, decide_false, Bool.not_false, Bool.true_eq_false, ite_false, wp_bind, wp_load, wp_checkObject]
    refine ⟨_, hrb, _, Storable.ofVal_toVal _, ⟨_, read_offset_arrayAt hA i hil⟩, _, read_offset_arrayAt hA i hil, _,
      Storable.ofVal_toVal _, ?_⟩
    obtain ⟨hse, hple⟩ := hpc xs[i]
    have hsum : (c + BitVec.signExtend 64 (bit.popcount xs[i])).toNat = c.toNat + (bit.popcount xs[i]).toNat := by
      rw [BitVec.toNat_add, hse]; exact Nat.mod_eq_of_lt (by cxx_omega)
    have hult : (1#64).ult (c + BitVec.signExtend 64 (bit.popcount xs[i])) =
        decide (1 < c.toNat + (bit.popcount xs[i]).toNat) := by
      rw [BitVec.ult, hsum]; simp
    rw [hult]
    have hbc := bitCount_take_succ xs i hil
    by_cases h1 : 1 < c.toNat + (bit.popcount xs[i]).toNat
    · simp only [h1, decide_true, ite_true]
      cxx_vcgen
      refine ⟨hs1, hs0', hq _ _ hwf' hfr' (by simp; cxx_omega) ⟨fun h => absurd h (by simp), fun hk => ?_⟩⟩
      have h1' := (bitCount_eq_one_iff hW32 xs).mpr hk
      have := bitCount_take_le xs (i + 1)
      cxx_omega
    · simp only [h1, decide_false, Bool.false_eq_true, ite_false, wp_bind, wp_load]
      refine ⟨_, hrb, _, Storable.ofVal_toVal _, ?_⟩
      rw [wp_ptrAdd_offset_arrayAt hA i 1 (by cxx_omega) (by cxx_omega)]
      simp only [wp_store, wp_pure]
      obtain ⟨m', hw⟩ := Mem.write_exists mc m.next [] (Storable.toVal (d.offset ((i : Int) + 1))) _ hrb
      obtain ⟨b, pre, j, es, hde, -⟩ := hA
      have hoff : ∀ k : Nat, d.offset (k : Int) = .loc b (pre ++ [j + k]) := by
        intro k; rw [hde, Ptr.offset_elem]; congr
      have hi1 : ((i : Int) + 1) = ((i + 1 : Nat) : Int) := by cxx_omega
      rw [hi1] at hw
      refine ⟨m', hw, ⟨i + 1, by cxx_omega, trivial, by rw [hsum, hbc, hc], by cxx_omega,
        Mem.read_write_same _ _ _ _ _ hw, ?_, fun b' hb' => ?_, Mem.wf_write hwf hw,
        by rw [Mem.write_next _ _ _ _ hw]; exact hnx⟩, ?_⟩
      · rw [Mem.read_write_other _ _ _ _ _ _ _ hw (Or.inl (by cxx_omega))]; exact hre
      · rw [Mem.val_write_other _ _ _ _ _ _ hw (by cxx_omega)]; exact hfr b' hb'
      · rw [Mem.read_write_same _ _ _ _ _ hw, hrb]
        show (d.lastIndex + xs.length - (d.offset ((i + 1 : Nat) : Int)).lastIndex) <
          (d.lastIndex + xs.length - (d.offset (i : Int)).lastIndex)
        rw [hoff, hoff, hde]
        simp [Ptr.lastIndex]
        cxx_omega

/-- Two 32-bit limbs put together, as `to<uint64_t>` does for 32-bit limbs. -/
theorem or_two (a b : BitVec 32) : (0#64 ||| BitVec.setWidth 64 a <<< 0 ||| BitVec.setWidth 64 b <<< 32) = b ++ a := by
  rw [BitVec.append_def, BitVec.shiftLeftZeroExtend_eq, BitVec.setWidth'_eq]
  simp only [BitVec.zero_or, BitVec.shiftLeft_zero]
  exact BitVec.or_comm _ _

theorem or_one (a : BitVec 32) : (0#64 ||| BitVec.setWidth 64 a <<< 0) = BitVec.setWidth 64 a := by
  simp only [BitVec.zero_or, BitVec.shiftLeft_zero]

theorem toNat_append_32 (a b : BitVec 32) : (b ++ a).toNat = a.toNat + 2 ^ 32 * b.toNat := by
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt a.isLt, Nat.shiftLeft_eq]
  cxx_omega

/-- **`x.to<T>()`** for a 64-bit unsigned `T` (`unsigned long` and `unsigned long long`, one of which is `uint64_t`):
the magnitude modulo `2^64` (one limb for 64-bit limbs, two for 32-bit limbs; the code differs per configuration,
so the proof tries both). -/
theorem to_uint64_correct {f : Ptr → CxxM (BitVec 64)} (tb : Nat) (tp : List Nat) (xs : List (BitVec W)) (s : BitVec 8) (m : Mem)
    (h : bigIntAt m tb tp xs s) (Q : BitVec 64 → Mem → Prop) (E : Exn → Mem → Prop)
    (hq : Q (BitVec.ofNat 64 (value xs)) m)
    (hf : ToU64 f := by first | with_reducible exact .inl rfl | with_reducible exact .inr rfl) :
    wp (f (.loc tb tp)) Q E m := by
  rcases hf with rfl | rfl
  all_goals
    cxx_unfold
    rw [wp_bind]
    refine is_zero_correct tb tp xs m h.1 _ _ ?_
    by_cases h0 : xs = []
    · subst h0; simpa [wp_pure, value] using hq
    · simp only [h0, decide_false, Bool.false_eq_true, ite_false]
      cxx_vcgen
      have hn : 0 < xs.length := List.length_pos_iff.mpr h0
      simp only [Ptr.field_loc]
      obtain ⟨x, rest, rfl⟩ := List.exists_cons_of_ne_nil h0
      first
      | -- 64-bit limbs: the low limb.
        refine wp_vector_index h.1 (0#64) (by simp) _ _ (fun d hd => ?_)
        refine ⟨_, by simpa using read_offset_arrayAt (vectorAt_arrayAt h.1 hd hn) 0 hn, x, Storable.ofVal_toVal _, ?_⟩
        have hx : BitVec.ofNat 64 (value (x :: rest)) = x := by
          apply BitVec.eq_of_toNat_eq
          simp only [value, BitVec.toNat_ofNat]
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt x.isLt]
        rw [hx] at hq; exact hq
      | -- 32-bit limbs: the two low limbs.
        have hl := vectorAt_length_lt h.1
        simp only [List.length_map, List.length_cons] at hl
        have hlen : (BitVec.ofNat 64 (rest.length + 1)).toNat = rest.length + 1 := toNat_ofNat_lt hl
        rw [wp_forever_step]
        simp only [wp_bind, List.length_map, List.length_cons]
        rw [wp_vector_size h.1]
        simp only [List.length_map, List.length_cons, BitVec.ult, hlen]
        simp only [show (0#64).toNat = 0 from rfl, show (2#64).toNat = 2 from rfl, Nat.zero_lt_succ, decide_true,
          Bool.and_true, Bool.true_eq_false, ite_false]
        rw [wp_bind]
        refine wp_vector_index h.1 (0#64) (by simp) _ _ (fun d hd => ?_)
        have hA := vectorAt_arrayAt h.1 hd hn
        rw [wp_bind, wp_load]
        refine ⟨_, by simpa using read_offset_arrayAt hA 0 hn, x, Storable.ofVal_toVal _, ?_⟩
        simp only [wp_bind, Cxx.wp_site, wp_shiftAmount, wp_pure]
        refine ⟨by decide, by decide, ?_⟩
        rw [wp_forever_step]
        simp only [wp_bind]
        rw [wp_vector_size h.1]
        simp only [List.length_map, List.length_cons, BitVec.ult, hlen]
        cases rest with
        | nil =>
          simp only [show (0#64 + 1#64).toNat = 1 from rfl, show (2#64).toNat = 2 from rfl, List.length_nil,
            Nat.lt_irrefl, decide_false, Bool.false_and, ite_true, wp_pure]
          rw [show BitVec.toNat (0#64 * 32#64) = 0 from rfl, or_one]
          have hv : BitVec.ofNat 64 (value [x]) = BitVec.setWidth 64 x := by
            apply BitVec.eq_of_toNat_eq; simp [value, BitVec.toNat_setWidth]
          rw [hv] at hq; exact hq
        | cons y r =>
          have h1 : 1 < (x :: y :: r).length := by simp
          simp only [show (0#64 + 1#64).toNat = 1 from rfl, show (2#64).toNat = 2 from rfl, List.length_cons,
            show 1 < r.length + 1 + 1 by cxx_omega, decide_true, show decide (1 < 2) = true from rfl, Bool.and_true,
            Bool.true_eq_false, ite_false]
          rw [wp_bind]
          refine wp_vector_index h.1 (0#64 + 1#64) (by simp) _ _ (fun d' hd' => ?_)
          rw [vectorData_unique hd' hd, wp_bind, wp_load]
          refine ⟨_, by simpa using read_offset_arrayAt hA 1 h1, y, Storable.ofVal_toVal _, ?_⟩
          simp only [wp_bind, Cxx.wp_site, wp_shiftAmount, wp_pure]
          refine ⟨by decide, by decide, ?_⟩
          rw [wp_forever_step]
          simp only [wp_bind]
          rw [wp_vector_size h.1]
          simp only [show (0#64 + 1#64 + 1#64).toNat = 2 from rfl, show (2#64).toNat = 2 from rfl,
            Nat.lt_irrefl, decide_false, Bool.and_false, ite_true, wp_pure]
          rw [show BitVec.toNat (0#64 * 32#64) = 0 from rfl, show BitVec.toNat ((0#64 + 1#64) * 32#64) = 32 from rfl,
            or_two]
          have hv : BitVec.ofNat 64 (value (x :: y :: r)) = y ++ x := by
            apply BitVec.eq_of_toNat_eq
            rw [toNat_append_32]
            simp only [value, BitVec.toNat_ofNat]
            have hx := x.isLt
            have hy := y.isLt
            simp only [W, CppType.yabil.bigint.bigint_base_t.width] at hx hy ⊢
            rw [show x.toNat + 2 ^ 32 * (y.toNat + 2 ^ 32 * value r) = (x.toNat + 2 ^ 32 * y.toNat) + 2 ^ 64 * value r by
              rw [Nat.mul_add, ← Nat.mul_assoc, ← Nat.pow_add]; cxx_omega]
            rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by cxx_omega)]
          rw [hv] at hq; exact hq

/-- **`x.to<unsigned int>()`**: the magnitude modulo `2^32` (the low limb, truncated with 64-bit limbs). -/
theorem to_uint32_correct (tb : Nat) (tp : List Nat) (xs : List (BitVec W)) (s : BitVec 8) (m : Mem)
    (h : bigIntAt m tb tp xs s) (Q : BitVec 32 → Mem → Prop) (E : Exn → Mem → Prop)
    (hq : Q (BitVec.ofNat 32 (value xs)) m) :
    wp (Cpp.yabil.bigint.BigInt.«to<unsigned int>» (.loc tb tp)) Q E m := by
  unfold Cpp.yabil.bigint.BigInt.«to<unsigned int>»
  rw [wp_bind]
  refine is_zero_correct tb tp xs m h.1 _ _ ?_
  by_cases h0 : xs = []
  · subst h0; simpa [wp_pure, value] using hq
  · simp only [h0, decide_false, Bool.false_eq_true, ite_false]
    cxx_vcgen
    have hn : 0 < xs.length := List.length_pos_iff.mpr h0
    simp only [Ptr.field_loc]
    obtain ⟨x, rest, rfl⟩ := List.exists_cons_of_ne_nil h0
    refine wp_vector_index h.1 (0#64) (by simp) _ _ (fun d hd => ?_)
    refine ⟨_, by simpa using read_offset_arrayAt (vectorAt_arrayAt h.1 hd hn) 0 hn, x, Storable.ofVal_toVal _, ?_⟩
    have hx := x.isLt
    have hv : BitVec.ofNat 32 (value (x :: rest)) = BitVec.ofNat 32 x.toNat := by
      apply BitVec.eq_of_toNat_eq
      simp only [value, BitVec.toNat_ofNat]
      obtain ⟨k, hk⟩ : 2 ^ 32 ∣ 2 ^ W * value rest :=
        Nat.dvd_trans (Nat.pow_dvd_pow 2 (by decide : 32 ≤ W)) (Nat.dvd_mul_right _ _)
      rw [hk, Nat.add_mul_mod_self_left]
    rw [hv] at hq
    first
    | simpa using hq
    | exact hq

/-- Negating the magnitude modulo `2^w` when the number is negative gives `toInt` modulo `2^w`. -/
theorem signed_result {w : Nat} (xs : List (BitVec W)) (s : BitVec 8) (hs : s = 0 ∨ s = 1) :
    (if decide (toInt xs s < 0) = true then -BitVec.ofNat w (value xs) else BitVec.ofNat w (value xs)) =
      BitVec.ofInt w (toInt xs s) := by
  rcases hs with rfl | rfl
  · have : ¬ ((value xs : Int) < 0) := by cxx_omega
    simp [toInt, this]
  · by_cases hv : value xs = 0
    · simp [toInt, hv]
    · simp [toInt, hv, BitVec.ofInt_neg]

/-- **`x.to<int>()`**: `x` modulo `2^32`, as a two's complement `int`. -/
theorem to_int32_correct (tb : Nat) (tp : List Nat) (xs : List (BitVec W)) (s : BitVec 8) (m : Mem)
    (h : bigIntAt m tb tp xs s) (hwf : WellFormed xs s) (Q : BitVec 32 → Mem → Prop) (E : Exn → Mem → Prop)
    (hq : Q (BitVec.ofInt 32 (toInt xs s)) m) :
    wp (Cpp.yabil.bigint.BigInt.«to<int>» (.loc tb tp)) Q E m := by
  unfold Cpp.yabil.bigint.BigInt.«to<int>»
  rw [wp_bind]
  refine to_uint32_correct tb tp xs s m h _ _ ?_
  rw [wp_bind]
  refine is_negative_correct tb tp xs s m h hwf _ _ ?_
  rw [wp_pure, signed_result xs s hwf.2.2]
  exact hq

/-- **`x.to<T>()`** for a 64-bit signed `T` (`long` and `long long`, one of which is `int64_t`): `x` modulo `2^64`,
as a two's complement `int64_t`. -/
theorem to_int64_correct {f : Ptr → CxxM (BitVec 64)} (tb : Nat) (tp : List Nat) (xs : List (BitVec W)) (s : BitVec 8) (m : Mem)
    (h : bigIntAt m tb tp xs s) (hwf : WellFormed xs s) (Q : BitVec 64 → Mem → Prop) (E : Exn → Mem → Prop)
    (hq : Q (BitVec.ofInt 64 (toInt xs s)) m)
    (hf : ToI64 f := by first | with_reducible exact .inl rfl | with_reducible exact .inr rfl) :
    wp (f (.loc tb tp)) Q E m := by
  rcases hf with rfl | rfl
  all_goals
    cxx_unfold
    rw [wp_bind]
    refine to_uint64_correct tb tp xs s m h _ _ ?_
    rw [wp_bind]
    refine is_negative_correct tb tp xs s m h hwf _ _ ?_
    rw [wp_pure, signed_result xs s hwf.2.2]
    exact hq

/-- **`x.is_zero()`** of a canonical `BigInt` is whether it stands for 0. -/
theorem is_zero_iff_correct (tb : Nat) (tp : List Nat) (xs : List (BitVec W)) (s : BitVec 8) (m : Mem)
    (h : bigIntAt m tb tp xs s) (hwf : WellFormed xs s) (Q : Bool → Mem → Prop) (E : Exn → Mem → Prop)
    (hq : Q (decide (toInt xs s = 0)) m) :
    wp (Cpp.yabil.bigint.BigInt.is_zero (.loc tb tp)) Q E m := by
  refine is_zero_correct tb tp xs m h.1 _ _ ?_
  have : (xs = []) ↔ toInt xs s = 0 := by
    rw [eq_nil_iff_val_eq_zero xs hwf.1]
    rcases hwf.2.2 with rfl | rfl <;> simp [toInt] <;> cxx_omega
  simpa only [decide_eq_decide.mpr this] using hq

/-- **`explicit operator bool()`**: whether the canonical `BigInt` is non-zero. -/
theorem to_bool_correct (tb : Nat) (tp : List Nat) (xs : List (BitVec W)) (s : BitVec 8) (m : Mem)
    (h : bigIntAt m tb tp xs s) (hwf : WellFormed xs s) (Q : Bool → Mem → Prop) (E : Exn → Mem → Prop)
    (hq : Q (decide (toInt xs s ≠ 0)) m) :
    wp (Cpp.yabil.bigint.BigInt.«operator bool» (.loc tb tp)) Q E m := by
  unfold Cpp.yabil.bigint.BigInt.«operator bool»
  rw [wp_bind]
  refine is_zero_iff_correct tb tp xs s m h hwf _ _ ?_
  rw [wp_pure]
  simpa using hq

end ConversionProofs
