/-
Proofs about `BigInt::set_sign` and `BigInt::is_even` (libs/bigint/src/BigInt.cpp), for 64- and 32-bit limbs.
-/
import Gen.Bigint
import CxxTactic
import BigIntMembers

open Cxx CxxStd

namespace SignParityProofs

open BigIntBasics BigIntMembers Limbs

/-- **`x.set_sign(new_sign)`**: the sign becomes `new_sign`, or `Plus` for zero; the limbs and their storage stay. -/
theorem set_sign_correct (tb : Nat) (tp : List Nat) (xs : List (BitVec W)) (s : BitVec 8) (m : Mem)
    (h : bigIntAt m tb tp xs s) (hwf : WellFormed xs s) (hmwf : m.wf) (ns : BitVec 8) (hns : ns = 0 ∨ ns = 1)
    (Q : Unit → Mem → Prop) (E : Exn → Mem → Prop)
    (hq : ∀ m', bigIntAt m' tb tp xs (if xs = [] then 0 else ns) → WellFormed xs (if xs = [] then 0 else ns) →
      toInt xs (if xs = [] then 0 else ns) = (if ns = 1 then -(value xs : Int) else value xs) → m'.wf →
      m'.next = m.next → (∀ b, b ≠ tb → m'.val b = m.val b) →
      (∀ d, vectorData m (.loc tb (tp ++ [0])) d → vectorData m' (.loc tb (tp ++ [0])) d) →
      (∀ q, PathDisjoint tp q → m'.read (.loc tb q) = m.read (.loc tb q)) → Q () m') :
    wp (Cpp.yabil.bigint.BigInt.set_sign (.loc tb tp) ns) Q E m := by
  unfold Cpp.yabil.bigint.BigInt.set_sign
  rw [wp_bind, wp_checkObject]
  refine ⟨bigIntAt_obj h, ?_⟩
  rw [wp_bind]
  refine is_zero_correct tb tp xs m h.1 _ _ ?_
  simp only [Ptr.field_loc, wp_bind, wp_store, wp_pure]
  obtain ⟨m', hw⟩ := Mem.write_exists m tb (tp ++ [1])
    (Storable.toVal ((if decide (xs = []) = true then 0#8 else ns) : BitVec 8)) _ h.2
  refine ⟨m', hw, ?_⟩
  have hs : (if decide (xs = []) = true then 0#8 else ns) = (if xs = [] then 0 else ns) := by
    by_cases h0 : xs = [] <;> simp [h0]
  rw [hs] at hw
  refine hq m' ⟨vectorAt_write_disjoint h.1 hw (PathDisjoint.append_singleton (by decide)),
    Mem.read_write_same _ _ _ _ _ hw⟩ ⟨hwf.1, fun h0 => by simp [h0], ?_⟩ ?_ (Mem.wf_write hmwf hw)
    (Mem.write_next _ _ _ _ hw) (fun b hb => Mem.val_write_other _ _ _ _ _ _ hw (Ne.symm hb))
    (fun d hd => vectorData_write_disjoint hd hw (PathDisjoint.append_singleton (by decide)))
    (fun q hq => Mem.read_write_other _ _ _ _ _ _ _ hw (Or.inr (hq.append_left 1)))
  · by_cases h0 : xs = []
    · simp [h0]
    · simpa [h0] using hns
  · by_cases h0 : xs = []
    · subst h0; rcases hns with rfl | rfl <;> simp [toInt, value]
    · simp only [h0, ite_false, toInt]

/-- The low limb decides the parity: `value xs % 2` is that of `xs[0]`. -/
theorem value_mod_two (x : BitVec W) (xs : List (BitVec W)) : value (x :: xs) % 2 = x.toNat % 2 := by
  simp only [value]
  have : 2 ^ W = 2 * 2 ^ (W - 1) := by
    rw [← Nat.pow_succ']; congr 1
  rw [this, Nat.mul_assoc, Nat.add_mul_mod_self_left]

/-- `x & 1 == 0`: whether `x` is even. -/
theorem and_one_eq_zero (x : BitVec W) : (x &&& BitVec.ofNat W 1 == BitVec.ofNat W 0) = decide (x.toNat % 2 = 0) := by
  have e1 : (x &&& BitVec.ofNat W 1).toNat = x.toNat % 2 := by
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (two_le_pow W_pos), Nat.and_one_is_mod]
  by_cases h : x.toNat % 2 = 0
  · have : x &&& BitVec.ofNat W 1 = BitVec.ofNat W 0 := BitVec.eq_of_toNat_eq (by rw [e1, h]; simp)
    simp [this, h]
  · have : x &&& BitVec.ofNat W 1 ≠ BitVec.ofNat W 0 := fun e => by
      rw [e] at e1; simp at e1; cxx_omega
    simp [this, h]

/-- **`x.is_even()`**: whether the value is even. -/
theorem is_even_correct (tb : Nat) (tp : List Nat) (xs : List (BitVec W)) (s : BitVec 8) (m : Mem)
    (h : bigIntAt m tb tp xs s) (Q : Bool → Mem → Prop) (E : Exn → Mem → Prop)
    (hq : Q (decide (toInt xs s % 2 = 0)) m) :
    wp (Cpp.yabil.bigint.BigInt.is_even (.loc tb tp)) Q E m := by
  unfold Cpp.yabil.bigint.BigInt.is_even
  rw [wp_bind]
  refine is_zero_correct tb tp xs m h.1 _ _ ?_
  by_cases h0 : xs = []
  · subst h0
    simp only [decide_true, Bool.not_true, Bool.false_eq_true, ite_false, wp_pure]
    simpa [toInt, value] using hq
  · simp only [h0, decide_false, Bool.not_false, ite_true, wp_bind, Ptr.field_loc]
    have hn : 0 < xs.length := List.length_pos_iff.mpr h0
    refine wp_vector_front h.1 (by simpa using hn) _ _ (fun d hd => ?_)
    rw [wp_load]
    have hA := vectorAt_arrayAt h.1 hd hn
    refine ⟨_, by simpa using read_offset_arrayAt hA 0 hn, _, Storable.ofVal_toVal _, ?_⟩
    simp only [wp_pure]
    rw [and_one_eq_zero]
    obtain ⟨x, rest, rfl⟩ := List.exists_cons_of_ne_nil h0
    have hp := value_mod_two x rest
    have : (toInt (x :: rest) s % 2 = 0) ↔ ((x :: rest)[0].toNat % 2 = 0) := by
      simp only [List.getElem_cons_zero]
      unfold toInt
      split <;> cxx_omega
    simpa [this] using hq

end SignParityProofs
