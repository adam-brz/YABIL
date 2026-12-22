/-
Proofs about the increment and decrement of BigInt (libs/bigint/src/BigIntArithmeticOperators.cpp:218-283,
`operator++()`, `operator--()`, `operator++(int)`, `operator--(int)`; libs/bigint/src/arithmetic/Add.cpp:21,
`increment_unsigned`), for 64- and 32-bit limbs. `increment_unsigned` carries through the limbs in place and pushes a
limb 1 when every limb was `2^W - 1`; the operators grow or shrink the magnitude by the sign (`decrement_unsigned` then
`normalize()` to shrink), and the postfix ones first copy `this` into the return slot.
-/
import Gen.Bigint
import CxxTactic
import DivHelpersProofs

open Cxx CxxStd
namespace IncDecProofs
open BigIntBasics CtorProofs DivHelpersProofs Limbs OperatorPlusProofs

/-- `x + 1 = 0` exactly when `x = 2^w - 1`. -/
theorem add_one_eq_zero_iff {w : Nat} (hw : 0 < w) (x : BitVec w) : x + 1#w = 0#w ↔ x = BitVec.allOnes w := by
  rw [← BitVec.toNat_inj, ← BitVec.toNat_inj, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    BitVec.toNat_allOnes, Nat.zero_mod, Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by cxx_omega))]
  have := x.isLt
  have h2 : 0 < 2 ^ w := Nat.two_pow_pos w
  constructor
  · intro h
    rcases Nat.lt_or_ge (x.toNat + 1) (2 ^ w) with hl | hl
    · rw [Nat.mod_eq_of_lt hl] at h; cxx_omega
    · cxx_omega
  · intro h
    rw [h, show 2 ^ w - 1 + 1 = 2 ^ w by cxx_omega, Nat.mod_self]

/-- One carry step: `i` limbs `2^w - 1` become 0 and the next limb, not `2^w - 1`, gains 1. -/
theorem value_increment_step {w : Nat} (i : Nat) (x : BitVec w) (rest : List (BitVec w)) (hx : x ≠ BitVec.allOnes w) :
    value (List.replicate i (0#w) ++ (x + 1#w) :: rest) = value (List.replicate i (BitVec.allOnes w) ++ x :: rest) + 1 := by
  have hxl := x.isLt
  have hx1 : (x + 1#w).toNat = x.toNat + 1 := by
    have hne : x.toNat ≠ 2 ^ w - 1 := fun e => hx (BitVec.eq_of_toNat_eq (by rw [e, BitVec.toNat_allOnes]))
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    rcases Nat.eq_zero_or_pos w with h0 | h0
    · subst h0; simp at hxl; cxx_omega
    · rw [Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by cxx_omega)), Nat.mod_eq_of_lt (by cxx_omega)]
  rw [value_append, value_append, value_replicate_allOnes,
    value_eq_zero_of_all_zero (List.replicate i (0#w)) (fun y hy => (List.mem_replicate.mp hy).2)]
  simp only [value, hx1, List.length_replicate]
  have h2 : 1 ≤ 2 ^ (w * i) := Nat.one_le_two_pow
  rw [show x.toNat + 1 + 2 ^ w * value rest = (x.toNat + 2 ^ w * value rest) + 1 by cxx_omega, Nat.mul_succ]
  cxx_omega

/-- The carry step keeps the array normalized. -/
theorem normalized_increment_step {w : Nat} (hw : 0 < w) (i : Nat) (x : BitVec w) (rest : List (BitVec w))
    (hx : x ≠ BitVec.allOnes w) (hn : (List.replicate i (BitVec.allOnes w) ++ x :: rest).getLast? ≠ some 0) :
    (List.replicate i (0#w) ++ (x + 1#w) :: rest).getLast? ≠ some 0 := by
  rw [List.getLast?_append, List.getLast?_cons, Option.some_or] at hn ⊢
  cases rest with
  | nil =>
    simp only [List.getLast?_nil, Option.getD_none, ne_eq, Option.some.injEq]
    exact fun h => hx ((add_one_eq_zero_iff hw x).mp h)
  | cons y ys => simpa only [List.getLast?_cons, Option.getD_some] using hn

/-- What `increment_unsigned(n)` leaves of the vector `n` that held `ns`: it holds `ns'`, normalized, worth one more,
with at most one more limb. Only the vector object and its old storage change below `m.next`, the other fields of the
object holding the vector keep their values, and new storage, if any, is a new block. -/
abbrev IncPost (m : Mem) (n : Ptr) (ns : List (BitVec W)) (m' : Mem) : Prop :=
  ∃ ns' : List (BitVec W), vectorAt 64 m' n (ns'.map Storable.toVal) ∧ value ns' = value ns + 1 ∧ Normalized ns' ∧
    ns'.length ≤ ns.length + 1 ∧ m'.wf ∧ m.next ≤ m'.next ∧
    (∀ b, b < m.next → n.block ≠ some b → (∀ d, vectorData m n d → d.block ≠ some b) → m'.val b = m.val b) ∧
    (∀ d b, vectorData m' n d → d.block = some b → b < m.next → vectorData m n d) ∧
    (∀ pb pp, n = .loc pb pp → ∀ q, PathDisjoint pp q → m'.read (.loc pb q) = m.read (.loc pb q))

/-- **`arithmetic::increment_unsigned(n)`** (`Add.cpp:21`) on a normalized vector: the carry loop over the limbs, then
`push_back(1)` when it carried out of the last limb, leaves `n + 1`, still normalized (`IncPost`); it returns `n`. -/
theorem increment_unsigned_correct (n : Ptr) (ns : List (BitVec W)) (m : Mem) (hwf : m.wf)
    (hv : vectorAt 64 m n (ns.map Storable.toVal)) (hn : Normalized ns) (hl : ns.length < 2 ^ 60) :
    wpOk (Cpp.yabil.bigint.arithmetic.increment_unsigned n) (fun r m' => r = n ∧ IncPost m n ns m') m := by
  obtain ⟨nb, np, rfl, hnb⟩ := vectorAt_blk_lt hv hwf
  obtain ⟨d, hd⟩ := vectorAt_data hv
  have hdbl : ∀ b, d.block = some b → b < m.next := vectorData_blk_lt hv hd hwf
  have hdn : d.block ≠ some nb := vectorData_block_ne_self hv hd
  cxx_vcgen [Cpp.yabil.bigint.arithmetic.increment_unsigned]
  have hv1 := vectorAt_allocate hv hwf (Storable.toVal (1#W))
  have hwf1 := Mem.wf_allocate hwf (Storable.toVal (1#W))
  have hd1 := vectorData_allocate hv hwf hd (Storable.toVal (1#W))
  refine wp_vector_begin hv1 _ _ (fun d1 hd1' => ?_)
  rw [vectorData_unique hd1' hd1]
  have hv2 := vectorAt_allocate hv1 hwf1 (Storable.toVal d)
  refine wp_vector_end hv2 _ _ (fun d2 hd2 => ?_)
  rw [← vectorData_unique (vectorData_allocate hv1 hwf1 hd1 _) hd2]
  simp only [List.length_map, Mem.allocate_next]
  have hA : ∀ (v : Val) (M : Mem) b, b < M.next → (M.allocate v).val b = M.val b := by
    intro v M b hb; simp [Mem.val_allocate, show b ≠ M.next by cxx_omega]
  have hrd : ∀ (v : Val) (M : Mem), (M.allocate v).read (.loc M.next []) = some v := by
    intro v M; simp [Mem.read_loc, Mem.val_allocate]
  generalize hM3 : ((m.allocate (Storable.toVal (1#W))).allocate (Storable.toVal d)).allocate
    (Storable.toVal (d.offset (ns.length : Int))) = M3
  have hM3wf : M3.wf := by rw [← hM3]; exact Mem.wf_allocate (Mem.wf_allocate hwf1 _) _
  have hM3n : M3.next = m.next + 1 + 1 + 1 := by rw [← hM3]; simp
  have hM3v : ∀ b, b < m.next → M3.val b = m.val b := fun b hb => by
    rw [← hM3, hA _ _ _ (by simp; cxx_omega), hA _ _ _ (by simp; cxx_omega), hA _ _ _ hb]
  have hM3c : M3.read (.loc m.next []) = some (Storable.toVal (1#W)) := by
    rw [← hM3, Mem.read_of_val_eq (hA _ _ _ (by simp; cxx_omega)), Mem.read_of_val_eq (hA _ _ _ (by simp)), hrd]
  have hM3b : M3.read (.loc (m.next + 1) []) = some (.ptr (d.offset ((0 : Nat) : Int))) := by
    rw [← hM3, Mem.read_of_val_eq (hA _ _ _ (by simp))]
    have := hrd (Storable.toVal d) (m.allocate (Storable.toVal (1#W)))
    simp only [Mem.allocate_next] at this; rw [this]; simp
  have hM3e : M3.read (.loc (m.next + 1 + 1) []) = some (.ptr (d.offset (ns.length : Int))) := by
    rw [← hM3]
    have := hrd (Storable.toVal (d.offset (ns.length : Int)))
      ((m.allocate (Storable.toVal (1#W))).allocate (Storable.toVal d))
    simp only [Mem.allocate_next] at this; rw [this]; rfl
  have hA3 : 0 < ns.length → arrayAt M3 d (List.replicate 0 (0#W) ++ ns.drop 0) := fun hpos => by
    simpa using arrayAt_congr (vectorAt_arrayAt hv hd hpos) (fun b hb => hM3v b (hdbl b hb))
  refine wp_forever _ _ (fun _ M => ∃ i, i ≤ ns.length ∧ ns.take i = List.replicate i (BitVec.allOnes W) ∧
      M.read (.loc (m.next + 1) []) = some (.ptr (d.offset (i : Int))) ∧
      M.read (.loc (m.next + 1 + 1) []) = some (.ptr (d.offset (ns.length : Int))) ∧
      (0 < ns.length → arrayAt M d (List.replicate i (0#W) ++ ns.drop i)) ∧ M.wf ∧ M.next = m.next + 1 + 1 + 1 ∧
      (∀ b, d.block ≠ some b → b ≠ m.next + 1 → M.val b = M3.val b) ∧
      (∀ b es, d.block = some b → M3.val b = some (.array es) →
        ∃ es', M.val b = some (.array es') ∧ es'.length = es.length))
    (fun _ M => match M.read (.loc (m.next + 1) []) with
      | some (.ptr p) => d.lastIndex + ns.length - p.lastIndex
      | _ => 0) _ _ M3
    ⟨0, by cxx_omega, by simp, hM3b, hM3e, hA3, hM3wf, hM3n, fun _ _ _ => rfl, fun _ es _ h => ⟨es, h, rfl⟩⟩
    (fun _ M hI => ?_)
  obtain ⟨i, hil, hto, hbc, hec, hAr, hwfM, hnM, hfrM, hlenM⟩ := hI
  cxx_vcgen
  have hlenL : (List.replicate i (0#W) ++ ns.drop i).length = ns.length := by simp; cxx_omega
  have hcar : ∀ b, d.block = some b → b ≠ m.next := fun b hb => by have := hdbl b hb; cxx_omega
  have hMnb : M.val nb = m.val nb := by rw [hfrM nb hdn (by cxx_omega), hM3v nb hnb]
  have hMc : M.read (.loc m.next []) = some (Storable.toVal (1#W)) := by
    rw [Mem.read_of_val_eq (hfrM m.next (fun e => hcar _ e rfl) (by cxx_omega))]; exact hM3c
  refine ⟨_, hbc, _, rfl, _, hec, _, rfl, ?_⟩
  rw [wp_ptrEq_range (fun hp => hAr (hlenL ▸ hp)) i ns.length (by rw [hlenL]; exact hil)
    (by rw [hlenL]; exact Nat.le_refl _)]
  refine ⟨fun hc => ?_, fun hc => ?_⟩
  · -- `begin == end`: every limb was `2^W - 1` and is now 0; the carry is pushed.
    have hi : i = ns.length := by simpa using hc
    subst hi
    rw [List.take_length] at hto
    have hF : ∀ b, b ≠ m.next + 1 + 1 → b ≠ m.next + 1 →
        ((M.deallocate (m.next + 1 + 1)).deallocate (m.next + 1)).val b = M.val b := fun b h1 h2 => by
      simp [Mem.val_deallocate, h1, h2]
    generalize hFd : (M.deallocate (m.next + 1 + 1)).deallocate (m.next + 1) = F at hF
    have hFnb : F.val nb = m.val nb := by rw [hF nb (by cxx_omega) (by cxx_omega), hMnb]
    have hFc : F.read (.loc m.next []) = some (Storable.toVal (1#W)) := by
      rw [Mem.read_of_val_eq (hF _ (by cxx_omega) (by cxx_omega))]; exact hMc
    have hFm : ∀ b, b < m.next → d.block ≠ some b → F.val b = m.val b := fun b hb h1 => by
      rw [hF b (by cxx_omega) (by cxx_omega), hfrM b h1 (by cxx_omega), hM3v b hb]
    have hFwf : F.wf := by
      rw [← hFd]; exact Mem.wf_deallocate (Mem.wf_deallocate hwfM (by cxx_omega)) (by simp; cxx_omega)
    have hFn : F.next = m.next + 1 + 1 + 1 := by rw [← hFd]; simp; exact hnM
    have hvF : vectorAt 64 F (.loc nb np) ((List.replicate ns.length (0#W)).map Storable.toVal) := by
      refine vectorAt_of_storage hv (fun b hb => by simp [Ptr.block] at hb; subst hb; exact hFnb) (by simp)
        (fun d' hd' => ?_)
      rw [vectorData_unique hd' hd]
      refine ⟨fun hpos => ?_, fun b es hb hes => ?_⟩
      · have := arrayAt_congr (hAr (by simpa using hpos)) (fun b hb => hF b
          (by have := hdbl b hb; cxx_omega) (by have := hdbl b hb; cxx_omega))
        simpa using this
      · obtain ⟨es', h1, h2⟩ := hlenM b es hb (by rw [hM3v b (hdbl b hb)]; exact hes)
        exact ⟨es', by rw [hF b (by have := hdbl b hb; cxx_omega) (by have := hdbl b hb; cxx_omega)]; exact h1, h2⟩
    have hFdata : ∀ d', vectorData F (.loc nb np) d' → vectorData m (.loc nb np) d' := fun d' hd' =>
      vectorData_frame hd' (fun b hb => by simp [Ptr.block] at hb; subst hb; exact hFnb.symm)
    refine ⟨Mem.val_isSome_of_read hec, by simp only [Mem.val_deallocate]; simpa using Mem.val_isSome_of_read hbc, _,
      hFc, _, Storable.ofVal_toVal _, fun _ => ⟨_, hFc, _, Storable.ofVal_toVal _, ?_⟩, fun h => ?_⟩
    rotate_left
    · exact (h (by decide)).elim
    have hgrow := CxxTarget.stdImpl.grow_le ns.length ns.length (ns.length + 1)
    refine wp_vector_push_back _ _ hvF hFwf (by simp; cxx_omega) _ _ _
      (fun m' hv' hkm' hold' hpath' => ?_)
    have hwf' := hkm'.wf
    have hn' := hkm'.next_le
    have hf' := hkm'.val₂
    have hm'c : m'.val m.next = F.val m.next := hf' _ (by cxx_omega) (by simp [Ptr.block]; cxx_omega)
      (fun d' hd' e => hcar _ (by rw [← vectorData_unique (hFdata d' hd') hd]; exact e) rfl)
    obtain ⟨d', hd'⟩ := vectorAt_data hv'
    have hd'c : ∀ b, d'.block = some b → b ≠ m.next := fun b hb e => by
      subst e
      have := hold' d' m.next hd' hb (by cxx_omega)
      exact hcar _ (by rw [← vectorData_unique (hFdata d' this) hd]; exact hb) rfl
    have hD : ∀ b, b ≠ m.next → (m'.deallocate m.next).val b = m'.val b := fun b hb => by
      simp [Mem.val_deallocate, hb]
    refine ⟨by rw [hm'c]; exact Mem.val_isSome_of_read hFc, List.replicate ns.length (0#W) ++ [1#W], ?_, ?_, ?_,
      by simp, Mem.wf_deallocate hwf' (by cxx_omega), by simp; cxx_omega, fun b hb hbn hbd => ?_,
      fun d'' b hd'' hb hbl => ?_, fun pb pp he q hq => ?_⟩
    · have hnbD : ∀ b, (Ptr.loc nb np).block = some b → (m'.deallocate m.next).val b = m'.val b := fun b hb => by
        simp only [Ptr.block, Option.some.injEq] at hb; subst hb; exact hD _ (by cxx_omega)
      have := vectorAt_congr hv' hd' hnbD (fun b hb => hD b (hd'c b hb))
      simpa using this
    · rw [value_append, value_eq_zero_of_all_zero (List.replicate ns.length (0#W))
        (fun y hy => (List.mem_replicate.mp hy).2), value_singleton]
      have h1 := value_replicate_allOnes (w := W) ns.length
      rw [← hto] at h1
      have h2 : 1 ≤ 2 ^ (W * ns.length) := Nat.one_le_two_pow
      simp only [List.length_replicate, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by decide))]
      cxx_omega
    · simp only [Normalized, List.getLast?_append, List.getLast?_singleton, Option.some_or]
      decide
    · rw [hD b (by cxx_omega), hf' b (by cxx_omega) hbn (fun d₀ hd₀ => hbd d₀ (hFdata d₀ hd₀)),
        hFm b hb (fun e => hbd d hd e)]
    · have h1 : vectorData m' (.loc nb np) d'' := vectorData_frame hd'' (fun b' hb' => by
        simp [Ptr.block] at hb'; subst hb'; exact (hD _ (by cxx_omega)).symm)
      exact hFdata d'' (hold' d'' b h1 hb (by cxx_omega))
    · simp only [Ptr.loc.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      rw [Mem.read_of_val_eq (hD _ (by cxx_omega)), hpath' _ _ rfl q hq, Mem.read_of_val_eq hFnb]
  · have hi : i < ns.length := by simp at hc; cxx_omega
    have hpos : 0 < ns.length := by cxx_omega
    have hAr' := hAr hpos
    have hdi : ns.drop i = ns[i] :: ns.drop (i + 1) := List.drop_eq_getElem_cons hi
    have hil' : i < (List.replicate i (0#W) ++ ns.drop i).length := by rw [hlenL]; exact hi
    have hr : M.read (d.offset (i : Int)) = some (Storable.toVal ns[i]) := by
      have := read_offset_arrayAt hAr' i hil'
      rw [this]; congr 2; simp [List.getElem_append_right]
    obtain ⟨M4, hw4⟩ := arrayAt_write_exists hAr' i hil' (Storable.toVal (ns[i] + 1#W))
    have hA4 := arrayAt_write hAr' i hil' (ns[i] + 1#W) hw4
    rw [hdi, set_replicate_append] at hA4
    have hr4 : M4.read (d.offset (i : Int)) = some (Storable.toVal (ns[i] + 1#W)) := by
      have := read_offset_arrayAt hA4 i (by simp)
      rw [this]; congr 2; simp
    obtain ⟨db, hdb⟩ : ∃ db, d.block = some db := by
      obtain ⟨b, pre, j, es, hde, _⟩ := hAr'; exact ⟨b, by rw [hde]; rfl⟩
    have hdbl' : db < m.next := hdbl db hdb
    obtain ⟨b3, q3, hbq3, hb3⟩ := arrayAt_loc hAr' (i : Int)
    rw [hdb] at hb3; cases hb3
    have hq3 : q3 ≠ [] := by
      obtain ⟨b, pre, j, es, hde, _⟩ := hAr'
      rw [hde, Ptr.offset_elem] at hbq3; cases hbq3; simp
    have hw4l : M.write (.loc db q3) (Storable.toVal (ns[i] + 1#W)) = some M4 := by rw [← hbq3]; exact hw4
    have hM4 : ∀ b, b ≠ db → M4.val b = M.val b := fun b hb => Mem.val_write_other _ _ _ _ _ _ hw4l (Ne.symm hb)
    have hwf4 : M4.wf := Mem.wf_write hwfM hw4
    have hn4 : M4.next = M.next := Mem.write_next _ _ _ _ hw4
    have hlen4 : ∀ b es, d.block = some b → M3.val b = some (.array es) →
        ∃ es', M4.val b = some (.array es') ∧ es'.length = es.length := fun b es hb h => by
      rw [hdb] at hb; cases hb
      obtain ⟨es1, h1, hl1⟩ := hlenM db es hdb h
      obtain ⟨es2, h2, hl2⟩ := Mem.write_array_length _ _ _ _ _ hq3 hw4l es1 h1
      exact ⟨es2, h2, hl2.trans hl1⟩
    have hns : ns = List.replicate i (BitVec.allOnes W) ++ ns[i] :: ns.drop (i + 1) := by
      rw [← hdi, ← hto, List.take_append_drop]
    refine ⟨_, hbc, _, rfl, ⟨_, hr⟩, _, hr, _, Storable.ofVal_toVal _, M4, hw4, _, hr4, _, Storable.ofVal_toVal _,
      fun hc2 => ?_, fun hc2 => ?_⟩
    · -- The limb did not wrap: clear the carry and stop.
      have hx : ns[i] ≠ BitVec.allOnes W := fun h1 => by
        rw [bne_iff_ne] at hc2
        exact hc2 ((add_one_eq_zero_iff W_pos _).mpr h1)
      have hc4 : M4.read (.loc m.next []) = some (Storable.toVal (1#W)) := by
        rw [Mem.read_of_val_eq (hM4 _ (by cxx_omega))]; exact hMc
      obtain ⟨M5, hw5⟩ := Mem.write_exists M4 m.next [] (Storable.toVal (0#W)) _ hc4
      have hM5 : ∀ b, b ≠ m.next → M5.val b = M4.val b := fun b hb =>
        Mem.val_write_other _ _ _ _ _ _ hw5 (Ne.symm hb)
      have hwf5 : M5.wf := Mem.wf_write hwf4 hw5
      have hn5 : M5.next = M.next := by rw [Mem.write_next _ _ _ _ hw5, hn4]
      have hG : ∀ b, b ≠ m.next + 1 + 1 → b ≠ m.next + 1 →
          ((M5.deallocate (m.next + 1 + 1)).deallocate (m.next + 1)).val b = M5.val b := fun b h1 h2 => by
        simp [Mem.val_deallocate, h1, h2]
      have hc5 : ((M5.deallocate (m.next + 1 + 1)).deallocate (m.next + 1)).read (.loc m.next []) =
          some (Storable.toVal (0#W)) := by
        rw [Mem.read_of_val_eq (hG _ (by cxx_omega) (by cxx_omega)), Mem.read_write_same _ _ _ _ _ hw5]
      have hGwf : ((M5.deallocate (m.next + 1 + 1)).deallocate (m.next + 1)).wf :=
        Mem.wf_deallocate (Mem.wf_deallocate hwf5 (by cxx_omega)) (by simp; cxx_omega)
      have hGn : ((M5.deallocate (m.next + 1 + 1)).deallocate (m.next + 1)).next = m.next + 1 + 1 + 1 := by
        simp; cxx_omega
      have hc5' : M5.read (.loc m.next []) = some (Storable.toVal (0#W)) := Mem.read_write_same _ _ _ _ _ hw5
      refine ⟨M5, hw5, ?_⟩
      refine ⟨by rw [hM5 _ (by cxx_omega), hM4 _ (by cxx_omega)]; exact Mem.val_isSome_of_read hec,
        by rw [Mem.val_deallocate_ne (by cxx_omega), hM5 _ (by cxx_omega), hM4 _ (by cxx_omega)]
           exact Mem.val_isSome_of_read hbc,
        _, hc5, _, Storable.ofVal_toVal _, fun h => absurd h (by decide), fun _ => ?_⟩
      generalize hGd : (M5.deallocate (m.next + 1 + 1)).deallocate (m.next + 1) = G at hG hc5 hGwf hGn
      have hH : ∀ b, b < m.next → (G.deallocate m.next).val b = M4.val b := fun b hb => by
        rw [Mem.val_deallocate_ne (by cxx_omega), hG b (by cxx_omega) (by cxx_omega), hM5 b (by cxx_omega)]
      have hHnb : (G.deallocate m.next).val nb = m.val nb := by
        rw [hH nb hnb, hM4 nb (fun e => hdn (by rw [hdb, e])), hMnb]
      have hHdb : (G.deallocate m.next).val db = M4.val db := hH db hdbl'
      refine ⟨by rw [hG _ (by cxx_omega) (by cxx_omega)]; exact Mem.val_isSome_of_read hc5',
        List.replicate i (0#W) ++ (ns[i] + 1#W) :: ns.drop (i + 1), ?_, ?_, ?_, by simp; cxx_omega,
        Mem.wf_deallocate hGwf (by cxx_omega), by simp; cxx_omega, fun b hb hbn hbd => ?_, fun d'' b hd'' hb hbl => ?_,
        fun pb pp he q hq => ?_⟩
      · refine vectorAt_of_storage hv (fun b hb => by simp [Ptr.block] at hb; subst hb; exact hHnb) (by simp; cxx_omega)
          (fun d' hd' => ?_)
        rw [vectorData_unique hd' hd]
        refine ⟨fun _ => arrayAt_congr hA4 (fun b hb => by rw [hdb] at hb; cases hb; exact hHdb),
          fun b es hb hes => ?_⟩
        obtain ⟨es', h1, h2⟩ := hlen4 b es hb (by rw [hM3v _ (hdbl b hb)]; exact hes)
        rw [hdb] at hb; cases hb
        exact ⟨es', by rw [hHdb]; exact h1, h2⟩
      · rw [value_increment_step i _ _ hx, ← hns]
      · exact normalized_increment_step W_pos i _ _ hx (by rw [← hns]; exact hn)
      · rw [hH b hb, hM4 b (fun e => hbd d hd (by rw [hdb, e])), hfrM b (fun e => hbd d hd e) (by cxx_omega),
          hM3v b hb]
      · exact vectorData_frame hd'' (fun b' hb' => by simp [Ptr.block] at hb'; subst hb'; exact hHnb.symm)
      · simp only [Ptr.loc.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        exact Mem.read_of_val_eq hHnb
    · -- The limb wrapped to 0: `++begin`.
      have hx : ns[i] = BitVec.allOnes W := by
        simp only [bne_iff_ne, ne_eq] at hc2
        exact (add_one_eq_zero_iff W_pos _).mp (Classical.not_not.mp hc2)
      have hmax : ns[i] + 1#W = 0#W := (add_one_eq_zero_iff W_pos _).mpr hx
      have hbc4 : M4.read (.loc (m.next + 1) []) = some (.ptr (d.offset (i : Int))) := by
        rw [Mem.read_of_val_eq (hM4 _ (by cxx_omega))]; exact hbc
      have hrep : List.replicate i (0#W) ++ 0#W :: ns.drop (i + 1) =
          List.replicate (i + 1) (0#W) ++ ns.drop (i + 1) := by
        rw [List.replicate_succ', List.append_assoc]; rfl
      rw [hmax, hrep] at hA4
      refine ⟨_, hbc4, _, rfl, ?_⟩
      rw [wp_ptrAdd_offset_arrayAt hA4 i 1 (by cxx_omega) (by simp; cxx_omega)]
      obtain ⟨M5, hw5⟩ := Mem.write_exists M4 (m.next + 1) [] (Storable.toVal (d.offset ((i : Int) + 1))) _ hbc4
      have hM5 : ∀ b, b ≠ m.next + 1 → M5.val b = M4.val b := fun b hb =>
        Mem.val_write_other _ _ _ _ _ _ hw5 (Ne.symm hb)
      have hr5 : M5.read (.loc (m.next + 1) []) = some (.ptr (d.offset (((i + 1 : Nat) : Int)))) := by
        rw [Mem.read_write_same _ _ _ _ _ hw5]; push_cast; rfl
      have hdbm : db ≠ m.next + 1 := by cxx_omega
      refine ⟨M5, hw5, ⟨i + 1, by cxx_omega, ?_, hr5, ?_, fun _ => arrayAt_congr hA4 (fun b hb => by
          rw [hdb] at hb; cases hb; exact hM5 _ hdbm), Mem.wf_write hwf4 hw5,
        by rw [Mem.write_next _ _ _ _ hw5, hn4, hnM],
        fun b h1 h2 => by rw [hM5 b h2, hM4 b (fun e => h1 (by rw [hdb, e])), hfrM b h1 h2],
        fun b es hb h => ?_⟩, ?_⟩
      · rw [List.take_succ_eq_append_getElem hi, hto, hx, List.replicate_succ']
      · rw [Mem.read_of_val_eq (hM5 _ (by cxx_omega)), Mem.read_of_val_eq (hM4 _ (by cxx_omega))]; exact hec
      · obtain ⟨es', h1, h2⟩ := hlen4 b es hb h
        rw [hdb] at hb; cases hb
        exact ⟨es', by rw [hM5 _ hdbm]; exact h1, h2⟩
      · rw [hr5, hbc]
        show d.lastIndex + ns.length - (d.offset (((i + 1 : Nat) : Int))).lastIndex <
          d.lastIndex + ns.length - (d.offset (i : Int)).lastIndex
        rw [arrayAt_lastIndex_offset hAr', arrayAt_lastIndex_offset hAr']
        cxx_omega

/-- What a change of `this` in place (`++`, `--`) leaves of the memory: it stays well-formed, only the block of `this`
and its old storage change below `m.next`, its storage is the old one or a new block, and the rest of the block of
`this` (the paths disjoint from `tp`) reads the same. -/
abbrev Changes (m : Mem) (tb : Nat) (tp : List Nat) (m' : Mem) : Prop :=
  m'.wf ∧ m.next ≤ m'.next ∧
    (∀ b, b < m.next → b ≠ tb → (∀ d₀, vectorData m (.loc tb (tp ++ [0])) d₀ → d₀.block ≠ some b) →
      m'.val b = m.val b) ∧
    (∀ d b, vectorData m' (.loc tb (tp ++ [0])) d → d.block = some b → b < m.next →
      vectorData m (.loc tb (tp ++ [0])) d) ∧
    (∀ q, PathDisjoint tp q → m'.read (.loc tb q) = m.read (.loc tb q))

/-- `this` canonical for `n` after a change in place (`Changes`). -/
abbrev StepPost (m : Mem) (tb : Nat) (tp : List Nat) (n : Int) (m' : Mem) : Prop :=
  ∃ zs : List (BitVec W), ∃ sz : BitVec 8, bigIntAt m' tb tp zs sz ∧ WellFormed zs sz ∧ toInt zs sz = n ∧
    Changes m tb tp m'

/-- `increment_unsigned(data)` on the limbs of a `BigInt` object: the sign stays. -/
theorem inc_member (tb : Nat) (tp : List Nat) (xs : List (BitVec W)) (s : BitVec 8) (M : Mem) (hwf : M.wf)
    (hx : bigIntAt M tb tp xs s) (hn : Normalized xs) (hl : xs.length < 2 ^ 60) (Q : Ptr → Mem → Prop)
    (E : Exn → Mem → Prop)
    (hq : ∀ r m', (∃ zs, bigIntAt m' tb tp zs s ∧ Normalized zs ∧ value zs = value xs + 1 ∧ Changes M tb tp m') →
      Q r m') :
    wp (Cpp.yabil.bigint.arithmetic.increment_unsigned (.loc tb (tp ++ [0]))) Q E M := by
  refine wp_consequence (fun r m' h => hq r m' ?_) (fun _ _ h => h.elim)
    (increment_unsigned_correct _ xs M hwf hx.1 hn hl)
  obtain ⟨_, zs, hv', hval, hnz, _, hwf', hn', hfr, hold, hpath⟩ := h
  have hdis : PathDisjoint (tp ++ [0]) (tp ++ [1]) := PathDisjoint.append_singleton (by decide)
  exact ⟨zs, ⟨hv', by rw [hpath _ _ rfl _ hdis]; exact hx.2⟩, hnz, hval, hwf', hn',
    fun b hb hne hbd => hfr b hb (by simp [Ptr.block]; cxx_omega) hbd, hold,
    fun q hq => hpath _ _ rfl q (hq.append_left 0)⟩

/-- `decrement_unsigned(data)` then `normalize()` on a `BigInt` object worth more than 0 in magnitude: the sign
stays, or becomes `Plus` when nothing is left. -/
theorem dec_member (tb : Nat) (tp : List Nat) (xs : List (BitVec W)) (s : BitVec 8) (M : Mem) (hwf : M.wf)
    (hx : bigIntAt M tb tp xs s) (hpos : 0 < value xs) (P : Mem → Prop) (E : Exn → Mem → Prop)
    (hq : ∀ m', (∃ ys, bigIntAt m' tb tp ys (if ys = [] then 0 else s) ∧ Normalized ys ∧
      value ys = value xs - 1 ∧ Changes M tb tp m') → P m') :
    wp (Cpp.yabil.bigint.arithmetic.decrement_unsigned (.loc tb (tp ++ [0])))
      (fun _ m1 => wp (Cpp.yabil.bigint.BigInt.normalize (.loc tb tp)) (fun _ m' => P m') E m1) E M := by
  obtain ⟨hv, hs⟩ := hx
  obtain ⟨d, hd⟩ := vectorAt_data hv
  have htb : tb < M.next := by obtain ⟨_, _, he, h⟩ := vectorAt_blk_lt hv hwf; simp at he; cxx_omega
  have hdn := vectorData_block_ne_self hv hd
  refine wp_consequence (fun _ m1 h => ?_) (fun _ _ h => h.elim) (decrement_unsigned_correct _ xs M hwf hv hpos)
  obtain ⟨_, ns', hv1, _, hval1, hwf1, hn1, hfr1, hd1⟩ := h
  have hm1tb : m1.val tb = M.val tb := hfr1 tb htb (fun d' hd' => by rw [vectorData_unique hd' hd]; exact hdn)
  have hs1 : m1.read (.loc tb (tp ++ [1])) = some (.bv 8 s) := by rw [Mem.read_of_val_eq hm1tb]; exact hs
  refine wp_consequence (fun _ m2 h2 => hq m2 ?_) (fun _ _ h => h.elim) (normalize_paths tb tp ns' s m1 hwf1 hv1 hs1)
  obtain ⟨ys, hv2, hs2, hval2, hn2, _, hk2, hd2, hp2⟩ := h2
  have hwf2 := hk2.wf
  have hn2' := hk2.next_le
  have hfr2 := objectBlocks_val hk2
  have hback : ∀ d₀, vectorData m1 (.loc tb (tp ++ [0])) d₀ → vectorData M (.loc tb (tp ++ [0])) d₀ := fun d₀ hd₀ =>
    vectorData_frame hd₀ (fun b hb => by simp [Ptr.block] at hb; subst hb; exact hm1tb.symm)
  refine ⟨ys, ⟨hv2, hs2⟩, hn2, by rw [hval2, hval1], hwf2, by cxx_omega, fun b hb hne hbd => ?_,
    fun d' b hd' _ _ => ?_, fun q hq => by rw [hp2 q hq, Mem.read_of_val_eq hm1tb]⟩
  · rw [hfr2 b (by cxx_omega) hne (fun d₀ hd₀ => hbd d₀ (hback d₀ hd₀)), hfr1 b hb hbd]
  · rw [vectorData_unique hd' (hd2 d (hd1 d hd))]; exact hd

/-- `Changes` from the memory before a write of the sign of `this`. -/
theorem Changes.of_write_sign {tb : Nat} {tp : List Nat} {m m1 m' : Mem} {x : Val} {l : List Val}
    (hv : vectorAt 64 m (.loc tb (tp ++ [0])) l) (hw : m.write (.loc tb (tp ++ [1])) x = some m1)
    (h : Changes m1 tb tp m') : Changes m tb tp m' := by
  obtain ⟨hwf', hn', hfr, hold, hpath⟩ := h
  have hdis : PathDisjoint (tp ++ [0]) (tp ++ [1]) := PathDisjoint.append_singleton (by decide)
  have hn1 : m1.next = m.next := Mem.write_next _ _ _ _ hw
  obtain ⟨d, hd⟩ := vectorAt_data hv
  have hd1 := vectorData_write_disjoint hd hw hdis
  refine ⟨hwf', by cxx_omega, fun b hb hne hbd => ?_, fun d' b hd' hb hbl => ?_, fun q hq => ?_⟩
  · rw [hfr b (by cxx_omega) hne (fun d₀ hd₀ => by rw [vectorData_unique hd₀ hd1]; exact hbd d hd),
      Mem.val_write_other _ _ _ _ _ _ hw (Ne.symm hne)]
  · rw [vectorData_unique (hold d' b hd' hb (by cxx_omega)) hd1]; exact hd
  · rw [hpath q hq, Mem.read_write_other _ _ _ _ _ _ _ hw (Or.inr (hq.append_left 1))]

/-- The body of `operator++()` and `operator++(int)` on a canonical `BigInt` object: by its sign, the magnitude grows
or shrinks. -/
theorem inc_body (tb : Nat) (tp : List Nat) (xs : List (BitVec W)) (sx : BitVec 8) (m : Mem) (hwf : m.wf)
    (hx : bigIntAt m tb tp xs sx) (hw : WellFormed xs sx) (hxl : xs.length < 2 ^ 60) (P : Mem → Prop)
    (E : Exn → Mem → Prop) (hP : ∀ m', StepPost m tb tp (toInt xs sx + 1) m' → P m') :
    ∃ v, m.read (.loc tb (tp ++ [1])) = some v ∧ ∃ a : BitVec 8, Storable.ofVal v = some a ∧
      ((a == 0#8) = true → wp (Cpp.yabil.bigint.arithmetic.increment_unsigned (.loc tb (tp ++ [0])))
        (fun _ m' => P m') E m) ∧
      (¬(a == 0#8) = true → wp (Cpp.yabil.bigint.arithmetic.decrement_unsigned (.loc tb (tp ++ [0])))
        (fun _ m1 => wp (Cpp.yabil.bigint.BigInt.normalize (.loc tb tp)) (fun _ m' => P m') E m1) E m) := by
  refine ⟨_, hx.2, sx, rfl, fun h0 => ?_, fun h0 => ?_⟩
  · -- `Plus`: the magnitude grows.
    have hs : sx = 0 := by simpa using h0
    subst hs
    exact inc_member tb tp xs 0 m hwf hx hw.1 hxl _ _ (fun _ m' ⟨zs, hz, hnz, hval, hch⟩ => hP m'
      ⟨zs, 0, hz, ⟨hnz, fun _ => rfl, Or.inl rfl⟩, by simp [toInt, hval], hch⟩)
  · -- `Minus`: the magnitude, not 0, shrinks.
    have hs : sx = 1 := by
      rcases hw.2.2 with h | h
      · subst h; simp at h0
      · exact h
    subst hs
    have hne : xs ≠ [] := fun h => absurd (hw.2.1 h) (by decide)
    have hpos : 0 < value xs := Nat.pos_of_ne_zero (fun h => hne ((eq_nil_iff_val_eq_zero xs hw.1).mpr h))
    refine dec_member tb tp xs 1 m hwf hx hpos _ _ (fun m' ⟨ys, hy, hny, hval, hch⟩ => hP m'
      ⟨ys, _, hy, ⟨hny, fun h => by simp [h], by by_cases h : ys = [] <;> simp [h]⟩, ?_, hch⟩)
    by_cases h : ys = []
    · subst h
      simp only [value] at hval
      simp [toInt, value]; cxx_omega
    · simp only [toInt, h, ite_false, ite_true]; cxx_omega

/-- **`BigInt::operator++()`** (`BigIntArithmeticOperators.cpp:218`): for a canonical `x` (`this`), `++x` returns
`this`, canonical and worth `x + 1`; it changes `x` in place (the old storage, or a new block when the vector grows). -/
theorem preIncrement_correct (tb : Nat) (tp : List Nat) (xs : List (BitVec W)) (sx : BitVec 8) (m : Mem)
    (hwf : m.wf) (hx : bigIntAt m tb tp xs sx) (hw : WellFormed xs sx) (hxl : xs.length < 2 ^ 60) :
    wpOk (Cpp.yabil.bigint.BigInt.«operator++()» (.loc tb tp)) (fun r m' =>
      r = .loc tb tp ∧ StepPost m tb tp (toInt xs sx + 1) m') m := by
  cxx_vcgen [Cpp.yabil.bigint.BigInt.«operator++()»]
  simp only [Ptr.field_loc]
  exact inc_body tb tp xs sx m hwf hx hw hxl _ _ (fun _ h => h)

/-- `x.is_zero()`'s test on the size of a vector of limbs. -/
theorem size_eq_zero_iff (xs : List (BitVec W)) (hl : xs.length < 2 ^ 64) :
    (BitVec.ofNat 64 xs.length == 0#64) = decide (xs = []) := by
  by_cases h0 : xs = []
  · simp [h0]
  · have hl0 : xs.length ≠ 0 := fun e => h0 (List.eq_nil_of_length_eq_zero e)
    have hb0 : BitVec.ofNat 64 xs.length ≠ 0#64 := fun e => by
      have he := congrArg BitVec.toNat e
      rw [toNat_ofNat_lt hl] at he
      exact hl0 (by simpa using he)
    simp [h0, hb0]

/-- The body of `operator--()` and `operator--(int)` on a canonical `BigInt` object: zero becomes `Minus`, then by
the sign the magnitude grows or shrinks. -/
theorem dec_body (tb : Nat) (tp : List Nat) (xs : List (BitVec W)) (sx : BitVec 8) (m : Mem) (hwf : m.wf)
    (hx : bigIntAt m tb tp xs sx) (hw : WellFormed xs sx) (hxl : xs.length < 2 ^ 60) (P : Mem → Prop)
    (E : Exn → Mem → Prop) (hP : ∀ m', StepPost m tb tp (toInt xs sx - 1) m' → P m') :
    (∃ v, m.read (.loc tb tp) = some v) ∧ wp (vector.size 64 (.loc tb (tp ++ [0]))) (fun a m0 =>
      ((a == 0#64) = true → ∃ m1, m0.write (.loc tb (tp ++ [1])) (Storable.toVal (1#8)) = some m1 ∧
        ∃ v, m1.read (.loc tb (tp ++ [1])) = some v ∧ ∃ a : BitVec 8, Storable.ofVal v = some a ∧
          ((a == 1#8) = true → wp (Cpp.yabil.bigint.arithmetic.increment_unsigned (.loc tb (tp ++ [0])))
            (fun _ m' => P m') E m1) ∧
          (¬(a == 1#8) = true → wp (Cpp.yabil.bigint.arithmetic.decrement_unsigned (.loc tb (tp ++ [0])))
            (fun _ m2 => wp (Cpp.yabil.bigint.BigInt.normalize (.loc tb tp)) (fun _ m' => P m') E m2) E m1)) ∧
      (¬(a == 0#64) = true → ∃ v, m0.read (.loc tb (tp ++ [1])) = some v ∧ ∃ a : BitVec 8, Storable.ofVal v = some a ∧
          ((a == 1#8) = true → wp (Cpp.yabil.bigint.arithmetic.increment_unsigned (.loc tb (tp ++ [0])))
            (fun _ m' => P m') E m0) ∧
          (¬(a == 1#8) = true → wp (Cpp.yabil.bigint.arithmetic.decrement_unsigned (.loc tb (tp ++ [0])))
            (fun _ m2 => wp (Cpp.yabil.bigint.BigInt.normalize (.loc tb tp)) (fun _ m' => P m') E m2) E m0)))
      E m := by
  refine ⟨bigIntAt_obj hx, ?_⟩
  rw [wp_vector_size hx.1]
  have hl := vectorAt_length_lt hx.1
  simp only [List.length_map] at hl ⊢
  rw [size_eq_zero_iff xs hl]
  have hdis : PathDisjoint (tp ++ [0]) (tp ++ [1]) := PathDisjoint.append_singleton (by decide)
  by_cases h0 : xs = []
  · -- Zero: the sign becomes `Minus`, and the magnitude becomes 1.
    subst h0
    have hs0 : sx = 0 := hw.2.1 rfl
    subst hs0
    obtain ⟨m1, hw1⟩ := Mem.write_exists m tb (tp ++ [1]) (Storable.toVal (1#8)) _ hx.2
    have hx1 : bigIntAt m1 tb tp [] 1 := ⟨vectorAt_write_disjoint hx.1 hw1 hdis, Mem.read_write_same _ _ _ _ _ hw1⟩
    refine ⟨fun _ => ⟨m1, hw1, _, hx1.2, 1#8, rfl, fun _ => ?_, fun h => absurd rfl h⟩, fun h => absurd (by simp) h⟩
    exact inc_member tb tp [] 1 m1 (Mem.wf_write hwf hw1) hx1 (by simp [Normalized]) (by simp) _ _
      (fun _ m' ⟨zs, hz, hnz, hval, hch⟩ => hP m' ⟨zs, 1, hz,
        ⟨hnz, fun h => by subst h; simp [value] at hval, Or.inr rfl⟩, by simp [toInt, value] at hval ⊢; cxx_omega,
        Changes.of_write_sign hx.1 hw1 hch⟩)
  · simp only [h0, decide_false, Bool.false_eq_true, false_implies, true_and, not_false_eq_true, true_implies]
    refine ⟨_, hx.2, sx, rfl, fun h1 => ?_, fun h1 => ?_⟩
    · -- `Minus`: the magnitude grows.
      have hs : sx = 1 := by simpa using h1
      subst hs
      exact inc_member tb tp xs 1 m hwf hx hw.1 hxl _ _ (fun _ m' ⟨zs, hz, hnz, hval, hch⟩ => hP m'
        ⟨zs, 1, hz, ⟨hnz, fun h => by subst h; simp [value] at hval, Or.inr rfl⟩,
          by simp only [toInt, ite_true]; cxx_omega, hch⟩)
    · -- `Plus`, not zero: the magnitude shrinks.
      have hs : sx = 0 := by
        rcases hw.2.2 with h | h
        · exact h
        · subst h; simp at h1
      subst hs
      have hpos : 0 < value xs := Nat.pos_of_ne_zero (fun h => h0 ((eq_nil_iff_val_eq_zero xs hw.1).mpr h))
      refine dec_member tb tp xs 0 m hwf hx hpos _ _ (fun m' ⟨ys, hy, hny, hval, hch⟩ => hP m'
        ⟨ys, 0, by simpa using hy, ⟨hny, fun _ => rfl, Or.inl rfl⟩, ?_, hch⟩)
      simp only [toInt, show ¬ (0 : BitVec 8) = 1 by decide, ite_false]; cxx_omega

/-- **`BigInt::operator--()`** (`BigIntArithmeticOperators.cpp:230`): for a canonical `x` (`this`), `--x` returns
`this`, canonical and worth `x - 1` (zero becomes `Minus` before its magnitude grows); it changes `x` in place. -/
theorem preDecrement_correct (tb : Nat) (tp : List Nat) (xs : List (BitVec W)) (sx : BitVec 8) (m : Mem)
    (hwf : m.wf) (hx : bigIntAt m tb tp xs sx) (hw : WellFormed xs sx) (hxl : xs.length < 2 ^ 60) :
    wpOk (Cpp.yabil.bigint.BigInt.«operator--()» (.loc tb tp)) (fun r m' =>
      r = .loc tb tp ∧ StepPost m tb tp (toInt xs sx - 1) m') m := by
  cxx_vcgen [Cpp.yabil.bigint.BigInt.«operator--()», Cpp.yabil.bigint.BigInt.is_zero]
  simp only [Ptr.field_loc]
  exact dec_body tb tp xs sx m hwf hx hw hxl _ _ (fun _ h => h)

/-- What `x++` and `x--` leave: the copy in `ret` holds the old limbs and sign, in fresh storage, and `this` is
canonical for `n`, changed in place; below `m.next` only the blocks of `this`, its old storage and `ret` change, and
the rest of the block of `this` (the paths disjoint from `tp`) and of `ret` (disjoint from `rp`) reads the same. -/
abbrev PostfixPost (m : Mem) (tb : Nat) (tp : List Nat) (rb : Nat) (rp : List Nat) (xs : List (BitVec W))
    (sx : BitVec 8) (n : Int) (m' : Mem) : Prop :=
  bigIntAt m' rb rp xs sx ∧ (∀ d, vectorData m' (.loc rb (rp ++ [0])) d → ∀ b, d.block = some b → m.next ≤ b) ∧
    ∃ zs : List (BitVec W), ∃ sz : BitVec 8, bigIntAt m' tb tp zs sz ∧ WellFormed zs sz ∧ toInt zs sz = n ∧
      m'.wf ∧ m.next ≤ m'.next ∧
      (∀ b, b < m.next → b ≠ tb → b ≠ rb → (∀ d₀, vectorData m (.loc tb (tp ++ [0])) d₀ → d₀.block ≠ some b) →
        m'.val b = m.val b) ∧
      (∀ d b, vectorData m' (.loc tb (tp ++ [0])) d → d.block = some b → b < m.next →
        vectorData m (.loc tb (tp ++ [0])) d) ∧
      (∀ q, PathDisjoint tp q → m'.read (.loc tb q) = m.read (.loc tb q)) ∧
      (∀ q, PathDisjoint rp q → m'.read (.loc rb q) = m.read (.loc rb q))

/-- The copy constructor into `ret`, then a change of `this` in place: the copy stays. -/
theorem copy_then_step (tb : Nat) (tp : List Nat) (rb : Nat) (rp : List Nat) (xs : List (BitVec W)) (sx : BitVec 8)
    (m : Mem) (hwf : m.wf) (hx : bigIntAt m tb tp xs sx) (hrb : rb < m.next) (hrt : rb ≠ tb)
    (hsep : ∀ d, vectorData m (.loc tb (tp ++ [0])) d → d.block ≠ some rb) (n : Int) (m1 m' : Mem)
    (h1 : bigIntAt m1 rb rp xs sx ∧ m1.wf ∧ m.next ≤ m1.next ∧ (∀ b, b < m.next → b ≠ rb → m1.val b = m.val b) ∧
      (∀ d, vectorData m1 (.loc rb (rp ++ [0])) d → ∀ b, d.block = some b → m.next ≤ b) ∧
      (∀ q, PathDisjoint rp q → m1.read (.loc rb q) = m.read (.loc rb q)))
    (hS : StepPost m1 tb tp n m') : PostfixPost m tb tp rb rp xs sx n m' := by
  obtain ⟨hr1, hwf1, hn1, hfr1, hfresh1, hpr1⟩ := h1
  obtain ⟨zs, sz, hz, hwz, hval, hwf', hn', hfr', hold', hpath'⟩ := hS
  obtain ⟨d, hd⟩ := vectorAt_data hx.1
  have hdl := vectorData_blk_lt hx.1 hd hwf
  have htb : tb < m.next := by obtain ⟨_, _, he, h⟩ := vectorAt_blk_lt hx.1 hwf; simp at he; cxx_omega
  have hd1 : vectorData m1 (.loc tb (tp ++ [0])) d := vectorData_frame hd (fun b hb => by
    simp [Ptr.block] at hb; subst hb; exact hfr1 _ htb (Ne.symm hrt))
  have hm'rb : m'.val rb = m1.val rb := hfr' rb (by cxx_omega) hrt (fun d₀ hd₀ => by
    rw [vectorData_unique hd₀ hd1]; exact hsep d hd)
  refine ⟨bigIntAt_congr hr1 hm'rb (fun d' hd' b hb => hfr' b (vectorData_blk_lt hr1.1 hd' hwf1 b hb)
      (by have := hfresh1 d' hd' b hb; cxx_omega) (fun d₀ hd₀ e => by
        rw [vectorData_unique hd₀ hd1] at e; have := hdl b e; have := hfresh1 d' hd' b hb; cxx_omega)),
    fun d' hd' => hfresh1 d' (vectorData_frame hd' (fun b hb => by
      simp [Ptr.block] at hb; subst hb; exact hm'rb.symm)),
    zs, sz, hz, hwz, hval, hwf', by cxx_omega, fun b hb hne hner hbd => ?_, fun d' b hd' hb hbl => ?_,
    fun q hq => by rw [hpath' q hq, Mem.read_of_val_eq (hfr1 _ htb (Ne.symm hrt))],
    fun q hq => by rw [Mem.read_of_val_eq hm'rb, hpr1 q hq]⟩
  · rw [hfr' b (by cxx_omega) hne (fun d₀ hd₀ => by rw [vectorData_unique hd₀ hd1]; exact hbd d hd), hfr1 b hb hner]
  · rw [vectorData_unique (hold' d' b hd' hb (by cxx_omega)) hd1]; exact hd

/-- **`BigInt::operator++(int)`** (`BigIntArithmeticOperators.cpp:248`): for a canonical `x` (`this`) and a return
slot `ret` (a live object in another block, outside `x`'s storage), `x++` constructs in `ret` a copy of the old `x`
and leaves `x` canonical and worth one more. -/
theorem postIncrement_correct (tb : Nat) (tp : List Nat) (rb : Nat) (rp : List Nat) (xs : List (BitVec W))
    (sx : BitVec 8) (m : Mem) (hwf : m.wf) (hx : bigIntAt m tb tp xs sx) (hw : WellFormed xs sx)
    (hxl : xs.length < 2 ^ 60) (v0 v1 : Val) (hret : m.read (.loc rb rp) = some (.struct [v0, v1])) (hrt : rb ≠ tb)
    (hsep : ∀ d, vectorData m (.loc tb (tp ++ [0])) d → d.block ≠ some rb) (k : BitVec 32) :
    wpOk (Cpp.yabil.bigint.BigInt.«operator++(int)» (.loc tb tp) k (.loc rb rp)) (fun _ m' =>
      PostfixPost m tb tp rb rp xs sx (toInt xs sx + 1) m') m := by
  cxx_vcgen [Cpp.yabil.bigint.BigInt.«operator++(int)»]
  refine wp_consequence (fun _ m1 h => ?_) (fun _ _ h => h.elim)
    (CtorProofs.ctor_copy_paths rb rp tb tp xs sx m hwf hx v0 v1 hret hrt hsep)
  have hm1tb : m1.val tb = m.val tb := h.2.2.2.1 tb
    (by obtain ⟨_, _, he, h⟩ := vectorAt_blk_lt hx.1 hwf; simp at he; cxx_omega) (Ne.symm hrt)
  have hx1 : bigIntAt m1 tb tp xs sx := bigIntAt_congr hx hm1tb (fun d hd b hb =>
    h.2.2.2.1 b (vectorData_blk_lt hx.1 hd hwf b hb) (fun e => hsep d hd (e ▸ hb)))
  simp only [Ptr.field_loc]
  exact inc_body tb tp xs sx m1 h.2.1 hx1 hw hxl _ _ (fun m' hS =>
    copy_then_step tb tp rb rp xs sx m hwf hx (Mem.blk_lt_of_read hwf hret) hrt hsep _ m1 m' h hS)

/-- **`BigInt::operator--(int)`** (`BigIntArithmeticOperators.cpp:263`): with the hypotheses of
`postIncrement_correct`, `x--` constructs in `ret` a copy of the old `x` and leaves `x` canonical and worth one less. -/
theorem postDecrement_correct (tb : Nat) (tp : List Nat) (rb : Nat) (rp : List Nat) (xs : List (BitVec W))
    (sx : BitVec 8) (m : Mem) (hwf : m.wf) (hx : bigIntAt m tb tp xs sx) (hw : WellFormed xs sx)
    (hxl : xs.length < 2 ^ 60) (v0 v1 : Val) (hret : m.read (.loc rb rp) = some (.struct [v0, v1])) (hrt : rb ≠ tb)
    (hsep : ∀ d, vectorData m (.loc tb (tp ++ [0])) d → d.block ≠ some rb) (k : BitVec 32) :
    wpOk (Cpp.yabil.bigint.BigInt.«operator--(int)» (.loc tb tp) k (.loc rb rp)) (fun _ m' =>
      PostfixPost m tb tp rb rp xs sx (toInt xs sx - 1) m') m := by
  cxx_vcgen [Cpp.yabil.bigint.BigInt.«operator--(int)», Cpp.yabil.bigint.BigInt.is_zero]
  refine wp_consequence (fun _ m1 h => ?_) (fun _ _ h => h.elim)
    (CtorProofs.ctor_copy_paths rb rp tb tp xs sx m hwf hx v0 v1 hret hrt hsep)
  have hm1tb : m1.val tb = m.val tb := h.2.2.2.1 tb
    (by obtain ⟨_, _, he, h⟩ := vectorAt_blk_lt hx.1 hwf; simp at he; cxx_omega) (Ne.symm hrt)
  have hx1 : bigIntAt m1 tb tp xs sx := bigIntAt_congr hx hm1tb (fun d hd b hb =>
    h.2.2.2.1 b (vectorData_blk_lt hx.1 hd hwf b hb) (fun e => hsep d hd (e ▸ hb)))
  simp only [Ptr.field_loc]
  exact dec_body tb tp xs sx m1 h.2.1 hx1 hw hxl _ _ (fun m' hS =>
    copy_then_step tb tp rb rp xs sx m hwf hx (Mem.blk_lt_of_read hwf hret) hrt hsep _ m1 m' h hS)

end IncDecProofs
