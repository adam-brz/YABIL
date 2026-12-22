/-
Proofs about `arithmetic::div_unsigned_basecase` (libs/bigint/src/arithmetic/Div.cpp:135), for 64- and 32-bit limbs:
the step arithmetic, the lambda `digit_of_A`, the double-width constructor, the pair constructors and
`div_unsigned_basecase_correct`.
-/
import Gen.Bigint
import CxxTactic
import AbsNegProofs
import AddAssignProofs
import CompareProofs
import OperatorMulProofs

open Cxx CxxStd
namespace DivBasecaseProofs
open AbsNegProofs AddAssignProofs BigIntBasics BigIntMembers CompareProofs CtorProofs Limbs OperatorMulProofs
  OperatorPlusProofs ShiftProofs

/-- The lambda `digit_of_A` of `div_unsigned_basecase` (`[&A](index) { index < digits.size() ? digits[index] : 0 }`,
widened to the double limb), its capture (`&A`) in field 0 of the lambda object: limb `index` of `A`, 0 past its end. -/
theorem digit_of_A_correct (lb : Nat) (lp : List Nat) (tb : Nat) (tp : List Nat) (xs : List (BitVec W)) (s : BitVec 8)
    (m : Mem) (hl : m.read (.loc lb (lp ++ [0])) = some (.ptr (.loc tb tp))) (hA : bigIntAt m tb tp xs s)
    (i : BitVec 64) (Q : BitVec (2 * W) → Mem → Prop) (E : Exn → Mem → Prop)
    (hq : Q (BitVec.setWidth (2 * W) (limbAt xs i.toNat)) m) :
    wp (cxx_fn% yabil.bigint.arithmetic.div_unsigned_basecase.lambda_1.«operator()» (.loc lb lp) i) Q E m := by
  cxx_vcgen [cxx_fn% yabil.bigint.arithmetic.div_unsigned_basecase.lambda_1.«operator()»,
    Cpp.yabil.bigint.BigInt.raw_data]
  simp only [Ptr.field_loc]
  refine ⟨_, hl, _, Storable.ofVal_toVal (Ptr.loc tb tp), ?_⟩
  simp only [Ptr.field_loc]
  have hxl := vectorAt_length_lt hA.1
  simp only [List.length_map] at hxl
  rw [wp_vector_size hA.1]
  simp only [List.length_map, BitVec.ult, toNat_ofNat_lt hxl, decide_eq_true_eq]
  refine ⟨fun hi => ?_, fun hi => ?_⟩
  · obtain ⟨d, hd⟩ := vectorAt_data hA.1
    refine wp_vector_index hA.1 i (by simpa using hi) _ _ (fun d' hd' => ?_)
    rw [← vectorData_unique hd hd']
    refine ⟨_, read_offset_arrayAt (vectorAt_arrayAt hA.1 hd (by cxx_omega)) _ hi, _, Storable.ofVal_toVal _, ?_⟩
    simp only [limbAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at hq
    exact hq
  · have h0 : BitVec.setWidth (2 * W) (limbAt xs i.toNat) = 0#(2 * W) := by
      apply BitVec.eq_of_toNat_eq
      simp [limbAt, List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi)]
    rw [h0] at hq
    exact hq

/-! ## Arithmetic of one step (plain `Nat`) -/

theorem value_drop_limbAt (l : List (BitVec W)) (k : Nat) :
    value (l.drop k) = (limbAt l k).toNat + 2 ^ W * value (l.drop (k + 1)) := by
  by_cases hk : k < l.length
  · rw [List.drop_eq_getElem_cons hk]
    simp only [value, limbAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
  · rw [List.drop_of_length_le (by cxx_omega), List.drop_of_length_le (by cxx_omega)]
    simp [value, limbAt, List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hk)]

theorem value_div_pow (l : List (BitVec W)) (k : Nat) : value l / 2 ^ (W * k) = value (l.drop k) := by
  have hsplit : value l = value (l.take k) + 2 ^ (W * (l.take k).length) * value (l.drop k) := by
    rw [← value_append, List.take_append_drop]
  by_cases hk : k ≤ l.length
  · have hlen : (l.take k).length = k := by simp; cxx_omega
    have := value_lt (l.take k)
    rw [hlen] at this
    rw [hsplit, hlen, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt this, Nat.zero_add]
  · rw [List.drop_of_length_le (by cxx_omega)]
    have := value_lt l
    have : 2 ^ (W * l.length) ≤ 2 ^ (W * k) := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by cxx_omega))
    simp only [value]
    exact Nat.div_eq_of_lt (by cxx_omega)

/-- The two limbs of `A` at `k + 1` and `k` are `A / 2^(W k)`, when `A < 2^(W (k + 2))`. -/
theorem top_two_limbs (l : List (BitVec W)) (k : Nat) (h : value l < 2 ^ (W * (k + 2))) :
    value l / 2 ^ (W * k) = (limbAt l (k + 1)).toNat * 2 ^ W + (limbAt l k).toNat := by
  rw [value_div_pow, value_drop_limbAt, value_drop_limbAt, ← value_div_pow l (k + 1 + 1),
    Nat.div_eq_of_lt (by rwa [show k + 1 + 1 = k + 2 by cxx_omega])]
  simp only [Nat.mul_zero, Nat.add_zero]
  rw [Nat.mul_comm]; cxx_omega

/-- The quotient digit `⌊A / (B 2^(W i))⌋` is at most the estimate `⌊⌊A / 2^(W (n + i - 1))⌋ / btop⌋` from the top
limb `btop` of `B` (`btop 2^(W (n - 1)) ≤ B`). -/
theorem digit_le_estimate (Av Bv btop n i : Nat) (hn : 1 ≤ n) (htop : btop * 2 ^ (W * (n - 1)) ≤ Bv)
    (hbt : 0 < btop) :
    Av / (Bv * 2 ^ (W * i)) ≤ Av / 2 ^ (W * (n + i - 1)) / btop := by
  rw [Nat.div_div_eq_div_mul]
  apply Nat.div_le_div_left _ (Nat.mul_pos (Nat.two_pow_pos _) hbt)
  rw [show n + i - 1 = (n - 1) + i by cxx_omega, Nat.mul_add, Nat.pow_add, Nat.mul_comm, ← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ htop

/-- A top limb with its top bit set: `top 2^(W (n-1)) ≤ B` and `2^(W n) ≤ 2 B`. -/
theorem divisor_bounds (b : List (BitVec W)) (hbne : b ≠ []) (htop : 2 ^ (W - 1) ≤ (b.getLast hbne).toNat) :
    (b.getLast hbne).toNat * 2 ^ (W * (b.length - 1)) ≤ value b ∧ 2 ^ (W * b.length) ≤ 2 * value b := by
  have hl := List.dropLast_concat_getLast hbne
  have hlen : b.dropLast.length = b.length - 1 := List.length_dropLast
  have hval : value b = value b.dropLast + 2 ^ (W * (b.length - 1)) * (b.getLast hbne).toNat := by
    conv => lhs; rw [← hl]
    rw [value_append, value_singleton, hlen]
  have hpos : 1 ≤ b.length := by
    rcases b with _ | _
    · exact absurd rfl hbne
    · simp
  have hW := W_pos
  constructor
  · rw [hval, Nat.mul_comm]; cxx_omega
  · have h2 : 2 ^ (W * b.length) = 2 * (2 ^ (W - 1) * 2 ^ (W * (b.length - 1))) := by
      rw [← Nat.mul_assoc, ← Nat.pow_succ', ← Nat.pow_add]; congr 1
      rw [Nat.mul_sub, Nat.mul_one]
      have : W ≤ W * b.length := Nat.le_mul_of_pos_right W hpos
      cxx_omega
    have h3 : 2 ^ (W - 1) * 2 ^ (W * (b.length - 1)) ≤ (b.getLast hbne).toNat * 2 ^ (W * (b.length - 1)) :=
      Nat.mul_le_mul_right _ htop
    rw [h2, hval, Nat.mul_comm (2 ^ (W * (b.length - 1)))]
    cxx_omega

/-- The double limb `(d1 << W) | d0` of `div_unsigned_basecase` (`top_two_digits`). -/
theorem toNat_top_two (d1 d0 : BitVec W) :
    ((BitVec.setWidth (2 * W) d1 <<< W) ||| BitVec.setWidth (2 * W) d0).toNat = d1.toNat * 2 ^ W + d0.toNat := by
  have h1 := d1.isLt
  have h0 := d0.isLt
  have hpw : 2 ^ (2 * W) = 2 ^ W * 2 ^ W := by rw [Nat.two_mul, Nat.pow_add]
  have hW1 : 2 ^ W < 2 ^ (2 * W) := Nat.pow_lt_pow_right (by decide) (by have := W_pos; cxx_omega)
  have hm : d1.toNat * 2 ^ W < 2 ^ (2 * W) := by rw [hpw]; exact Nat.mul_lt_mul_of_pos_right h1 (Nat.two_pow_pos W)
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (by cxx_omega : d1.toNat < 2 ^ (2 * W)), Nat.mod_eq_of_lt (by cxx_omega : d0.toNat < 2 ^ (2 * W)),
    Nat.shiftLeft_eq, Nat.mod_eq_of_lt hm, Nat.mul_comm d1.toNat, ← Nat.two_pow_add_eq_or_of_lt h0, Nat.mul_comm]

/-- One pass of the correction loop `while (A < 0) { q_i -= 1; A += S; }`: with `A = Av - qc S` negative and
`⌊Av / S⌋ ≤ qc`, `qc ≥ 1`, and the invariant holds for `qc - 1`. -/
theorem correction_step (Av S qc : Nat) (A : Int) (hS : 0 < S) (hA : A = Av - (qc * S : Nat)) (hneg : A < 0)
    (hq : Av / S ≤ qc) : 1 ≤ qc ∧ Av / S ≤ qc - 1 ∧ A + S = Av - ((qc - 1) * S : Nat) := by
  have hlt : Av < qc * S := by cxx_omega
  have hd : Av / S < qc := (Nat.div_lt_iff_lt_mul hS).mpr hlt
  have hsub : (qc - 1) * S = qc * S - S := by rw [Nat.sub_mul, Nat.one_mul]
  have hle : S ≤ qc * S := Nat.le_mul_of_pos_left S (Nat.lt_of_le_of_lt (Nat.zero_le _) hd)
  refine ⟨Nat.lt_of_le_of_lt (Nat.zero_le _) hd, Nat.le_sub_one_of_lt hd, ?_⟩
  rw [hA, hsub, Int.natCast_sub hle]; cxx_omega

/-- The correction loop ends with `A = Av - qc S ≥ 0` and `⌊Av / S⌋ ≤ qc`: then `qc = ⌊Av / S⌋`. -/
theorem correction_done (Av S qc : Nat) (hS : 0 < S) (hA : 0 ≤ (Av : Int) - (qc * S : Nat)) (hq : Av / S ≤ qc) :
    qc = Av / S := by
  have : qc * S ≤ Av := by cxx_omega
  have := (Nat.le_div_iff_mul_le hS).mpr this
  cxx_omega

/-- After step `i` of the main loop: the quotient digit `Av / S` (`S = B 2^(W i)`) set at `i` in `qs` (where it was 0)
and the remainder `Av % S` keep `value qs * B + A = value xs`. -/
theorem step_sum (qs : List (BitVec W)) (i Av Bv : Nat) (hi : i < qs.length) (h0 : limbAt qs i = 0)
    (d : BitVec W) (hd : d.toNat = Av / (Bv * 2 ^ (W * i))) :
    value (qs.set i d) * Bv + Av % (Bv * 2 ^ (W * i)) = value qs * Bv + Av := by
  have hset := value_set qs i d hi
  have h0' : qs[i].toNat = 0 := by
    have : limbAt qs i = qs[i] := by simp [limbAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    rw [← this, h0]; rfl
  rw [h0', Nat.mul_zero, Nat.add_zero] at hset
  rw [hset, hd, Nat.add_mul]
  have := Nat.div_add_mod Av (Bv * 2 ^ (W * i))
  have e : 2 ^ (W * i) * (Av / (Bv * 2 ^ (W * i))) * Bv = Bv * 2 ^ (W * i) * (Av / (Bv * 2 ^ (W * i))) := by
    ac_rfl
  rw [e]
  cxx_omega

/-! ## `BigInt(double_width_t<bigint_base_t>)` -/

/-- `normalize_building` with the value of the limbs given. -/
theorem normalize_building_eq {tb : Nat} {tp : List Nat} {m M : Mem} {L : List (BitVec W)} {s : BitVec 8}
    (hs : s = 0 ∨ s = 1) (hB : Building m tb tp L s M) {n : Nat} (hn : value L = n) :
    wp (Cpp.yabil.bigint.BigInt.normalize (Ptr.loc tb tp)) (fun _ m' => CtorPost m tb tp (signed s n) m')
      (fun _ _ => False) M := hn ▸ normalize_building hs hB

/-- **`BigInt(double_width_t<bigint_base_t> number, Sign sign)`** (`BigIntImpl.h:15` with two limbs per number), the
constructor `div_unsigned_basecase` calls for `BigInt(q_i)`: `reserve(2)`, then the loop pushes the low and the high
limb, then `normalize()`. Named by its caller and type, the instance is `ctor<unsigned __int128>` with 64-bit limbs and
`ctor<uint64_t>` with 32-bit limbs (`uint64_t` is `unsigned long` with libstdc++, where `ctor<unsigned long long>` is
another instance of the same type). -/
theorem ctor_dw_correct (tb : Nat) (tp : List Nat) (number : BitVec (2 * W)) (s : BitVec 8) (hs : s = 0 ∨ s = 1)
    (m : Mem) (hwf : m.wf) (v0 v1 : Val) (hthis : m.read (.loc tb tp) = some (.struct [v0, v1])) :
    wpOk ((cxx_fn% yabil.bigint.BigInt.ctor in Cpp.yabil.bigint.arithmetic.div_unsigned_basecase :
      Ptr → BitVec (2 * W) → BitVec 8 → CxxM Unit) (.loc tb tp) number s)
      (fun _ m' => CtorPost m tb tp (signed s number.toNat) m') m := by
  cxx_vcgen [cxx_fn% yabil.bigint.BigInt.ctor in Cpp.yabil.bigint.arithmetic.div_unsigned_basecase :
      Ptr → BitVec (2 * W) → BitVec 8 → CxxM Unit, vector.ctor]
  simp only [Ptr.field_loc]
  obtain ⟨m1, m2, hw1, hw2⟩ := ctor_writes s hthis
  obtain ⟨hwf2, hn2, htb, he, hs2, hf2⟩ := ctor_init hwf hthis hw1 hw2
  have hp2 := ctor_init_paths hw1 hw2
  refine ⟨m1, hw1, m2, hw2, fun hz => ?_, fun hz => ?_⟩
  · have hn0 : number = 0 := beq_iff_eq.mp hz
    have h0 : signed s number.toNat = 0 := by simp [hn0, signed]
    rw [h0]
    exact ctor_zero hwf2 hn2 he hs2 hf2 hp2
  · have hdis : PathDisjoint (tp ++ [0]) (tp ++ [1]) := PathDisjoint.append_singleton (by decide)
    apply (wp_vector_checkReserve (vectorAt_empty_of_read he) _ _ _ (.inr (max_size_ok (by decide))) _ _).2
    refine wp_vector_reserve Val.indeterminate (vectorAt_empty_of_read he) hwf2 (2#64) _ _
      (fun M d c hr hcap hc hst hv hMwf hnext hfr hold hpath _ => ?_)
    have hnull : ∀ d0, vectorData m2 (.loc tb (tp ++ [0])) d0 → d0 = .null := fun d0 hd0 => vectorData_of_empty he hd0
    have hB : Building m tb tp [] s M := by
      refine ⟨⟨hv, by rw [hpath _ hdis]; exact hs2⟩, hMwf, by cxx_omega, htb, fun b hb hne => ?_, fun d' hd' b hb => ?_,
        fun q hq => by rw [hpath _ (hq.append_left 0), hp2 q hq]⟩
      · rw [hfr b (by cxx_omega) hne (fun d0 hd0 e => by rw [hnull d0 hd0] at e; simp [Ptr.block] at e), hf2 b hne]
      · have hdd : d' = d := vectorData_unique hd' (by unfold vectorData; rw [Mem.read_field _ _ _ 0 hr]; rfl)
        subst hdd
        rcases hst with ⟨hc0, _⟩ | ⟨b0, rfl, -⟩
        · simp at hcap; cxx_omega
        · simp [Ptr.block] at hb; subst hb
          refine Nat.le_of_not_lt (fun hlt => ?_)
          have := hnull _ (hold b0 rfl (by cxx_omega)); simp at this
    rw [wp_forever_step]
    simp only [show (0#64).ult 2#64 = true from rfl, Bool.true_eq_false, ite_false, wp_bind, wp_shiftAmount,
      wp_pure, wp_alloc, wp_load, wp_free_loc]
    refine ⟨by decide, by decide, _, by simp only [Mem.read_loc, Mem.val_allocate, ↓reduceIte]; rfl, _,
      Storable.ofVal_toVal _, ?_⟩
    refine push_cell hB (by decide) _ _ (fun M1 hB1 => ?_)
    rw [wp_forever_step]
    simp only [show (0#64 + 1#64).ult 2#64 = true from rfl, Bool.true_eq_false, ite_false, wp_bind, wp_shiftAmount,
      wp_pure, wp_alloc, wp_load, wp_free_loc]
    refine ⟨by decide, by decide, _, by simp only [Mem.read_loc, Mem.val_allocate, ↓reduceIte]; rfl, _,
      Storable.ofVal_toVal _, ?_⟩
    refine push_cell hB1 (by simp; decide) _ _ (fun M2 hB2 => ?_)
    rw [wp_forever_step]
    simp only [show (0#64 + 1#64 + 1#64).ult 2#64 = false from rfl, ite_true, wp_pure, ← wp_exceptT_run,
      wp_exceptT_pure]
    refine wp_of_wpOk (normalize_building_eq hs hB2 ?_)
    have hlt := number.isLt
    simp only [List.nil_append, List.singleton_append, value, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow, Nat.mul_zero, Nat.add_zero]
    simp only [W, CppType.yabil.bigint.bigint_base_t.width] at hlt ⊢
    simp only [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMul, Nat.reduceMod,
      Nat.reduceAdd, Nat.zero_mod, Nat.pow_zero, Nat.div_one] at hlt ⊢
    cxx_omega

/-! ## Destroying a temporary `BigInt` -/

/-! ## Signed index arithmetic -/

theorem toInt_ofNat_small {n : Nat} (h : n < 2 ^ 62) : (BitVec.ofNat 64 n).toInt = n := by
  rw [BitVec.toInt_eq_toNat_of_lt] <;> rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by cxx_omega)] <;> cxx_omega

theorem ssub_small {a b : BitVec 64} (ha : -2 ^ 62 ≤ a.toInt ∧ a.toInt < 2 ^ 62)
    (hb : -2 ^ 62 ≤ b.toInt ∧ b.toInt < 2 ^ 62) : a.ssubOverflow b = false ∧ (a - b).toInt = a.toInt - b.toInt := by
  have h : a.ssubOverflow b = false := by simp [BitVec.ssubOverflow]; cxx_omega
  exact ⟨h, BitVec.toInt_sub_of_not_ssubOverflow (by simp [h])⟩

theorem sadd_small {a b : BitVec 64} (ha : -2 ^ 62 ≤ a.toInt ∧ a.toInt < 2 ^ 62)
    (hb : -2 ^ 62 ≤ b.toInt ∧ b.toInt < 2 ^ 62) : a.saddOverflow b = false ∧ (a + b).toInt = a.toInt + b.toInt := by
  have h : a.saddOverflow b = false := by simp [BitVec.saddOverflow]; cxx_omega
  exact ⟨h, BitVec.toInt_add_of_not_saddOverflow (by simp [h])⟩

/-- A limb with its top bit set has no leading zero. -/
theorem countl_zero_top (x : BitVec W) (h : 2 ^ (W - 1) ≤ x.toNat) : bit.countl_zero x = 0#32 := by
  have hx : x ≠ 0 := fun e => by subst e; have := Nat.two_pow_pos (W - 1); simp at h <;> cxx_omega
  have hv : x.toNat ≠ 0 := fun e => hx (BitVec.eq_of_toNat_eq (by simpa using e))
  have h1 : W - 1 ≤ x.toNat.log2 := (Nat.le_log2 hv).mpr h
  have h2 : x.toNat.log2 < W := (Nat.log2_lt hv).mpr x.isLt
  apply BitVec.eq_of_toNat_eq
  rw [bit.countl_zero_eq x hx (by decide), show x.toNat.log2 = W - 1 by cxx_omega]
  simp

theorem mul_lit_toNat (K x : BitVec 64) (hK : K.toNat = W) (h : W * x.toNat < 2 ^ 64) :
    (K * x).toNat = W * x.toNat := by
  rw [BitVec.toNat_mul, hK, Nat.mod_eq_of_lt h]

/-- vcgen copies the code after an `if` without `else` into both branches: this proves that code (`R`) once,
from `I`, which both branches establish. -/
theorem forall_and_of_rest {α : Type} {P : α → Mem → Prop} {c : α → Prop} {X : α → Mem → Prop} {R I : Mem → Prop}
    (hR : ∀ M', I M' → R M') (hX : ∀ r M, P r M → c r → (∀ M', I M' → R M') → X r M)
    (hI : ∀ r M, P r M → ¬ c r → I M) : ∀ r M, P r M → (c r → X r M) ∧ (¬ c r → R M) :=
  fun r M h => ⟨fun hc => hX r M h hc hR, fun hc => hR M (hI r M h hc)⟩

/-- The state of `div_unsigned_basecase` with `j` quotient digits left, from the memory `M4` after `B_m`: `A` (at
`m.next`, its storage in its first blocks or fresh) holds a canonical non-negative `zs` below `B 2^(W j)`, `q` (at
`M2.next`, storage `dq`) holds `qs` with `qs[p] = 0` below `j`, `q B + A = a`; below `M4.next` only `A`'s first blocks
and `dq`'s block changed. -/
abbrev Core (m M1 M2 M4 : Mem) (dq : Ptr) (xs ys : List (BitVec W)) (mm j : Nat) (M : Mem) : Prop :=
  M.wf ∧ M4.next ≤ M.next ∧
  (∀ b, b < M4.next → ¬(m.next ≤ b ∧ b < M1.next) → dq.block ≠ some b → M.val b = M4.val b) ∧
  ∃ zs qs : List (BitVec W), bigIntAt M m.next [] zs 0 ∧ Normalized zs ∧
    (∀ d, vectorData M (.loc m.next ([] ++ [0])) d → ∀ b, d.block = some b →
      (m.next < b ∧ b < M1.next) ∨ M4.next ≤ b) ∧
    vectorAt 64 M (.loc M2.next []) (qs.map Storable.toVal) ∧ vectorData M (.loc M2.next []) dq ∧
    qs.length = mm + 1 ∧ (∀ p, p < j → limbAt qs p = 0) ∧ value qs * value ys + value zs = value xs ∧
    value zs < value ys * 2 ^ (W * j)

/-- `Core` survives a memory change that keeps the blocks below the old memory's `next`. -/
theorem Core_frame {m M1 M2 M4 : Mem} {dq : Ptr} {xs ys : List (BitVec W)} {mm j : Nat} {M M' : Mem}
    (h : Core m M1 M2 M4 dq xs ys mm j M) (hwf' : M'.wf) (hn : M.next ≤ M'.next)
    (hf : ∀ b, b < M.next → M'.val b = M.val b) : Core m M1 M2 M4 dq xs ys mm j M' := by
  obtain ⟨hwf, hn4, hfr, zs, qs, hA, hnz, hst, hq, hdq, hql, hq0, hsum, hlt⟩ := h
  obtain ⟨dA, hdA⟩ := vectorAt_data hA.1
  have hAb : m.next < M.next := Mem.blk_lt_of_read hwf hA.2
  have hdAM : ∀ d, vectorData M' (.loc m.next ([] ++ [0])) d → vectorData M (.loc m.next ([] ++ [0])) d :=
    fun d hd => vectorData_frame hd (fun b hb => by simp [Ptr.block] at hb; subst hb; exact (hf _ hAb).symm)
  refine ⟨hwf', by cxx_omega, fun b hb h1 h2 => by rw [hf b (by cxx_omega), hfr b hb h1 h2], zs, qs,
    bigIntAt_congr hA (hf _ hAb) (fun d hd b hb => hf b (vectorData_blk_lt hA.1 hd hwf b hb)),
    hnz, fun d hd => hst d (hdAM d hd), vectorAt_frame hq hwf hf,
    vectorData_frame hdq (fun b hb => hf b (by
      obtain ⟨_, _, he, hlt⟩ := vectorAt_blk_lt hq hwf; simp at he; obtain ⟨rfl, rfl⟩ := he
      simp [Ptr.block] at hb; cxx_omega)),
    hql, hq0, hsum, hlt⟩

theorem toNat_of_toInt_nonneg (x : BitVec 64) (h : 0 ≤ x.toInt) : (x.toNat : Int) = x.toInt := by
  have hc := BitVec.toInt_eq_toNat_cond x
  have := x.isLt
  split at hc <;> cxx_omega

/-- The quotient estimate of `div_unsigned_basecase`: `quotient_part = top_two_digits / B[n - 1]` in a cell, the
largest limb in a second cell, `std::min` of the two, loaded: `q = min(⌊(d1 2^W + d0) / bt⌋, 2^W - 1)`. The memory
after the two cells is passed on abstractly. -/
theorem wp_qhat {M : Mem} (hwf : M.wf) (d1 d0 bt : BitVec W) (K : Nat) (hK : K = W) (mx : BitVec (2 * W))
    (hmx : mx.toNat = 2 ^ W - 1) (R : BitVec (2 * W) → Mem → Prop) (E : Exn → Mem → Prop)
    (hR : ∀ (q : BitVec (2 * W)) (M2 : Mem), q.toNat = min ((d1.toNat * 2 ^ W + d0.toNat) / bt.toNat) (2 ^ W - 1) →
      M2.wf → M2.next = M.next + 1 + 1 → (∀ b, b < M.next → M2.val b = M.val b) →
      (M2.val M.next).isSome = true → (M2.val (M.next + 1)).isSome = true → R q M2) :
    wp (algorithm.min_ (algorithm.lessU (w := 2 * W)) (.loc M.next [])
        (.loc (M.allocate (Storable.toVal
          (((BitVec.setWidth (2 * W) d1 <<< K) ||| BitVec.setWidth (2 * W) d0) / BitVec.setWidth (2 * W) bt))).next []))
      (fun a m' => ∃ v, m'.read a = some v ∧ ∃ a6, Storable.ofVal v = some a6 ∧ R a6 m') E
      ((M.allocate (Storable.toVal
        (((BitVec.setWidth (2 * W) d1 <<< K) ||| BitVec.setWidth (2 * W) d0) / BitVec.setWidth (2 * W) bt))).allocate
        (Storable.toVal mx)) := by
  subst hK
  generalize hX : ((BitVec.setWidth (2 * W) d1 <<< W) ||| BitVec.setWidth (2 * W) d0) / BitVec.setWidth (2 * W) bt = X
  have hXv : X.toNat = (d1.toNat * 2 ^ W + d0.toNat) / bt.toNat := by
    have h1 := d1.isLt
    have hl : 2 ^ W ≤ 2 ^ (2 * W) := Nat.pow_le_pow_right (by decide) (by cxx_omega)
    rw [← hX, BitVec.toNat_udiv, toNat_top_two, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := bt.isLt; cxx_omega)]
  rw [wp_min_lessU (x := X) (y := mx) (by simp [Mem.read_loc, Mem.val_allocate])
    (by simp [Mem.read_loc, Mem.val_allocate])]
  have hwf2 := Mem.wf_allocate (Mem.wf_allocate hwf (Storable.toVal X)) (Storable.toVal mx)
  have hfr : ∀ b, b < M.next → ((M.allocate (Storable.toVal X)).allocate (Storable.toVal mx)).val b = M.val b :=
    fun b hb => by simp [Mem.val_allocate, show b ≠ M.next by cxx_omega, show b ≠ M.next + 1 by cxx_omega]
  have hs0 : (((M.allocate (Storable.toVal X)).allocate (Storable.toVal mx)).val M.next).isSome = true := by
    simp [Mem.val_allocate]
  have hs1 : (((M.allocate (Storable.toVal X)).allocate (Storable.toVal mx)).val (M.next + 1)).isSome = true := by
    simp [Mem.val_allocate]
  split
  · rename_i hlt
    refine ⟨_, by simp [Mem.read_loc, Mem.val_allocate], mx, Storable.ofVal_toVal _,
      hR mx _ (by rw [hmx, hXv] at *; cxx_omega) hwf2 (by simp) hfr hs0 hs1⟩
  · rename_i hlt
    refine ⟨_, by simp [Mem.read_loc, Mem.val_allocate], X, Storable.ofVal_toVal _,
      hR X _ (by rw [hmx, hXv] at *; cxx_omega) hwf2 (by simp) hfr hs0 hs1⟩

theorem digit_lt (Av S : Nat) (hS : 0 < S) (h : Av < S * 2 ^ W) : Av / S < 2 ^ W := by
  rw [Nat.div_lt_iff_lt_mul hS, Nat.mul_comm]; exact h

/-- The estimate `q_i = min(⌊(A[n + k] 2^W + A[n + k - 1]) / B[n - 1]⌋, 2^W - 1)` is at least the quotient digit
`⌊A / (B 2^(W k))⌋`, when `A < B 2^(W (k + 1))` and the top limb of `B` has its top bit set. -/
theorem qhat_ge (zs ys : List (BitVec W)) (hbne : ys ≠ []) (htop : 2 ^ (W - 1) ≤ (ys.getLast hbne).toNat) (k : Nat)
    (hz : value zs < value ys * 2 ^ (W * (k + 1))) (q : Nat)
    (hq : q = min (((limbAt zs (ys.length + k)).toNat * 2 ^ W + (limbAt zs (ys.length + k - 1)).toNat) /
      (ys[ys.length - 1]'(by have := List.length_pos_iff.mpr hbne; cxx_omega)).toNat) (2 ^ W - 1)) :
    value zs / (value ys * 2 ^ (W * k)) ≤ q := by
  have hn : 1 ≤ ys.length := List.length_pos_iff.mpr hbne
  have hlast : ys.getLast hbne = ys[ys.length - 1] := List.getLast_eq_getElem hbne
  obtain ⟨hbt, -⟩ := divisor_bounds ys hbne htop
  rw [hlast] at hbt htop
  have hbt0 : 0 < ys[ys.length - 1].toNat := by have := Nat.two_pow_pos (W - 1); cxx_omega
  have hS : 0 < value ys * 2 ^ (W * k) := by
    have := Nat.two_pow_pos (W * (ys.length - 1))
    exact Nat.mul_pos (by
      have := Nat.mul_le_mul_right (2 ^ (W * (ys.length - 1))) (Nat.succ_le_of_lt hbt0); cxx_omega) (Nat.two_pow_pos _)
  have hz' : value zs < 2 ^ (W * (ys.length + k - 1 + 2)) := by
    rw [show ys.length + k - 1 + 2 = ys.length + (k + 1) by cxx_omega, Nat.mul_add, Nat.pow_add]
    exact Nat.lt_of_lt_of_le hz (Nat.mul_le_mul_right _ (Nat.le_of_lt (value_lt ys)))
  have htwo := top_two_limbs zs (ys.length + k - 1) hz'
  rw [show ys.length + k - 1 + 1 = ys.length + k by cxx_omega] at htwo
  have hest := digit_le_estimate (value zs) (value ys) ys[ys.length - 1].toNat ys.length k hn hbt hbt0
  rw [htwo] at hest
  have hlt := digit_lt (value zs) _ hS (by
    rw [Nat.mul_assoc, ← Nat.pow_add, show W * k + W = W * (k + 1) by rw [Nat.mul_add, Nat.mul_one]]; exact hz)
  rw [hq]; cxx_omega

theorem toNat_sub_one {w : Nat} (x : BitVec w) (h : 1 ≤ x.toNat) : (x - 1#w).toNat = x.toNat - 1 := by
  have hw : 0 < w := by
    rcases Nat.eq_zero_or_pos w with h0 | h0
    · subst h0; have := x.isLt; simp at this; cxx_omega
    · exact h0
  have h1 : (1#w).toNat = 1 := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by cxx_omega))
  rw [BitVec.toNat_sub, h1]
  have := x.isLt
  rw [show 2 ^ w - 1 + x.toNat = (x.toNat - 1) + 2 ^ w by cxx_omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by cxx_omega)]

/-- A canonical number of magnitude `|Av - P|` with `Av, P < B ≤ 2^(W k)` has at most `k` limbs. -/
theorem len_le_of_diff (zX : List (BitVec W)) (hn : Normalized zX) (t : Int) (ht : t.natAbs = value zX)
    (Av P B k : Nat) (hAv : Av < B) (hP : P < B) (htv : t = (Av : Int) - (P : Int)) (hB : B ≤ 2 ^ (W * k)) :
    zX.length ≤ k := by
  apply length_le_of_value_lt_pow zX hn k
  rw [← ht]
  rcases Int.natAbs_eq t with h | h <;> cxx_omega

/-- `~vector()` of a vector object at `(t, [])`, then the free of `t`. -/
theorem vdtor_free_temp {M : Mem} {t : Nat} {l : List Val} (hwf : M.wf) (h : vectorAt 64 M (.loc t []) l)
    (Q : Mem → Prop) (E : Exn → Mem → Prop)
    (hK : ∀ M', M'.wf → M'.next = M.next →
      (∀ b, b ≠ t → (∀ d, vectorData M (.loc t []) d → d.block ≠ some b) → M'.val b = M.val b) → Q M') :
    wp (vector.dtor 64 (.loc t [])) (fun _ m' => (m'.val t).isSome = true ∧ Q (m'.deallocate t)) E M := by
  obtain ⟨_, _, he, ht⟩ := vectorAt_blk_lt h hwf
  cases he
  apply wp_vector_dtor hwf h
  intro M1 hkM1 hn1 _
  have hf1 := hkM1.val_of_next_eq hwf hn1
  have hwf1 := hkM1.wf
  obtain ⟨d, hd⟩ := vectorAt_data h
  have hdt := vectorData_block_ne_self h hd
  refine ⟨by
      rw [hf1 t (fun d' hd' => by rw [vectorData_unique hd' hd]; exact hdt)]
      obtain ⟨_, _, hr, _⟩ := h; exact Mem.val_isSome_of_read hr,
    hK _ (Mem.wf_deallocate hwf1 (by cxx_omega)) (by simp; cxx_omega) (fun b hb hd' => ?_)⟩
  simp only [Mem.val_deallocate, hb, ite_false]
  exact hf1 b hd'

/-! ## The pair constructors -/

/-- The storages of the vectors at `p` and `q` are in different blocks. -/
def StorageApart (m : Mem) (p q : Ptr) : Prop :=
  ∀ d0 d1, vectorData m p d0 → vectorData m q d1 → ∀ b, d0.block = some b → d1.block ≠ some b

theorem StorageApart.frame {m m' : Mem} {pb : Nat} {pp qp : List Nat} (h : StorageApart m (.loc pb pp) (.loc pb qp))
    (hb : m'.val pb = m.val pb) : StorageApart m' (.loc pb pp) (.loc pb qp) := fun d0 d1 h0 h1 =>
  h d0 d1 (vectorData_frame h0 (fun b e => by simp [Ptr.block] at e; subst e; exact hb.symm))
    (vectorData_frame h1 (fun b e => by simp [Ptr.block] at e; subst e; exact hb.symm))

abbrev PairPost (m : Mem) (rb : Nat) (rp : List Nat) (l1 l2 : List Val) (m' : Mem) : Prop :=
  vectorAt 64 m' (.loc rb (rp ++ [0])) l1 ∧ vectorAt 64 m' (.loc rb (rp ++ [1])) l2 ∧
    m'.wf ∧ m.next ≤ m'.next ∧ (∀ b, b < m.next → b ≠ rb → m'.val b = m.val b) ∧
    (∀ d, vectorData m' (.loc rb (rp ++ [0])) d → ∀ b, d.block = some b → m.next ≤ b) ∧
    (∀ d, vectorData m' (.loc rb (rp ++ [1])) d → ∀ b, d.block = some b → m.next ≤ b) ∧
    StorageApart m' (.loc rb (rp ++ [0])) (.loc rb (rp ++ [1]))

/-- A `std::pair` of two vectors built by copying `u1` and `u2` into the live object `ret` (both pair
constructors `div_unsigned_basecase` uses are two `vector(const vector &)`). -/
theorem pair_copies_correct (rb : Nat) (rp : List Nat) (u1 u2 : Ptr) (l1 l2 : List Val) (m : Mem) (hwf : m.wf)
    (v0 v1 : Val) (hret : m.read (.loc rb rp) = some (.struct [v0, v1]))
    (h1 : vectorAt 64 m u1 l1) (h2 : vectorAt 64 m u2 l2) (hu2 : u2.block ≠ some rb)
    (hd2 : ∀ d, vectorData m u2 d → d.block ≠ some rb) :
    wpOk (do
      vector.ctor_copy 64 Val.indeterminate ((Ptr.loc rb rp).field 0) u1
      vector.ctor_copy 64 Val.indeterminate ((Ptr.loc rb rp).field 1) u2
      pure ()) (fun _ m' => PairPost m rb rp l1 l2 m') m := by
  simp only [wp_bind, Ptr.field_loc, wp_pure]
  have hdis : PathDisjoint (rp ++ [0]) (rp ++ [1]) := PathDisjoint.append_singleton (by decide)
  have hr0 : m.read (.loc rb (rp ++ [0])) = some v0 := by
    have := Mem.read_field _ _ _ 0 hret; simpa [Ptr.field_loc] using this
  have hr1 : m.read (.loc rb (rp ++ [1])) = some v1 := by
    have := Mem.read_field _ _ _ 1 hret; simpa [Ptr.field_loc] using this
  refine wp_vector_ctor_copy 64 _ rb (rp ++ [0]) u1 l1 m hwf h1 v0 hr0 _ _
    (fun m1 hv1 hkm1 hfr1 _ hp1 => ?_)
  have hwf1 := hkm1.wf
  have hn1 := hkm1.next_le
  have hf1 := hkm1.val
  replace hp1 := hp1.loc
  have hrb : rb < m.next := Mem.blk_lt_of_read hwf hret
  obtain ⟨d2, hd2'⟩ := vectorAt_data h2
  have h2' : vectorAt 64 m1 u2 l2 := by
    obtain ⟨ub, up, hu, _⟩ := vectorAt_blk_lt h2 hwf
    subst hu
    refine vectorAt_congr h2 hd2' (fun b hb => ?_) (fun b hb => ?_)
    · simp [Ptr.block] at hb; subst hb; exact hf1 _ (by cxx_omega) (fun e => hu2 (by simp [Ptr.block, e]))
    · exact hf1 _ (vectorData_blk_lt h2 hd2' hwf b hb) (fun e => hd2 d2 hd2' (by rw [hb, e]))
  refine wp_vector_ctor_copy 64 _ rb (rp ++ [1]) u2 l2 m1 hwf1 h2' v1 (by rw [hp1 _ hdis]; exact hr1) _ _
    (fun m2 hv2 hkm2 hfr2 _ hp2 => ?_)
  have hwf2 := hkm2.wf
  have hn2 := hkm2.next_le
  have hf2 := hkm2.val
  replace hp2 := hp2.loc
  obtain ⟨e1, he1⟩ := vectorAt_data hv1
  have he1b : ∀ b, e1.block = some b → m.next ≤ b ∧ b < m1.next := fun b hb =>
    ⟨hfr1 e1 he1 b hb, vectorData_blk_lt hv1 he1 hwf1 b hb⟩
  have hrb : rb < m.next := Mem.blk_lt_of_read hwf hret
  have hp20 : m2.read (.loc rb (rp ++ [0])) = m1.read (.loc rb (rp ++ [0])) := hp2 _ hdis.symm
  refine ⟨vectorAt_of_read hv1 he1 hp20 (fun b hb => hf2 b (he1b b hb).2 (by have := (he1b b hb).1; cxx_omega)),
    hv2, hwf2, by cxx_omega, fun b hb hne => by rw [hf2 b (by cxx_omega) hne, hf1 b hb hne], fun d hd b hb => ?_,
    fun d hd b hb => by have := hfr2 d hd b hb; cxx_omega, fun d0 d1 hd0 hd1 b hb0 hb1 => ?_⟩
  · have hd1 : vectorData m1 (.loc rb (rp ++ [0])) d := by
      unfold vectorData at hd ⊢; simp only [Ptr.field_loc] at hd ⊢
      have := hp2 (rp ++ [0] ++ [0]) (PathDisjoint.append_left hdis 0).symm
      rw [← this]; exact hd
    exact (he1b b (by rw [vectorData_unique hd1 he1] at hb; exact hb)).1
  · have hd0' : vectorData m1 (.loc rb (rp ++ [0])) d0 := by
      unfold vectorData at hd0 ⊢; simp only [Ptr.field_loc] at hd0 ⊢
      have := hp2 (rp ++ [0] ++ [0]) (PathDisjoint.append_left hdis 0).symm
      rw [← this]; exact hd0
    have h1 := (he1b b (by rw [vectorData_unique hd0' he1] at hb0; exact hb0)).2
    have h2 := hfr2 d1 hd1 b hb1
    cxx_omega

/-- `pair(const vector &, const vector &)` (`return {{}, std::vector(a.begin(), a.end())};`): a template constructor
with libc++, a plain one with libstdc++, so it is taken from the goal (`f`) and recognized by its body. -/
theorem pair_ctor_check_correct (rb : Nat) (rp : List Nat) (u1 u2 : Ptr) (l1 l2 : List Val) (m : Mem) (hwf : m.wf)
    (v0 v1 : Val) (hret : m.read (.loc rb rp) = some (.struct [v0, v1]))
    (h1 : vectorAt 64 m u1 l1) (h2 : vectorAt 64 m u2 l2) (hu2 : u2.block ≠ some rb)
    (hd2 : ∀ d, vectorData m u2 d → d.block ≠ some rb) {f : Ptr → Ptr → Ptr → CxxM Unit}
    (hf : ∀ r a b, f r a b = (do
      vector.ctor_copy 64 Val.indeterminate (r.field 0) a
      vector.ctor_copy 64 Val.indeterminate (r.field 1) b
      pure ()) := by intros; rfl) :
    wpOk (f (.loc rb rp) u1 u2) (fun _ m' => PairPost m rb rp l1 l2 m') m := by
  rw [hf]
  exact pair_copies_correct rb rp u1 u2 l1 l2 m hwf v0 v1 hret h1 h2 hu2 hd2

/-- `pair(vector &, const vector &)` (`return {q, A.raw_data()};`). -/
theorem pair_ctor_refs_correct (rb : Nat) (rp : List Nat) (u1 u2 : Ptr) (l1 l2 : List Val) (m : Mem) (hwf : m.wf)
    (v0 v1 : Val) (hret : m.read (.loc rb rp) = some (.struct [v0, v1]))
    (h1 : vectorAt 64 m u1 l1) (h2 : vectorAt 64 m u2 l2) (hu2 : u2.block ≠ some rb)
    (hd2 : ∀ d, vectorData m u2 d → d.block ≠ some rb) :
    wpOk ((cxx_fn% std.pair.ctor "(std::vector") (.loc rb rp) u1 u2)
      (fun _ m' => PairPost m rb rp l1 l2 m') m := by
  cxx_unfold
  exact pair_copies_correct rb rp u1 u2 l1 l2 m hwf v0 v1 hret h1 h2 hu2 hd2

set_option maxHeartbeats 20000000 in
/-- **`div_unsigned_basecase(a, b)`** (Algorithm 1.6 of Brent and Zimmermann, *Modern Computer Arithmetic*), for a
divisor `b` whose top limb has its top bit set (the products `BigInt(q_i) * B`): the pair
in `ret` holds `q` (normalized) and `r` with `a = q b + r` and `r < b`. Covers the `m < 0` branch, the constructors of
`A`, `B`, `q` and `B_m`, the `if (A >= B_m)`, the main loop (estimate `q_i`, `A -= (BigInt(q_i) * B) << (W i)`, the
correction loop `while (A.is_negative())`, the store of `q[i]`), `remove_trailing_zeros`, the pair constructor and the
destructors of the temporaries. Among the existing blocks only `ret`'s changes. -/
theorem div_unsigned_basecase_correct (sa da sb db : Ptr)
    (xs ys : List (BitVec W)) (rb : Nat) (rp : List Nat) (m : Mem) (hwf : m.wf)
    (ha : spanAt 64 m sa da xs) (hb : spanAt 64 m sb db ys) (hxl : xs.length < 2 ^ 55) (hyl : ys.length < 2 ^ 55)
    (hbne : ys ≠ []) (htop : 2 ^ (W - 1) ≤ (ys.getLast hbne).toNat)
    (v0 v1 : Val) (hret : m.read (.loc rb rp) = some (.struct [v0, v1])) :
    wpOk (Cpp.yabil.bigint.arithmetic.div_unsigned_basecase sa sb (.loc rb rp)) (fun _ m' =>
      ∃ qs rs : List (BitVec W), vectorAt 64 m' (.loc rb (rp ++ [0])) (qs.map Storable.toVal) ∧
        vectorAt 64 m' (.loc rb (rp ++ [1])) (rs.map Storable.toVal) ∧
        value xs = value qs * value ys + value rs ∧ value rs < value ys ∧ Normalized qs ∧ m'.wf ∧ m.next ≤ m'.next ∧
        (∀ b, b < m.next → b ≠ rb → m'.val b = m.val b) ∧ rs.length ≤ ys.length ∧
        (∀ d, vectorData m' (.loc rb (rp ++ [0])) d → ∀ b, d.block = some b → m.next ≤ b) ∧
        (∀ d, vectorData m' (.loc rb (rp ++ [1])) d → ∀ b, d.block = some b → m.next ≤ b) ∧
        StorageApart m' (.loc rb (rp ++ [0])) (.loc rb (rp ++ [1]))) m := by
  have hpos : 0 < ys.length := List.length_pos_iff.mpr hbne
  have hlast : ys.getLast hbne = ys[ys.length - 1] := List.getLast_eq_getElem hbne
  cxx_vcgen [Cpp.yabil.bigint.arithmetic.div_unsigned_basecase, span.empty, span.back, vector.ctor]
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
  refine ⟨hov, fun hlt => ?_, fun hge => ?_⟩
  · -- `m < 0`: `{{}, std::vector(a.begin(), a.end())}`.
    have hm0 : xs.length < ys.length := by
      have h := hlt
      simp only [BitVec.slt, decide_eq_true_eq, hmi, hxi, hyi, BitVec.toInt_zero] at h
      cxx_omega
    have hrb : rb < m.next := Mem.blk_lt_of_read hwf hret
    have hnorm : Normalized ys := by
      unfold Normalized; rw [List.getLast?_eq_some_getLast hbne]
      intro h; simp only [Option.some.injEq] at h; rw [h] at htop
      have := Nat.two_pow_pos (W - 1); simp at htop <;> cxx_omega
    obtain ⟨m1, hw1⟩ := Mem.write_exists (m.allocate (.struct [.indeterminate, .indeterminate, .indeterminate])) m.next []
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
    have hf2 : ∀ b, b < m.next → (m1.allocate (.struct [.indeterminate, .indeterminate, .indeterminate])).val b = m.val b := fun b hb => by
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
    · rw [Mem.val_deallocate_ne (show b ≠ m.next by cxx_omega), hf7', Mem.val_deallocate_ne (show b ≠ m1.next by cxx_omega), hf5' b (by cxx_omega),
        hf4 b (by cxx_omega) hne, hm3 b hb]
    · have hd4 : vectorData m4 (.loc rb (rp ++ [0])) d := vectorData_frame hd (fun b' hb' => by
        simp [Ptr.block] at hb'; subst hb'; exact (hfin _ (Or.inl rfl)).symm)
      have := hfq4 d hd4 b hb; cxx_omega
    · have hd4 : vectorData m4 (.loc rb (rp ++ [1])) d := vectorData_frame hd (fun b' hb' => by
        simp [Ptr.block] at hb'; subst hb'; exact (hfin _ (Or.inl rfl)).symm)
      have := hfr4 d hd4 b hb; cxx_omega
  · -- `m ≥ 0`.
    have hge' : ys.length ≤ xs.length := by
      have h := hge; simp only [BitVec.slt, decide_eq_true_eq, hmi, hxi, hyi, BitVec.toInt_zero] at h; cxx_omega
    obtain ⟨mm, hmm⟩ : ∃ mm, mm = xs.length - ys.length := ⟨_, rfl⟩
    have hmBn : (BitVec.ofNat 64 xs.length - BitVec.ofNat 64 ys.length).toNat = mm := by
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by cxx_omega : xs.length < 2 ^ 64),
        Nat.mod_eq_of_lt (by cxx_omega : ys.length < 2 ^ 64)]
      cxx_omega
    have hmBi : (BitVec.ofNat 64 xs.length - BitVec.ofNat 64 ys.length).toInt = mm := by rw [hmi, hxi, hyi]; cxx_omega
    generalize BitVec.ofNat 64 xs.length - BitVec.ofNat 64 ys.length = mB at hmBn hmBi ⊢
    have hrb : rb < m.next := Mem.blk_lt_of_read hwf hret
    have hnorm : Normalized ys := by
      unfold Normalized; rw [List.getLast?_eq_some_getLast hbne]
      intro h; simp only [Option.some.injEq] at h; rw [h] at htop
      have := Nat.two_pow_pos (W - 1); simp at htop <;> cxx_omega
    -- `BigInt A{a}` at `a1 = m.next`.
    have hA0 : ∀ b, b < m.next → (m.allocate (.struct [.struct [.indeterminate, .indeterminate, .indeterminate],
        .indeterminate])).val b = m.val b := fun b hb => by simp [Mem.val_allocate, show b ≠ m.next by cxx_omega]
    refine wp_consequence (fun _ M1 h1 => ?_) (fun _ _ h => h)
      (ctor_span_correct m.next [] sa da xs 0 (Or.inl rfl) _ (Mem.wf_allocate hwf _) (spanAt_frame ha hwf hA0)
        (by cxx_omega) (fun e => by have := spanAt_blk_lt ha hwf _ e; cxx_omega)
        (fun hp e => by have := arrayAt_blk_lt (ha.2.2 hp) hwf _ e; cxx_omega)
        (.struct [.indeterminate, .indeterminate, .indeterminate]) .indeterminate
        (by simp [Mem.read_loc, Mem.val_allocate]))
    obtain ⟨zA, sA, hAt1, hAw1, hAv1, hwf1, hn1, hf1, hfr1, -⟩ := h1
    simp only [Mem.allocate_next] at hn1 hf1 hfr1
    have hm1 : ∀ b, b < m.next → M1.val b = m.val b := fun b hb => by rw [hf1 b (by cxx_omega) (by cxx_omega), hA0 b hb]
    -- `const BigInt B{b}` at `a2 = M1.next`.
    have hB0 : ∀ b, b < M1.next → (M1.allocate (.struct [.struct [.indeterminate, .indeterminate, .indeterminate],
        .indeterminate])).val b = M1.val b := fun b hb => by simp [Mem.val_allocate, show b ≠ M1.next by cxx_omega]
    have hbM1 : spanAt 64 M1 sb db ys := spanAt_frame hb hwf hm1
    refine wp_consequence (fun _ M2 h2 => ?_) (fun _ _ h => h.elim)
      (ctor_span_correct M1.next [] sb db ys 0 (Or.inl rfl) _ (Mem.wf_allocate hwf1 _) (spanAt_frame hbM1 hwf1 hB0)
        (by cxx_omega) (fun e => by have := spanAt_blk_lt hb hwf _ e; cxx_omega)
        (fun hp e => by have := arrayAt_blk_lt (hb.2.2 hp) hwf _ e; cxx_omega)
        (.struct [.indeterminate, .indeterminate, .indeterminate]) .indeterminate
        (by simp [Mem.read_loc, Mem.val_allocate]))
    obtain ⟨zB, sB, hBt2, hBw2, hBv2, hwf2, hn2, hf2, hfr2, -⟩ := h2
    simp only [Mem.allocate_next] at hn2 hf2 hfr2
    have hm2 : ∀ b, b < M1.next → M2.val b = M1.val b := fun b hb => by
      rw [hf2 b (by cxx_omega) (by cxx_omega), hB0 b hb]
    -- `B` holds `ys`.
    have hvys : value ys ≠ 0 := fun h => hbne ((eq_nil_iff_val_eq_zero ys hnorm).mpr h)
    have hsB : sB = 0 := by
      rcases hBw2.2.2 with h | h
      · exact h
      · exfalso; simp [toInt, h, signed] at hBv2; cxx_omega
    subst hsB
    have hzB : zB = ys := eq_of_val_eq _ _ hBw2.1 hnorm (by simp [toInt, signed] at hBv2; exact_mod_cast hBv2)
    subst zB
    have hsA : sA = 0 := by
      rcases hAw1.2.2 with h | h
      · exact h
      · exfalso
        have h1 : toInt zA sA = -(value zA : Int) := by simp [toInt, h]
        have h2 : signed 0 (value xs) = (value xs : Int) := by simp [signed]
        have hz : value zA = 0 := by rw [h1, h2] at hAv1; cxx_omega
        have := hAw1.2.1 ((eq_nil_iff_val_eq_zero zA hAw1.1).mpr hz); rw [h] at this; exact absurd this (by decide)
    subst hsA
    have hzA : value zA = value xs := by simp [toInt, signed] at hAv1; exact_mod_cast hAv1
    obtain ⟨dA1, hdA1⟩ := vectorAt_data hAt1.1
    have hdA1b : ∀ b, dA1.block = some b → m.next < b ∧ b < M1.next := fun b hb =>
      ⟨hfr1 dA1 hdA1 b hb, vectorData_blk_lt hAt1.1 hdA1 hwf1 b hb⟩
    obtain ⟨dB2, hdB2⟩ := vectorAt_data hBt2.1
    have hdB2b : ∀ b, dB2.block = some b → M1.next < b ∧ b < M2.next := fun b hb =>
      ⟨hfr2 dB2 hdB2 b hb, vectorData_blk_lt hBt2.1 hdB2 hwf2 b hb⟩
    have hAt2 : bigIntAt M2 m.next [] zA 0 := bigIntAt_congr hAt1 (hm2 _ (by cxx_omega))
      (fun d hd b hb => by rw [vectorData_unique hd hdA1] at hb; have := hdA1b b hb; exact hm2 b (by cxx_omega))
    -- `std::vector q(m + 1)` at `a3 = M2.next`.
    obtain ⟨hov1, hm1i⟩ := sadd_small (a := mB) (b := 1#64) (by cxx_omega) (by decide)
    refine ⟨hov1, ?_⟩
    have hmB1 : (mB + 1#64).toNat = mm + 1 := by rw [BitVec.toNat_add, hmBn]; simp; cxx_omega
    cxx_step
    · exact max_size_ok (by rw [hmB1]; cxx_omega)
    refine wp_vector_ctor_n 64 _ M2.next [] (mB + 1#64) _ (Mem.wf_allocate hwf2 _)
      (.struct [.indeterminate, .indeterminate, .indeterminate]) (by simp [Mem.read_loc, Mem.val_allocate]) _ _ (fun M3 hv3 hkM3 hfr3 _ => ?_)
    have hwf3 := hkM3.wf
    have hn3 := hkM3.next_le
    have hf3 := hkM3.val
    simp only [Mem.allocate_next, hmB1] at hn3 hf3 hfr3 hv3
    have hm3 : ∀ b, b < M2.next → M3.val b = M2.val b := fun b hb => by
      rw [hf3 b (by cxx_omega) (by cxx_omega)]; simp [Mem.val_allocate, show b ≠ M2.next by cxx_omega]
    obtain ⟨dq, hdq⟩ := vectorAt_data hv3
    have hdqb : ∀ b, dq.block = some b → M2.next < b ∧ b < M3.next := fun b hb =>
      ⟨hfr3 dq hdq b hb, vectorData_blk_lt hv3 hdq hwf3 b hb⟩
    have hW64 : W ≤ 64 := by decide
    have hWmm : W * mm < 2 ^ 61 := by have := Nat.mul_le_mul_right mm hW64; cxx_omega
    -- `const BigInt B_m = B << (digit_bit_size * m)` at `a4 = M3.next`.
    have hm3a : ∀ b, b < M3.next → (M3.allocate (.struct [.struct [.indeterminate, .indeterminate, .indeterminate],
        .indeterminate])).val b = M3.val b := fun b hb => by simp [Mem.val_allocate, show b ≠ M3.next by cxx_omega]
    have hB3 : bigIntAt (M3.allocate (.struct [.struct [.indeterminate, .indeterminate, .indeterminate],
        .indeterminate])) M1.next [] ys 0 := bigIntAt_congr hBt2 (by rw [hm3a _ (by cxx_omega), hm3 _ (by cxx_omega)])
      (fun d hd b hb => by
        rw [vectorData_unique hd hdB2] at hb; have := hdB2b b hb; rw [hm3a _ (by cxx_omega), hm3 _ (by cxx_omega)])
    have hdB3 : vectorData (M3.allocate (.struct [.struct [.indeterminate, .indeterminate, .indeterminate],
        .indeterminate])) (.loc M1.next ([] ++ [0])) dB2 := vectorData_frame hdB2 (fun b hb => by
      simp [Ptr.block] at hb; subst hb; rw [hm3a _ (by cxx_omega), hm3 _ (by cxx_omega)])
    refine wp_consequence (fun _ M4 h4 => ?_) (fun _ _ h => h.elim)
      (shl_correct M1.next [] M3.next [] ys 0 _ _ (Mem.wf_allocate hwf3 _) hB3 (Or.inl rfl)
        (by rw [mul_lit_toNat _ _ (by decide) (by rw [hmBn]; cxx_omega), hmBn, Nat.mul_div_cancel_left mm W_pos]; cxx_omega)
        (.struct [.indeterminate, .indeterminate, .indeterminate]) .indeterminate
        (by simp [Mem.read_loc, Mem.val_allocate]) (by cxx_omega)
        (fun d hd e => by rw [vectorData_unique hd hdB3] at e; have := hdB2b _ e; cxx_omega))
    obtain ⟨zBm, sBm, hBmt4, hBmw4, hBmv4, hB4, hk4, hfr4, -⟩ := h4
    have hwf4 := hk4.wf
    have hn4 := hk4.next_le
    have hf4 := hk4.val
    simp only [Mem.allocate_next] at hn4 hf4 hfr4
    have hsh : ∀ K : BitVec 64, K.toNat = W → (K * mB).toNat = W * mm := fun K hK => by
      rw [mul_lit_toNat _ _ hK (by rw [hmBn]; cxx_omega), hmBn]
    have hm4 : ∀ b, b < M3.next → M4.val b = M3.val b := fun b hb => by rw [hf4 b (by cxx_omega) (by cxx_omega), hm3a b hb]
    -- The objects so far, kept by any memory that keeps their blocks.
    have hAk : ∀ M : Mem, (∀ b, b < M1.next → M.val b = M1.val b) → bigIntAt M m.next [] zA 0 := fun M hM =>
      bigIntAt_congr hAt1 (hM _ (by cxx_omega))
        (fun d hd b hb => by rw [vectorData_unique hd hdA1] at hb; exact hM b (hdA1b b hb).2)
    have hBk : ∀ M : Mem, (∀ b, M1.next ≤ b → b < M2.next → M.val b = M2.val b) → bigIntAt M M1.next [] ys 0 :=
      fun M hM => bigIntAt_congr hBt2 (hM _ (by cxx_omega) (by cxx_omega))
        (fun d hd b hb => by rw [vectorData_unique hd hdB2] at hb; exact hM b (by have := hdB2b b hb; cxx_omega) (hdB2b b hb).2)
    obtain ⟨dBm, hdBm⟩ := vectorAt_data hBmt4.1
    have hdBmb : ∀ b, dBm.block = some b → M3.next < b ∧ b < M4.next := fun b hb =>
      ⟨hfr4 dBm hdBm b hb, vectorData_blk_lt hBmt4.1 hdBm hwf4 b hb⟩
    have hBmk : ∀ M : Mem, (∀ b, M3.next ≤ b → b < M4.next → M.val b = M4.val b) →
        bigIntAt M M3.next [] zBm sBm := fun M hM => bigIntAt_congr hBmt4 (hM _ (by cxx_omega) (by cxx_omega))
      (fun d hd b hb => by rw [vectorData_unique hd hdBm] at hb; exact hM b (by have := hdBmb b hb; cxx_omega) (hdBmb b hb).2)
    have hBmv : toInt zBm sBm = (value ys * 2 ^ (W * mm) : Nat) := by
      rw [hBmv4, hsh _ (by decide)]; simp [toInt]
    have hsBm : sBm = 0 := by
      rcases hBmw4.2.2 with h | h
      · exact h
      · exfalso
        have h1 : toInt zBm sBm = -(value zBm : Int) := by simp [toInt, h]
        rw [h1] at hBmv
        have : 0 < value ys * 2 ^ (W * mm) := Nat.mul_pos (by cxx_omega) (Nat.two_pow_pos _)
        cxx_omega
    subst hsBm
    have hzBm : value zBm = value ys * 2 ^ (W * mm) := by simp [toInt] at hBmv; exact_mod_cast hBmv
    have hA4 : bigIntAt M4 m.next [] zA 0 := hAk M4 (fun b hb => by rw [hm4 b (by cxx_omega), hm3 b (by cxx_omega), hm2 b hb])
    have hv3' : vectorAt 64 M3 (.loc M2.next []) ((List.replicate (mm + 1) (0#W)).map Storable.toVal) := by
      rw [List.map_replicate]; exact hv3
    have hq4 : ∀ M : Mem, (∀ b, M2.next ≤ b → b < M3.next → M.val b = M3.val b) →
        vectorAt 64 M (.loc M2.next []) ((List.replicate (mm + 1) (0#W)).map Storable.toVal) ∧
          vectorData M (.loc M2.next []) dq := fun M hM =>
      ⟨vectorAt_congr hv3' hdq (fun b hb => by simp [Ptr.block] at hb; subst hb; exact hM _ (by cxx_omega) (by cxx_omega))
        (fun b hb => hM b (by have := hdqb b hb; cxx_omega) (hdqb b hb).2),
       vectorData_frame hdq (fun b hb => by simp [Ptr.block] at hb; subst hb; exact hM _ (by cxx_omega) (by cxx_omega))⟩
    have hrep0 : ∀ p, limbAt (List.replicate (mm + 1) (0#W)) p = 0 := fun p => by
      simp [limbAt, List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl
    have hvx : value xs < 2 ^ (W * (ys.length + mm)) := by
      have := value_lt xs; rwa [show xs.length = ys.length + mm by cxx_omega] at this
    obtain ⟨hbtop, h2b⟩ := divisor_bounds ys hbne htop
    have h2bm : 2 ^ (W * (ys.length + mm)) ≤ 2 * (value ys * 2 ^ (W * mm)) := by
      rw [Nat.mul_add, Nat.pow_add, ← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ h2b
    refine wp_consequence (forall_and_of_rest (I := Core m M1 M2 M4 dq xs ys mm mm) ?_ ?_ ?_) (fun _ _ h => h.elim)
      (operator_ge_correct m.next [] M3.next [] zA zBm 0 0 M4 hwf4 hA4 hBmt4 hAw1 hBmw4)
    · intro M' hC
      obtain ⟨hwfC, hnC, hfC, zs0, qs0, hAC, hnzC, hstC, hqC, hdqC, hqlC, hq0C, hsumC, hltC⟩ := hC
      -- The lambda `digit_of_A` at `lb = M'.next`, holding `&A`.
      obtain ⟨M0, hw0⟩ := Mem.write_exists (M'.allocate (.struct [.indeterminate])) M'.next [0]
        (Storable.toVal (Ptr.loc m.next [])) .indeterminate (by simp [Mem.read_loc, Mem.val_allocate])
      refine ⟨M0, by simpa [Ptr.field_loc] using hw0, ?_⟩
      have hwf0 : M0.wf := Mem.wf_write (Mem.wf_allocate hwfC _) hw0
      have hn0 : M0.next = M'.next + 1 := by rw [Mem.write_next _ _ _ _ hw0]; simp
      have hf0 : ∀ b, b < M'.next → M0.val b = M'.val b := fun b hb => by
        rw [Mem.val_write_other _ _ _ _ _ _ hw0 (by cxx_omega)]; simp [Mem.val_allocate, show b ≠ M'.next by cxx_omega]
      have hl0 : M0.read (.loc M'.next [0]) = some (.ptr (.loc m.next [])) := Mem.read_write_same _ _ _ _ _ hw0
      obtain ⟨hovm, hmmi⟩ := ssub_small (a := mB) (b := 1#64) (by cxx_omega) (by decide)
      refine ⟨hovm, ?_⟩
      have hC0 : Core m M1 M2 M4 dq xs ys mm mm M0 := Core_frame ⟨hwfC, hnC, hfC, zs0, qs0, hAC, hnzC, hstC, hqC, hdqC,
        hqlC, hq0C, hsumC, hltC⟩ hwf0 (by cxx_omega) hf0
      have hm1i' : (mB - 1#64).toInt = (mm : Int) - 1 := by rw [hmmi, hmBi]; rfl
      refine wp_forever _ _ (fun i M => ∃ j : Nat, (j : Int) - 1 = i.toInt ∧ j ≤ mm ∧
          Core m M1 M2 M4 dq xs ys mm j M ∧ M0.next ≤ M.next ∧
          M.read (.loc M'.next [0]) = some (.ptr (.loc m.next [])) ∧
          (∀ d, vectorData M (.loc m.next ([] ++ [0])) d → d.block ≠ some M'.next))
        (fun i _ => (i.toInt + 1).toNat) _ _ M0 ⟨mm, by rw [hm1i'], Nat.le_refl _, hC0, Nat.le_refl _, hl0,
          fun d hd e => ?_⟩ (fun i M hI => ?_)
      · obtain ⟨_, _, _, _, _, _, hd', _⟩ := hC0
        have hd' : vectorData M' (.loc m.next ([] ++ [0])) d := vectorData_frame hd (fun b hb => by
          simp [Ptr.block] at hb; subst hb; exact (hf0 _ (Mem.blk_lt_of_read hwfC hAC.2)).symm)
        have := vectorData_blk_lt hAC.1 hd' hwfC _ e; cxx_omega
      obtain ⟨j, hj, hjm, hCj, hn0M, hlM, hlbM⟩ := hI
      cxx_vcgen [Cpp.yabil.bigint.BigInt.raw_data]
      refine ⟨fun hle => ?_, fun hle => ?_⟩
      · -- The loop is done (`i = -1`): `remove_trailing_zeros(q)`, `return {q, A.raw_data()}`, the destructors.
        have hj0 : j = 0 := by
          have : i.toInt < 0 := by
            have h := hle; simp only [BitVec.sle, decide_eq_false_iff_not, BitVec.toInt_zero] at h; cxx_omega
          cxx_omega
        subst hj0
        obtain ⟨hC1, hC2, hC3, zs, qs, hA, hnz, hst, hq, hdq, hql, hq0, hsum, hlt⟩ := hCj
        simp only [Nat.mul_zero, Nat.pow_zero, Nat.mul_one] at hlt
        have hAM : m.next < M.next := Mem.blk_lt_of_read hC1 hA.2
        obtain ⟨dA, hdA⟩ := vectorAt_data hA.1
        have hdAl : ∀ b, dA.block = some b → b < M.next := vectorData_blk_lt hA.1 hdA hC1
        have hdAq : ∀ b, dA.block = some b → (dq.block ≠ some b ∧ b ≠ M2.next) := fun b hb => by
          rcases hst dA hdA b hb with h | h
          · exact ⟨fun e => by have := hdqb b e; cxx_omega, by cxx_omega⟩
          · exact ⟨fun e => by have := hdqb b e; cxx_omega, by cxx_omega⟩
        refine wp_consequence (fun _ Q1 h1 => ?_) (fun _ _ h => h.elim)
          (remove_trailing_zeros_correct (.loc M2.next []) qs M hC1 hq)
        obtain ⟨qs', hq1, hvq1, hnq1, -, hkQ1, hdq1, -⟩ := h1
        have hwfQ1 := hkQ1.wf
        have hnQ1 := hkQ1.next_le
        have hfQ1 := OperatorPlusProofs.vectorBlocks_val hkQ1
        have hQ1k : ∀ b, b < M.next → b ≠ M2.next → dq.block ≠ some b → Q1.val b = M.val b := fun b hb h1 h2 =>
          hfQ1 b hb (by simp [Ptr.block]; cxx_omega) (fun d hd e => by rw [vectorData_unique hd hdq] at e; exact h2 e)
        have hdq1' : vectorData Q1 (.loc M2.next []) dq := hdq1 dq hdq
        have hAQ1 : bigIntAt Q1 m.next [] zs 0 := bigIntAt_congr hA (hQ1k _ hAM (by cxx_omega) (fun e => by
            have := hdqb _ e; cxx_omega))
          (fun d hd b hb => by
            rw [vectorData_unique hd hdA] at hb
            exact hQ1k b (hdAl b hb) (hdAq b hb).2 (hdAq b hb).1)
        have hrbQ1 : Q1.val rb = m.val rb := by
          rw [hQ1k _ (by cxx_omega) (by cxx_omega) (fun e => by have := hdqb _ e; cxx_omega),
            hC3 rb (by cxx_omega) (by cxx_omega) (fun e => by have := hdqb _ e; cxx_omega), hm4 rb (by cxx_omega),
            hm3 rb (by cxx_omega), hm2 rb (by cxx_omega), hm1 rb hrb]
        refine wp_consequence (fun _ Q2 h2 => ?_) (fun _ _ h => h.elim)
          (pair_ctor_refs_correct rb rp (.loc M2.next []) ((Ptr.loc m.next []).field 0) (qs'.map Storable.toVal)
            (zs.map Storable.toVal) Q1 hwfQ1 v0 v1 (by rw [Mem.read_of_val_eq hrbQ1]; exact hret) hq1 hAQ1.1
            (by simp [Ptr.field_loc, Ptr.block]; cxx_omega)
            (fun d hd e => by
              have hd' : vectorData Q1 (.loc m.next ([] ++ [0])) d := hd
              have hdA1 : vectorData Q1 (.loc m.next ([] ++ [0])) dA := vectorData_frame hdA (fun b hb => by
                simp [Ptr.block] at hb; subst hb
                exact hQ1k _ hAM (by cxx_omega) (fun e => by have := hdqb _ e; cxx_omega))
              rw [vectorData_unique hd' hdA1] at e
              rcases hst dA hdA _ e with h | h <;> cxx_omega))
        obtain ⟨hr0, hr1, hwfQ2, hnQ2, hfQ2, hfr0, hfr1, hap2⟩ := h2
        -- The memories after `return`: frees of `digit_of_A`, `B_m`, `q`, `B`, `A`.
        have hM'M : M'.next < M.next := by cxx_omega
        have hQ2M : ∀ b, b < M.next → b ≠ rb → b ≠ M2.next → dq.block ≠ some b → Q2.val b = M.val b :=
          fun b hb h1 h2 h3 => by rw [hfQ2 b (by cxx_omega) h1, hQ1k b hb h2 h3]
        have hQ2M4 : ∀ b, M1.next ≤ b → b < M4.next → b ≠ M2.next → dq.block ≠ some b → Q2.val b = M4.val b :=
          fun b h0 hb h2 h3 => by rw [hQ2M b (by cxx_omega) (by cxx_omega) h2 h3, hC3 b hb (by cxx_omega) h3]
        refine ⟨by
            rw [hQ2M _ hM'M (by cxx_omega) (by cxx_omega) (fun e => by have := hdqb _ e; cxx_omega)]
            exact Mem.val_isSome_of_read hlM, ?_⟩
        have hwfR1 : (Q2.deallocate M'.next).wf := Mem.wf_deallocate hwfQ2 (by cxx_omega)
        generalize hR1e : Q2.deallocate M'.next = R1 at hwfR1 ⊢
        have hR1k : ∀ b, b ≠ M'.next → R1.val b = Q2.val b := fun b hb => by
          rw [← hR1e]; simp [Mem.val_deallocate, hb]
        have hnR1 : R1.next = Q2.next := by rw [← hR1e]; rfl
        -- `~BigInt()` of `B_m`.
        have hR1M4 : ∀ b, M3.next ≤ b → b < M4.next → R1.val b = M4.val b := fun b h1 h2 => by
          rw [hR1k b (by cxx_omega), hQ2M4 b (by cxx_omega) h2 (by cxx_omega) (fun e => by have := hdqb _ e; cxx_omega)]
        have hBmR1 : bigIntAt R1 M3.next [] zBm 0 := hBmk R1 hR1M4
        have hdBmR1 : vectorData R1 (.loc M3.next ([] ++ [0])) dBm := vectorData_frame hdBm (fun b hb => by
          simp [Ptr.block] at hb; subst hb; exact hR1M4 _ (by cxx_omega) (by cxx_omega))
        refine wp_consequence (fun _ m' h => ?_) (fun _ _ h => h) (dtor_free_temp hwfR1 hBmR1
          (fun d hd e => by rw [vectorData_unique hd hdBmR1] at e; have := hdBmb _ e; cxx_omega)
          (fun M' => M'.wf ∧ M'.next = R1.next ∧ ∀ b, b ≠ M3.next →
            (∀ d, vectorData R1 (.loc M3.next ([] ++ [0])) d → d.block ≠ some b) → M'.val b = R1.val b) _
          (fun M' h1 h2 h3 => ⟨h1, h2, h3⟩))
        obtain ⟨hisR2, hwfR2, hnR2, hfR2⟩ := h
        refine ⟨hisR2, ?_⟩
        generalize m'.deallocate M3.next = R2 at hwfR2 hnR2 hfR2 ⊢
        have hR2k : ∀ b, b ≠ M3.next → dBm.block ≠ some b → R2.val b = R1.val b := fun b h1 h2 =>
          hfR2 b h1 (fun d hd e => by rw [vectorData_unique hd hdBmR1] at e; exact h2 e)
        -- `~vector()` of `q`.
        have hR2Q1 : ∀ b, b < Q1.next → b ≠ M3.next → b ≠ M'.next → b ≠ rb → dBm.block ≠ some b →
            R2.val b = Q1.val b := fun b hb h1 h2 h3 h4 => by
          rw [hR2k b h1 h4, hR1k b h2, hfQ2 b hb h3]
        have hqR2 : vectorAt 64 R2 (.loc M2.next []) (qs'.map Storable.toVal) := vectorAt_congr hq1 hdq1'
          (fun b hb => by
            simp [Ptr.block] at hb; subst hb
            exact hR2Q1 _ (by cxx_omega) (by cxx_omega) (by cxx_omega) (by cxx_omega) (fun e => by have := hdBmb _ e; cxx_omega))
          (fun b hb => by
            have := hdqb b hb
            exact hR2Q1 b (by cxx_omega) (by cxx_omega) (by cxx_omega) (by cxx_omega) (fun e => by have := hdBmb _ e; cxx_omega))
        have hdqR2 : vectorData R2 (.loc M2.next []) dq := vectorData_frame hdq1' (fun b hb => by
          simp [Ptr.block] at hb; subst hb
          exact hR2Q1 _ (by cxx_omega) (by cxx_omega) (by cxx_omega) (by cxx_omega) (fun e => by have := hdBmb _ e; cxx_omega))
        refine wp_consequence (fun _ m' h => ?_) (fun _ _ h => h) (vdtor_free_temp hwfR2 hqR2
          (fun M' => M'.wf ∧ M'.next = R2.next ∧ ∀ b, b ≠ M2.next →
            (∀ d, vectorData R2 (.loc M2.next []) d → d.block ≠ some b) → M'.val b = R2.val b) _
          (fun M' h1 h2 h3 => ⟨h1, h2, h3⟩))
        obtain ⟨hisR3, hwfR3, hnR3, hfR3⟩ := h
        refine ⟨hisR3, ?_⟩
        generalize m'.deallocate M2.next = R3 at hwfR3 hnR3 hfR3 ⊢
        have hR3k : ∀ b, b ≠ M2.next → dq.block ≠ some b → R3.val b = R2.val b := fun b h1 h2 =>
          hfR3 b h1 (fun d hd e => by rw [vectorData_unique hd hdqR2] at e; exact h2 e)
        have hR3Q1 : ∀ b, b < Q1.next → b ≠ M3.next → b ≠ M'.next → b ≠ rb → b ≠ M2.next → dBm.block ≠ some b →
            dq.block ≠ some b → R3.val b = Q1.val b := fun b hb h1 h2 h3 h4 h5 h6 => by
          rw [hR3k b h4 h6, hR2Q1 b hb h1 h2 h3 h5]
        -- `~BigInt()` of `B`.
        have hR3M2 : ∀ b, M1.next ≤ b → b < M2.next → R3.val b = M2.val b := fun b h1 h2 => by
          rw [hR3Q1 b (by cxx_omega) (by cxx_omega) (by cxx_omega) (by cxx_omega) (by cxx_omega)
              (fun e => by have := hdBmb _ e; cxx_omega) (fun e => by have := hdqb _ e; cxx_omega),
            hQ1k b (by cxx_omega) (by cxx_omega) (fun e => by have := hdqb _ e; cxx_omega),
            hC3 b (by cxx_omega) (by cxx_omega) (fun e => by have := hdqb _ e; cxx_omega), hm4 b (by cxx_omega), hm3 b h2]
        have hBR3 : bigIntAt R3 M1.next [] ys 0 := hBk R3 hR3M2
        have hdBR3 : vectorData R3 (.loc M1.next ([] ++ [0])) dB2 := vectorData_frame hdB2 (fun b hb => by
          simp [Ptr.block] at hb; subst hb; exact hR3M2 _ (by cxx_omega) (by cxx_omega))
        refine wp_consequence (fun _ m' h => ?_) (fun _ _ h => h) (dtor_free_temp hwfR3 hBR3
          (fun d hd e => by rw [vectorData_unique hd hdBR3] at e; have := hdB2b _ e; cxx_omega)
          (fun M' => M'.wf ∧ M'.next = R3.next ∧ ∀ b, b ≠ M1.next →
            (∀ d, vectorData R3 (.loc M1.next ([] ++ [0])) d → d.block ≠ some b) → M'.val b = R3.val b) _
          (fun M' h1 h2 h3 => ⟨h1, h2, h3⟩))
        obtain ⟨hisR4, hwfR4, hnR4, hfR4⟩ := h
        refine ⟨hisR4, ?_⟩
        generalize m'.deallocate M1.next = R4 at hwfR4 hnR4 hfR4 ⊢
        have hR4k : ∀ b, b ≠ M1.next → dB2.block ≠ some b → R4.val b = R3.val b := fun b h1 h2 =>
          hfR4 b h1 (fun d hd e => by rw [vectorData_unique hd hdBR3] at e; exact h2 e)
        -- `~BigInt()` of `A`.
        have hR4Q1 : ∀ b, b < Q1.next → (b < M1.next ∨ M4.next ≤ b) → b ≠ M'.next → b ≠ rb →
            b ≠ M1.next → R4.val b = Q1.val b := fun b hb h0 h2 h3 h4 => by
          rw [hR4k b h4 (fun e => by have := hdB2b _ e; cxx_omega),
            hR3Q1 b hb (by cxx_omega) h2 h3 (by cxx_omega) (fun e => by have := hdBmb _ e; cxx_omega)
              (fun e => by have := hdqb _ e; cxx_omega)]
        have hdAM' : dA.block ≠ some M'.next := hlbM dA hdA
        have hAR4 : bigIntAt R4 m.next [] zs 0 := bigIntAt_congr hAQ1
          (hR4Q1 _ (by cxx_omega) (by cxx_omega) (by cxx_omega) (by cxx_omega) (by cxx_omega))
          (fun d hd b hb => by
            have hdA1 : vectorData Q1 (.loc m.next ([] ++ [0])) dA := vectorData_frame hdA (fun b hb => by
              simp [Ptr.block] at hb; subst hb
              exact hQ1k _ hAM (by cxx_omega) (fun e => by have := hdqb _ e; cxx_omega))
            rw [vectorData_unique hd hdA1] at hb
            have hbl := hdAl b hb
            have hne : b ≠ M'.next := fun e => hdAM' (e ▸ hb)
            rcases hst dA hdA b hb with h | h
            · exact hR4Q1 b (by cxx_omega) (by cxx_omega) hne (by cxx_omega) (by cxx_omega)
            · exact hR4Q1 b (by cxx_omega) (by cxx_omega) hne (by cxx_omega) (by cxx_omega))
        have hdAR4 : vectorData R4 (.loc m.next ([] ++ [0])) dA := vectorData_frame hdA (fun b hb => by
          simp [Ptr.block] at hb; subst hb
          rw [hR4Q1 _ (by cxx_omega) (by cxx_omega) (by cxx_omega) (by cxx_omega) (by cxx_omega)]
          exact hQ1k _ hAM (by cxx_omega) (fun e => by have := hdqb _ e; cxx_omega))
        refine wp_consequence (fun _ m' h => ?_) (fun _ _ h => h) (dtor_free_temp hwfR4 hAR4
          (fun d hd e => by
            rw [vectorData_unique hd hdAR4] at e
            rcases hst dA hdA _ e with h | h <;> cxx_omega)
          (fun M' => M'.wf ∧ M'.next = R4.next ∧ ∀ b, b ≠ m.next →
            (∀ d, vectorData R4 (.loc m.next ([] ++ [0])) d → d.block ≠ some b) → M'.val b = R4.val b) _
          (fun M' h1 h2 h3 => ⟨h1, h2, h3⟩))
        obtain ⟨hisR5, hwfR5, hnR5, hfR5⟩ := h
        refine ⟨hisR5, ?_⟩
        generalize m'.deallocate m.next = R5 at hwfR5 hnR5 hfR5 ⊢
        -- The result pair and the post.
        have hR5Q2 : ∀ b, (b < m.next ∨ Q1.next ≤ b) → R5.val b = Q2.val b := fun b hb => by
          rw [hfR5 b (by cxx_omega) (fun d hd e => by
              rw [vectorData_unique hd hdAR4] at e; have := hdAl _ e
              rcases hst dA hdA _ e with h | h <;> cxx_omega),
            hR4k b (by cxx_omega) (fun e => by have := hdB2b _ e; cxx_omega),
            hR3k b (by cxx_omega) (fun e => by have := hdqb _ e; cxx_omega),
            hR2k b (by cxx_omega) (fun e => by have := hdBmb _ e; cxx_omega),
            hR1k b (by cxx_omega)]
        have hR5k : ∀ b, b < m.next → b ≠ rb → R5.val b = m.val b := fun b hb h1 => by
          rw [hR5Q2 b (Or.inl hb), hfQ2 b (by cxx_omega) h1,
            hQ1k b (by cxx_omega) (by cxx_omega) (fun e => by have := hdqb _ e; cxx_omega),
            hC3 b (by cxx_omega) (by cxx_omega) (fun e => by have := hdqb _ e; cxx_omega), hm4 b (by cxx_omega), hm3 b (by cxx_omega),
            hm2 b (by cxx_omega), hm1 b hb]
        have hres : ∀ k (l : List Val), vectorAt 64 Q2 (.loc rb (rp ++ [k])) l →
            (∀ d, vectorData Q2 (.loc rb (rp ++ [k])) d → ∀ b, d.block = some b → Q1.next ≤ b) →
            vectorAt 64 R5 (.loc rb (rp ++ [k])) l := fun k l h hfr => by
          obtain ⟨d, hd⟩ := vectorAt_data h
          exact vectorAt_congr h hd (fun b hb => by simp [Ptr.block] at hb; subst hb; exact hR5Q2 _ (Or.inl hrb))
            (fun b hb => hR5Q2 b (Or.inr (hfr d hd b hb)))
        have hfresh : ∀ k, (∀ d, vectorData Q2 (.loc rb (rp ++ [k])) d → ∀ b, d.block = some b → Q1.next ≤ b) →
            ∀ d, vectorData R5 (.loc rb (rp ++ [k])) d → ∀ b, d.block = some b → m.next ≤ b := fun k hfr d hd b hb => by
          have hd2 : vectorData Q2 (.loc rb (rp ++ [k])) d := vectorData_frame hd (fun b' hb' => by
            simp [Ptr.block] at hb'; subst hb'; exact (hR5Q2 _ (Or.inl hrb)).symm)
          have := hfr d hd2 b hb
          cxx_omega
        exact ⟨qs', zs, hres 0 _ hr0 hfr0, hres 1 _ hr1 hfr1, by rw [hvq1]; exact hsum.symm, hlt, hnq1, hwfR5,
          by cxx_omega, hR5k, length_le_of_value_lt_pow zs hnz _ (Nat.lt_of_lt_of_le hlt (Nat.le_of_lt (value_lt ys))),
          hfresh 0 hfr0, hfresh 1 hfr1, hap2.frame (hR5Q2 _ (Or.inl hrb))⟩
      have hi0 : 0 ≤ i.toInt := by simpa [BitVec.sle] using hle
      have hj1 : 1 ≤ j := by cxx_omega
      have hiN : (i.toNat : Int) = (j : Int) - 1 := by rw [toNat_of_toInt_nonneg i hi0]; cxx_omega
      obtain ⟨hC1, hC2, hC3, zs, qs, hA, hnz, hst, hqv, hdq, hql, hq0, hsum, hlt⟩ := hCj
      have hBM : bigIntAt M M1.next [] ys 0 := hBk M (fun b hb1 hb2 => by
        rw [hC3 b (by cxx_omega) (by cxx_omega) (fun e => by have := hdqb b e; cxx_omega), hm4 b (by cxx_omega), hm3 b hb2])
      obtain ⟨dBM, hdBM⟩ := vectorAt_data hBM.1
      obtain ⟨hov1, hv1⟩ := sadd_small (a := BitVec.ofNat 64 ys.length) (b := i) (by cxx_omega) (by cxx_omega)
      refine ⟨hov1, ?_⟩
      refine digit_of_A_correct M'.next [] m.next [] zs 0 M hlM hA _ _ _ ?_
      refine ⟨by decide, by decide, hov1, ?_⟩
      obtain ⟨hov2, hv2⟩ := ssub_small (a := BitVec.ofNat 64 ys.length + i) (b := 1#64) (by cxx_omega) (by decide)
      refine ⟨hov2, ?_⟩
      refine digit_of_A_correct M'.next [] m.next [] zs 0 M hlM hA _ _ _ ?_
      obtain ⟨hov3, hv3⟩ := ssub_small (a := BitVec.ofNat 64 ys.length) (b := 1#64) (by cxx_omega) (by decide)
      refine ⟨hov3, ?_⟩
      have hn1N : (BitVec.ofNat 64 ys.length - 1#64).toNat = ys.length - 1 := by
        rw [BitVec.toNat_sub]
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by cxx_omega : ys.length < 2 ^ 64)]
        cxx_omega
      simp only [Ptr.field_loc]
      refine wp_vector_index hBM.1 _ (by simp; cxx_omega) _ _ (fun d hd => ?_)
      rw [vectorData_unique hd hdBM, hn1N]
      refine ⟨_, read_offset_arrayAt (vectorAt_arrayAt hBM.1 hdBM hpos) _ (by cxx_omega), _, Storable.ofVal_toVal _,
        ?_, ?_⟩
      · intro h0
        have := congrArg BitVec.toNat h0
        have hl1 := ys[ys.length - 1].isLt
        have hl2 : 2 ^ W ≤ 2 ^ (2 * W) := Nat.pow_le_pow_right (by decide) (by cxx_omega)
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by cxx_omega)] at this
        rw [← hlast] at this; simp at this; have := Nat.two_pow_pos (W - 1); cxx_omega
      refine wp_qhat hC1 _ _ _ _ (by decide) _ (by decide) _ _ (fun q M2' hq hwf2' hn2' hf2' hs0 hs1 => ?_)
      simp only [Mem.allocate_next, Mem.deallocate_next]
      refine ⟨hs1, ?_⟩
      have hiW : i.toNat = j - 1 := by cxx_omega
      have hAM : m.next < M.next := Mem.blk_lt_of_read hC1 hA.2
      have hB1M : M1.next < M.next := by cxx_omega
      -- The three temporaries `__t38 = M2'.next`, `__t39 = + 1`, `__t40 = + 2`; `BigInt(q_i)` in `__t40`.
      refine wp_consequence (fun _ N1 h1 => ?_) (fun _ _ h => h.elim)
        (ctor_dw_correct _ [] q 0 (Or.inl rfl) _ (by cxx_wf)
          (.struct [.indeterminate, .indeterminate, .indeterminate]) .indeterminate
          (by simp [Mem.read_loc, Mem.val_allocate]))
      obtain ⟨x40, s40, hT40, hT40w, hT40v, hwfN1, hnN1, hfN1, hfrN1, -⟩ := h1
      simp only [Mem.allocate_next, Mem.deallocate_next] at hnN1 hfN1 hfrN1
      have hN1M : ∀ b, b < M.next → N1.val b = M.val b := fun b hb => by
        rw [hfN1 b (by cxx_omega) (by cxx_omega)]
        simp [Mem.val_allocate, show b ≠ M2'.next by cxx_omega, show b ≠ M2'.next + 1 by cxx_omega,
          show b ≠ M2'.next + 1 + 1 by cxx_omega, show b ≠ M.next + 1 by cxx_omega, hf2' b hb]
      -- `M` keeps `B` and `B_m`.
      have hMB : ∀ b, M1.next ≤ b → b < M2.next → M.val b = M2.val b := fun b h1 h2 => by
        rw [hC3 b (by cxx_omega) (by cxx_omega) (fun e => by have := hdqb b e; cxx_omega), hm4 b (by cxx_omega), hm3 b h2]
      have hBdk : ∀ N : Mem, N.val M1.next = M2.val M1.next →
          ∀ d, vectorData N (.loc M1.next ([] ++ [0])) d → d = dB2 := fun N hN d hd =>
        vectorData_unique (vectorData_frame hd (fun b hb => by simp [Ptr.block] at hb; subst hb; exact hN.symm)) hdB2
      have hBN1 : bigIntAt N1 M1.next [] ys 0 := hBk N1 (fun b h1 h2 => by rw [hN1M b (by cxx_omega), hMB b h1 h2])
      have hvx40 : value x40 = q.toNat := by
        rw [← natAbs_toInt x40 s40, hT40v]; simp [signed]
      have hx40l : x40.length ≤ 2 := length_le_of_value_lt_pow x40 hT40w.1 2 (by
        rw [hvx40]; have := q.isLt; rwa [show W * 2 = 2 * W by cxx_omega])
      -- `BigInt(q_i) * B` in `__t39`.
      refine wp_consequence (fun _ N2 h2 => ?_) (fun _ _ h => h.elim)
        (operator_mul_correct _ [] M1.next [] _ [] x40 ys s40 0 N1 hwfN1 hT40 hBN1 hT40w.2.2 (Or.inl rfl)
          (by cxx_omega) (by cxx_omega) (.struct [.indeterminate, .indeterminate, .indeterminate]) .indeterminate
          (by rw [Mem.read_loc, hfN1 _ (by cxx_omega) (by cxx_omega)]; simp [Mem.val_allocate]) (by cxx_omega) (by cxx_omega)
          (fun d hd e => by have := hfrN1 d hd _ e; cxx_omega)
          (fun d hd e => by
            rw [hBdk N1 (by rw [hN1M _ (by cxx_omega), hMB _ (by cxx_omega) (by cxx_omega)]) d hd] at e
            have := hdB2b _ e; cxx_omega))
      obtain ⟨zP, sP, hP2, hPw, hPv, hT40_2, hB2', hwfN2, hnN2, hfN2, hfrN2, -⟩ := h2
      have hPv' : toInt zP sP = ((q.toNat * value ys : Nat) : Int) := by
        rw [hPv, hT40v]; simp [signed, toInt]
      have hvzP : value zP = q.toNat * value ys := by
        have := congrArg Int.natAbs hPv'; rwa [natAbs_toInt, Int.natAbs_natCast] at this
      have hqlt : q.toNat < 2 ^ W := by
        rw [hq]; exact Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt (Nat.two_pow_pos W) Nat.one_pos)
      have hzPl : zP.length ≤ ys.length + 1 := length_le_of_value_lt_pow zP hPw.1 _ (by
        rw [hvzP, Nat.mul_add, Nat.pow_add, Nat.mul_one, Nat.mul_comm (2 ^ (W * ys.length))]
        exact Nat.mul_lt_mul_of_lt_of_le hqlt (Nat.le_of_lt (value_lt ys)) (Nat.two_pow_pos _))
      have hshi : ∀ K : BitVec 64, K.toNat = W → (K * i).toNat = W * (j - 1) := fun K hK => by
        rw [mul_lit_toNat _ _ hK (by rw [hiW]; have := Nat.mul_le_mul_right (j - 1) hW64; cxx_omega), hiW]
      -- `(BigInt(q_i) * B) << (digit_bit_size * i)` in `__t38`.
      refine wp_consequence (fun _ N3 h3 => ?_) (fun _ _ h => h.elim)
        (shl_correct _ [] _ [] zP sP _ N2 hwfN2 hP2 hPw.2.2
          (by rw [hshi _ (by decide), Nat.mul_div_cancel_left _ W_pos]; cxx_omega)
          (.struct [.indeterminate, .indeterminate, .indeterminate]) .indeterminate
          (by rw [Mem.read_loc, hfN2 _ (by cxx_omega) (by cxx_omega), hfN1 _ (by cxx_omega) (by cxx_omega)]; simp [Mem.val_allocate])
          (by cxx_omega) (fun d hd e => by have := hfrN2 d hd _ e; cxx_omega))
      obtain ⟨zT, sT, hT3, hTw, hTv, hP3, hkN3, hfrN3, -⟩ := h3
      have hwfN3 := hkN3.wf
      have hnN3 := hkN3.next_le
      have hfN3 := hkN3.val
      have hN3M : ∀ b, b < M.next → N3.val b = M.val b := fun b hb => by
        rw [hfN3 b (by cxx_omega) (by cxx_omega), hfN2 b (by cxx_omega) (by cxx_omega), hN1M b hb]
      obtain ⟨dA, hdA⟩ := vectorAt_data hA.1
      have hdAl : ∀ b, dA.block = some b → b < M.next := vectorData_blk_lt hA.1 hdA hC1
      have hdAn : ∀ b, dA.block = some b → m.next < b := fun b hb => by
        rcases hst dA hdA b hb with h | h <;> cxx_omega
      have hA3 : bigIntAt N3 m.next [] zs 0 := bigIntAt_congr hA (hN3M _ hAM)
        (fun d hd b hb => by rw [vectorData_unique hd hdA] at hb; exact hN3M b (hdAl b hb))
      have hdA3 : vectorData N3 (.loc m.next ([] ++ [0])) dA := vectorData_frame hdA (fun b hb => by
        simp [Ptr.block] at hb; subst hb; exact hN3M _ hAM)
      obtain ⟨dT, hdT⟩ := vectorAt_data hT3.1
      have hdTb : ∀ b, dT.block = some b → N2.next ≤ b ∧ b < N3.next := fun b hb =>
        ⟨hfrN3 dT hdT b hb, vectorData_blk_lt hT3.1 hdT hwfN3 b hb⟩
      -- The value subtracted: `q_i B 2^(W i)`.
      obtain ⟨S, hS⟩ : ∃ S, S = value ys * 2 ^ (W * (j - 1)) := ⟨_, rfl⟩
      have hSpos : 0 < S := by rw [hS]; exact Nat.mul_pos (by cxx_omega) (Nat.two_pow_pos _)
      have hTv' : toInt zT sT = ((q.toNat * S : Nat) : Int) := by
        rw [hTv, hPv', hshi _ (by decide), hS]; simp [Int.natCast_mul, Int.natCast_pow, Int.mul_assoc]
      have hvzT : value zT = q.toNat * S := by
        have := congrArg Int.natAbs hTv'; rwa [natAbs_toInt, Int.natAbs_natCast] at this
      have hSlt : S < 2 ^ (W * (ys.length + (j - 1))) := by
        rw [hS, Nat.mul_add, Nat.pow_add]
        exact Nat.mul_lt_mul_of_pos_right (value_lt ys) (Nat.two_pow_pos _)
      have hzTl : zT.length ≤ ys.length + (j - 1) + 1 := length_le_of_value_lt_pow zT hTw.1 _ (by
        rw [hvzT, Nat.mul_add, Nat.pow_add, Nat.mul_one, Nat.mul_comm (2 ^ (W * (ys.length + (j - 1))))]
        exact Nat.mul_lt_mul_of_lt_of_le hqlt (Nat.le_of_lt hSlt) (Nat.two_pow_pos _))
      have hzsl : zs.length ≤ ys.length + j := length_le_of_value_lt_pow zs hnz _ (by
        rw [Nat.mul_add, Nat.pow_add]
        exact Nat.lt_of_lt_of_le hlt (Nat.mul_le_mul_right _ (Nat.le_of_lt (value_lt ys))))
      -- `A -= …`.
      refine wp_consequence (fun _ N4 h4 => ?_) (fun _ _ h => h.elim)
        (sub_assign_correct m.next [] _ [] zs zT 0 sT N3 hwfN3 hA3 hT3 ⟨hnz, fun _ => rfl, Or.inl rfl⟩ hTw
          (by cxx_omega) (by cxx_omega) (by cxx_omega)
          (fun d hd e => by rw [vectorData_unique hd hdA3] at e; have := hdAn _ e; cxx_omega)
          (fun d hd e => by rw [vectorData_unique hd hdA3] at e; have := hdAl _ e; cxx_omega)
          (fun d hd e => by rw [vectorData_unique hd hdT] at e; have := (hdTb _ e).1; cxx_omega)
          (fun d1 d2 h1 h2 b e1 e2 => by
            rw [vectorData_unique h1 hdA3] at e1; rw [vectorData_unique h2 hdT] at e2
            have := hdAl _ e1; have := (hdTb _ e2).1; cxx_omega))
      obtain ⟨-, zA4, sA4, hA4', hAw4, hAv4, hwfN4, hnN4, hfN4, hstN4, -⟩ := h4
      have hN4k : ∀ b, b < N3.next → b ≠ m.next → dA.block ≠ some b → N4.val b = N3.val b := fun b hb h1 h2 =>
        hfN4 b hb h1 (fun d hd e => by rw [vectorData_unique hd hdA3] at e; exact h2 e)
      have hdAM : ∀ b, dA.block = some b → b < M.next := hdAl
      -- `~BigInt()` of `__t38`, `__t39`, `__t40`.
      have hT4 : bigIntAt N4 M2'.next [] zT sT := bigIntAt_congr hT3
        (hN4k _ (by cxx_omega) (by cxx_omega) (fun e => by have := hdAl _ e; cxx_omega))
        (fun d hd b hb => by
          rw [vectorData_unique hd hdT] at hb; have := hdTb b hb
          exact hN4k b (by cxx_omega) (by cxx_omega) (fun e => by have := hdAl _ e; cxx_omega))
      have hdT4 : vectorData N4 (.loc M2'.next ([] ++ [0])) dT := vectorData_frame hdT (fun b hb => by
        simp [Ptr.block] at hb; subst hb; exact hN4k _ (by cxx_omega) (by cxx_omega) (fun e => by have := hdAl _ e; cxx_omega))
      refine dtor_free_temp hwfN4 hT4
        (fun d hd e => by rw [vectorData_unique hd hdT4] at e; have := (hdTb _ e).1; cxx_omega) _ _
        (fun N5 hwfN5 hnN5 hfN5 => ?_)
      have hN5k : ∀ b, b ≠ M2'.next → dT.block ≠ some b → N5.val b = N4.val b :=
        fun b h1 h2 => hfN5 b h1 (fun d hd e => by rw [vectorData_unique hd hdT4] at e; exact h2 e)
      have hch2 : ∀ b, b < N2.next → b ≠ M2'.next → b ≠ m.next → dA.block ≠ some b →
          N5.val b = N2.val b := fun b hb h1 h2 h3 => by
        rw [hN5k b h1 (fun e => by have := (hdTb _ e).1; cxx_omega), hN4k b (by cxx_omega) h2 h3, hfN3 b hb h1]
      obtain ⟨dP, hdP⟩ := vectorAt_data hP2.1
      have hdPb : ∀ b, dP.block = some b → N1.next ≤ b ∧ b < N2.next := fun b hb =>
        ⟨hfrN2 dP hdP b hb, vectorData_blk_lt hP2.1 hdP hwfN2 b hb⟩
      have hP5 : bigIntAt N5 (M2'.next + 1) [] zP sP := bigIntAt_congr hP2
        (hch2 _ (by cxx_omega) (by cxx_omega) (by cxx_omega) (fun e => by have := hdAl _ e; cxx_omega))
        (fun d hd b hb => by
          rw [vectorData_unique hd hdP] at hb; have := hdPb b hb
          exact hch2 b (by cxx_omega) (by cxx_omega) (by cxx_omega) (fun e => by have := hdAl _ e; cxx_omega))
      have hdP5 : vectorData N5 (.loc (M2'.next + 1) ([] ++ [0])) dP :=
        vectorData_frame hdP (fun b hb => by
          simp [Ptr.block] at hb; subst hb
          exact hch2 _ (by cxx_omega) (by cxx_omega) (by cxx_omega) (fun e => by have := hdAl _ e; cxx_omega))
      refine dtor_free_temp hwfN5 hP5
        (fun d hd e => by rw [vectorData_unique hd hdP5] at e; have := (hdPb _ e).1; cxx_omega) _ _
        (fun N6 hwfN6 hnN6 hfN6 => ?_)
      have hN6k : ∀ b, b ≠ M2'.next + 1 → dP.block ≠ some b →
          N6.val b = N5.val b := fun b h1 h2 =>
        hfN6 b h1 (fun d hd e => by rw [vectorData_unique hd hdP5] at e; exact h2 e)
      have hch1 : ∀ b, b < N1.next → b ≠ M2'.next → b ≠ M2'.next + 1 → b ≠ m.next → dA.block ≠ some b →
          N6.val b = N1.val b := fun b hb h1 h2 h3 h4 => by
        rw [hN6k b h2 (fun e => by have := (hdPb _ e).1; cxx_omega), hch2 b (by cxx_omega) h1 h3 h4, hfN2 b hb h2]
      obtain ⟨d40, hd40⟩ := vectorAt_data hT40.1
      have hd40b : ∀ b, d40.block = some b → M2'.next + 1 + 1 + 1 ≤ b ∧ b < N1.next := fun b hb =>
        ⟨hfrN1 d40 hd40 b hb, vectorData_blk_lt hT40.1 hd40 hwfN1 b hb⟩
      have hT406 : bigIntAt N6 (M2'.next + 1 + 1) [] x40 s40 := bigIntAt_congr hT40
        (hch1 _ (by cxx_omega) (by cxx_omega) (by cxx_omega) (by cxx_omega) (fun e => by have := hdAl _ e; cxx_omega))
        (fun d hd b hb => by
          rw [vectorData_unique hd hd40] at hb; have := hd40b b hb
          exact hch1 b (by cxx_omega) (by cxx_omega) (by cxx_omega) (by cxx_omega) (fun e => by have := hdAl _ e; cxx_omega))
      have hd406 : vectorData N6 (.loc (M2'.next + 1 + 1) ([] ++ [0])) d40 :=
        vectorData_frame hd40 (fun b hb => by
          simp [Ptr.block] at hb; subst hb
          exact hch1 _ (by cxx_omega) (by cxx_omega) (by cxx_omega) (by cxx_omega) (fun e => by have := hdAl _ e; cxx_omega))
      refine dtor_free_temp hwfN6 hT406
        (fun d hd e => by rw [vectorData_unique hd hd406] at e; have := (hd40b _ e).1; cxx_omega) _ _
        (fun N7 hwfN7 hnN7 hfN7 => ?_)
      have hN7k : ∀ b, b ≠ M2'.next + 1 + 1 → d40.block ≠ some b →
          N7.val b = N6.val b := fun b h1 h2 =>
        hfN7 b h1 (fun d hd e => by rw [vectorData_unique hd hd406] at e; exact h2 e)
      -- The memory `X0` the correction loop starts in.
      have hX0N4 : ∀ b, (b < M.next ∨ N3.next ≤ b) → N7.val b = N4.val b :=
        fun b hb => by
          rw [hN7k b (by cxx_omega) (fun e => by have := hd40b _ e; cxx_omega),
            hN6k b (by cxx_omega) (fun e => by have := hdPb _ e; cxx_omega),
            hN5k b (by cxx_omega) (fun e => by have := hdTb _ e; cxx_omega)]
      have hX0M : ∀ b, b < M.next → b ≠ m.next → dA.block ≠ some b →
          N7.val b = M.val b := fun b hb h1 h2 => by
        rw [hX0N4 b (Or.inl hb), hN4k b (by cxx_omega) h1 h2, hN3M b hb]
      obtain ⟨dA4, hdA4⟩ := vectorAt_data hA4'.1
      have hdA4b : ∀ b, dA4.block = some b → dA.block = some b ∨ N3.next ≤ b := fun b hb => by
        by_cases hlt : b < N3.next
        · have := hstN4 dA4 b hdA4 hb hlt
          rw [vectorData_unique this hdA3] at hb; exact Or.inl hb
        · exact Or.inr (by cxx_omega)
      have hAX0 : bigIntAt N7 m.next [] zA4 sA4 := bigIntAt_congr hA4'
        (hX0N4 _ (Or.inl hAM)) (fun d hd b hb => by
          rw [vectorData_unique hd hdA4] at hb
          rcases hdA4b b hb with h | h
          · exact hX0N4 b (Or.inl (hdAl b h))
          · exact hX0N4 b (Or.inr h))
      have hcX0 : (N7.val M.next).isSome = true := by
        rw [hN7k _ (by cxx_omega) (fun e => by have := hd40b _ e; cxx_omega),
          hN6k _ (by cxx_omega) (fun e => by have := hdPb _ e; cxx_omega),
          hN5k _ (by cxx_omega) (fun e => by have := hdTb _ e; cxx_omega),
          hN4k _ (by cxx_omega) (by cxx_omega) (fun e => by have := hdAl _ e; cxx_omega),
          hfN3 _ (by cxx_omega) (by cxx_omega), hfN2 _ (by cxx_omega) (by cxx_omega), hfN1 _ (by cxx_omega) (by cxx_omega)]
        simp [Mem.val_allocate, show M.next ≠ M2'.next by cxx_omega, show M.next ≠ M2'.next + 1 by cxx_omega,
          show M.next ≠ M2'.next + 1 + 1 by cxx_omega]
        exact hs0
      -- The correction loop `while (A.is_negative()) { q_i -= 1; A += B << (digit_bit_size * i); }`.
      have hix1 : (BitVec.ofNat 64 ys.length + i).toNat = ys.length + (j - 1) := by
        have := toNat_of_toInt_nonneg _ (show 0 ≤ (BitVec.ofNat 64 ys.length + i).toInt by rw [hv1, hyi]; cxx_omega)
        rw [hv1, hyi] at this; cxx_omega
      have hix2 : (BitVec.ofNat 64 ys.length + i - 1#64).toNat = ys.length + (j - 1) - 1 := by
        have h1 : (1#64).toInt = 1 := by decide
        have := toNat_of_toInt_nonneg _ (show 0 ≤ (BitVec.ofNat 64 ys.length + i - 1#64).toInt by
          rw [hv2, hv1, hyi, h1]; cxx_omega)
        rw [hv2, hv1, hyi, h1] at this; cxx_omega
      have hqge : value zs / S ≤ q.toNat := by
        rw [hS]; exact qhat_ge zs ys hbne htop (j - 1) (by rw [show j - 1 + 1 = j by cxx_omega]; exact hlt) q.toNat
          (by rw [hq, hix1, hix2])
      have hvA4 : toInt zA4 sA4 = (value zs : Int) - ((q.toNat * S : Nat) : Int) := by
        rw [hAv4, hTv']; simp [toInt]
      have hdAX0 : ∀ d, vectorData N7 (.loc m.next ([] ++ [0])) d → d = dA4 := fun d hd =>
        vectorData_unique (vectorData_frame hd (fun b hb => by
          simp [Ptr.block] at hb; subst hb; exact (hX0N4 _ (Or.inl hAM)).symm)) hdA4
      have hnX0 : N3.next ≤ N7.next := by cxx_omega
      refine wp_forever _ _ (fun qc X => X.wf ∧ N3.next ≤ X.next ∧
          (∀ b, b < M.next → b ≠ m.next → dA.block ≠ some b → X.val b = M.val b) ∧ (X.val M.next).isSome = true ∧
          ∃ zX sX, bigIntAt X m.next [] zX sX ∧ WellFormed zX sX ∧
            (∀ d, vectorData X (.loc m.next ([] ++ [0])) d → ∀ b, d.block = some b →
              dA.block = some b ∨ N3.next ≤ b) ∧
            toInt zX sX = (value zs : Int) - ((qc.toNat * S : Nat) : Int) ∧ value zs / S ≤ qc.toNat ∧ qc.toNat < 2 ^ W)
        (fun qc _ => qc.toNat - value zs / S) _ _ _
        ⟨hwfN7, hnX0, hX0M, hcX0, zA4, sA4, hAX0, hAw4,
          fun d hd b hb => by rw [hdAX0 d hd] at hb; exact hdA4b b hb, hvA4, hqge, hqlt⟩
        (fun qc X hJ => ?_)
      obtain ⟨hwfX, hnX, hfX, hcX, zX, sX, hAX, hAwX, hstX, hvX, hqgeX, hqltX⟩ := hJ
      cxx_vcgen
      refine is_negative_correct m.next [] zX sX X hAX hAwX _ _ ?_
      have hBj : value ys * 2 ^ (W * j) ≤ 2 ^ (W * (ys.length + j)) := by
        rw [Nat.mul_add, Nat.pow_add]; exact Nat.mul_le_mul_right _ (Nat.le_of_lt (value_lt ys))
      have h2S : 2 ^ W * S = value ys * 2 ^ (W * j) := by
        rw [hS, Nat.mul_comm (2 ^ W), Nat.mul_assoc, ← Nat.pow_add]
        congr 2; rw [Nat.mul_sub, Nat.mul_one]; have : W ≤ W * j := Nat.le_mul_of_pos_right W (by cxx_omega); cxx_omega
      have hqSlt : ∀ c : Nat, c < 2 ^ W → c * S < value ys * 2 ^ (W * j) := fun c hc => by
        rw [← h2S]; exact Nat.mul_lt_mul_of_pos_right hc hSpos
      have hdAq : ∀ b, dA.block = some b → (dq.block ≠ some b ∧ b ≠ M2.next ∧ b ≠ M1.next) := fun b hb => by
        rcases hst dA hdA b hb with h | h
        · exact ⟨fun e => by have := hdqb b e; cxx_omega, by cxx_omega, by cxx_omega⟩
        · exact ⟨fun e => by have := hdqb b e; cxx_omega, by cxx_omega, by cxx_omega⟩
      refine ⟨fun hnn => ?_, fun hneg => ?_⟩
      · -- `A >= 0`: `q[i] = q_i`, then the next digit.
        have hnn' : 0 ≤ toInt zX sX := by simpa using hnn
        have hqc : qc.toNat = value zs / S := correction_done (value zs) S qc.toNat hSpos (by rw [← hvX]; exact hnn') hqgeX
        have hsX : sX = 0 := by
          rcases hAwX.2.2 with h | h
          · exact h
          · exfalso
            have h1 : toInt zX sX = -(value zX : Int) := by simp [toInt, h]
            have hz : value zX = 0 := by cxx_omega
            have := hAwX.2.1 ((eq_nil_iff_val_eq_zero zX hAwX.1).mpr hz); rw [h] at this
            exact absurd this (by decide)
        subst hsX
        have hvzX : value zX = value zs % S := by
          have h1 : toInt zX 0 = (value zX : Int) := by simp [toInt]
          rw [h1, hqc] at hvX
          have := Nat.mod_add_div (value zs) S
          have h2 : ((value zs / S * S : Nat) : Int) = ((S * (value zs / S) : Nat) : Int) := by rw [Nat.mul_comm]
          cxx_omega
        have hqX : vectorAt 64 X (.loc M2.next []) (qs.map Storable.toVal) := vectorAt_congr hqv hdq
          (fun b hb => by
            simp [Ptr.block] at hb; subst hb
            exact hfX _ (by cxx_omega) (by cxx_omega) (fun e => (hdAq _ e).2.1 rfl))
          (fun b hb => by
            have := hdqb b hb
            exact hfX b (by cxx_omega) (by cxx_omega) (fun e => (hdAq _ e).1 hb))
        have hdqX : vectorData X (.loc M2.next []) dq := vectorData_frame hdq (fun b hb => by
          simp [Ptr.block] at hb; subst hb; exact hfX _ (by cxx_omega) (by cxx_omega) (fun e => (hdAq _ e).2.1 rfl))
        have hiq : i.toNat < qs.length := by rw [hql]; cxx_omega
        refine wp_vector_index hqX i (by simp; exact hiq) _ _ (fun d hd => ?_)
        rw [vectorData_unique hd hdqX]
        obtain ⟨X1, hw1⟩ := arrayAt_write_exists (vectorAt_arrayAt hqX hdqX (by (try simp); cxx_omega)) i.toNat
          (by (try simp); exact hiq) (Storable.toVal (BitVec.setWidth W qc))
        obtain ⟨hv1', hd1', b1, q1, hq1e, hb1⟩ := store_result hqX hdqX (fun e => by have := hdqb _ e; cxx_omega) hiq hw1
        have hb1' := hdqb b1 hb1
        refine ⟨X1, hw1, ?_⟩
        rw [hq1e] at hw1
        have hX1 : ∀ b, b ≠ b1 → X1.val b = X.val b := fun b hb => Mem.val_write_other _ _ _ _ _ _ hw1 (Ne.symm hb)
        have hX1' : ∀ b, b ≠ b1 → b ≠ M.next → (X1.deallocate M.next).val b = X.val b := fun b h1 h2 => by
          rw [Mem.val_deallocate_ne h2, hX1 b h1]
        obtain ⟨hov4, hv4⟩ := ssub_small (a := i) (b := 1#64) (by cxx_omega) (by decide)
        have h1i : (1#64).toInt = 1 := by decide
        obtain ⟨dX, hdX⟩ := vectorAt_data hAX.1
        have hdXb : ∀ b, dX.block = some b → (m.next < b ∧ b < M1.next) ∨ (M4.next ≤ b ∧ b ≠ M'.next) := fun b hb => by
          rcases hstX dX hdX b hb with h | h
          · rcases hst dA hdA b h with h' | h'
            · exact Or.inl h'
            · exact Or.inr ⟨h', fun e => hlbM dA hdA (e ▸ h)⟩
          · exact Or.inr ⟨by cxx_omega, by cxx_omega⟩
        have hdXn : ∀ b, dX.block = some b → b ≠ b1 ∧ b ≠ M.next := fun b hb => by
          rcases hstX dX hdX b hb with h | h
          · have := hdAl b h
            rcases hdXb b hb with h' | h' <;> exact ⟨by cxx_omega, by cxx_omega⟩
          · exact ⟨by cxx_omega, by cxx_omega⟩
        have hsetv : (BitVec.setWidth W qc).toNat = value zs / (value ys * 2 ^ (W * i.toNat)) := by
          rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hqltX, hqc, hS, hiW]
        refine ⟨by rw [hX1 _ (by cxx_omega)]; exact hcX, hov4, ⟨j - 1, by rw [hv4, h1i]; cxx_omega, by cxx_omega,
          ⟨Mem.wf_deallocate (Mem.wf_write hwfX hw1) (by rw [Mem.write_next _ _ _ _ hw1]; cxx_omega),
            by simp [Mem.write_next _ _ _ _ hw1]; cxx_omega, fun b hb h1 h2 => ?_, zX,
            qs.set i.toNat (BitVec.setWidth W qc),
            bigIntAt_congr hAX (hX1' _ (by cxx_omega) (by cxx_omega)) (fun d hd b hb => by
              rw [vectorData_unique hd hdX] at hb; exact hX1' b (hdXn b hb).1 (hdXn b hb).2),
            hAwX.1, fun d hd b hb => ?_,
            vectorAt_congr hv1' hd1' (fun b hb => by simp [Ptr.block] at hb; subst hb; exact Mem.val_deallocate_ne (by cxx_omega))
              (fun b hb => by rw [hb1] at hb; simp at hb; subst hb; exact Mem.val_deallocate_ne (by cxx_omega)),
            vectorData_frame hd1' (fun b hb => by simp [Ptr.block] at hb; subst hb; exact Mem.val_deallocate_ne (by cxx_omega)),
            by simp [hql], fun p hp => ?_, ?_, by rw [hvzX, hS]; exact Nat.mod_lt _ (by rw [← hS]; exact hSpos)⟩,
          by simp [Mem.write_next _ _ _ _ hw1]; cxx_omega, ?_, fun d hd e => ?_⟩, by rw [hv4, h1i]; cxx_omega⟩
        · rw [hX1' b (fun e => h2 (by rw [e]; exact hb1)) (by cxx_omega),
            hfX b (by cxx_omega) (fun e => h1 ⟨by cxx_omega, by cxx_omega⟩) (fun e => by
              rcases hst dA hdA b e with h | h
              · exact h1 ⟨by cxx_omega, by cxx_omega⟩
              · cxx_omega), hC3 b hb h1 h2]
        · have hdX1 : vectorData X (.loc m.next ([] ++ [0])) d := vectorData_frame hd (fun b' hb' => by
            simp [Ptr.block] at hb'; subst hb'; exact (hX1' _ (by cxx_omega) (by cxx_omega)).symm)
          rw [vectorData_unique hdX1 hdX] at hb
          rcases hdXb b hb with h | h
          · exact Or.inl h
          · exact Or.inr h.1
        · rw [limbAt, List.getD_eq_getElem?_getD, List.getElem?_set_ne (by cxx_omega)]
          have := hq0 p (by cxx_omega); rwa [limbAt, List.getD_eq_getElem?_getD] at this
        · rw [hvzX, hS, ← hiW, step_sum qs i.toNat (value zs) (value ys) hiq (hq0 i.toNat (by cxx_omega)) _ hsetv]
          exact hsum
        · rw [Mem.read_of_val_eq (hX1' _ (by cxx_omega) (by cxx_omega)),
            Mem.read_of_val_eq (hfX _ (by cxx_omega) (by cxx_omega) (fun e => hlbM dA hdA e))]
          exact hlM
        · have hdX1 : vectorData X (.loc m.next ([] ++ [0])) d := vectorData_frame hd (fun b' hb' => by
            simp [Ptr.block] at hb'; subst hb'; exact (hX1' _ (by cxx_omega) (by cxx_omega)).symm)
          rw [vectorData_unique hdX1 hdX] at e
          rcases hdXb _ e with h | h
          · cxx_omega
          · exact h.2 rfl
      · -- `A < 0`: `q_i -= 1; A += B << (digit_bit_size * i);`.
        have hneg' : toInt zX sX < 0 := by simpa using hneg
        obtain ⟨hq1, hqge1, hsum1⟩ := correction_step (value zs) S qc.toNat (toInt zX sX) hSpos hvX hneg' hqgeX
        have hXa : ∀ b, b < X.next → (X.allocate (.struct [.struct [.indeterminate, .indeterminate, .indeterminate],
            .indeterminate])).val b = X.val b := fun b hb => by simp [Mem.val_allocate, show b ≠ X.next by cxx_omega]
        have hXB : ∀ b, M1.next ≤ b → b < M2.next → X.val b = M2.val b := fun b h1 h2 => by
          rw [hfX b (by cxx_omega) (by cxx_omega) (fun e => by rcases hst dA hdA b e with h | h <;> cxx_omega), hMB b h1 h2]
        have hBX : bigIntAt (X.allocate (.struct [.struct [.indeterminate, .indeterminate, .indeterminate],
            .indeterminate])) M1.next [] ys 0 := hBk _ (fun b h1 h2 => by rw [hXa b (by cxx_omega), hXB b h1 h2])
        refine wp_consequence (fun _ Y1 h1 => ?_) (fun _ _ h => h.elim)
          (shl_correct M1.next [] X.next [] ys 0 _ _ (Mem.wf_allocate hwfX _) hBX (Or.inl rfl)
            (by rw [hshi _ (by decide), Nat.mul_div_cancel_left _ W_pos]; cxx_omega)
            (.struct [.indeterminate, .indeterminate, .indeterminate]) .indeterminate
            (by simp [Mem.read_loc, Mem.val_allocate]) (by cxx_omega)
            (fun d hd e => by
              rw [hBdk _ (by rw [hXa _ (by cxx_omega), hXB _ (by cxx_omega) (by cxx_omega)]) d hd] at e
              have := hdB2b _ e; cxx_omega))
        obtain ⟨zS, sS, hS1, hSw, hSv, hB1', hkY1, hfrY1, -⟩ := h1
        have hwfY1 := hkY1.wf
        have hnY1 := hkY1.next_le
        have hfY1 := hkY1.val
        simp only [Mem.allocate_next] at hnY1 hfY1 hfrY1
        have hSv' : toInt zS sS = (S : Int) := by rw [hSv, hshi _ (by decide), hS]; simp [toInt]
        have hvzS : value zS = S := by
          have := congrArg Int.natAbs hSv'; rwa [natAbs_toInt, Int.natAbs_natCast] at this
        obtain ⟨dX, hdX⟩ := vectorAt_data hAX.1
        have hdXb : ∀ b, dX.block = some b → b < X.next := vectorData_blk_lt hAX.1 hdX hwfX
        have hY1X : ∀ b, b < X.next → Y1.val b = X.val b := fun b hb => by
          rw [hfY1 b (by cxx_omega) (by cxx_omega), hXa b hb]
        have hAY1 : bigIntAt Y1 m.next [] zX sX := bigIntAt_congr hAX (hY1X _ (by cxx_omega))
          (fun d hd b hb => by rw [vectorData_unique hd hdX] at hb; exact hY1X b (hdXb b hb))
        have hdXY1 : vectorData Y1 (.loc m.next ([] ++ [0])) dX := vectorData_frame hdX (fun b hb => by
          simp [Ptr.block] at hb; subst hb; exact hY1X _ (by cxx_omega))
        obtain ⟨dS, hdS⟩ := vectorAt_data hS1.1
        have hdSb : ∀ b, dS.block = some b → X.next + 1 ≤ b ∧ b < Y1.next := fun b hb =>
          ⟨hfrY1 dS hdS b hb, vectorData_blk_lt hS1.1 hdS hwfY1 b hb⟩
        have hdXn : ∀ b, dX.block = some b → m.next < b := fun b hb => by
          rcases hstX dX hdX b hb with h | h
          · exact hdAn b h
          · cxx_omega
        have hzXl : zX.length < 2 ^ 59 := by
          have := len_le_of_diff zX hAwX.1 _ (natAbs_toInt zX sX) (value zs) (qc.toNat * S)
            (value ys * 2 ^ (W * j)) (ys.length + j) hlt (hqSlt _ hqltX) hvX hBj
          cxx_omega
        have hzSl : zS.length < 2 ^ 59 := by
          have := length_le_of_value_lt_pow zS hSw.1 (ys.length + (j - 1)) (by rw [hvzS]; exact hSlt); cxx_omega
        refine wp_consequence (fun _ Y2 h2 => ?_) (fun _ _ h => h.elim)
          (add_assign_correct m.next [] X.next [] zX zS sX sS Y1 hwfY1 hAY1 hS1 hAwX hSw hzXl hzSl (by cxx_omega)
            (fun d hd e => by rw [vectorData_unique hd hdXY1] at e; have := hdXn _ e; cxx_omega)
            (fun d hd e => by rw [vectorData_unique hd hdXY1] at e; have := hdXb _ e; cxx_omega)
            (fun d hd e => by rw [vectorData_unique hd hdS] at e; have := (hdSb _ e).1; cxx_omega)
            (fun d1 d2 h1 h2 b e1 e2 => by
              rw [vectorData_unique h1 hdXY1] at e1; rw [vectorData_unique h2 hdS] at e2
              have := hdXb _ e1; have := (hdSb _ e2).1; cxx_omega))
        obtain ⟨-, zY, sY, hAY2, hAwY, hAvY, hwfY2, hnY2, hfY2, hstY2, -⟩ := h2
        have hY2k : ∀ b, b < Y1.next → b ≠ m.next → dX.block ≠ some b → Y2.val b = Y1.val b := fun b hb h1 h2 =>
          hfY2 b hb h1 (fun d hd e => by rw [vectorData_unique hd hdXY1] at e; exact h2 e)
        have hSY2 : bigIntAt Y2 X.next [] zS sS := bigIntAt_congr hS1
          (hY2k _ (by cxx_omega) (by cxx_omega) (fun e => by have := hdXb _ e; cxx_omega))
          (fun d hd b hb => by
            rw [vectorData_unique hd hdS] at hb; have := hdSb b hb
            exact hY2k b (by cxx_omega) (by cxx_omega) (fun e => by have := hdXb _ e; cxx_omega))
        have hdSY2 : vectorData Y2 (.loc X.next ([] ++ [0])) dS := vectorData_frame hdS (fun b hb => by
          simp [Ptr.block] at hb; subst hb; exact hY2k _ (by cxx_omega) (by cxx_omega) (fun e => by have := hdXb _ e; cxx_omega))
        refine wp_consequence (fun _ m' h => ?_) (fun _ _ h => h) (dtor_free_temp hwfY2 hSY2
          (fun d hd e => by rw [vectorData_unique hd hdSY2] at e; have := (hdSb _ e).1; cxx_omega)
          (fun M' => M'.wf ∧ M'.next = Y2.next ∧ ∀ b, b ≠ X.next →
            (∀ d, vectorData Y2 (.loc X.next ([] ++ [0])) d → d.block ≠ some b) → M'.val b = Y2.val b) _
          (fun M' h1 h2 h3 => ⟨h1, h2, h3⟩))
        obtain ⟨hisS, hwfY3, hnY3, hfY3⟩ := h
        refine ⟨hisS, ?_⟩
        generalize m'.deallocate X.next = Y3 at hwfY3 hnY3 hfY3 ⊢
        have hY3k : ∀ b, b ≠ X.next → dS.block ≠ some b → Y3.val b = Y2.val b := fun b h1 h2 =>
          hfY3 b h1 (fun d hd e => by rw [vectorData_unique hd hdSY2] at e; exact h2 e)
        obtain ⟨dY, hdY⟩ := vectorAt_data hAY2.1
        have hdYb : ∀ b, dY.block = some b → dX.block = some b ∨ Y1.next ≤ b := fun b hb => by
          by_cases hlt : b < Y1.next
          · have := hstY2 dY b hdY hb hlt; rw [vectorData_unique this hdXY1] at hb; exact Or.inl hb
          · exact Or.inr (by cxx_omega)
        have hY3Y2 : ∀ b, (b < X.next ∨ Y1.next ≤ b) → Y3.val b = Y2.val b := fun b hb =>
          hY3k b (by cxx_omega) (fun e => by have := hdSb _ e; cxx_omega)
        have hsub1 : (qc - 1#(2 * W)).toNat = qc.toNat - 1 := toNat_sub_one qc hq1
        have hdXA : ∀ b, b < M.next → dA.block ≠ some b → dX.block ≠ some b := fun b hb h e => by
          rcases hstX dX hdX b e with h' | h'
          · exact h h'
          · cxx_omega
        refine ⟨⟨hwfY3, (by cxx_omega : N3.next ≤ Y3.next), fun b hb h1 h2 => ?_, ?_, zY, sY,
          bigIntAt_congr hAY2 (hY3Y2 _ (Or.inl (by cxx_omega))) (fun d hd b hb => by
            rw [vectorData_unique hd hdY] at hb
            rcases hdYb b hb with h | h
            · exact hY3Y2 b (Or.inl (hdXb b h))
            · exact hY3Y2 b (Or.inr h)),
          hAwY, fun d hd b hb => ?_,
          (by rw [hAvY, hSv', hsub1, hsum1] : toInt zY sY = (value zs : Int) - (((qc - 1#(2 * W)).toNat * S : Nat) : Int)),
          (by rw [hsub1]; exact hqge1 : value zs / S ≤ (qc - 1#(2 * W)).toNat),
          (by rw [hsub1]; cxx_omega : (qc - 1#(2 * W)).toNat < 2 ^ W)⟩,
          (by rw [hsub1]; cxx_omega : (qc - 1#(2 * W)).toNat - value zs / S < qc.toNat - value zs / S)⟩
        · rw [hY3Y2 b (Or.inl (by cxx_omega)), hY2k b (by cxx_omega) h1 (hdXA b hb h2), hY1X b (by cxx_omega), hfX b hb h1 h2]
        · rw [hY3Y2 _ (Or.inl (by cxx_omega)), hY2k _ (by cxx_omega) (by cxx_omega) (fun e => by
            rcases hstX dX hdX _ e with h | h
            · have := hdAl _ h; cxx_omega
            · cxx_omega), hY1X _ (by cxx_omega)]
          exact hcX
        · have hdY3 : vectorData Y2 (.loc m.next ([] ++ [0])) d := vectorData_frame hd (fun b' hb' => by
            simp [Ptr.block] at hb'; subst hb'; exact (hY3Y2 _ (Or.inl (by cxx_omega))).symm)
          rw [vectorData_unique hdY3 hdY] at hb
          rcases hdYb b hb with h | h
          · exact hstX dX hdX b h
          · exact Or.inr (by cxx_omega)
    · -- `A >= B_m`: `A -= B_m; q[m] = 1;`.
      intro r M5 ⟨hr5, hwf5, hn5, hf5, _, _, _, _⟩ hc hR
      have hge5 : value ys * 2 ^ (W * mm) ≤ value xs := by
        have := hr5.mp hc
        simp only [toInt, hzA, hzBm] at this; simp at this; exact_mod_cast this
      have hm5 : ∀ b, b < M3.next → M5.val b = M3.val b := fun b hb => by rw [hf5 b (by cxx_omega), hm4 b hb]
      have hA5 : bigIntAt M5 m.next [] zA 0 := hAk M5 (fun b hb => by rw [hm5 b (by cxx_omega), hm3 b (by cxx_omega), hm2 b hb])
      have hBm5 : bigIntAt M5 M3.next [] zBm 0 := hBmk M5 (fun b _ hb => hf5 b hb)
      have hdA5 : vectorData M5 (.loc m.next ([] ++ [0])) dA1 := vectorData_frame hdA1 (fun b' hb' => by
        simp [Ptr.block] at hb'; subst hb'; rw [hm5 _ (by cxx_omega), hm3 _ (by cxx_omega), hm2 _ (by cxx_omega)])
      have hdBm5 : vectorData M5 (.loc M3.next ([] ++ [0])) dBm := vectorData_frame hdBm (fun b' hb' => by
        simp [Ptr.block] at hb'; subst hb'; exact hf5 _ (by cxx_omega))
      have hzAl : zA.length < 2 ^ 59 := by
        have := length_le_of_value_lt_pow zA hAw1.1 (ys.length + mm) (by rw [hzA]; exact hvx); cxx_omega
      have hzBml : zBm.length < 2 ^ 59 := by
        have := length_le_of_value_lt_pow zBm hBmw4.1 (ys.length + mm) (by rw [hzBm]; cxx_omega); cxx_omega
      refine wp_consequence (fun _ M6 h6 => ?_) (fun _ _ h => h.elim)
        (sub_assign_correct m.next [] M3.next [] zA zBm 0 0 M5 hwf5 hA5 hBm5 hAw1 hBmw4 hzAl hzBml (by cxx_omega)
          (fun d hd e => by rw [vectorData_unique hd hdA5] at e; have := hdA1b _ e; cxx_omega)
          (fun d hd e => by rw [vectorData_unique hd hdA5] at e; have := hdA1b _ e; cxx_omega)
          (fun d hd e => by rw [vectorData_unique hd hdBm5] at e; have := hdBmb _ e; cxx_omega)
          (fun d1 d2 h1 h2 b e1 e2 => by
            rw [vectorData_unique h1 hdA5] at e1; rw [vectorData_unique h2 hdBm5] at e2
            have := hdA1b _ e1; have := hdBmb _ e2; cxx_omega))
      obtain ⟨-, zs6, sz6, hAt6, hAw6, hAv6, hwf6, hn6, hf6, hst6, -⟩ := h6
      have hval6 : toInt zs6 sz6 = (value xs : Int) - ((value ys * 2 ^ (W * mm) : Nat) : Int) := by
        rw [hAv6, ← hzBm, ← hzA]; simp [toInt]
      generalize hPd : value ys * 2 ^ (W * mm) = P at hval6 hge5
      have hsz6 : sz6 = 0 := by
        rcases hAw6.2.2 with h | h
        · exact h
        · exfalso
          have h1 : toInt zs6 sz6 = -(value zs6 : Int) := by simp [toInt, h]
          rw [h1] at hval6
          have hz : value zs6 = 0 := by cxx_omega
          have := hAw6.2.1 ((eq_nil_iff_val_eq_zero zs6 hAw6.1).mpr hz); rw [h] at this; exact absurd this (by decide)
      subst hsz6
      have hzs6 : value zs6 = value xs - P := by simp [toInt] at hval6; cxx_omega
      have hf6' : ∀ b, b < M5.next → ¬(m.next ≤ b ∧ b < M1.next) → M6.val b = M5.val b := fun b hb hb' =>
        hf6 b hb (by cxx_omega) (fun d hd e => by rw [vectorData_unique hd hdA5] at e; have := hdA1b _ e; cxx_omega)
      obtain ⟨hq6, hdq6⟩ := hq4 M6 (fun b hb1 hb2 => by rw [hf6' b (by cxx_omega) (by cxx_omega), hm5 b hb2])
      refine wp_vector_index hq6 mB (by simp; cxx_omega) _ _ (fun d hd => ?_)
      rw [vectorData_unique hd hdq6, hmBn]
      have hA6 := vectorAt_arrayAt hq6 hdq6 (by simp)
      obtain ⟨M7, hw7⟩ := arrayAt_write_exists hA6 mm (by simp) (Storable.toVal (1#W))
      obtain ⟨hv7, hd7, b7, q7, hq7, hb7⟩ := store_result hq6 hdq6
        (fun e => by have := hdqb _ e; cxx_omega) (by simp) hw7
      refine ⟨M7, hw7, hR M7 ?_⟩
      rw [hq7] at hw7
      have hf7 : ∀ b, b ≠ b7 → M7.val b = M6.val b := fun b hb => Mem.val_write_other _ _ _ _ _ _ hw7 (Ne.symm hb)
      have hb7' : M2.next < b7 ∧ b7 < M3.next := hdqb b7 hb7
      refine ⟨Mem.wf_write hwf6 hw7, by rw [Mem.write_next _ _ _ _ hw7]; cxx_omega, fun b hb h1 h2 => ?_, zs6, _,
        bigIntAt_congr hAt6 (hf7 _ (by cxx_omega)) (fun d hd b hb => hf7 b (fun e => by
          have := hst6 d b hd hb (by rw [e]; cxx_omega)
          rw [vectorData_unique this hdA5] at hb; have := hdA1b _ hb; cxx_omega)),
        hAw6.1, fun d hd b hb => ?_, hv7, hd7, by simp, fun p hp => ?_, ?_, by rw [hzs6, hPd]; cxx_omega⟩
      · rw [hf7 b (fun e => h2 (by rw [e]; exact hb7)), hf6' b (by cxx_omega) h1, hf5 b hb]
      · have hd6 : vectorData M6 (.loc m.next ([] ++ [0])) d := vectorData_frame hd (fun b' hb' => by
          simp [Ptr.block] at hb'; subst hb'; exact (hf7 _ (by cxx_omega)).symm)
        by_cases hlt : b < M5.next
        · have := hst6 d b hd6 hb hlt
          rw [vectorData_unique this hdA5] at hb; exact Or.inl (hdA1b _ hb)
        · exact Or.inr (by cxx_omega)
      · rw [limbAt, List.getD_eq_getElem?_getD, List.getElem?_set_ne (by cxx_omega)]
        have := hrep0 p; rwa [limbAt, List.getD_eq_getElem?_getD] at this
      · have hset := value_set (List.replicate (mm + 1) (0#W)) mm (1#W) (by simp)
        rw [value_replicate_zero] at hset
        simp only [List.getElem_replicate, BitVec.toNat_zero, Nat.mul_zero, Nat.add_zero, Nat.zero_add] at hset
        have h1W : (1#W).toNat = 1 := by
          rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by have := W_pos; cxx_omega))
        rw [hset, h1W, hzs6, Nat.mul_one, Nat.mul_comm, hPd]; cxx_omega
    · -- `A < B_m`: nothing changes.
      intro r M5 ⟨hr5, hwf5, hn5, hf5, _, _, _, _⟩ hc
      have hlt5 : value xs < value ys * 2 ^ (W * mm) := by
        have : ¬ (toInt zA 0 ≥ toInt zBm 0) := fun h => hc (hr5.mpr h)
        simp only [toInt, hzA, hzBm] at this; simp at this; exact_mod_cast this
      obtain ⟨hq5, hdq5⟩ := hq4 M5 (fun b _ hb => by rw [hf5 b (by cxx_omega), hm4 b hb])
      refine ⟨hwf5, hn5, fun b hb _ _ => hf5 b hb, zA, _, hAk M5 (fun b hb => by
          rw [hf5 b (by cxx_omega), hm4 b (by cxx_omega), hm3 b (by cxx_omega), hm2 b hb]), hAw1.1, fun d hd b hb => ?_,
        hq5, hdq5, by simp, fun p _ => hrep0 p, by rw [value_replicate_zero]; cxx_omega, by cxx_omega⟩
      have hd4 : vectorData M4 (.loc m.next ([] ++ [0])) d := vectorData_frame hd (fun b' hb' => by
        simp [Ptr.block] at hb'; subst hb'; exact (hf5 _ (by cxx_omega)).symm)
      have hdA4 : vectorData M4 (.loc m.next ([] ++ [0])) dA1 := vectorData_frame hdA1 (fun b' hb' => by
        simp [Ptr.block] at hb'; subst hb'; rw [hm4 _ (by cxx_omega), hm3 _ (by cxx_omega), hm2 _ (by cxx_omega)])
      rw [vectorData_unique hd4 hdA4] at hb
      exact Or.inl (hdA1b b hb)

end DivBasecaseProofs
