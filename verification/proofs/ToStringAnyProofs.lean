/-
Proofs about `to_string_any` of libs/bigint/src/impl/StrConversion.cpp (from line 99), for 64- and 32-bit limbs: the
digits of a number in a base from 2 to 16 by repeated `divide`, then the sign, then `std::reverse`.
-/
import Gen.Bigint
import CxxTactic
import DivideProofs
import StrUtilsProofs
import ToString10Proofs

open Cxx CxxStd
namespace ToStringAnyProofs
open AbsNegProofs BigIntBasics BigIntMembers ConversionProofs CtorProofs DivBasecaseProofs DivUnbalancedProofs
  DivideProofs Limbs StrUtilsProofs Strings ToString10Proofs

/-! ### Digits -/

/-- The digits of `n` in base `b` as characters (`0`-`9`, `a`-`f`), most significant first. -/
def digits (b n : Nat) : List (BitVec 8) := (Nat.toDigits b n).map fun c => BitVec.ofNat 8 c.toNat

theorem digits_of_lt {b n : Nat} (h : n < b) : digits b n = [BitVec.ofNat 8 (Nat.digitChar n).toNat] := by
  simp [digits, Nat.toDigits_of_lt_base h]

theorem digits_of_le {b n : Nat} (hb : 1 < b) (h : b ≤ n) :
    digits b n = digits b (n / b) ++ [BitVec.ofNat 8 (Nat.digitChar (n % b)).toNat] := by
  simp [digits, Nat.toDigits_of_base_le hb h]

/-- At most `k` digits below `2^k`. -/
theorem digits_length_le {b : Nat} (hb : 2 ≤ b) : ∀ k n : Nat, 1 ≤ k → n < 2 ^ k → (digits b n).length ≤ k
  | 0, _, h, _ => absurd h (by decide)
  | k + 1, n, _, hn => by
    by_cases h : n < b
    · rw [digits_of_lt h]; simp
    · rw [digits_of_le (by cxx_omega) (by cxx_omega), List.length_append]
      have hq : n / b < 2 ^ k := by
        rw [Nat.div_lt_iff_lt_mul (by cxx_omega)]
        have := Nat.pow_succ 2 k
        calc n < 2 ^ (k + 1) := hn
          _ = 2 ^ k * 2 := this
          _ ≤ 2 ^ k * b := Nat.mul_le_mul_left _ hb
      by_cases hk : k = 0
      · subst hk; simp at hq; cxx_omega
      · have := digits_length_le hb k (n / b) (by cxx_omega) hq
        simp; cxx_omega

theorem digit_char_lt : ∀ d : Nat, d < 16 → (Nat.digitChar d).toNat < 256 := by decide

/-- `get_digit_char` of a digit below 16 is the digit's character. -/
theorem digit_char_eq : ∀ d : Nat, d < 16 →
    (if 10 ≤ d ∧ d ≤ 16 then d + 97 - 10 else d + 48) = (Nat.digitChar d).toNat := by
  decide

/-! ### The loop -/

/-- The loop invariant of `to_string_any`: `n` (block `N`) holds `q`, the result string at `ret` holds the digits
already produced, last digit first (`digits b X = digits b q ++ str.reverse` once `q` is no longer `X`); the
storages of `n` and of the string are newer than `m`, apart, and not `N`. -/
def AnyInv (m : Mem) (rb : Nat) (rp : List Nat) (N b X : Nat) (mc : Mem) : Prop :=
  ∃ (zs : List (BitVec W)) (str : List (BitVec 8)),
    bigIntAt mc N [] zs 0 ∧ WellFormed zs 0 ∧ ToString10Proofs.Building m rb rp str mc ∧ value zs ≤ X ∧
    ((str = [] ∧ value zs = X) ∨ (0 < value zs ∧ digits b X = digits b (value zs) ++ str.reverse)) ∧
    m.next ≤ N ∧ N < mc.next ∧ (∀ c, StoreIn mc N c → m.next ≤ c ∧ c ≠ N) ∧
    (∀ d c, stringData mc (.loc rb rp) d → d.block = some c → ¬StoreIn mc N c ∧ c ≠ N)

/-- After the loop: the string holds all digits, last first; `n` holds 0. -/
def AnyDone (m : Mem) (rb : Nat) (rp : List Nat) (N b X : Nat) (mc : Mem) : Prop :=
  ∃ (zs : List (BitVec W)) (str : List (BitVec 8)),
    bigIntAt mc N [] zs 0 ∧ WellFormed zs 0 ∧ ToString10Proofs.Building m rb rp str mc ∧ str.reverse = digits b X ∧
    m.next ≤ N ∧ N < mc.next ∧ (∀ c, StoreIn mc N c → m.next ≤ c ∧ c ≠ N) ∧
    (∀ d c, stringData mc (.loc rb rp) d → d.block = some c → ¬StoreIn mc N c ∧ c ≠ N)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
/-- **The loop of `to_string_any`** (`do { auto [q, r] = n.divide(BigInt{base}); n = std::move(q);
str_number.append(1, get_digit_char(r.to<int>())); } while (!n.is_zero());`). -/
theorem any_loop_correct (m : Mem) (hwf : m.wf)
    (rb : Nat) (rp : List Nat) (hrb : rb < m.next) (N b X : Nat) (hb2 : 2 ≤ b) (hb16 : b ≤ 16)
    (hX : X < 2 ^ (W * 2 ^ 50)) (mc0 : Mem) (h0 : AnyInv m rb rp N b X mc0) (Q : PUnit → Mem → Prop)
    (E : Exn → Mem → Prop) (hQ : ∀ mc, AnyDone m rb rp N b X mc → Q PUnit.unit mc) :
    wp (forIn forever PUnit.unit fun _ _ => do
      let arg ← alloc CppClass.std.«pair<yabil::bigint::BigInt, yabil::bigint::BigInt>».indeterminate
      let t3 ← alloc CppClass.yabil.bigint.BigInt.indeterminate
      onThrow (Cpp.yabil.bigint.BigInt.«ctor<unsigned int>» t3 (BitVec.ofNat 32 b) 0#8) do
          free t3
          free arg
      onThrow (Cpp.yabil.bigint.BigInt.divide (Ptr.loc N []) t3 arg) do
          Cpp.yabil.bigint.BigInt.dtor t3
          free t3
          free arg
      Cpp.yabil.bigint.BigInt.dtor t3
      free t3
      tryFinally
          (do
            let _ ← Cpp.yabil.bigint.BigInt.«operator=(BigInt &&)» (Ptr.loc N []) (arg.field 0)
            let t6 ← Cpp.yabil.bigint.BigInt.«to<int>» (arg.field 1)
            let t7 ← Cpp.yabil.bigint.get_digit_char t6
            let _ ← string.append_n_char 64 (Ptr.loc rb rp) (1#64) t7
            pure ())
          do
          Cpp.std.«pair<yabil::bigint::BigInt, yabil::bigint::BigInt>».dtor arg
          free arg
      let t9 ← Cpp.yabil.bigint.BigInt.is_zero (Ptr.loc N [])
      if (!t9) = false then pure (ForInStep.done PUnit.unit) else pure (ForInStep.yield PUnit.unit)) Q E mc0 := by
  apply wp_forever _ _ (fun _ mc => AnyInv m rb rp N b X mc) (fun _ mc => otherVal N mc) _ _ _ h0
  rintro _ mc ⟨zs, str, hZ, hwZ, hB, hZX, hrel, hmN, hNc, hsZ, hsS⟩
  cxx_vcgen
  simp only [Mem.allocate_next]
  obtain ⟨hsS0, hdS0, hfS0, hwfc, hnc⟩ := hB
  have hP0 : ((mc.allocate CppClass.std.«pair<yabil::bigint::BigInt, yabil::bigint::BigInt>».indeterminate).allocate
      CppClass.yabil.bigint.BigInt.indeterminate).read (.loc mc.next []) =
      some CppClass.std.«pair<yabil::bigint::BigInt, yabil::bigint::BigInt>».indeterminate := by
    rw [alloc_read_old _ _ _ (by simp)]; simp [Mem.read_loc, Mem.val_allocate]
  obtain ⟨v, sv, hBi⟩ := bigint_ind_eq
  have hT0 : ((mc.allocate CppClass.std.«pair<yabil::bigint::BigInt, yabil::bigint::BigInt>».indeterminate).allocate
      CppClass.yabil.bigint.BigInt.indeterminate).read (.loc (mc.next + 1) []) = some (.struct [v, sv]) := by
    simp [Mem.read_loc, Mem.val_allocate, hBi]
  generalize hA : (mc.allocate CppClass.std.«pair<yabil::bigint::BigInt, yabil::bigint::BigInt>».indeterminate).allocate
      CppClass.yabil.bigint.BigInt.indeterminate = A at hP0 hT0
  have hAn : A.next = mc.next + 2 := by rw [← hA]; simp
  have hwfA : A.wf := by rw [← hA]; exact Mem.wf_allocate (Mem.wf_allocate hwfc _) _
  have hAv : ∀ b, b < mc.next → A.val b = mc.val b := fun b hb => by
    rw [← hA, alloc_val _ _ b (by simp; cxx_omega), alloc_val _ _ b hb]
  -- `BigInt{base}` into `t3`.
  have hbB : (BitVec.ofNat 32 b).toNat = b := by rw [BitVec.toNat_ofNat]; cxx_omega
  refine wp_consequence (fun _ M1 h1 => ?_) (fun _ _ h => h.elim)
    (ctor_unsigned_correct (mc.next + 1) [] (BitVec.ofNat 32 b) 0 (Or.inl rfl) A hwfA v sv hT0)
  obtain ⟨ys, sy, hY, hwY, hvY, hwf1, hn1, hf1, hs1⟩ := h1
  have hvY' : toInt ys sy = (b : Int) := by rw [hvY, hbB]; simp [signed]
  have hY0 : ys ≠ [] := fun e => by subst e; simp [toInt, value] at hvY'; cxx_omega
  have hsy : sy = 0 := sign_zero_of_nonneg ys sy hwY (by rw [hvY']; cxx_omega)
  subst hsy
  have hM1 : ∀ c, c < mc.next → M1.val c = mc.val c := fun c hc => by rw [hf1 c (by cxx_omega) (by cxx_omega), hAv c hc]
  have hfm : ∀ (M' : Mem), (∀ c, c < mc.next → M'.val c = mc.val c) → ∀ c, c < m.next → c ≠ rb →
      M'.val c = m.val c := fun M' h c hc hcr => by rw [h c (by cxx_omega), hfS0 c hc hcr]
  have hZ1 := bigIntAt_frame hZ hwfc hM1
  have hP1 : M1.read (.loc mc.next []) =
      some CppClass.std.«pair<yabil::bigint::BigInt, yabil::bigint::BigInt>».indeterminate := by
    rw [Mem.read_of_val_eq (hf1 _ (by cxx_omega) (by cxx_omega))]; exact hP0
  have hzl : zs.length ≤ 2 ^ 50 := length_le_of_value_lt_pow zs hwZ.1 _ (Nat.lt_of_le_of_lt hZX hX)
  have hW1 : 1 ≤ W := by simp [W, CppType.yabil.bigint.bigint_base_t.width]
  have hW16 : 16 < 2 ^ W := by
    have : (2 : Nat) ^ 5 ≤ 2 ^ W :=
      Nat.pow_le_pow_right (by decide) (by simp [W, CppType.yabil.bigint.bigint_base_t.width])
    cxx_omega
  have hyl : ys.length ≤ 1 := length_le_of_value_lt_pow ys hwY.1 1 (by
    rw [← natAbs_toInt ys 0, hvY']; simp; cxx_omega)
  -- `n.divide(BigInt{base})` into the pair `arg`.
  refine wp_consequence (fun _ M2 h2 => ?_) (fun _ _ h => h.elim)
    (divide_correct N [] (mc.next + 1) [] mc.next [] zs ys 0 0 M1 hwf1
      hZ1 hY hwZ hwY (by cxx_omega) (by cxx_omega) hY0 _ _ _ _ hP1)
  obtain ⟨qs, rs, sq, sr, hq2, hr2, hwq, hwr, htq, htr, hwf2, hn2, hf2, hfq2, hfr2, hap2⟩ := h2
  have hq' : toInt qs sq = ((value zs / b : Nat) : Int) := by
    rw [htq, toInt_zero, hvY', Int.ofNat_tdiv]
  have hr' : toInt rs sr = ((value zs % b : Nat) : Int) := by
    rw [htr, toInt_zero, hvY', Int.ofNat_tmod]
  have hsq : sq = 0 := sign_zero_of_nonneg qs sq hwq (by rw [hq']; exact Int.natCast_nonneg _)
  have hsr : sr = 0 := sign_zero_of_nonneg rs sr hwr (by rw [hr']; exact Int.natCast_nonneg _)
  subst hsq hsr
  -- `~BigInt()` of `t3` and its free.
  have oT : ObjIn M2 (mc.next + 1) ys 0 A.next M1.next :=
    (show ObjIn M1 (mc.next + 1) ys 0 A.next M1.next from
      ⟨hY, fun d hd c hc => ⟨hs1 d hd c hc, vectorData_blk_lt hY.1 hd hwf1 c hc⟩⟩).keep
      (fun c hc => hf2 c (by rcases hc with h | h <;> cxx_omega) (by rcases hc with h | h <;> cxx_omega))
  refine wp_consequence (fun _ m3 h => ⟨h.1, ?_⟩) (fun _ _ h => h) (dtor_band hwf2 oT (by cxx_omega) _)
  obtain ⟨hwf3, hn3, hf3⟩ := h.2
  generalize m3.deallocate (mc.next + 1) = M3 at hwf3 hn3 hf3 ⊢
  have hMc : ∀ c, c < mc.next → M3.val c = mc.val c := fun c hc => by
    rw [hf3 c (by cxx_omega) (Or.inl (by cxx_omega)), hf2 c (by cxx_omega) (by cxx_omega), hM1 c hc]
  have hP3 : M3.val mc.next = M2.val mc.next := hf3 _ (by cxx_omega) (Or.inl (by cxx_omega))
  have hdq3 : ∀ d, vectorData M3 (.loc mc.next ([] ++ [0] ++ [0])) d → ∀ c, d.block = some c → M1.next ≤ c :=
    fun d hd c hc => hfq2 d ((vectorData_iff hP3 _ d).1 hd) c hc
  have hdr3 : ∀ d, vectorData M3 (.loc mc.next ([] ++ [1] ++ [0])) d → ∀ c, d.block = some c → M1.next ≤ c :=
    fun d hd c hc => hfr2 d ((vectorData_iff hP3 _ d).1 hd) c hc
  have hq3 : bigIntAt M3 mc.next ([] ++ [0]) qs 0 := bigIntAt_congr hq2 hP3 (fun d hd c hc =>
    hf3 c (by have := hfq2 d hd c hc; cxx_omega) (Or.inr (hfq2 d hd c hc)))
  have hr3 : bigIntAt M3 mc.next ([] ++ [1]) rs 0 := bigIntAt_congr hr2 hP3 (fun d hd c hc =>
    hf3 c (by have := hfr2 d hd c hc; cxx_omega) (Or.inr (hfr2 d hd c hc)))
  have hZ3 : bigIntAt M3 N [] zs 0 := bigIntAt_frame hZ hwfc hMc
  have hsZ3 : ∀ c, StoreIn M3 N c → m.next ≤ c ∧ c ≠ N ∧ c < mc.next := fun c hc => by
    have hc' := (StoreIn_congr (hMc N hNc) c).1 hc
    obtain ⟨d, hd, e⟩ := id hc'
    exact ⟨(hsZ c hc').1, (hsZ c hc').2, vectorData_blk_lt hZ.1 hd hwfc c e⟩
  -- `n = std::move(q)`.
  refine wp_consequence (fun _ M4 h4 => ?_) (fun _ _ h => h.elim)
    (move_assign_correct N [] mc.next [0] zs qs 0 0 M3 hwf3 hZ3 hq3 (by cxx_omega)
      (fun d hd e => by have := hdq3 d hd N e; cxx_omega)
      (fun d₀ hd₀ c hc => by
        have := hsZ3 c ⟨d₀, hd₀, hc⟩
        exact ⟨by cxx_omega, fun d hd e => by have := hdq3 d hd c e; cxx_omega⟩))
  obtain ⟨-, hZ4, he4, hs4, hvd4, hf4, hwf4, hn4, hpN, hpO⟩ := h4
  have hdis : PathDisjoint ([] ++ [0]) ([] ++ [1]) := PathDisjoint.append_singleton (by decide)
  have hd00_10 : PathDisjoint ([0] ++ [0]) ([] ++ [1] ++ [0]) :=
    PathDisjoint.append_left (PathDisjoint.append_left hdis.symm 0).symm 0
  have hd00_11 : PathDisjoint ([0] ++ [0]) ([] ++ [1] ++ [1]) :=
    PathDisjoint.append_left (PathDisjoint.append_left hdis.symm 1).symm 0
  obtain ⟨dr, hdr⟩ := vectorAt_data hr3.1
  have hf4' : ∀ c, c ≠ N → c ≠ mc.next → (c < m.next ∨ mc.next ≤ c) → M4.val c = M3.val c := fun c h1 h2 h3 =>
    hf4 c h1 h2 (fun d₀ hd₀ e => by
      have := hsZ3 c ⟨d₀, hd₀, e⟩; rcases h3 with h3 | h3 <;> cxx_omega)
  have hr4 : bigIntAt M4 mc.next ([] ++ [1]) rs 0 :=
    ⟨vectorAt_of_read hr3.1 hdr (hpO _ hd00_10) (fun c hc => by
        have := hdr3 dr hdr c hc; exact hf4' c (by cxx_omega) (by cxx_omega) (Or.inr (by cxx_omega))),
      by rw [hpO _ hd00_11]; exact hr3.2⟩
  -- `r.to<int>()`, `get_digit_char`.
  simp only [Ptr.field_loc]
  refine to_int32_correct mc.next ([] ++ [1]) rs 0 M4 hr4 hwr _ _ ?_
  rw [hr', BitVec.ofInt_natCast]
  refine wp_consequence (fun c M5 hc => ?_) (fun _ _ h => h.elim)
    (StrUtilsProofs.get_digit_char_correct (value zs % b) (by
      have := Nat.mod_lt (value zs) (show 0 < b by cxx_omega); cxx_omega) M4)
  obtain ⟨hM5, hcv⟩ := hc
  subst M5
  -- The result string, unchanged so far.
  obtain ⟨bS, hdS, hvS⟩ := stringAt_data hsS0
  have hbS : m.next ≤ bS ∧ bS < mc.next ∧ ¬StoreIn mc N bS ∧ bS ≠ N :=
    ⟨hdS0 _ bS hdS rfl, Mem.blk_lt_of_val hwfc hvS, (hsS _ bS hdS rfl).1, (hsS _ bS hdS rfl).2⟩
  have hrbN : rb ≠ N := by cxx_omega
  have hS4 : stringAt 64 M4 (.loc rb rp) str := by
    refine stringAt_congr hsS0 (Mem.read_of_val_eq (by rw [hf4' rb hrbN (by cxx_omega) (Or.inl hrb), hMc rb (by cxx_omega)]))
      (fun d c hd hc => ?_)
    rw [stringData_unique hd hdS] at hc
    simp [Ptr.block] at hc
    subst hc
    rw [hf4 _ (by cxx_omega) (by cxx_omega) (fun d₀ hd₀ e => hbS.2.2.1 ((StoreIn_congr (hMc N hNc) _).1 ⟨d₀, hd₀, e⟩)),
      hMc _ hbS.2.1]
  have hW64 : W ≤ 64 := by decide
  have hstrl : str.length ≤ W * 2 ^ 50 := by
    have hD := digits_length_le hb2 (W * 2 ^ 50) X
      (Nat.le_trans hW1 (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos 50))) hX
    rcases hrel with ⟨rfl, -⟩ | ⟨-, he⟩
    · simp
    · have := congrArg List.length he; simp at this; cxx_omega
  -- `str_number.append(1, c)`.
  refine wp_string_append_n_char hS4 hwf4 (1#64) _ (by
      have : W * 2 ^ 50 ≤ 64 * 2 ^ 50 := Nat.mul_le_mul_right _ hW64
      simp; cxx_omega) _ _ (fun M6 hs6 hkM6 hold6 hfresh6 hpath6 => ?_)
  have hwf6 := hkM6.wf
  have hn6 := hkM6.next_le
  have hfr6 := hkM6.val₂
  simp only [show (1#64).toNat = 1 from rfl, List.replicate_one] at hs6
  have hrb4 : M4.val rb = mc.val rb := by rw [hf4' rb hrbN (by cxx_omega) (Or.inl hrb), hMc rb (by cxx_omega)]
  have hf6' : ∀ c, c < M4.next → c ≠ rb → c ≠ bS → M6.val c = M4.val c := fun c h1 h2 h3 =>
    hfr6 c h1 (by simp [Ptr.block]; cxx_omega) (fun d hd e => by
      rw [stringData_unique ((stringData_of_val hrb4).mp hd) hdS] at e
      simp [Ptr.block] at e; cxx_omega)
  have hP6 : M6.val mc.next = M4.val mc.next := hf6' _ (by cxx_omega) (by cxx_omega) (by cxx_omega)
  have hdr4 : vectorData M4 (.loc mc.next ([] ++ [1] ++ [0])) dr := by
    have h := hdr; unfold vectorData at h ⊢; simp only [Ptr.field_loc] at h ⊢
    rw [hpO _ (PathDisjoint.append_left hd00_10.symm 0).symm]; exact h
  have hdrB : ∀ c, dr.block = some c → M1.next ≤ c ∧ c < M4.next := fun c hc =>
    ⟨hdr3 dr hdr c hc, vectorData_blk_lt hr4.1 hdr4 hwf4 c hc⟩
  have he6 : M6.read (.loc mc.next ([0] ++ [0])) = some (.struct [.ptr .null, .bv 64 0, .bv 64 0]) := by
    rw [Mem.read_of_val_eq hP6]; exact he4
  -- `~pair()` of `arg` and its free.
  refine bigint_pair_dtor_free hwf6 (vectorAt_empty_of_read he6)
    (vectorAt_of_read hr4.1 hdr4 (Mem.read_of_val_eq hP6) (fun c hc => by
      have := hdrB c hc; exact hf6' c (by cxx_omega) (by cxx_omega) (by cxx_omega)))
    (fun d0 d1 h0 h1 c hc e => by rw [vectorData_null_block he6 h0] at hc; simp at hc) _ _
    (fun M7 hwf7 hn7 hf7 => ?_)
  have hdr6 : vectorData M6 (.loc mc.next ([] ++ [1] ++ [0])) dr := (vectorData_iff hP6 _ dr).2 hdr4
  have hf7' : ∀ c, c ≠ mc.next → dr.block ≠ some c → M7.val c = M6.val c := fun c h1 h2 =>
    hf7 c h1 (fun d hd e => by rw [vectorData_null_block he6 hd] at e; simp at e)
      (fun d hd e => by rw [vectorData_unique hd hdr6] at e; exact h2 e)
  obtain ⟨dq, hdq⟩ := vectorAt_data hq3.1
  have hdq4 := hvd4 dq hdq
  have hdqB : ∀ c, dq.block = some c → M1.next ≤ c ∧ c < M4.next ∧ dr.block ≠ some c := fun c hc =>
    ⟨hdq3 dq hdq c hc, vectorData_blk_lt hZ4.1 hdq4 hwf4 c hc,
      hap2 dq dr ((vectorData_iff hP3 _ dq).1 hdq) ((vectorData_iff hP3 _ dr).1 hdr) c hc⟩
  have hZ7 : bigIntAt M7 N [] qs 0 := bigIntAt_congr hZ4
    (by rw [hf7' N (by cxx_omega) (fun e => by have := (hdrB N e).1; cxx_omega),
          hf6' N (by cxx_omega) (Ne.symm hrbN) (Ne.symm hbS.2.2.2)])
    (fun d hd c hc => by
      rw [vectorData_unique hd hdq4] at hc
      have := hdqB c hc
      rw [hf7' c (by cxx_omega) this.2.2, hf6' c this.2.1 (by cxx_omega) (by cxx_omega)])
  -- The new state: `n` holds `q / b`, the string one more digit.
  have hmd : value zs % b < 16 := by have := Nat.mod_lt (value zs) (show 0 < b by cxx_omega); cxx_omega
  have hc' : c = BitVec.ofNat 8 (Nat.digitChar (value zs % b)).toNat := by
    apply BitVec.eq_of_toNat_eq
    rw [hcv, digit_char_eq _ hmd, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (digit_char_lt _ hmd)]
  subst hc'
  have hvq : value qs = value zs / b := by rw [toInt_zero] at hq'; exact_mod_cast hq'
  obtain ⟨bS6, hdS6, hvS6⟩ := stringAt_data hs6
  have hbS6 : M4.next ≤ bS6 := hfresh6 _ bS6 hdS6 rfl
  have hdrne : ∀ c, c < M1.next → dr.block ≠ some c := fun c hc e => by have := (hdrB c e).1; cxx_omega
  have hrb7 : M7.val rb = M6.val rb := hf7' rb (by cxx_omega) (hdrne rb (by cxx_omega))
  have hS7 : stringAt 64 M7 (.loc rb rp) (str ++ [BitVec.ofNat 8 (Nat.digitChar (value zs % b)).toNat]) := by
    refine stringAt_congr hs6 (Mem.read_of_val_eq hrb7) (fun d c hd hc => ?_)
    rw [stringData_unique hd hdS6] at hc
    simp [Ptr.block] at hc
    subst hc
    exact hf7' _ (by cxx_omega) (fun e => by have := (hdrB _ e).2; cxx_omega)
  have hB7 : ToString10Proofs.Building m rb rp (str ++ [BitVec.ofNat 8 (Nat.digitChar (value zs % b)).toNat]) M7 := by
    refine ⟨hS7, fun d c hd hc => ?_, fun c hc hcr => ?_, hwf7, by cxx_omega⟩
    · have hd6 := (stringData_of_val hrb7).mp hd
      rw [stringData_unique hd6 hdS6] at hc
      simp [Ptr.block] at hc
      cxx_omega
    · rw [hf7' c (by cxx_omega) (hdrne c (by cxx_omega)), hf6' c (by cxx_omega) hcr (by cxx_omega),
        hf4' c (by cxx_omega) (by cxx_omega) (Or.inl hc), hMc c (by cxx_omega), hfS0 c hc hcr]
  have hN74 : M7.val N = M4.val N := by
    rw [hf7' N (by cxx_omega) (hdrne N (by cxx_omega)), hf6' N (by cxx_omega) (Ne.symm hrbN) (Ne.symm hbS.2.2.2)]
  have hsZ7 : ∀ c, StoreIn M7 N c → m.next ≤ c ∧ c ≠ N := fun c hc => by
    obtain ⟨d, hd, e⟩ := (StoreIn_congr hN74 c).1 hc
    rw [vectorData_unique hd hdq4] at e
    have := hdqB c e
    cxx_omega
  have hsS7 : ∀ d c, stringData M7 (.loc rb rp) d → d.block = some c → ¬StoreIn M7 N c ∧ c ≠ N := by
    intro d c hd hc
    have hd6 := (stringData_of_val hrb7).mp hd
    rw [stringData_unique hd6 hdS6] at hc
    simp [Ptr.block] at hc
    subst hc
    refine ⟨fun h => ?_, by cxx_omega⟩
    obtain ⟨d', hd', e⟩ := (StoreIn_congr hN74 _).1 h
    rw [vectorData_unique hd' hdq4] at e
    have := hdqB _ e
    cxx_omega
  have hq0b : 0 < b := by cxx_omega
  refine is_zero_correct N [] qs M7 hZ7.1 _ _ ⟨fun hz => ?_, fun hz => ?_⟩
  · -- `n` is zero: the loop ends.
    have hqs : qs = [] := by simpa using hz
    have hlt : value zs < b := by
      rw [hqs] at hvq; simp [value] at hvq; exact (Nat.div_eq_zero_iff_lt hq0b).mp hvq.symm
    refine hQ M7 ⟨qs, _, hZ7, hwq, hB7, ?_, hmN, by cxx_omega, hsZ7, hsS7⟩
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append, Nat.mod_eq_of_lt hlt]
    rcases hrel with ⟨rfl, hX'⟩ | ⟨-, he⟩
    · rw [← hX', digits_of_lt hlt]; rfl
    · rw [he, digits_of_lt hlt]; rfl
  · -- `n` is not zero: the next step.
    have hqs : qs ≠ [] := by simpa using hz
    have hq0 : 0 < value qs := by
      rcases Nat.eq_zero_or_pos (value qs) with h | h
      · exact absurd ((eq_nil_iff_val_eq_zero qs hwq.1).mpr h) hqs
      · exact h
    have hle : b ≤ value zs := by
      rw [hvq] at hq0; exact (Nat.div_pos_iff.mp hq0).2
    refine ⟨⟨qs, _, hZ7, hwq, hB7, by rw [hvq]; exact Nat.le_trans (Nat.div_le_self _ _) hZX, Or.inr ⟨hq0, ?_⟩,
      hmN, by cxx_omega, hsZ7, hsS7⟩, ?_⟩
    · rw [hvq, List.reverse_append, List.reverse_singleton, List.singleton_append]
      rcases hrel with ⟨rfl, hX'⟩ | ⟨-, he⟩
      · rw [← hX', digits_of_le (by cxx_omega) (by cxx_omega)]; rfl
      · rw [he, digits_of_le (by cxx_omega) hle, List.append_assoc]; rfl
    · rw [otherVal_eq hZ7, otherVal_eq hZ, hvq]
      exact Nat.div_lt_self (by cxx_omega) (by cxx_omega)

/-- The end of `to_string_any`: `std::reverse(str_number.begin(), str_number.end())`, then `~BigInt()` of `n` and its
free. -/
theorem any_tail {m M : Mem} {rb : Nat} {rp : List Nat} {N : Nat} {cs : List (BitVec 8)} {zs : List (BitVec W)}
    (hrb : rb < m.next) (hB : ToString10Proofs.Building m rb rp cs M) (hZ : bigIntAt M N [] zs 0) (hmN : m.next ≤ N)
    (hsZ : ∀ c, StoreIn M N c → m.next ≤ c ∧ c ≠ N)
    (hsS : ∀ d c, stringData M (.loc rb rp) d → d.block = some c → ¬StoreIn M N c ∧ c ≠ N)
    (Q : Mem → Prop) (hQ : ∀ M', ToString10Proofs.Building m rb rp cs.reverse M' → Q M')
    (E1 E2 E3 E4 : Exn → Mem → Prop) :
    wp (string.begin_ 64 (.loc rb rp)) (fun d M1 => wp (string.end_ 64 (.loc rb rp)) (fun e M2 =>
      wp (algorithm.reverse d e) (fun _ M3 => wp (Cpp.yabil.bigint.BigInt.dtor (.loc N []))
        (fun _ M4 => (M4.val N).isSome = true ∧ Q (M4.deallocate N)) E4 M3) E3 M2) E2 M1) E1 M := by
  obtain ⟨hS, hdS, hfS, hwfM, hnM⟩ := hB
  refine wp_string_begin hS _ _ (fun d hd => ?_)
  refine wp_string_end hS _ _ (fun d' hd' => ?_)
  rw [stringData_unique hd' hd]
  refine wp_string_reverse hS hd _ _ (fun M3 hs3 hd3 hc3 => ?_)
  obtain ⟨hf3, _, hwf3, hn3, _, _⟩ := hc3
  obtain ⟨bS, hdS', hvS⟩ := stringAt_data hS
  have hdb : d = .loc bS [0] := stringData_unique hd hdS'
  subst hdb
  have hbS := hsS _ bS hdS' rfl
  have hbm := hdS _ bS hdS' rfl
  have hN3 : M3.val N = M.val N := hf3 N (by simp [Ptr.block]; exact hbS.2)
  have hZ3 : bigIntAt M3 N [] zs 0 := bigIntAt_congr hZ hN3 (fun d hd c hc => hf3 c (by
    simp [Ptr.block]; intro e; subst e; exact hbS.1 ⟨d, hd, hc⟩))
  refine dtor_free_temp (hwf3 hwfM) hZ3 (fun d hd e => (hsZ N ⟨d, (vectorData_iff hN3 _ d).1 hd, e⟩).2 rfl) _ _
    (fun M4 hwf4 hn4 hf4 => hQ _ ?_)
  have hst : ∀ c, StoreIn M3 N c → m.next ≤ c ∧ c ≠ N ∧ c ≠ bS := fun c hc => by
    have hc' := (StoreIn_congr hN3 c).1 hc
    exact ⟨(hsZ c hc').1, (hsZ c hc').2, fun e => by subst e; exact hbS.1 hc'⟩
  have hf4' : ∀ c, c ≠ N → (c < m.next ∨ c = bS) → M4.val c = M3.val c := fun c h1 h2 =>
    hf4 c h1 (fun d hd e => by have := hst c ⟨d, hd, e⟩; rcases h2 with h2 | h2 <;> cxx_omega)
  have hrb4 : M4.val rb = M.val rb := by rw [hf4' rb (by cxx_omega) (Or.inl hrb), hf3 rb (by simp [Ptr.block]; cxx_omega)]
  refine ⟨stringAt_congr hs3 (Mem.read_of_val_eq (by rw [hf4' rb (by cxx_omega) (Or.inl hrb)])) (fun d c hd hc => ?_),
    fun d c hd hc => ?_, fun c hc hcr => ?_, hwf4, by rw [hn4, hn3]; exact hnM⟩
  · have hd' := (stringData_of_val (show M3.val rb = M.val rb from
      hf3 rb (by simp [Ptr.block]; cxx_omega))).mp hd
    rw [stringData_unique hd' hdS'] at hc; simp [Ptr.block] at hc; subst hc
    exact hf4' _ (Ne.symm (Ne.symm hbS.2)) (Or.inr rfl)
  · rw [stringData_unique ((stringData_of_val hrb4).mp hd) hdS'] at hc
    simp [Ptr.block] at hc; cxx_omega
  · rw [hf4' c (by cxx_omega) (Or.inl hc), hf3 c (by simp [Ptr.block]; cxx_omega), hfS c hc hcr]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
/-- **`to_string_any(number, base)`** for a base from 2 to 16 (canonical `number` of fewer than `2^50` limbs,
`ret` a struct outside `number`'s block and storage): the sign and the digits of `|number|` in `base`, in the string
made at `ret`. -/
theorem to_string_any_correct (nb : Nat) (np : List Nat)
    (xs : List (BitVec W)) (s : BitVec 8) (b : Nat) (hb2 : 2 ≤ b) (hb16 : b ≤ 16) (rb : Nat) (rp : List Nat)
    (os : List Val) (m : Mem) (hwf : m.wf)
    (hx : bigIntAt m nb np xs s) (hw : WellFormed xs s) (hxl : xs.length < 2 ^ 50)
    (hold : m.read (.loc rb rp) = some (.struct os)) (hrb : rb ≠ nb)
    (hrs : ∀ d, vectorData m (.loc nb (np ++ [0])) d → d.block ≠ some rb) :
    wpOk (Cpp.yabil.bigint.impl.anonymous.to_string_any (.loc nb np) (BitVec.ofNat 32 b) (.loc rb rp)) (fun _ m' =>
      ToString10Proofs.Building m rb rp ((if toInt xs s < 0 then [45#8] else []) ++ digits b (toInt xs s).natAbs) m')
      m := by
  have hrbm : rb < m.next := Mem.blk_lt_of_read hwf hold
  unfold Cpp.yabil.bigint.impl.anonymous.to_string_any
  cxx_vcgen
  refine wp_string_ctor hwf hold _ _ (fun m1 hs1 hkm1 hfresh1 hpath1 => ?_)
  have hwf1 := hkm1.wf
  have hn1 := hkm1.next_le
  have hfr1 := hkm1.val
  have hnb : nb < m.next := Mem.blk_lt_of_read hwf hx.2
  have hx1 : bigIntAt m1 nb np xs s := bigIntAt_congr hx (hfr1 nb hnb (by simp [Ptr.block]; cxx_omega))
    (fun d hd c hc => hfr1 c (vectorData_blk_lt hx.1 hd hwf c hc)
      (by simp [Ptr.block]; intro e; subst e; exact hrs d hd hc))
  obtain ⟨v, sv, hBi⟩ := bigint_ind_eq
  -- `n = number.abs()` in the new block `N = m1.next`.
  refine wp_consequence (fun _ M2 h2 => ?_) (fun _ _ h => h.elim)
    (abs_correct nb np xs s (m1.allocate CppClass.yabil.bigint.BigInt.indeterminate) (Mem.wf_allocate hwf1 _)
      (bigIntAt_frame hx1 hwf1 (fun c hc => alloc_val _ _ c hc)) (by cxx_omega) m1.next [] v sv
      (by simp [Mem.read_loc, Mem.val_allocate, hBi])
      (fun d hd e => by
        have hd1 := (vectorData_iff (alloc_val _ _ nb (by cxx_omega)) _ d).1 hd
        have := vectorData_blk_lt hx1.1 hd1 hwf1 _ e; cxx_omega))
  obtain ⟨zs, sz, hZ, hwZ, hvZ, hwf2, hn2, hf2, hs2⟩ := h2
  simp only [Mem.allocate_next] at hn2 hf2 hs2
  have hsz : sz = 0 := sign_zero_of_nonneg zs sz hwZ (by rw [hvZ]; exact Int.natCast_nonneg _)
  subst hsz
  have hvz : value zs = value xs := by rw [toInt_zero] at hvZ; exact_mod_cast hvZ
  have hf21 : ∀ c, c < m1.next → M2.val c = m1.val c := fun c hc => by
    rw [hf2 c (by cxx_omega) (by cxx_omega), alloc_val _ _ c hc]
  obtain ⟨bS, hdS, hvS⟩ := stringAt_data hs1
  have hbS : m.next ≤ bS ∧ bS < m1.next := ⟨hfresh1 _ bS hdS rfl, Mem.blk_lt_of_val hwf1 hvS⟩
  have hrb2 : M2.val rb = m1.val rb := hf21 rb (by cxx_omega)
  have hS2 : stringAt 64 M2 (.loc rb rp) [] := stringAt_congr hs1 (Mem.read_of_val_eq hrb2) (fun d c hd hc => by
    rw [stringData_unique hd hdS] at hc; simp [Ptr.block] at hc; subst hc; exact hf21 _ hbS.2)
  have hxv : value xs < 2 ^ (W * 2 ^ 50) := Nat.lt_of_lt_of_le (Limbs.value_lt xs)
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by cxx_omega)))
  -- The loop.
  refine any_loop_correct m hwf rb rp hrbm m1.next b (value xs) hb2 hb16 hxv M2
    ⟨zs, [], hZ, hwZ, ⟨hS2, fun d c hd hc => ?_, fun c hc hcr => ?_, hwf2, by cxx_omega⟩, by cxx_omega, Or.inl ⟨rfl, hvz⟩,
      by cxx_omega, by cxx_omega, fun c hc => ?_, fun d c hd hc => ?_⟩ _ _ (fun mc hD => ?_)
  · rw [stringData_unique ((stringData_of_val hrb2).mp hd) hdS] at hc
    simp [Ptr.block] at hc; cxx_omega
  · rw [hf21 c (by cxx_omega), hfr1 c hc (by simp [Ptr.block]; cxx_omega)]
  · obtain ⟨d, hd, e⟩ := hc; have := hs2 d hd c e; cxx_omega
  · rw [stringData_unique ((stringData_of_val hrb2).mp hd) hdS] at hc
    simp [Ptr.block] at hc; subst hc
    exact ⟨fun ⟨d', hd', e⟩ => by have := hs2 d' hd' _ e; cxx_omega, by cxx_omega⟩
  obtain ⟨zs', str, hZc, hwZc, hBc, hrev, hmNc, hNc, hsZc, hsSc⟩ := hD
  have hsg : mc.read ((Ptr.loc nb np).field 1) = some (.bv 8 s) := by
    rw [Ptr.field_loc, Mem.read_of_val_eq (hBc.2.2.1 nb hnb (fun e => hrb e.symm))]; exact hx.2
  unfold Cpp.yabil.bigint.BigInt.get_sign
  rw [wp_load]
  refine ⟨_, hsg, s, by simp [ofVal_bv], ?_⟩
  have hna : (toInt xs s).natAbs = value xs := natAbs_toInt xs s
  have hW64 : W ≤ 64 := by decide
  have hstrl : str.length ≤ W * 2 ^ 50 := by
    have hD := digits_length_le hb2 (W * 2 ^ 50) (value xs) (Nat.le_trans (by simp [W,
      CppType.yabil.bigint.bigint_base_t.width]) (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos 50))) hxv
    have := congrArg List.length hrev; simp at this; cxx_omega
  refine ⟨fun h1 => ?_, fun h0 => ?_⟩
  · -- `number` is negative: `str_number += '-'`.
    have hs1' : s = 1 := by simpa using h1
    have hx0 : xs ≠ [] := fun e => by have := hw.2.1 e; rw [hs1'] at this; exact absurd this (by decide)
    have hneg : toInt xs s < 0 := by
      have : 0 < value xs := Nat.pos_of_ne_zero (fun h => hx0 ((eq_nil_iff_val_eq_zero xs hw.1).mpr h))
      simp [toInt, hs1']; cxx_omega
    obtain ⟨hSc, hdSc, hfSc, hwfc, hnc⟩ := hBc
    refine wp_string_append_char hSc hwfc 45#8 (by
        have : W * 2 ^ 50 ≤ 64 * 2 ^ 50 := Nat.mul_le_mul_right _ hW64
        cxx_omega) _ _ (fun M5 hs5 hkM5 hold5 hfresh5 hpath5 => ?_)
    have hwf5 := hkM5.wf
    have hn5 := hkM5.next_le
    have hfr5 := hkM5.val₂
    obtain ⟨bS', hdS', hvS'⟩ := stringAt_data hSc
    have hbS' := hsSc _ bS' hdS' rfl
    have hbm' := hdSc _ bS' hdS' rfl
    have hf5' : ∀ c, c < mc.next → c ≠ rb → c ≠ bS' → M5.val c = mc.val c := fun c h1 h2 h3 =>
      hfr5 c h1 (by simp [Ptr.block]; cxx_omega) (fun d hd e => by
        rw [stringData_unique hd hdS'] at e; simp [Ptr.block] at e; cxx_omega)
    have hN5 : M5.val m1.next = mc.val m1.next := hf5' _ hNc (by cxx_omega) (Ne.symm hbS'.2)
    have hstN : ∀ c, StoreIn mc m1.next c → c < mc.next ∧ c ≠ bS' := fun c hc => by
      obtain ⟨d, hd, e⟩ := id hc
      exact ⟨vectorData_blk_lt hZc.1 hd hwfc c e, fun h => by subst h; exact hbS'.1 hc⟩
    refine any_tail hrbm ⟨hs5, fun d c hd hc => ?_, fun c hc hcr => ?_, hwf5, by cxx_omega⟩
      (bigIntAt_congr hZc hN5 (fun d hd c hc => by
        have := hstN c ⟨d, hd, hc⟩; exact hf5' c this.1 (by have := hsZc c ⟨d, hd, hc⟩; cxx_omega) this.2))
      hmNc (fun c hc => hsZc c ((StoreIn_congr hN5 c).1 hc)) (fun d c hd hc => ?_) _ (fun M' hB' => ?_) _ _ _ _
    · have := hfresh5 d c hd hc; cxx_omega
    · rw [hf5' c (by cxx_omega) hcr (by cxx_omega), hfSc c hc hcr]
    · have := hfresh5 d c hd hc
      exact ⟨fun h => by have := (hstN c ((StoreIn_congr hN5 c).1 h)).1; cxx_omega, by cxx_omega⟩
    · rw [List.reverse_append, hrev, if_pos hneg, hna] at *
      simpa using hB'
  · -- `number` is not negative.
    have hs0 : s ≠ 1 := by simpa using h0
    have hnn : ¬toInt xs s < 0 := by
      unfold toInt; split
      · exact absurd ‹_› hs0
      · cxx_omega
    refine any_tail hrbm hBc hZc hmNc hsZc hsSc _ (fun M' hB' => ?_) _ _ _ _
    rw [if_neg hnn, hna, List.nil_append, ← hrev]
    exact hB'

/-- **`to_string(number, base)`** for a base from 2 to 16 other than 2, 8, 10, 16 (as `to_string_any_correct`; the
literal `"0"` still holding its initial characters): `"0"` for zero, else `to_string_any(number, base)`. -/
theorem to_string_other_base_correct (nb : Nat) (np : List Nat)
    (xs : List (BitVec W)) (s : BitVec 8) (b : Nat) (hb2 : 2 ≤ b) (hb16 : b ≤ 16)
    (hb : b ≠ 2 ∧ b ≠ 8 ∧ b ≠ 10 ∧ b ≠ 16) (rb : Nat) (rp : List Nat) (os : List Val) (m : Mem) (hwf : m.wf)
    (hx : bigIntAt m nb np xs s) (hw : WellFormed xs s) (hxl : xs.length < 2 ^ 50)
    (hold : m.read (.loc rb rp) = some (.struct os)) (hrb : rb ≠ nb)
    (hrs : ∀ d, vectorData m (.loc nb (np ++ [0])) d → d.block ≠ some rb)
    (hlit : m.read Cpp.string_literal_4907F150260F32CE = some (.array [.bv 8 48, .bv 8 0])) :
    wpOk (Cpp.yabil.bigint.impl.to_string (.loc nb np) (BitVec.ofNat 32 b) (.loc rb rp)) (fun _ m' =>
      ToString10Proofs.Building m rb rp ((if toInt xs s < 0 then [45#8] else []) ++ digits b (toInt xs s).natAbs) m')
      m := by
  unfold Cpp.yabil.bigint.impl.to_string
  cxx_vcgen [Cpp.yabil.bigint.impl.anonymous.check_base, Cpp.yabil.bigint.BigInt.is_zero]
  have hbB : (BitVec.ofNat 32 b).toNat = b := by rw [BitVec.toNat_ofNat]; cxx_omega
  have hk : ∀ k : BitVec 32, k.toNat ≠ b → ¬(BitVec.ofNat 32 b == k) = true := fun k hk e => by
    simp only [beq_iff_eq] at e; apply hk; rw [← e, hbB]
  refine ⟨fun h => absurd h (by simp [BitVec.ult, hbB]; cxx_omega), fun _ => ?_⟩
  simp only [Ptr.field_loc]
  rw [wp_vector_size hx.1]
  have hl := vectorAt_length_lt hx.1
  simp only [List.length_map] at hl ⊢
  by_cases hxs : xs = []
  · subst hxs
    refine ⟨fun _ => ?_, fun h => absurd (by decide) h⟩
    have hA : arrayAt m (Cpp.string_literal_4907F150260F32CE.field 0) ([48#8] ++ [0#8]) :=
      ⟨_, [], 0, _, rfl, hlit, by simp, fun k hk => by
        rcases k with _ | _ | k
        · rfl
        · rfl
        · simp at hk; cxx_omega⟩
    refine wp_string_ctor_cstr hwf hold hA (by decide) (by decide) _ _ (fun m' hs' hkm' hfresh' _ => ?_)
    have hwf' := hkm'.wf
    have hn' := hkm'.next_le
    have hfr' := hkm'.val
    rw [hw.2.1 rfl, show toInt [] (0 : BitVec 8) = 0 from rfl, if_neg (by decide), Int.natAbs_zero,
      digits_of_lt (by cxx_omega : 0 < b)]
    exact ⟨hs', hfresh', fun c hc hcr => hfr' c hc (by simp [Ptr.block]; cxx_omega), hwf', hn'⟩
  · have hne : BitVec.ofNat 64 xs.length ≠ 0 := fun e => by
      have := congrArg BitVec.toNat e
      rw [toNat_ofNat_lt hl] at this
      exact hxs (List.length_eq_zero_iff.mp (by simpa using this))
    refine ⟨fun h => absurd (by simpa using h) hne, fun _ => ⟨fun h => absurd h (hk _ (by simp; cxx_omega)),
      fun _ => ⟨fun h => absurd h (hk _ (by simp; cxx_omega)), fun _ => ⟨fun h => absurd h (hk _ (by simp; cxx_omega)),
        fun _ => ⟨fun h => absurd h (hk _ (by simp; cxx_omega)), fun _ => ?_⟩⟩⟩⟩⟩
    exact to_string_any_correct nb np xs s b hb2 hb16 rb rp os m hwf hx hw hxl hold hrb hrs

end ToStringAnyProofs
