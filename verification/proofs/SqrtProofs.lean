/-
Proofs about `math::sqrt` of libs/math/src/Math.cpp (from line 221), for 64- and 32-bit limbs.
-/
import Gen.Bigint
import CxxTactic
import DivOperatorProofs

open Cxx CxxStd
namespace SqrtProofs
open BigIntBasics BigIntMembers CompareProofs CtorProofs DivOperatorProofs DivUnbalancedProofs DivideProofs Limbs
  OperatorPlusProofs ShiftProofs

/-! ### Integer facts -/

theorem two_mul_le (a b : Nat) : 2 * a * b ≤ a * a + b * b := by
  rcases Nat.le_total a b with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h; grind
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h; grind

/-- Every number has an integer square root. -/
theorem exists_isqrt : ∀ n : Nat, ∃ s, s * s ≤ n ∧ n < (s + 1) * (s + 1)
  | 0 => ⟨0, by simp⟩
  | n + 1 => by
    obtain ⟨s, h1, h2⟩ := exists_isqrt n
    by_cases h : n + 1 < (s + 1) * (s + 1)
    · exact ⟨s, by cxx_omega, h⟩
    · have : (s + 1) * (s + 1) < (s + 1 + 1) * (s + 1 + 1) := Nat.mul_lt_mul'' (by cxx_omega) (by cxx_omega)
      exact ⟨s + 1, by cxx_omega, by cxx_omega⟩

/-- One integer Newton step stays at or above `⌊√n⌋`. -/
theorem sqrt_step_ge (n s t : Nat) (hs : s * s ≤ n) (ht : 0 < t) : s ≤ (t + n / t) / 2 := by
  have h1 := Nat.lt_mul_div_succ n ht
  have h2 := two_mul_le s t
  apply Classical.byContradiction
  intro hlt
  have h3 : t * (n / t + 1) + t * t ≤ t * (2 * s) := by
    rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by cxx_omega)
  have h4 : t * (2 * s) = 2 * s * t := by rw [Nat.mul_comm, Nat.mul_assoc]
  cxx_omega

/-- Above `⌊√n⌋` the Newton step decreases. -/
theorem sqrt_step_lt (n s t : Nat) (hs1 : n < (s + 1) * (s + 1)) (hst : s < t) : (t + n / t) / 2 < t := by
  have h1 : (s + 1) * (s + 1) ≤ t * t := Nat.mul_le_mul (by cxx_omega) (by cxx_omega)
  have h2 : n / t < t := (Nat.div_lt_iff_lt_mul (by cxx_omega)).mpr (by cxx_omega)
  cxx_omega

/-! ### `BigInt()` and `BigInt::operator=(const BigInt &)` -/

/-- **`BigInt::operator=(const BigInt &other)`** (the implicit copy assignment), `this` and `other` in different
blocks: both hold `other`'s limbs and sign; `this`'s storage is new (at or above `m.next`) or its old one. Only the
block of `this` and its old storage change below `m.next`. -/
theorem copy_assign_correct (tb : Nat) (tp : List Nat) (ob : Nat) (op : List Nat) (xs ys : List (BitVec W))
    (sx sy : BitVec 8) (m : Mem) (hwf : m.wf) (hx : bigIntAt m tb tp xs sx) (hy : bigIntAt m ob op ys sy)
    (hyl : ys.length < 2 ^ 63) (htob : tb ≠ ob) (hsep : ∀ d, vectorData m (.loc ob (op ++ [0])) d → d.block ≠ some tb)
    (hsep₀ : ∀ d₀, vectorData m (.loc tb (tp ++ [0])) d₀ → ∀ b, d₀.block = some b →
      b ≠ ob ∧ ∀ d, vectorData m (.loc ob (op ++ [0])) d → d.block ≠ some b) :
    wpOk (cxx_fn% yabil.bigint.BigInt.«operator=» "const BigInt &" (.loc tb tp) (.loc ob op)) (fun r m' =>
      r = .loc tb tp ∧ bigIntAt m' tb tp ys sy ∧ bigIntAt m' ob op ys sy ∧ m'.wf ∧ m.next ≤ m'.next ∧
      (∀ b, b < m.next → b ≠ tb → (∀ d₀, vectorData m (.loc tb (tp ++ [0])) d₀ → d₀.block ≠ some b) →
        m'.val b = m.val b) ∧
      (∀ d b, vectorData m' (.loc tb (tp ++ [0])) d → d.block = some b → b < m.next →
        vectorData m (.loc tb (tp ++ [0])) d) ∧
      (∀ q, PathDisjoint tp q → m'.read (.loc tb q) = m.read (.loc tb q))) m := by
  cxx_vcgen [cxx_fn% yabil.bigint.BigInt.«operator=» "const BigInt &"]
  simp only [Ptr.field_loc]
  have hdis : PathDisjoint (tp ++ [0]) (tp ++ [1]) := PathDisjoint.append_singleton (by decide)
  have hob : ob < m.next := Mem.blk_lt_of_read hwf hy.2
  have hobo : ∀ d₀, vectorData m (.loc tb (tp ++ [0])) d₀ → d₀.block ≠ some ob := fun d₀ hd₀ e =>
    (hsep₀ d₀ hd₀ ob e).1 rfl
  refine wp_vector_assign_copy _ _ tb (tp ++ [0]) (.loc ob (op ++ [0])) _ _ m hwf hx.1 hy.1
    (fun _ _ e => by simp only [Ptr.loc.injEq] at e; exact Or.inl (e.1 ▸ htob)) hsep
    (fun d₀ hd₀ b hb => ⟨by
        simp only [Ptr.block, ne_eq, Option.some.injEq]; exact fun e => (hsep₀ d₀ hd₀ b hb).1 e.symm,
      (hsep₀ d₀ hd₀ b hb).2⟩)
    (fun c _ hc => by simp only [CxxTarget.stdImpl, CxxStd.libcxx, CxxStd.libstdcxxOf, List.length_map] at hc ⊢; cxx_omega) _ _
    (fun m' hv _ hk hold _ hpath => ?_)
  have hwf' := hk.wf
  have hn := hk.next_le
  have hfr := hk.val₂
  replace hpath := hpath.loc
  have hfo : m'.val ob = m.val ob := hfr ob hob (Ne.symm htob) (hobo · ·)
  have hs' : m'.read (.loc ob (op ++ [1])) = some (.bv 8 sy) := by rw [Mem.read_of_val_eq hfo]; exact hy.2
  have hx1 : m.read (.loc tb (tp ++ [1])) = some (.bv 8 sx) := hx.2
  have h1' : m'.read (.loc tb (tp ++ [1])) = some (.bv 8 sx) := by rw [hpath _ hdis]; exact hx1
  obtain ⟨m'', hw⟩ := Mem.write_exists m' tb (tp ++ [1]) (Storable.toVal sy) _ h1'
  have hfr'' : ∀ b, b ≠ tb → m''.val b = m'.val b := fun b hb => Mem.val_write_other _ _ _ _ _ _ hw (Ne.symm hb)
  refine ⟨_, hs', sy, Storable.ofVal_toVal _, m'', hw,
    ⟨vectorAt_write_disjoint hv hw hdis, Mem.read_write_same _ _ _ _ _ hw⟩,
    bigIntAt_congr hy (by rw [hfr'' ob (Ne.symm htob), hfo]) (fun d hd b hb => by
      have hbl := vectorData_blk_lt hy.1 hd hwf b hb
      rw [hfr'' b (fun e => hsep d hd (e ▸ hb)), hfr b hbl (fun e => hsep d hd (e ▸ hb))
        (fun d₀ hd₀ e => (hsep₀ d₀ hd₀ b e).2 d hd hb)]),
    Mem.wf_write hwf' hw, by rw [Mem.write_next _ _ _ _ hw]; exact hn,
    fun b hb hne hs => by rw [hfr'' b hne, hfr b hb hne hs], fun d b hd hb hbl => ?_, fun q hq => ?_⟩
  · obtain ⟨d', hd'⟩ := vectorAt_data hv
    rw [vectorData_unique hd (vectorData_write_disjoint hd' hw hdis)] at hb ⊢
    exact hold d' b hd' hb hbl
  · rw [Mem.read_write_other _ _ _ _ _ _ _ hw (Or.inr (PathDisjoint.append_left hq 1)),
      hpath _ (PathDisjoint.append_left hq 0)]

/-! ### The Newton loop -/

/-- `tmp` (at `m.next`) and `result` (at `R`) during the loop: the blocks below `m.next` as in `m`, the storages of
both above `m.next`, outside `R` and apart. -/
def SqFrame (m : Mem) (R : Nat) (mc : Mem) : Prop :=
  mc.wf ∧ R < mc.next ∧ (∀ b, b < m.next → mc.val b = m.val b) ∧
    (∀ c, StoreIn mc m.next c → m.next < c ∧ c ≠ R) ∧ (∀ c, StoreIn mc R c → m.next < c ∧ c ≠ R) ∧
    (∀ c, StoreIn mc m.next c → ¬StoreIn mc R c)

/-- The loop invariant: `tmp` holds `t` with `⌊√N⌋ ≤ t ≤ N`; `result` holds anything. -/
def SqInv (m : Mem) (R N s : Nat) (mc : Mem) : Prop :=
  ∃ (ts rl : List (BitVec W)) (rs : BitVec 8), bigIntAt mc m.next [] ts 0 ∧ WellFormed ts 0 ∧ s ≤ value ts ∧
    value ts ≤ N ∧ bigIntAt mc R [] rl rs ∧ SqFrame m R mc

/-- After the loop: `result` holds `⌊√N⌋`. -/
def SqDone (m : Mem) (R s : Nat) (mc : Mem) : Prop :=
  ∃ ts rl : List (BitVec W), bigIntAt mc m.next [] ts 0 ∧ WellFormed ts 0 ∧ bigIntAt mc R [] rl 0 ∧
    WellFormed rl 0 ∧ value rl = s ∧ SqFrame m R mc

/-- The three temporaries of one loop step. -/
def alloc3 (m : Mem) : Mem :=
  ((m.allocate CppClass.yabil.bigint.BigInt.indeterminate).allocate CppClass.yabil.bigint.BigInt.indeterminate).allocate
    CppClass.yabil.bigint.BigInt.indeterminate

theorem alloc3_facts (m : Mem) (hwf : m.wf) : (alloc3 m).wf ∧ (alloc3 m).next = m.next + 3 ∧
    (∀ b, b < m.next → (alloc3 m).val b = m.val b) ∧
    (∃ v0 v1, (alloc3 m).read (.loc m.next []) = some (.struct [v0, v1])) ∧
    (∃ v0 v1, (alloc3 m).read (.loc (m.next + 1) []) = some (.struct [v0, v1])) ∧
    (∃ v0 v1, (alloc3 m).read (.loc (m.next + 2) []) = some (.struct [v0, v1])) := by
  obtain ⟨v, s, hB⟩ := bigint_ind_eq
  unfold alloc3
  refine ⟨Mem.wf_allocate (Mem.wf_allocate (Mem.wf_allocate hwf _) _) _, by simp,
    fun b hb => by
      rw [alloc_val _ _ b (by simp; cxx_omega), alloc_val _ _ b (by simp; cxx_omega), alloc_val _ _ b hb],
    ⟨v, s, ?_⟩, ⟨v, s, ?_⟩, ⟨v, s, ?_⟩⟩
  · rw [alloc_read_old _ _ _ (by simp only [Mem.allocate_next]; cxx_omega),
      alloc_read_old _ _ _ (by simp only [Mem.allocate_next]; cxx_omega)]
    simp [Mem.read_loc, hB]
  · rw [alloc_read_old _ _ _ (by simp only [Mem.allocate_next]; cxx_omega)]
    simp [Mem.read_loc, hB]
  · simp [Mem.read_loc, hB]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
/-- **The loop of `sqrt`** (`do { result = tmp; tmp = (result + n / result) >> 1; } while (tmp < result);`) for
`n = N > 0`: it ends with `result = ⌊√N⌋`. -/
theorem sqrt_loop_correct (nb : Nat) (np : List Nat)
    (xs : List (BitVec W)) (m : Mem) (hwf : m.wf)
    (hx : bigIntAt m nb np xs 0) (hwx : WellFormed xs 0) (hxl : xs.length < 2 ^ 52) (R s : Nat)
    (hs : s * s ≤ value xs) (hs1 : value xs < (s + 1) * (s + 1)) (hsp : 0 < s) (hR : m.next < R) (mc0 : Mem)
    (h0 : SqInv m R (value xs) s mc0) (Q : PUnit → Mem → Prop) (E : Exn → Mem → Prop)
    (hQ : ∀ mc, SqDone m R s mc → Q PUnit.unit mc) :
    wp (forIn forever PUnit.unit fun _ _ => do
      let _ ← Cpp.yabil.bigint.BigInt.«operator=(const BigInt &)» (Ptr.loc R []) (Ptr.loc m.next [])
      let t6 ← alloc CppClass.yabil.bigint.BigInt.indeterminate
      let t7 ← alloc CppClass.yabil.bigint.BigInt.indeterminate
      let t9 ← alloc CppClass.yabil.bigint.BigInt.indeterminate
      onThrow (Cpp.yabil.bigint.BigInt.«operator/» (Ptr.loc nb np) (Ptr.loc R []) t9) (do
        free t9
        free t7
        free t6)
      onThrow (Cpp.yabil.bigint.BigInt.«operator+» (Ptr.loc R []) t9 t7) (do
        Cpp.yabil.bigint.BigInt.dtor t9
        free t9
        free t7
        free t6)
      onThrow (Cpp.yabil.bigint.BigInt.«operator>>» t7 (1#64) t6) (do
        Cpp.yabil.bigint.BigInt.dtor t7
        free t7
        Cpp.yabil.bigint.BigInt.dtor t9
        free t9
        free t6)
      let _ ← Cpp.yabil.bigint.BigInt.«operator=(BigInt &&)» (Ptr.loc m.next []) t6
      Cpp.yabil.bigint.BigInt.dtor t6
      free t6
      Cpp.yabil.bigint.BigInt.dtor t7
      free t7
      Cpp.yabil.bigint.BigInt.dtor t9
      free t9
      let t11 ← Cpp.yabil.bigint.BigInt.«operator<» (Ptr.loc m.next []) (Ptr.loc R [])
      if t11 = false then pure (ForInStep.done PUnit.unit) else pure (ForInStep.yield PUnit.unit)) Q E mc0 := by
  apply wp_forever _ _ (fun _ mc => SqInv m R (value xs) s mc) (fun _ mc => otherVal m.next mc) _ _ _ h0
  rintro _ mc ⟨ts, rl, rs, hT, hwT, hsT, hTN, hRc, hwfc, hRn, hfrc, hsTc, hsRc, hapc⟩
  cxx_vcgen
  simp only [Mem.allocate_next]
  have hnb : nb < m.next := Mem.blk_lt_of_read hwf hx.2
  have keepX : ∀ M' : Mem, (∀ b, b < m.next → M'.val b = m.val b) → bigIntAt M' nb np xs 0 := fun M' h =>
    bigIntAt_frame hx hwf h
  have hTl : ts.length ≤ xs.length := length_le_of_value_le ts xs hwT.1 hTN
  have hts0 : ts ≠ [] := fun e => by rw [e] at hsT; simp [value] at hsT; cxx_omega
  have hTst : ∀ c, StoreIn mc m.next c → m.next < c ∧ c ≠ R ∧ c < mc.next := fun c hc =>
    ⟨(hsTc c hc).1, (hsTc c hc).2, by obtain ⟨d, hd, e⟩ := hc; exact vectorData_blk_lt hT.1 hd hwfc c e⟩
  -- `result = tmp`
  refine wp_consequence (fun _ m1 h1 => ?_) (fun _ _ h => h.elim)
    (copy_assign_correct R [] m.next [] rl ts rs 0 mc hwfc hRc hT (by cxx_omega) (by cxx_omega)
      (fun d hd e => (hsTc R ⟨d, hd, e⟩).2 rfl)
      (fun d₀ hd₀ b hb => ⟨by have := (hsRc b ⟨d₀, hd₀, hb⟩).1; cxx_omega, fun d hd e => hapc b ⟨d, hd, e⟩ ⟨d₀, hd₀, hb⟩⟩))
  obtain ⟨-, hR1, hT1, hwf1, hn1, hf1, hold1, -⟩ := h1
  have hfr1 : ∀ b, b < m.next → m1.val b = m.val b := fun b hb => by
    rw [hf1 b (by cxx_omega) (by cxx_omega) (fun d hd e => by have := (hsRc b ⟨d, hd, e⟩).1; cxx_omega), hfrc b hb]
  have hT1v : m1.val m.next = mc.val m.next :=
    hf1 _ (by cxx_omega) (by cxx_omega) (fun d hd e => by have := (hsRc _ ⟨d, hd, e⟩).1; cxx_omega)
  have hRst : ∀ c, StoreIn m1 R c → c < m1.next ∧ m.next < c ∧ c ≠ R ∧ ¬StoreIn mc m.next c := by
    intro c ⟨d, hd, e⟩
    have hcl := vectorData_blk_lt hR1.1 hd hwf1 c e
    by_cases hc : c < mc.next
    · have hold := (⟨d, hold1 d c hd e hc, e⟩ : StoreIn mc R c)
      exact ⟨hcl, (hsRc c hold).1, (hsRc c hold).2, fun h => hapc c h hold⟩
    · exact ⟨hcl, by cxx_omega, by cxx_omega, fun h => by have := (hTst c h).2.2; cxx_omega⟩
  rw [show ((m1.allocate CppClass.yabil.bigint.BigInt.indeterminate).allocate
    CppClass.yabil.bigint.BigInt.indeterminate).allocate CppClass.yabil.bigint.BigInt.indeterminate = alloc3 m1
    from rfl]
  obtain ⟨hwfA, hnA, hfA, ⟨u60, u61, hr6⟩, ⟨u70, u71, hr7⟩, ⟨u90, u91, hr9⟩⟩ := alloc3_facts m1 hwf1
  generalize alloc3 m1 = A at hwfA hnA hfA hr6 hr7 hr9 ⊢
  have hfrA : ∀ b, b < m.next → A.val b = m.val b := fun b hb => by rw [hfA b (by cxx_omega), hfr1 b hb]
  have hRA : bigIntAt A R [] ts 0 := keep_obj hR1 (fun c hc => hfA c (by
    rcases hc with rfl | hc
    · cxx_omega
    · exact (hRst c hc).1))
  -- `n / result` into `__t9`
  refine wp_consequence (fun _ M2 h2 => ?_) (fun _ _ h => h.elim)
    (div_correct nb np R [] (m1.next + 2) [] xs ts 0 0 A hwfA (keepX A hfrA)
      hRA hwx hwT (by cxx_omega) (by cxx_omega) hts0 u90 u91 hr9)
  obtain ⟨q, sq, hq2, hwq, hvq, hwf2, hn2, hf2, hs2, -⟩ := h2
  have hvq' : toInt q sq = ((value xs / value ts : Nat) : Int) := by
    rw [hvq, toInt_zero, toInt_zero, Int.ofNat_tdiv]
  have hsq : sq = 0 := sign_zero_of_nonneg q sq hwq (by rw [hvq']; exact Int.natCast_nonneg _)
  subst hsq
  have hvq0 : value q = value xs / value ts := by rw [toInt_zero] at hvq'; exact_mod_cast hvq'
  have hql : q.length ≤ xs.length := length_le_of_value_le q xs hwq.1 (by rw [hvq0]; exact Nat.div_le_self _ _)
  have hfr2 : ∀ b, b < m.next → M2.val b = m.val b := fun b hb => by rw [hf2 b (by cxx_omega) (by cxx_omega), hfrA b hb]
  have hR2 : bigIntAt M2 R [] ts 0 := keep_obj hRA (fun c hc => by
    have hc' : c = R ∨ StoreIn m1 R c := by
      rcases hc with rfl | hc
      · exact Or.inl rfl
      · exact Or.inr ((StoreIn_congr (hfA R (by cxx_omega)) c).1 hc)
    rcases hc' with rfl | hc'
    · exact hf2 _ (by cxx_omega) (by cxx_omega)
    · have := (hRst c hc').1; exact hf2 c (by cxx_omega) (by cxx_omega))
  -- `result + __t9` into `__t7`
  refine wp_consequence (fun _ M3 h3 => ?_) (fun _ _ h => h.elim)
    (operator_plus_correct R [] (m1.next + 2) [] (m1.next + 1) [] ts q 0 0 M2 hwf2 hR2 hq2 hwT.1 hwq.1 (Or.inl rfl)
      (Or.inl rfl) (by cxx_omega) (by cxx_omega) u70 u71
      (by rw [Mem.read_of_val_eq (hf2 _ (by cxx_omega) (by cxx_omega))]; exact hr7) (by cxx_omega) (by cxx_omega) (Or.inl (by cxx_omega))
      (fun d hd e => by
        have hA : StoreIn A R (m1.next + 1) := (StoreIn_congr (hf2 R (by cxx_omega) (by cxx_omega)) _).1 ⟨d, hd, e⟩
        have := (hRst _ ((StoreIn_congr (hfA R (by cxx_omega)) _).1 hA)).1; cxx_omega)
      (fun d hd e => by have := hs2 d hd _ e; cxx_omega))
  obtain ⟨z7, s7, hz7, hw7, hv7, hR3, hq3, hk3, hs3, -⟩ := h3
  have hwf3 := hk3.wf
  have hn3 := hk3.next_le
  have hf3 := hk3.val
  have hs7 : s7 = 0 := sign_zero_of_nonneg z7 s7 hw7 (by
    rw [hv7, toInt_zero, toInt_zero]; cxx_omega)
  subst hs7
  have hvz7 : value z7 = value ts + value xs / value ts := by
    rw [toInt_zero, toInt_zero, toInt_zero, hvq0] at hv7; exact_mod_cast hv7
  have hz7l : z7.length ≤ xs.length + 1 := by
    have hW1 : 1 ≤ W := by simp [W, CppType.yabil.bigint.bigint_base_t.width]
    refine length_le_of_value_lt_pow z7 hw7.1 _ (Nat.lt_of_le_of_lt (show value z7 ≤ 2 * value xs by
      rw [hvz7]; have := Nat.div_le_self (value xs) (value ts); cxx_omega) ?_)
    rw [Nat.mul_add, Nat.pow_add, Nat.mul_comm 2]
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (Limbs.value_lt xs) (by decide))
      (Nat.mul_le_mul_left _ (Nat.le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by cxx_omega))))
  have hfr3 : ∀ b, b < m.next → M3.val b = m.val b := fun b hb => by rw [hf3 b (by cxx_omega) (by cxx_omega), hfr2 b hb]
  -- `__t7 >> 1` into `__t6`
  refine wp_consequence (fun _ M4 h4 => ?_) (fun _ _ h => h.elim)
    (shr_correct (m1.next + 1) [] m1.next [] z7 0 (1#64) M3 hwf3 hz7 (Or.inl rfl) (by cxx_omega) u60 u61
      (by rw [Mem.read_of_val_eq (hf3 _ (by cxx_omega) (by cxx_omega)), Mem.read_of_val_eq (hf2 _ (by cxx_omega) (by cxx_omega))]
          exact hr6) (by cxx_omega) (fun d hd e => by have := hs3 d hd _ e; cxx_omega))
  obtain ⟨z6, s6, hz6, hw6, hv6, hz74, hwf4, hn4, hf4, hs4, -⟩ := h4
  simp only [show m1.next + 1 + 1 = m1.next + 2 from rfl]
  have hv6' : toInt z6 s6 = ((value z7 / 2 : Nat) : Int) := by rw [hv6]; simp
  have hs6 : s6 = 0 := sign_zero_of_nonneg z6 s6 hw6 (by rw [hv6']; exact Int.natCast_nonneg _)
  subst hs6
  have hvz6 : value z6 = (value ts + value xs / value ts) / 2 := by
    rw [toInt_zero] at hv6'; rw [← hvz7]; exact_mod_cast hv6'
  have hlow4 : ∀ c, c < m1.next → M4.val c = m1.val c := fun c hc => by
    rw [hf4 c (by cxx_omega) (by cxx_omega), hf3 c (by cxx_omega) (by cxx_omega), hf2 c (by cxx_omega) (by cxx_omega), hfA c hc]
  have hT4 : bigIntAt M4 m.next [] ts 0 := bigIntAt_frame hT1 hwf1 hlow4
  have hR4 : bigIntAt M4 R [] ts 0 := bigIntAt_frame hR1 hwf1 hlow4
  have hTv4 : M4.val m.next = mc.val m.next := by rw [hlow4 _ (by cxx_omega), hT1v]
  have hTold : ∀ c, StoreIn M4 m.next c → StoreIn mc m.next c := fun c hc => (StoreIn_congr hTv4 c).1 hc
  have hRv4 : M4.val R = m1.val R := hlow4 _ (by cxx_omega)
  -- `tmp = std::move(__t6)`
  refine wp_consequence (fun _ M5 h5 => ?_) (fun _ _ h => h.elim)
    (move_assign_correct m.next [] m1.next [] ts z6 0 0 M4 hwf4 hT4 hz6 (by cxx_omega)
      (fun d hd e => by have := hs4 d hd _ e; cxx_omega)
      (fun d₀ hd₀ b hb => ⟨by have := (hTst b (hTold b ⟨d₀, hd₀, hb⟩)).2.2; cxx_omega,
        fun d hd e => by have := (hTst b (hTold b ⟨d₀, hd₀, hb⟩)).2.2; have := hs4 d hd b e; cxx_omega⟩))
  obtain ⟨-, hT5, he5, ⟨⟨-, hsg5⟩, -⟩, hvd5, hf5, hwf5, hn5, -, -⟩ := h5
  have hf5' : ∀ c, c ≠ m.next → c ≠ m1.next → (m.next < c → c < mc.next → ¬StoreIn mc m.next c) →
      M5.val c = M4.val c := fun c h1 h2 h3 => hf5 c h1 h2 (fun d₀ hd₀ e => by
    have hc := hTold c ⟨d₀, hd₀, e⟩
    exact h3 (hTst c hc).1 (hTst c hc).2.2 hc)
  obtain ⟨d6, hd6⟩ := vectorAt_data hz6.1
  have oT5 : ObjIn M5 m.next z6 0 M3.next M4.next := ⟨hT5, fun d hd c hc => by
    rw [vectorData_unique hd (hvd5 d6 hd6)] at hc
    exact ⟨hs4 d6 hd6 c hc, vectorData_blk_lt hz6.1 hd6 hwf4 c hc⟩⟩
  have oR5 : ObjIn M5 R ts 0 (m.next + 1) m1.next := by
    have hRv5 : M5.val R = M4.val R := hf5' R (by cxx_omega) (by cxx_omega) (fun _ _ h => (hTst R h).2.1 rfl)
    refine ⟨keep_obj hR4 (fun c hc => ?_), fun d hd c hc => ?_⟩
    · rcases hc with rfl | hc
      · exact hRv5
      · have := hRst c ((StoreIn_congr hRv4 c).1 hc)
        exact hf5' c (by cxx_omega) (by cxx_omega) (fun _ _ => this.2.2.2)
    · have := hRst c ((StoreIn_congr hRv4 c).1 ((StoreIn_congr hRv5 c).1 ⟨d, hd, hc⟩)); cxx_omega
  have o75 : ObjIn M5 (m1.next + 1) z7 0 M2.next M3.next :=
    ((show ObjIn M3 (m1.next + 1) z7 0 M2.next M3.next from ⟨hz7, fun d hd c hc =>
      ⟨hs3 d hd c hc, vectorData_blk_lt hz7.1 hd hwf3 c hc⟩⟩).keep (fun c hc => hf4 c (by cxx_omega) (by cxx_omega))).keep
      (fun c hc => hf5' c (by cxx_omega) (by cxx_omega) (fun _ _ => by cxx_omega))
  have o95 : ObjIn M5 (m1.next + 2) q 0 A.next M2.next :=
    (((show ObjIn M2 (m1.next + 2) q 0 A.next M2.next from ⟨hq2, fun d hd c hc =>
      ⟨hs2 d hd c hc, vectorData_blk_lt hq2.1 hd hwf2 c hc⟩⟩).keep (fun c hc => hf3 c (by cxx_omega) (by cxx_omega))).keep
      (fun c hc => hf4 c (by cxx_omega) (by cxx_omega))).keep (fun c hc => hf5' c (by cxx_omega) (by cxx_omega) (fun _ _ => by cxx_omega))
  have hfr5 : ∀ b, b < m.next → M5.val b = m.val b := fun b hb => by
    rw [hf5' b (by cxx_omega) (by cxx_omega) (fun _ _ => by cxx_omega), hlow4 b (by cxx_omega), hfr1 b hb]
  -- The destructors of `__t6`, `__t7`, `__t9` and their frees.
  refine wp_consequence (fun _ m6 h => ⟨h.1, ?_⟩) (fun _ _ h => h) (empty_dtor_free hwf5 he5 hsg5
    (fun M => M.wf ∧ M.next = M5.next ∧ ∀ b, b ≠ m1.next → M.val b = M5.val b) E (fun M a b c => ⟨a, b, c⟩))
  obtain ⟨hwf6, hn6, hf6⟩ := h.2
  generalize m6.deallocate m1.next = M6 at hwf6 hn6 hf6 ⊢
  refine wp_consequence (fun _ m7 h => ⟨h.1, ?_⟩) (fun _ _ h => h)
    (dtor_band hwf6 (o75.keep (fun c hc => hf6 c (by cxx_omega))) (by cxx_omega) E)
  obtain ⟨hwf7, hn7, hf7⟩ := h.2
  generalize m7.deallocate (m1.next + 1) = M7 at hwf7 hn7 hf7 ⊢
  refine wp_consequence (fun _ m8 h => ⟨h.1, ?_⟩) (fun _ _ h => h)
    (dtor_band hwf7 ((o95.keep (fun c hc => hf6 c (by cxx_omega))).keep (fun c hc => hf7 c (by cxx_omega) (by cxx_omega)))
      (by cxx_omega) E)
  obtain ⟨hwf8, hn8, hf8⟩ := h.2
  generalize m8.deallocate (m1.next + 2) = M8 at hwf8 hn8 hf8 ⊢
  have keep58 : ∀ c, c ≠ m1.next → c ≠ m1.next + 1 → c ≠ m1.next + 2 → (c < A.next ∨ M3.next ≤ c) →
      M8.val c = M5.val c := fun c h1 h2 h3 h4 => by
    rw [hf8 c h3 (by cxx_omega), hf7 c h2 (by cxx_omega), hf6 c h1]
  have oT8 : ObjIn M8 m.next z6 0 M3.next M4.next := oT5.keep (fun c hc => keep58 c (by cxx_omega) (by cxx_omega) (by cxx_omega)
    (by cxx_omega))
  have oR8 : ObjIn M8 R ts 0 (m.next + 1) m1.next := oR5.keep (fun c hc => keep58 c (by cxx_omega) (by cxx_omega) (by cxx_omega)
    (by cxx_omega))
  refine wp_consequence (fun r M9 h9 => ?_) (fun _ _ h => h.elim)
    (CompareProofs.operator_lt_correct m.next [] R [] z6 ts 0 0 M8 hwf8 oT8.1 oR8.1 hw6 hwT)
  obtain ⟨hiff, hwf9, hn9, hf9⟩ := h9
  have oT9 : ObjIn M9 m.next z6 0 M3.next M4.next := oT8.keep (fun c hc => hf9 c (by cxx_omega))
  have oR9 : ObjIn M9 R ts 0 (m.next + 1) m1.next := oR8.keep (fun c hc => hf9 c (by cxx_omega))
  have hRv9 : M9.val R = m1.val R := by
    rw [hf9 R (by cxx_omega), keep58 R (by cxx_omega) (by cxx_omega) (by cxx_omega) (by cxx_omega),
      hf5' R (by cxx_omega) (by cxx_omega) (fun _ _ h => (hTst R h).2.1 rfl), hRv4]
  have hfr9 : ∀ b, b < m.next → M9.val b = m.val b := fun b hb => by
    rw [hf9 b (by cxx_omega), keep58 b (by cxx_omega) (by cxx_omega) (by cxx_omega) (by cxx_omega), hfr5 b hb]
  have hF9 : SqFrame m R M9 := ⟨hwf9, by cxx_omega, hfr9,
    fun c hc => by have := oT9.2 _ hc.choose_spec.1 c hc.choose_spec.2; cxx_omega,
    fun c hc => by have := hRst c ((StoreIn_congr hRv9 c).1 hc); cxx_omega,
    fun c hT hR => by
      have h1 := oT9.2 _ hT.choose_spec.1 c hT.choose_spec.2
      have h2 := oR9.2 _ hR.choose_spec.1 c hR.choose_spec.2
      cxx_omega⟩
  have hge := sqrt_step_ge (value xs) s (value ts) hs (by cxx_omega)
  refine ⟨fun hr => ?_, fun hr => ?_⟩
  · -- `tmp >= result`: `result` holds `⌊√N⌋`.
    have hnlt : ¬ value z6 < value ts := fun h => by
      have := hiff.2 (by rw [toInt_zero, toInt_zero]; exact_mod_cast h); simp [hr] at this
    have hts : value ts = s := by
      refine Nat.le_antisymm (Nat.le_of_not_lt fun hlt => hnlt ?_) hsT
      rw [hvz6]; exact sqrt_step_lt (value xs) s (value ts) hs1 hlt
    exact hQ M9 ⟨z6, ts, oT9.1, hw6, oR9.1, hwT, hts, hF9⟩
  · -- `tmp < result`: another step.
    have hlt : value z6 < value ts := by
      have := hiff.1 (by simpa using hr); rw [toInt_zero, toInt_zero] at this; exact_mod_cast this
    refine ⟨⟨z6, ts, 0, oT9.1, hw6, by rw [hvz6]; exact hge, by cxx_omega, oR9.1, hF9⟩, ?_⟩
    rw [otherVal_eq oT9.1, otherVal_eq hT]; exact hlt

/-! ### `math::sqrt` -/

set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
/-- **`math::sqrt(n)`** for a canonical `n ≥ 0` of fewer than `2^52` limbs: `⌊√n⌋`, built in `ret` with fresh
storage. -/
theorem sqrt_correct (nb : Nat) (np : List Nat) (rb : Nat)
    (rp : List Nat) (xs : List (BitVec W)) (sx : BitVec 8) (m : Mem) (hwf : m.wf)
    (hx : bigIntAt m nb np xs sx) (hwx : WellFormed xs sx) (hxl : xs.length < 2 ^ 52) (hnn : 0 ≤ toInt xs sx)
    (v0 v1 : Val) (hret : m.read (.loc rb rp) = some (.struct [v0, v1])) :
    wpOk (Cpp.yabil.math.sqrt (.loc nb np) (.loc rb rp)) (fun _ m' => ∃ v, CtorPost m rb rp v m' ∧ 0 ≤ v ∧
      v * v ≤ toInt xs sx ∧ toInt xs sx < (v + 1) * (v + 1)) m := by
  have hsx : sx = 0 := sign_zero_of_nonneg xs sx hwx hnn
  subst hsx
  have hrb : rb < m.next := Mem.blk_lt_of_read hwf hret
  have hnb : nb < m.next := Mem.blk_lt_of_read hwf hx.2
  cxx_vcgen [Cpp.yabil.math.sqrt]
  -- `tmp(n)` at `T = m.next`
  refine wp_consequence (fun _ M1 h1 => ?_) (fun _ _ h => h.elim) (new_copy_correct m hwf nb np xs 0 hx)
  obtain ⟨hT1, hwf1, hn1, hf1, hs1⟩ := h1
  -- `result` at `R = M1.next`
  obtain ⟨u0, u1, hu⟩ := alloc_bigint_read M1
  refine wp_consequence (fun _ M2 h2 => ?_) (fun _ _ h => h.elim)
    (ctor_default_correct M1.next [] _ (Mem.wf_allocate hwf1 _) u0 u1 hu)
  obtain ⟨hR2, he2, hwf2, hn2, hf2, -⟩ := h2
  simp only [Mem.allocate_next] at hn2
  have hf12 : ∀ b, b < M1.next → M2.val b = M1.val b := fun b hb => by
    rw [hf2 b (by cxx_omega), alloc_val M1 _ b hb]
  have hfr2 : ∀ b, b < m.next → M2.val b = m.val b := fun b hb => by rw [hf12 b (by cxx_omega), hf1 b hb]
  have hT2 : bigIntAt M2 m.next [] xs 0 := bigIntAt_frame hT1 hwf1 hf12
  have hTst2 : ∀ c, StoreIn M2 m.next c → m.next + 1 ≤ c ∧ c < M1.next := fun c hc => by
    have hc1 := (StoreIn_congr (hf12 m.next (by cxx_omega)) c).1 hc
    obtain ⟨d, hd, e⟩ := hc1
    exact ⟨hs1 c ⟨d, hd, e⟩, vectorData_blk_lt hT1.1 hd hwf1 c e⟩
  have hRst2 : ∀ c, ¬StoreIn M2 M1.next c := fun c ⟨d, hd, e⟩ => by
    rw [vectorData_null_block he2 hd] at e; simp at e
  have hret2 : M2.read (.loc rb rp) = some (.struct [v0, v1]) := by
    rw [Mem.read_of_val_eq (hfr2 rb hrb)]; exact hret
  refine is_zero_correct nb np xs M2 (bigIntAt_frame hx hwf hfr2).1 _ _ ⟨fun hz => ?_, fun hz => ?_⟩
  · -- `n == 0`: `BigInt()`.
    have hx0 : xs = [] := by simpa using hz
    subst hx0
    obtain ⟨z0, z1, hz0⟩ := bigint_zero_eq
    obtain ⟨m3, hw3⟩ := Mem.write_exists M2 rb rp CppClass.yabil.bigint.BigInt.zero _ hret2
    refine ⟨m3, hw3, ?_⟩
    have hr3 : m3.read (.loc rb rp) = some (.struct [z0, z1]) := by rw [Mem.read_write_same _ _ _ _ _ hw3, hz0]
    have hwf3 := Mem.wf_write hwf2 hw3
    have hf3 : ∀ b, b ≠ rb → m3.val b = M2.val b := fun b hb => Mem.val_write_other _ _ _ _ _ _ hw3 (Ne.symm hb)
    refine wp_consequence (fun _ m4 h4 => ?_) (fun _ _ h => h.elim) (ctor_default_correct rb rp m3 hwf3 z0 z1 hr3)
    obtain ⟨hz4, he4, hwf4, hn4, hf4, hp4⟩ := h4
    have hR4 : M1.next ≠ rb := by cxx_omega
    refine wp_consequence (fun _ m5 h => ⟨h.1, ?_⟩) (fun _ _ h => h) (empty_dtor_free hwf4
      (by rw [Mem.read_of_val_eq (hf4 _ hR4), Mem.read_of_val_eq (hf3 _ hR4)]; exact he2)
      (by rw [Mem.read_of_val_eq (hf4 _ hR4), Mem.read_of_val_eq (hf3 _ hR4)]; exact hR2.2)
      (fun M => M.wf ∧ M.next = m4.next ∧ ∀ b, b ≠ M1.next → M.val b = m4.val b) _ (fun M a b c => ⟨a, b, c⟩))
    obtain ⟨hwf5, hn5, hf5⟩ := h.2
    generalize m5.deallocate M1.next = M5 at hwf5 hn5 hf5 ⊢
    have hT5 : bigIntAt M5 m.next [] [] 0 := keep_obj hT2 (fun c hc => by
      rcases hc with rfl | hc
      · rw [hf5 _ (by cxx_omega), hf4 _ (by cxx_omega), hf3 _ (by cxx_omega)]
      · have := hTst2 c hc; rw [hf5 _ (by cxx_omega), hf4 _ (by cxx_omega), hf3 _ (by cxx_omega)])
    have hTs5 : ∀ c, StoreIn M5 m.next c → m.next + 1 ≤ c ∧ c < M1.next := fun c hc =>
      hTst2 c ((StoreIn_congr (show M5.val m.next = M2.val m.next by
        rw [hf5 _ (by cxx_omega), hf4 _ (by cxx_omega), hf3 _ (by cxx_omega)]) c).1 hc)
    refine wp_consequence (fun _ m6 h => ⟨h.1, ?_⟩) (fun _ _ h => h) (dtor_free_temp hwf5 hT5
      (fun d hd e => by have := hTs5 _ ⟨d, hd, e⟩; cxx_omega)
      (fun M => M.wf ∧ M.next = M5.next ∧ ∀ b, b ≠ m.next → (b < m.next + 1 ∨ M1.next ≤ b) → M.val b = M5.val b) _
      (fun M a b c => ⟨a, b, fun x hx1 hx2 => c x hx1 (fun d hd e => by have := hTs5 x ⟨d, hd, e⟩; cxx_omega)⟩))
    obtain ⟨hwf6, hn6, hf6⟩ := h.2
    generalize m6.deallocate m.next = M6 at hwf6 hn6 hf6 ⊢
    have hrv : M6.val rb = m4.val rb := by rw [hf6 _ (by cxx_omega) (by cxx_omega), hf5 _ (by cxx_omega)]
    refine ⟨0, ⟨[], 0, bigIntAt_congr hz4 hrv (fun d hd b hb => by rw [vectorData_null_block he4 hd] at hb; simp at hb),
      ⟨by simp [Normalized], fun _ => rfl, Or.inl rfl⟩, by simp [toInt, value], hwf6,
      by rw [hn6, hn5, hn4, Mem.write_next _ _ _ _ hw3]; cxx_omega,
      fun b hb hne => ?_, fun d hd b hb => ?_, fun q hq => by
        rw [Mem.read_of_val_eq hrv, hp4 q hq, Mem.read_write_other _ _ _ _ _ _ _ hw3 (Or.inr hq),
          Mem.read_of_val_eq (hfr2 rb hrb)]⟩, Int.le_refl _, by simp [toInt, value], by simp [toInt, value]⟩
    · rw [hf6 b (by cxx_omega) (by cxx_omega), hf5 b (by cxx_omega), hf4 b hne, hf3 b hne, hfr2 b hb]
    · rw [vectorData_null_block he4 ((vectorData_iff hrv _ d).1 hd)] at hb; simp at hb
  · have hx0 : xs ≠ [] := by simpa using hz
    refine is_negative_correct nb np xs 0 M2 (bigIntAt_frame hx hwf hfr2) hwx _ _ ⟨fun hneg => ?_, fun _ => ?_⟩
    · exact absurd (by simpa using hneg) (Int.not_lt.mpr hnn)
    have hN0 : 0 < value xs := Nat.pos_of_ne_zero fun e => hx0 ((eq_nil_iff_val_eq_zero xs hwx.1).mpr e)
    obtain ⟨s, hs, hs1⟩ := exists_isqrt (value xs)
    have hsp : 0 < s := Nat.pos_of_ne_zero fun e => by subst e; cxx_omega
    have hsle : s ≤ value xs := Nat.le_trans (Nat.le_mul_self s) hs
    refine sqrt_loop_correct nb np xs m hwf hx hwx hxl M1.next s hs hs1 hsp (by cxx_omega) M2
      ⟨xs, [], 0, hT2, hwx, hsle, Nat.le_refl _, hR2, hwf2, by cxx_omega, hfr2,
        fun c hc => by have := hTst2 c hc; cxx_omega, fun c hc => absurd hc (hRst2 c), fun c _ hR => hRst2 c hR⟩ _ _
      (fun mc ⟨ts, rl, hTc, hwTc, hRc, hwRc, hvR, hwfc, hRn, hfrc, hsTc, hsRc, hapc⟩ => ?_)
    -- `return result;` (moved into `ret`), then the destructors of `result` and `tmp`.
    have hretc : mc.read (.loc rb rp) = some (.struct [v0, v1]) := by
      rw [Mem.read_of_val_eq (hfrc rb hrb)]; exact hret
    refine wp_consequence (fun _ m5 h5 => ?_) (fun _ _ h => h.elim)
      (ctor_move_paths rb rp M1.next [] rl 0 mc hwfc hRc v0 v1 hretc (by cxx_omega)
        (fun d hd e => by have := (hsRc rb ⟨d, hd, e⟩).1; cxx_omega))
    obtain ⟨hz5, he5, ⟨⟨-, hs5⟩, -⟩, hvd5, hf5, hwf5, hn5, hpT5, -⟩ := h5
    have hRne : M1.next ≠ m.next := by cxx_omega
    refine wp_consequence (fun _ m6 h => ⟨h.1, ?_⟩) (fun _ _ h => h) (empty_dtor_free hwf5 he5 hs5
      (fun M => M.wf ∧ M.next = m5.next ∧ ∀ b, b ≠ M1.next → M.val b = m5.val b) _ (fun M a b c => ⟨a, b, c⟩))
    obtain ⟨hwf6, hn6, hf6⟩ := h.2
    generalize m6.deallocate M1.next = M6 at hwf6 hn6 hf6 ⊢
    have hTv6 : M6.val m.next = mc.val m.next := by rw [hf6 _ (by cxx_omega), hf5 _ (by cxx_omega) (by cxx_omega)]
    have hT6 : bigIntAt M6 m.next [] ts 0 := keep_obj hTc (fun c hc => by
      rcases hc with rfl | hc
      · exact hTv6
      · have := hsTc c hc; rw [hf6 _ this.2, hf5 _ (by cxx_omega) this.2])
    refine wp_consequence (fun _ m7 h => ⟨h.1, ?_⟩) (fun _ _ h => h) (dtor_free_temp hwf6 hT6
      (fun d hd e => by have := hsTc _ ((StoreIn_congr hTv6 _).1 ⟨d, hd, e⟩); cxx_omega)
      (fun M => M.wf ∧ M.next = M6.next ∧ ∀ b, b ≠ m.next → ¬StoreIn mc m.next b → M.val b = M6.val b) _
      (fun M a b c => ⟨a, b, fun x hx1 hx2 => c x hx1 (fun d hd e => hx2 ((StoreIn_congr hTv6 x).1 ⟨d, hd, e⟩))⟩))
    obtain ⟨hwf7, hn7, hf7⟩ := h.2
    generalize m7.deallocate m.next = M7 at hwf7 hn7 hf7 ⊢
    -- `ret`'s storage is the old storage of `result`.
    obtain ⟨dR, hdR⟩ := vectorAt_data hRc.1
    have hdret := hvd5 dR hdR
    have hretS : ∀ c, dR.block = some c → m.next < c ∧ c ≠ M1.next ∧ ¬StoreIn mc m.next c := fun c e =>
      ⟨(hsRc c ⟨dR, hdR, e⟩).1, (hsRc c ⟨dR, hdR, e⟩).2, fun h => hapc c h ⟨dR, hdR, e⟩⟩
    have hrv7 : M7.val rb = m5.val rb := by
      rw [hf7 _ (by cxx_omega) (fun h => by have := (hsTc rb h).1; cxx_omega), hf6 _ (by cxx_omega)]
    refine ⟨(s : Int), ⟨rl, 0, bigIntAt_congr hz5 hrv7 (fun d hd c e => ?_), hwRc, by rw [toInt_zero, hvR],
      hwf7, by cxx_omega, fun b hb hne => ?_, fun d hd c e => ?_,
      fun q hq => by rw [Mem.read_of_val_eq hrv7, hpT5 q hq, Mem.read_of_val_eq (hfrc rb hrb)]⟩,
      Int.natCast_nonneg _, ?_, ?_⟩
    · rw [vectorData_unique hd hdret] at e
      have := hretS c e
      rw [hf7 _ (by cxx_omega) this.2.2, hf6 _ this.2.1]
    · rw [hf7 _ (by cxx_omega) (fun h => by have := (hsTc b h).1; cxx_omega), hf6 _ (by cxx_omega), hf5 _ hne (by cxx_omega),
        hfrc b hb]
    · rw [vectorData_unique ((vectorData_iff hrv7 _ d).1 hd) hdret] at e
      exact Nat.le_of_lt (hretS c e).1
    · rw [toInt_zero]; exact_mod_cast hs
    · rw [toInt_zero]; exact_mod_cast hs1

/-- **`math::sqrt(n)`** for a canonical `n < 0`: throws `std::invalid_argument` (after destroying `tmp` and
`result`). -/
theorem sqrt_throws_neg (nb : Nat) (np : List Nat) (rb : Nat) (rp : List Nat) (xs : List (BitVec W)) (sx : BitVec 8)
    (m : Mem) (hwf : m.wf) (hx : bigIntAt m nb np xs sx) (hwx : WellFormed xs sx) (hneg : toInt xs sx < 0) :
    wp (Cpp.yabil.math.sqrt (.loc nb np) (.loc rb rp)) (fun _ _ => False)
      (fun e _ => e.type = "std::invalid_argument") m := by
  have hnb : nb < m.next := Mem.blk_lt_of_read hwf hx.2
  cxx_vcgen [Cpp.yabil.math.sqrt]
  refine wp_consequence (fun _ M1 h1 => ?_) (fun _ _ h => h.elim) (new_copy_correct m hwf nb np xs sx hx)
  obtain ⟨hT1, hwf1, hn1, hf1, hs1⟩ := h1
  obtain ⟨u0, u1, hu⟩ := alloc_bigint_read M1
  refine wp_consequence (fun _ M2 h2 => ?_) (fun _ _ h => h.elim)
    (ctor_default_correct M1.next [] _ (Mem.wf_allocate hwf1 _) u0 u1 hu)
  obtain ⟨hR2, he2, hwf2, hn2, hf2, -⟩ := h2
  simp only [Mem.allocate_next] at hn2
  have hf12 : ∀ b, b < M1.next → M2.val b = M1.val b := fun b hb => by
    rw [hf2 b (by cxx_omega), alloc_val M1 _ b hb]
  have hfr2 : ∀ b, b < m.next → M2.val b = m.val b := fun b hb => by rw [hf12 b (by cxx_omega), hf1 b hb]
  have hT2 : bigIntAt M2 m.next [] xs sx := bigIntAt_frame hT1 hwf1 hf12
  have hTst2 : ∀ c, StoreIn M2 m.next c → m.next + 1 ≤ c ∧ c < M1.next := fun c hc => by
    obtain ⟨d, hd, e⟩ := (StoreIn_congr (hf12 m.next (by cxx_omega)) c).1 hc
    exact ⟨hs1 c ⟨d, hd, e⟩, vectorData_blk_lt hT1.1 hd hwf1 c e⟩
  have hx0 : xs ≠ [] := fun e => by subst e; simp [toInt, value] at hneg
  refine is_zero_correct nb np xs M2 (bigIntAt_frame hx hwf hfr2).1 _ _ ⟨fun hz => absurd (by simpa using hz) hx0,
    fun _ => ?_⟩
  refine is_negative_correct nb np xs sx M2 (bigIntAt_frame hx hwf hfr2) hwx _ _ ⟨fun _ => ?_, fun hn => ?_⟩
  · -- the `throw`, then `~BigInt()` of `result` and `tmp`
    simp only [stdexcept.ctor_literal, wp_storeVal]
    obtain ⟨M3, hw3⟩ := Mem.write_exists (M2.allocate CppClass.std.invalid_argument.indeterminate) M2.next []
      (.struct [.ptr (Cpp.string_literal_5C7D826680FD9E88.field 0)]) CppClass.std.invalid_argument.indeterminate
      (by simp [Mem.read_loc, Mem.val_allocate])
    refine ⟨M3, hw3, ?_⟩
    have hwf3 := Mem.wf_write (Mem.wf_allocate hwf2 _) hw3
    have hf3 : ∀ b, b < M2.next → M3.val b = M2.val b := fun b hb => by
      rw [Mem.val_write_other _ _ _ _ _ _ hw3 (by cxx_omega), alloc_val M2 _ b hb]
    refine wp_consequence (fun _ m5 h => ⟨h.1, ?_⟩) (fun _ _ h => h) (empty_dtor_free hwf3
      (by rw [Mem.read_of_val_eq (hf3 _ (by cxx_omega))]; exact he2)
      (by rw [Mem.read_of_val_eq (hf3 _ (by cxx_omega))]; exact hR2.2)
      (fun M => M.wf ∧ ∀ b, b ≠ M1.next → b < M2.next → M.val b = M2.val b) _
      (fun M a _ c => ⟨a, fun b hb hb' => by rw [c b hb, hf3 b hb']⟩))
    obtain ⟨hwf5, hf5⟩ := h.2
    generalize m5.deallocate M1.next = M5 at hwf5 hf5 ⊢
    have hT5 : bigIntAt M5 m.next [] xs sx := keep_obj hT2 (fun c hc => by
      rcases hc with rfl | hc
      · exact hf5 _ (by cxx_omega) (by cxx_omega)
      · have := hTst2 c hc; exact hf5 _ (by cxx_omega) (by cxx_omega))
    refine wp_consequence (fun _ _ h => h.1) (fun _ _ h => h) (dtor_free_temp hwf5 hT5
      (fun d hd e => by
        have := hTst2 _ ((StoreIn_congr (show M5.val m.next = M2.val m.next from hf5 _ (by cxx_omega) (by cxx_omega)) _).1
          ⟨d, hd, e⟩); cxx_omega) (fun _ => True) (fun _ _ => False) (fun _ _ _ _ => trivial))
  · exact absurd hneg (by simpa using hn)

end SqrtProofs
