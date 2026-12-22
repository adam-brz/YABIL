/-
Proofs about `math::pow(number, n, mod)` of libs/math/src/Math.cpp (from line 42), for 64- and 32-bit limbs.
-/
import Gen.Bigint
import CxxTactic
import GcdProofs
import ThrowProofs

open Cxx CxxStd
namespace PowModProofs
open BigIntBasics BigIntMembers CtorProofs DivOperatorProofs DivUnbalancedProofs DivideProofs GcdProofs Limbs
  OperatorMulProofs ShiftProofs SignParityProofs ThrowProofs

/-- One step of the square-and-multiply loop keeps `r * b ^ e mod M`. -/
theorem powmod_step (r b e M : Nat) :
    (if e % 2 = 1 then r * b % M else r) * (b * b % M) ^ (e / 2) % M = r * b ^ e % M := by
  have he : b ^ e = (b * b) ^ (e / 2) * b ^ (e % 2) := by
    rw [← Nat.pow_two, ← Nat.pow_mul, ← Nat.pow_add, Nat.div_add_mod]
  rw [Nat.mul_mod, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, he]
  split
  · rename_i h
    rw [h, Nat.pow_one, Nat.mod_mod, ← Nat.mul_mod]
    congr 1; grind
  · rename_i h; rw [show e % 2 = 0 by cxx_omega, Nat.pow_zero, Nat.mul_one, ← Nat.mul_mod]

/-! ### `x = (x * y) % mod;` -/

/-- The statement `x = (x * y) % mod;` as the generated code has it (`__t15`/`__t16`, `__t20`/`__t21`). -/
def mulModStep (x y md : Ptr) : CxxM Unit := do
  let t ← alloc CppClass.yabil.bigint.BigInt.indeterminate
  let u ← alloc CppClass.yabil.bigint.BigInt.indeterminate
  onThrow (Cpp.yabil.bigint.BigInt.«operator*» x y u) (do
    free u
    free t)
  onThrow (Cpp.yabil.bigint.BigInt.«operator%(const BigInt &) const» u md t) (do
    Cpp.yabil.bigint.BigInt.dtor u
    free u
    free t)
  let _ ← Cpp.yabil.bigint.BigInt.«operator=(BigInt &&)» x t
  Cpp.yabil.bigint.BigInt.dtor t
  free t
  Cpp.yabil.bigint.BigInt.dtor u
  free u

/-- Folds the inlined statement followed by `rest` into `mulModStep` (`simp only [mulModStep_seq]`). -/
theorem mulModStep_seq {β : Type} (x y md : Ptr) (rest : CxxM β) :
    (do
      let t ← alloc CppClass.yabil.bigint.BigInt.indeterminate
      let u ← alloc CppClass.yabil.bigint.BigInt.indeterminate
      onThrow (Cpp.yabil.bigint.BigInt.«operator*» x y u) (do
        free u
        free t)
      onThrow (Cpp.yabil.bigint.BigInt.«operator%(const BigInt &) const» u md t) (do
        Cpp.yabil.bigint.BigInt.dtor u
        free u
        free t)
      let _ ← Cpp.yabil.bigint.BigInt.«operator=(BigInt &&)» x t
      Cpp.yabil.bigint.BigInt.dtor t
      free t
      Cpp.yabil.bigint.BigInt.dtor u
      free u
      rest : CxxM β) = (do mulModStep x y md; rest) := by
  simp only [mulModStep, bind_assoc]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
/-- **`x = (x * y) % mod;`** for canonical non-negative `x` (at `xb`), `y` (at `yb`, possibly `x` itself) and `mod > 0`:
`x` ends with `(x * y) % mod` in fresh storage; below `M.next` only `x`'s block and old storage change. -/
theorem mulModStep_correct (xb yb mb : Nat) (mp : List Nat)
    (as bs ms : List (BitVec W)) (sm : BitVec 8) (M : Mem) (hwf : M.wf)
    (hX : bigIntAt M xb [] as 0) (hY : bigIntAt M yb [] bs 0) (hm : bigIntAt M mb mp ms sm)
    (hwm : WellFormed ms sm) (hm0 : ms ≠ [])
    (hal : as.length < 2 ^ 51) (hbl : bs.length < 2 ^ 51) (hml : ms.length < 2 ^ 53)
    (K : Mem → Prop) (E : Exn → Mem → Prop)
    (hK : ∀ M', M'.wf → M.next ≤ M'.next → (∀ c, c < M.next → c ≠ xb → ¬StoreIn M xb c → M'.val c = M.val c) →
      ∀ zs : List (BitVec W), bigIntAt M' xb [] zs 0 → WellFormed zs 0 →
        toInt zs 0 = (toInt as 0 * toInt bs 0).tmod (toInt ms sm) → (∀ c, StoreIn M' xb c → M.next ≤ c) → K M') :
    wp (mulModStep (.loc xb []) (.loc yb []) (.loc mb mp)) (fun _ M' => K M') E M := by
  have hxb : xb < M.next := Mem.blk_lt_of_read hwf hX.2
  have hyb : yb < M.next := Mem.blk_lt_of_read hwf hY.2
  have hXst : ∀ c, StoreIn M xb c → c < M.next := fun c ⟨d, hd, e⟩ => vectorData_blk_lt hX.1 hd hwf c e
  have hYst : ∀ c, StoreIn M yb c → c < M.next := fun c ⟨d, hd, e⟩ => vectorData_blk_lt hY.1 hd hwf c e
  cxx_vcgen [mulModStep]
  simp only [Mem.allocate_next]
  -- `t` at `M.next`, `u` at `M.next + 1`
  have hA1 : ∀ b, b < M.next → ((M.allocate CppClass.yabil.bigint.BigInt.indeterminate).allocate
      CppClass.yabil.bigint.BigInt.indeterminate).val b = M.val b := fun b hb => by
    rw [alloc_val _ _ b (by simp; cxx_omega), alloc_val _ _ b hb]
  generalize hA : (M.allocate CppClass.yabil.bigint.BigInt.indeterminate).allocate
    CppClass.yabil.bigint.BigInt.indeterminate = A at hA1 ⊢
  have hwfA : A.wf := by rw [← hA]; exact Mem.wf_allocate (Mem.wf_allocate hwf _) _
  have hnA : A.next = M.next + 2 := by rw [← hA]; simp
  obtain ⟨u0, u1, hu⟩ : ∃ v0 v1, A.read (.loc (M.next + 1) []) = some (.struct [v0, v1]) := by
    obtain ⟨v0, v1, h⟩ := alloc_bigint_read (M.allocate CppClass.yabil.bigint.BigInt.indeterminate)
    exact ⟨v0, v1, by rw [← hA]; simpa using h⟩
  obtain ⟨t0, t1, ht⟩ : ∃ v0 v1, A.read (.loc M.next []) = some (.struct [v0, v1]) := by
    obtain ⟨v0, v1, h⟩ := alloc_bigint_read M
    exact ⟨v0, v1, by rw [← hA, alloc_read_old _ _ _ (by simp)]; exact h⟩
  -- `x * y` into `u`
  refine wp_consequence (fun _ M1 h1 => ?_) (fun _ _ h => h.elim)
    (operator_mul_correct xb [] yb [] (M.next + 1) [] as bs 0 0 A hwfA
      (bigIntAt_frame hX hwf hA1) (bigIntAt_frame hY hwf hA1) (Or.inl rfl) (Or.inl rfl) (by cxx_omega) (by cxx_omega)
      u0 u1 hu (by cxx_omega) (by cxx_omega)
      (fun d hd e => by have := hXst _ ((StoreIn_congr (hA1 xb hxb) _).1 ⟨d, hd, e⟩); cxx_omega)
      (fun d hd e => by have := hYst _ ((StoreIn_congr (hA1 yb hyb) _).1 ⟨d, hd, e⟩); cxx_omega))
  obtain ⟨ps, sp, hp1, hwp, hvp, hX1, -, hwf1, hn1, hf1, hs1, -⟩ := h1
  have hfr1 : ∀ b, b < M.next → M1.val b = M.val b := fun b hb => by rw [hf1 b (by cxx_omega) (by cxx_omega), hA1 b hb]
  have hpl : ps.length < 2 ^ 53 := by
    have h1 := Limbs.value_lt as
    have h2 := Limbs.value_lt bs
    have hv : value ps = value as * value bs := by
      have := congrArg Int.natAbs hvp
      rw [natAbs_toInt, Int.natAbs_mul, natAbs_toInt, natAbs_toInt] at this
      exact this
    refine Nat.lt_of_le_of_lt (length_le_of_value_lt_pow ps hwp.1 (as.length + bs.length) ?_) (by cxx_omega)
    rw [hv, Nat.mul_add, Nat.pow_add]
    exact Nat.mul_lt_mul'' h1 h2
  -- `u % mod` into `t`
  refine wp_consequence (fun _ M2 h2 => ?_) (fun _ _ h => h.elim)
    (mod_correct (M.next + 1) [] mb mp M.next [] ps ms sp sm M1 hwf1 hp1
      (bigIntAt_frame hm hwf hfr1) hwp hwm hpl hml hm0 t0 t1
      (by rw [Mem.read_of_val_eq (hf1 _ (by cxx_omega) (by cxx_omega))]; exact ht))
  obtain ⟨zs, sz, hz2, hwz, hvz, hwf2, hn2, hf2, hs2, -⟩ := h2
  have hsz : sz = 0 := sign_zero_of_nonneg zs sz hwz (by
    rw [hvz, hvp]; exact Int.tmod_nonneg _ (Int.mul_nonneg (by simp [toInt]) (by simp [toInt])))
  subst hsz
  have hX2 : bigIntAt M2 xb [] as 0 := keep_obj hX1 (fun c hc => by
    rcases hc with rfl | hc
    · exact hf2 _ (by cxx_omega) (by cxx_omega)
    · have := hXst c ((StoreIn_congr (show M1.val xb = M.val xb from hfr1 xb hxb) c).1 hc)
      exact hf2 _ (by cxx_omega) (by cxx_omega))
  have hXv2 : M2.val xb = M.val xb := by rw [hf2 _ (by cxx_omega) (by cxx_omega), hfr1 xb hxb]
  -- `x = std::move(t)`
  refine wp_consequence (fun _ M3 h3 => ?_) (fun _ _ h => h.elim)
    (move_assign_correct xb [] M.next [] as zs 0 0 M2 hwf2 hX2 hz2 (by cxx_omega)
      (fun d hd e => by have := hs2 d hd _ e; cxx_omega)
      (fun d₀ hd₀ b hb => by
        have := hXst b ((StoreIn_congr hXv2 b).1 ⟨d₀, hd₀, hb⟩)
        exact ⟨by cxx_omega, fun d hd e => by have := hs2 d hd b e; cxx_omega⟩))
  obtain ⟨-, hX3, he3, ⟨⟨-, hsg3⟩, -⟩, hvd3, hf3, hwf3, hn3, -, -⟩ := h3
  have hf3' : ∀ c, c ≠ xb → c ≠ M.next → (StoreIn M xb c → False) → M3.val c = M2.val c := fun c h1 h2 h3 =>
    hf3 c h1 h2 (fun d₀ hd₀ e => h3 ((StoreIn_congr hXv2 c).1 ⟨d₀, hd₀, e⟩))
  obtain ⟨dz, hdz⟩ := vectorAt_data hz2.1
  have hXs3 : ∀ c, StoreIn M3 xb c → M1.next ≤ c ∧ c < M2.next := fun c ⟨d, hd, e⟩ => by
    rw [vectorData_unique hd (hvd3 dz hdz)] at e
    exact ⟨hs2 dz hdz c e, vectorData_blk_lt hz2.1 hdz hwf2 c e⟩
  refine wp_consequence (fun _ m4 h => ⟨h.1, ?_⟩) (fun _ _ h => h) (empty_dtor_free hwf3 he3 hsg3
    (fun M' => M'.wf ∧ M'.next = M3.next ∧ ∀ b, b ≠ M.next → M'.val b = M3.val b) E (fun M' a b c => ⟨a, b, c⟩))
  obtain ⟨hwf4, hn4, hf4⟩ := h.2
  generalize m4.deallocate M.next = M4 at hwf4 hn4 hf4 ⊢
  have ou : ObjIn M4 (M.next + 1) ps sp (M.next + 2) M1.next :=
    (((show ObjIn M1 (M.next + 1) ps sp (M.next + 2) M1.next from ⟨hp1, fun d hd c hc =>
      ⟨by have := hs1 d hd c hc; cxx_omega, vectorData_blk_lt hp1.1 hd hwf1 c hc⟩⟩).keep
      (fun c hc => hf2 c (by cxx_omega) (by cxx_omega))).keep
      (fun c hc => hf3' c (by cxx_omega) (by cxx_omega) (fun h => by have := hXst c h; cxx_omega))).keep
      (fun c hc => hf4 c (by cxx_omega))
  refine wp_consequence (fun _ m5 h => ⟨h.1, ?_⟩) (fun _ _ h => h) (dtor_band hwf4 ou (by cxx_omega) E)
  obtain ⟨hwf5, hn5, hf5⟩ := h.2
  generalize m5.deallocate (M.next + 1) = M5 at hwf5 hn5 hf5 ⊢
  have hXv5 : M5.val xb = M3.val xb := by rw [hf5 _ (by cxx_omega) (by cxx_omega), hf4 _ (by cxx_omega)]
  refine hK M5 hwf5 (by cxx_omega) (fun c hc h1 h2 => ?_) zs
    (keep_obj hX3 (fun c hc => by
      rcases hc with rfl | hc
      · exact hXv5
      · have := hXs3 c hc; rw [hf5 _ (by cxx_omega) (by cxx_omega), hf4 _ (by cxx_omega)]))
    hwz (by rw [hvz, hvp]) (fun c hc => by have := hXs3 c ((StoreIn_congr hXv5 c).1 hc); cxx_omega)
  rw [hf5 _ (by cxx_omega) (by cxx_omega), hf4 _ (by cxx_omega), hf3' c h1 (by cxx_omega) h2, hf2 c (by cxx_omega) (by cxx_omega), hfr1 c hc]

/-! ### The square-and-multiply loop -/

/-- `result` (at `R`), `base` (at `B`) and `exponent` (at `X`) during the loop: the blocks below `m.next` as in `m`; the
storages of the three at or above `m.next`, outside the three objects and pairwise apart. -/
def PmFrame (m : Mem) (R B X : Nat) (mc : Mem) : Prop :=
  mc.wf ∧ X < mc.next ∧ (∀ b, b < m.next → mc.val b = m.val b) ∧
    (∀ o c, (o = R ∨ o = B ∨ o = X) → StoreIn mc o c → m.next ≤ c ∧ c ≠ R ∧ c ≠ B ∧ c ≠ X) ∧
    (∀ c, StoreIn mc R c → ¬StoreIn mc B c) ∧ (∀ c, StoreIn mc R c → ¬StoreIn mc X c) ∧
    (∀ c, StoreIn mc B c → ¬StoreIn mc X c)

/-- The loop invariant: `r * b ^ e ≡ P (mod M)` with `r, b < M`, `e ≤ N`. -/
def PmInv (m : Mem) (R B X M N P : Nat) (mc : Mem) : Prop :=
  ∃ rs bs es : List (BitVec W), bigIntAt mc R [] rs 0 ∧ WellFormed rs 0 ∧ bigIntAt mc B [] bs 0 ∧ WellFormed bs 0 ∧
    bigIntAt mc X [] es 0 ∧ WellFormed es 0 ∧ value rs < M ∧ value bs < M ∧ value es ≤ N ∧
    value rs * value bs ^ value es % M = P ∧ PmFrame m R B X mc

/-- After the loop: `result` holds `P`. -/
def PmDone (m : Mem) (R B X P : Nat) (mc : Mem) : Prop :=
  ∃ rs bs es : List (BitVec W), bigIntAt mc R [] rs 0 ∧ WellFormed rs 0 ∧ bigIntAt mc B [] bs 0 ∧
    bigIntAt mc X [] es 0 ∧ value rs = P ∧ PmFrame m R B X mc

set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
/-- **The loop of `pow(number, n, mod)`** (`while (!exponent.is_zero()) { if (!exponent.is_even()) result = (result *
base) % mod; exponent >>= 1; base = (base * base) % mod; }`): it ends with `result = P`. -/
theorem pow_mod_loop_correct (mb : Nat) (mp : List Nat)
    (ms : List (BitVec W)) (m : Mem) (hwf : m.wf)
    (hm : bigIntAt m mb mp ms 0) (hwm : WellFormed ms 0) (hm0 : ms ≠ []) (hml : ms.length < 2 ^ 50)
    (R B X N P : Nat) (hN : N < 2 ^ (W * 2 ^ 52)) (hR : m.next ≤ R) (hRB : R < B) (hBX : B < X) (mc0 : Mem)
    (h0 : PmInv m R B X (value ms) N P mc0) (Q : PUnit → Mem → Prop) (E : Exn → Mem → Prop)
    (hQ : ∀ mc, PmDone m R B X P mc → Q PUnit.unit mc) :
    wp (forIn forever PUnit.unit fun _ _ => do
      let t13 ← Cpp.yabil.bigint.BigInt.is_zero (Ptr.loc X [])
      if (!t13) = false then pure (ForInStep.done PUnit.unit)
        else do
          let t14 ← Cpp.yabil.bigint.BigInt.is_even (Ptr.loc X [])
          if t14 = false then do
              mulModStep (Ptr.loc R []) (Ptr.loc B []) (Ptr.loc mb mp)
              let _ ← Cpp.yabil.bigint.BigInt.«operator>>=» (Ptr.loc X []) 1#64
              mulModStep (Ptr.loc B []) (Ptr.loc B []) (Ptr.loc mb mp)
              pure (ForInStep.yield PUnit.unit)
            else do
              let _ ← Cpp.yabil.bigint.BigInt.«operator>>=» (Ptr.loc X []) 1#64
              mulModStep (Ptr.loc B []) (Ptr.loc B []) (Ptr.loc mb mp)
              pure (ForInStep.yield PUnit.unit)) Q E mc0 := by
  apply wp_forever _ _ (fun _ mc => PmInv m R B X (value ms) N P mc) (fun _ mc => otherVal X mc) _ _ _ h0
  rintro _ mc ⟨rs, bs, es, hRc, hwR, hBc, hwB, hXc, hwX, hrM, hbM, heN, hP, hwfc, hXn, hfrc, hst, hRB', hRX', hBX'⟩
  cxx_vcgen
  have hmb : mb < m.next := Mem.blk_lt_of_read hwf hm.2
  have hM0 : 0 < value ms := Nat.pos_of_ne_zero fun e => hm0 ((eq_nil_iff_val_eq_zero ms hwm.1).mpr e)
  have hmsI : toInt ms 0 = (value ms : Int) := toInt_zero ms
  have hel : es.length ≤ 2 ^ 52 :=
    length_le_of_value_lt_pow es hwX.1 (2 ^ 52) (Nat.lt_of_le_of_lt heN hN)
  have hrl : rs.length < 2 ^ 51 := by have := length_le_of_value_lt rs ms hwR.1 hrM; cxx_omega
  have hbl : bs.length < 2 ^ 51 := by have := length_le_of_value_lt bs ms hwB.1 hbM; cxx_omega
  have hstX : ∀ c, StoreIn mc X c → c < mc.next := fun c ⟨d, hd, e⟩ => vectorData_blk_lt hXc.1 hd hwfc c e
  have hstB : ∀ c, StoreIn mc B c → c < mc.next := fun c ⟨d, hd, e⟩ => vectorData_blk_lt hBc.1 hd hwfc c e
  -- `exponent >>= 1; base = (base * base) % mod;` from a memory where only `result` changed.
  have tail : ∀ (M1 : Mem) (rs1 : List (BitVec W)), M1.wf → mc.next ≤ M1.next →
      (∀ b, b < m.next → M1.val b = m.val b) → bigIntAt M1 R [] rs1 0 → WellFormed rs1 0 → value rs1 < value ms →
      value rs1 * (value bs * value bs % value ms) ^ (value es / 2) % value ms = P →
      (∀ c, (c = B ∨ c = X ∨ StoreIn mc B c ∨ StoreIn mc X c) → M1.val c = mc.val c) →
      (∀ c, StoreIn M1 R c → m.next ≤ c ∧ c ≠ R ∧ c ≠ B ∧ c ≠ X ∧ ¬StoreIn mc B c ∧ ¬StoreIn mc X c ∧ c < M1.next) →
      es ≠ [] →
      wp (Cpp.yabil.bigint.BigInt.«operator>>=» (Ptr.loc X []) 1#64)
        (fun _ m' => wp (mulModStep (Ptr.loc B []) (Ptr.loc B []) (Ptr.loc mb mp))
          (fun _ m' => PmInv m R B X (value ms) N P m' ∧ otherVal X m' < otherVal X mc) E m') E M1 := by
    intro M1 rs1 hwf1 hn1 hfr1 hR1 hwR1 hr1M hP1 hk1 hRs1 hes0
    have hX1 : bigIntAt M1 X [] es 0 := keep_obj hXc (fun c hc => hk1 c (by
      rcases hc with rfl | hc
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr hc))))
    have hB1 : bigIntAt M1 B [] bs 0 := keep_obj hBc (fun c hc => hk1 c (by
      rcases hc with rfl | hc
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inl hc))))
    have hXs1 : ∀ c, StoreIn M1 X c ↔ StoreIn mc X c := StoreIn_congr (hk1 X (Or.inr (Or.inl rfl)))
    have hBs1 : ∀ c, StoreIn M1 B c ↔ StoreIn mc B c := StoreIn_congr (hk1 B (Or.inl rfl))
    refine wp_consequence (fun _ M2 h2 => ?_) (fun _ _ h => h.elim)
      (shrAssign_correct X [] es 0 (1#64) M1 hwf1 hX1 (Or.inl rfl) (by cxx_omega))
    obtain ⟨-, zs, sz, hz2, hwz, hvz, hwf2, hn2, hvd2, hf2, -⟩ := h2
    have hsz : sz = 0 := sign_zero_of_nonneg zs sz hwz (by rw [hvz]; simp; cxx_omega)
    subst hsz
    have hvz' : value zs = value es / 2 := by
      rw [toInt_zero] at hvz; simp at hvz; exact_mod_cast hvz
    have hf2' : ∀ c, c < M1.next → c ≠ X → ¬StoreIn mc X c → M2.val c = M1.val c := fun c h1 h2 h3 =>
      hf2 c h1 h2 (fun d hd e => h3 ((hXs1 c).1 ⟨d, hd, e⟩))
    have hXs2 : ∀ c, StoreIn M2 X c → StoreIn mc X c := by
      obtain ⟨dX, hdX⟩ := vectorAt_data hX1.1
      intro c ⟨d, hd, e⟩
      rw [vectorData_unique hd (hvd2 dX hdX)] at e
      exact (hXs1 c).1 ⟨dX, hdX, e⟩
    have hB2 : bigIntAt M2 B [] bs 0 := keep_obj hB1 (fun c hc => by
      rcases hc with rfl | hc
      · exact hf2' _ (by cxx_omega) (by cxx_omega) (fun h => (hst X _ (Or.inr (Or.inr rfl)) h).2.2.1 rfl)
      · have hc' := (hBs1 c).1 hc
        exact hf2' c (by have := hstB c hc'; cxx_omega) (hst B c (Or.inr (Or.inl rfl)) hc').2.2.2 (hBX' c hc'))
    have hBs2 : ∀ c, StoreIn M2 B c ↔ StoreIn mc B c := fun c =>
      (StoreIn_congr (hf2' B (by cxx_omega) (by cxx_omega) (fun h => (hst X B (Or.inr (Or.inr rfl)) h).2.2.1 rfl)) c).trans
        (hBs1 c)
    have hlow2 : ∀ b, b < m.next → M2.val b = m.val b := fun b hb => by
      rw [hf2' b (by cxx_omega) (by cxx_omega) (fun h => by have := (hst X b (Or.inr (Or.inr rfl)) h).1; cxx_omega), hfr1 b hb]
    refine mulModStep_correct B B mb mp bs bs ms 0 M2 hwf2 hB2 hB2
      (bigIntAt_frame hm hwf hlow2) hwm hm0 hbl hbl (by cxx_omega) _ E (fun M3 hwf3 hn3 hf3 ys hy3 hwy hvy hys3 => ?_)
    have hvy' : value ys = value bs * value bs % value ms := by
      simp only [toInt_zero] at hvy
      rw [show ((value bs : Int) * value bs).tmod (value ms) = ((value bs * value bs % value ms : Nat) : Int) by
        rw [← Int.natCast_mul]; exact (tmod_nat _ _)] at hvy
      exact_mod_cast hvy
    have hf3' : ∀ c, c < M2.next → c ≠ B → ¬StoreIn mc B c → M3.val c = M2.val c := fun c h1 h2 h3 =>
      hf3 c h1 h2 (fun h => h3 ((hBs2 c).1 h))
    -- `result`'s block and storage, `exponent`'s block and storage stay.
    have hRv3 : M3.val R = M1.val R := by
      rw [hf3' R (by cxx_omega) (by cxx_omega) (fun h => (hst B R (Or.inr (Or.inl rfl)) h).2.1 rfl),
        hf2' R (by cxx_omega) (by cxx_omega) (fun h => (hst X R (Or.inr (Or.inr rfl)) h).2.1 rfl)]
    have hRc3 : ∀ c, StoreIn M1 R c → M3.val c = M1.val c := fun c hc => by
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hRs1 c hc
      rw [hf3' c (by cxx_omega) h3 h5, hf2' c h7 h4 h6]
    have hXv3 : M3.val X = M2.val X :=
      hf3' X (by cxx_omega) (by cxx_omega) (fun h => (hst B X (Or.inr (Or.inl rfl)) h).2.2.2 rfl)
    have hR3 : bigIntAt M3 R [] rs1 0 := keep_obj hR1 (fun c hc => by
      rcases hc with rfl | hc
      · exact hRv3
      · exact hRc3 c hc)
    have hX3 : bigIntAt M3 X [] zs 0 := keep_obj hz2 (fun c hc => by
      rcases hc with rfl | hc
      · exact hXv3
      · have hc' := hXs2 c hc
        exact hf3' c (by have := hstX c hc'; cxx_omega) (hst X c (Or.inr (Or.inr rfl)) hc').2.2.1
          (fun h => hBX' c h hc'))
    have hRs3 : ∀ c, StoreIn M3 R c → StoreIn M1 R c := fun c hc => (StoreIn_congr hRv3 c).1 hc
    have hXs3 : ∀ c, StoreIn M3 X c → StoreIn mc X c := fun c hc => hXs2 c ((StoreIn_congr hXv3 c).1 hc)
    have hlow3 : ∀ b, b < m.next → M3.val b = m.val b := fun b hb => by
      rw [hf3' b (by cxx_omega) (by cxx_omega) (fun h => by have := (hst B b (Or.inr (Or.inl rfl)) h).1; cxx_omega), hlow2 b hb]
    have hes1 : 0 < value es := Nat.pos_of_ne_zero fun e => hes0 ((eq_nil_iff_val_eq_zero es hwX.1).mpr e)
    refine ⟨⟨rs1, ys, zs, hR3, hwR1, hy3, hwy, hX3, hwz, hr1M, by rw [hvy']; exact Nat.mod_lt _ hM0,
      by rw [hvz']; cxx_omega, by rw [hvy', hvz']; exact hP1, hwf3, by cxx_omega, hlow3, ?_, ?_, ?_, ?_⟩, ?_⟩
    · intro o c ho hc
      rcases ho with h | h | h <;> rw [h] at hc
      · have := hRs1 c (hRs3 c hc); exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.1⟩
      · have := hys3 c hc; cxx_omega
      · have := hst X c (Or.inr (Or.inr rfl)) (hXs3 c hc); exact this
    · intro c hR hB
      have := (hRs1 c (hRs3 c hR)).2.2.2.2.2.2; have := hys3 c hB; cxx_omega
    · intro c hR hX
      exact (hRs1 c (hRs3 c hR)).2.2.2.2.2.1 (hXs3 c hX)
    · intro c hB hX
      have := hstX c (hXs3 c hX); have := hys3 c hB; cxx_omega
    · rw [otherVal_eq hX3, otherVal_eq hXc, hvz']; cxx_omega
  refine is_zero_correct X [] es mc hXc.1 _ _ ⟨fun hz => ?_, fun hz => ?_⟩
  · -- `exponent == 0`: `result` holds `P`.
    have he0 : es = [] := by simpa using hz
    subst he0
    refine hQ mc ⟨rs, bs, [], hRc, hwR, hBc, hXc, ?_, hwfc, hXn, hfrc, hst, hRB', hRX', hBX'⟩
    rw [← hP]; simp [value, Nat.mod_eq_of_lt hrM]
  have hes0 : es ≠ [] := by simpa using hz
  refine SignParityProofs.is_even_correct X [] es 0 mc hXc _ _ ⟨fun hodd => ?_, fun heven => ?_⟩
  · -- odd: `result = (result * base) % mod;` first
    have hodd' : value es % 2 = 1 := by
      have := hodd; rw [toInt_zero] at this; simp at this; cxx_omega
    refine mulModStep_correct R B mb mp rs bs ms 0 mc hwfc hRc hBc
      (bigIntAt_frame hm hwf hfrc) hwm hm0 hrl hbl (by cxx_omega) _ E (fun M1 hwf1 hn1 hf1 zs hz1 hwz hvz hzs1 => ?_)
    have hvz' : value zs = value rs * value bs % value ms := by
      simp only [toInt_zero] at hvz
      rw [show ((value rs : Int) * value bs).tmod (value ms) = ((value rs * value bs % value ms : Nat) : Int) by
        rw [← Int.natCast_mul]; exact (tmod_nat _ _)] at hvz
      exact_mod_cast hvz
    refine tail M1 zs hwf1 hn1 (fun b hb => by
        rw [hf1 b (by cxx_omega) (by cxx_omega) (fun h => by have := (hst R b (Or.inl rfl) h).1; cxx_omega), hfrc b hb])
      hz1 hwz (by rw [hvz']; exact Nat.mod_lt _ hM0) (by
        have h := powmod_step (value rs) (value bs) (value es) (value ms); rw [if_pos hodd'] at h; rw [hvz', ← hP, ← h])
      (fun c hc => ?_) (fun c hc => ?_) hes0
    · rcases hc with rfl | rfl | hc | hc
      · exact hf1 _ (by cxx_omega) (by cxx_omega) (fun h => (hst R c (Or.inl rfl) h).2.2.1 rfl)
      · exact hf1 _ (by cxx_omega) (by cxx_omega) (fun h => (hst R c (Or.inl rfl) h).2.2.2 rfl)
      · exact hf1 c (hstB c hc) (hst B c (Or.inr (Or.inl rfl)) hc).2.1 (fun h => hRB' c h hc)
      · exact hf1 c (hstX c hc) (hst X c (Or.inr (Or.inr rfl)) hc).2.1 (fun h => hRX' c h hc)
    · have h1 := hzs1 c hc
      have h2 : c < M1.next := by obtain ⟨d, hd, e⟩ := hc; exact vectorData_blk_lt hz1.1 hd hwf1 c e
      exact ⟨by cxx_omega, by cxx_omega, by cxx_omega, by cxx_omega, fun h => by have := hstB c h; cxx_omega,
        fun h => by have := hstX c h; cxx_omega, h2⟩
  · -- even
    have hev' : value es % 2 = 0 := by
      have h : ¬decide ((value es : Int) % 2 = 0) = false := by rw [← toInt_zero]; exact heven
      simp only [decide_eq_false_iff_not, Classical.not_not] at h; cxx_omega
    refine tail mc rs hwfc (Nat.le_refl _) hfrc hRc hwR hrM
      (by
        have h := powmod_step (value rs) (value bs) (value es) (value ms); rw [if_neg (by cxx_omega)] at h; rw [← hP, ← h])
      (fun _ _ => rfl) (fun c hc => ?_) hes0
    have := hst R c (Or.inl rfl) hc
    exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2, hRB' c hc, hRX' c hc,
      by obtain ⟨d, hd, e⟩ := hc; exact vectorData_blk_lt hRc.1 hd hwfc c e⟩

/-! ### `math::pow(number, n, mod)` -/

/-- `~BigInt()` of an object at `(t, [])` whose storage is not in `t`, and the free of `t`. -/
theorem dtor_obj {M : Mem} {t : Nat} {zs : List (BitVec W)} {s : BitVec 8} (hwf : M.wf) (h : bigIntAt M t [] zs s)
    (hst : ¬StoreIn M t t) (E : Exn → Mem → Prop) :
    wp (Cpp.yabil.bigint.BigInt.dtor (.loc t [])) (fun _ m' => (m'.val t).isSome = true ∧ (m'.deallocate t).wf ∧
      (m'.deallocate t).next = M.next ∧ ∀ b, b ≠ t → ¬StoreIn M t b → (m'.deallocate t).val b = M.val b) E M :=
  dtor_free_temp hwf h (fun d hd e => hst ⟨d, hd, e⟩)
    (fun M' => M'.wf ∧ M'.next = M.next ∧ ∀ b, b ≠ t → ¬StoreIn M t b → M'.val b = M.val b) E
    (fun _ a b c => ⟨a, b, fun x h1 h2 => c x h1 (fun d hd e => h2 ⟨d, hd, e⟩)⟩)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
/-- **`math::pow(number, n, mod)`** for canonical `number ≥ 0`, `n ≥ 0`, `mod > 0` (`number`, `n` of fewer than `2^52`
limbs, `mod` of fewer than `2^50`): `number ^ n % mod`, built in `ret` with fresh storage. -/
theorem pow_mod_correct (xb : Nat) (xp : List Nat) (eb : Nat)
    (ep : List Nat) (mb : Nat) (mp : List Nat) (rb : Nat) (rp : List Nat) (xs es ms : List (BitVec W))
    (sx se sm : BitVec 8) (m : Mem) (hwf : m.wf)
    (hx : bigIntAt m xb xp xs sx) (he : bigIntAt m eb ep es se) (hm : bigIntAt m mb mp ms sm)
    (hwx : WellFormed xs sx) (hwe : WellFormed es se) (hwm : WellFormed ms sm)
    (hx0 : 0 ≤ toInt xs sx) (he0 : 0 ≤ toInt es se) (hm0 : 0 < toInt ms sm)
    (hxl : xs.length < 2 ^ 52) (hel : es.length < 2 ^ 52) (hml : ms.length < 2 ^ 50)
    (v0 v1 : Val) (hret : m.read (.loc rb rp) = some (.struct [v0, v1])) :
    wpOk (cxx_fn% yabil.math.pow "const yabil::bigint::BigInt &, const yabil::bigint::BigInt &, const"
      (.loc xb xp) (.loc eb ep) (.loc mb mp) (.loc rb rp)) (fun _ m' => ∃ v, CtorPost m rb rp v m' ∧
        v = toInt xs sx ^ (toInt es se).toNat % toInt ms sm) m := by
  have hsx : sx = 0 := sign_zero_of_nonneg xs sx hwx hx0
  have hse : se = 0 := sign_zero_of_nonneg es se hwe he0
  have hsm : sm = 0 := sign_zero_of_nonneg ms sm hwm (by cxx_omega)
  subst hsx hse hsm
  have hrb : rb < m.next := Mem.blk_lt_of_read hwf hret
  have hmb : mb < m.next := Mem.blk_lt_of_read hwf hm.2
  have hms0 : ms ≠ [] := fun e => by subst e; simp [toInt, value] at hm0
  have hM0 : 0 < value ms := by rw [toInt_zero] at hm0; cxx_omega
  have hgoal : toInt xs 0 ^ (toInt es 0).toNat % toInt ms 0 = ((value xs ^ value es % value ms : Nat) : Int) := by
    simp only [toInt_zero, Int.toNat_natCast]; push_cast; rfl
  rw [hgoal]
  cxx_vcgen [cxx_fn% yabil.math.pow "const yabil::bigint::BigInt &, const yabil::bigint::BigInt &, const"]
  simp only [mulModStep_seq]
  have hnn : ∀ (zs : List (BitVec W)), decide (toInt zs 0 < 0) = false := fun zs => by simp [toInt]
  refine is_negative_correct xb xp xs 0 m hx hwx _ _ ⟨fun _ => ?_, fun h => absurd (hnn xs) h⟩
  refine is_negative_correct eb ep es 0 m he hwe _ _ ⟨fun _ => ?_, fun h => absurd (hnn es) h⟩
  refine is_negative_correct mb mp ms 0 m hm hwm _ _ ⟨fun h => absurd (hnn ms) (by simpa using h), fun _ => ?_⟩
  -- `BigInt(1)` at `m.next`
  refine is_zero_correct eb ep es m he.1 _ _ ⟨fun hz => ?_, fun hz => ?_⟩
  · -- `n == 0`: `BigInt(1) % mod`.
    have he0 : es = [] := by simpa using hz
    subst he0
    refine wp_consequence (fun _ M1 h1 => ?_) (fun _ _ h => h.elim) (new_int_correct m hwf 1#32)
    obtain ⟨os, so, ⟨ho, hwf1, hn1, hf1, hs1⟩, hwo, hvo⟩ := h1
    have hvo1 : toInt os so = 1 := by rw [hvo]; decide
    have hol : os.length ≤ 1 := length_le_of_value_lt_pow os hwo.1 1 (by
      have := natAbs_toInt os so; rw [hvo1] at this
      rw [← this]; exact Nat.lt_of_lt_of_le (by decide) (Limbs.two_le_pow (w := W * 1) (by decide)))
    refine wp_consequence (fun _ M2 h2 => ?_) (fun _ _ h => h.elim)
      (mod_correct m.next [] mb mp rb rp os ms so 0 M1 hwf1 ho
        (bigIntAt_frame hm hwf hf1) hwo hwm (by cxx_omega) (by cxx_omega) hms0 v0 v1
        (by rw [Mem.read_of_val_eq (hf1 rb hrb)]; exact hret))
    obtain ⟨zs, sz, hz2, hwz, hvz, hwf2, hn2, hf2, hs2, hp2⟩ := h2
    have o2 : ObjIn M2 m.next os so (m.next + 1) M1.next :=
      (show ObjIn M1 m.next os so (m.next + 1) M1.next from ⟨ho, fun d hd c hc =>
        ⟨hs1 c ⟨d, hd, hc⟩, vectorData_blk_lt ho.1 hd hwf1 c hc⟩⟩).keep (fun c hc => hf2 c (by cxx_omega) (by cxx_omega))
    refine wp_consequence (fun _ m3 h => ⟨h.1, ?_⟩) (fun _ _ h => h) (dtor_band hwf2 o2 (by cxx_omega) _)
    obtain ⟨hwf3, hn3, hf3⟩ := h.2
    generalize m3.deallocate m.next = M3 at hwf3 hn3 hf3 ⊢
    have hrv : M3.val rb = M2.val rb := hf3 rb (by cxx_omega) (Or.inl (by cxx_omega))
    refine ⟨toInt zs sz, ⟨zs, sz, bigIntAt_congr hz2 hrv (fun d hd c e => by
        have := hs2 d hd c e; exact hf3 c (by cxx_omega) (Or.inr (by cxx_omega))), hwz, rfl, hwf3, by cxx_omega,
      fun b hb hne => ?_, fun d hd c e => ?_,
      fun q hq => by rw [Mem.read_of_val_eq hrv, hp2 q hq, Mem.read_of_val_eq (hf1 rb hrb)]⟩, ?_⟩
    · rw [hf3 b (by cxx_omega) (Or.inl (by cxx_omega)), hf2 b (by cxx_omega) hne, hf1 b hb]
    · have := hs2 d ((vectorData_iff hrv _ d).1 hd) c e; cxx_omega
    · rw [hvz, hvo1, toInt_zero]; simp only [value, Nat.pow_zero]; exact_mod_cast tmod_nat 1 (value ms)
  have hes0 : es ≠ [] := by simpa using hz
  have hE0 : 0 < value es := Nat.pos_of_ne_zero fun e => hes0 ((eq_nil_iff_val_eq_zero es hwe.1).mpr e)
  -- `result(1)` at `R = m.next`
  refine wp_consequence (fun _ M1 h1 => ?_) (fun _ _ h => h.elim) (new_int_correct m hwf 1#32)
  obtain ⟨os, so, ⟨ho, hwf1, hn1, hf1, hs1⟩, hwo, hvo⟩ := h1
  have hvo1 : toInt os so = 1 := by rw [hvo]; decide
  have hso : so = 0 := sign_zero_of_nonneg os so hwo (by cxx_omega)
  subst hso
  have hvo' : value os = 1 := by rw [toInt_zero] at hvo1; exact_mod_cast hvo1
  -- `base(number % mod)` at `B = M1.next`
  obtain ⟨u0, u1, hu⟩ := alloc_bigint_read M1
  have hA1 := alloc_val M1 CppClass.yabil.bigint.BigInt.indeterminate
  have hfA : ∀ b, b < m.next → (M1.allocate CppClass.yabil.bigint.BigInt.indeterminate).val b = m.val b :=
    fun b hb => by rw [hA1 b (by cxx_omega), hf1 b hb]
  refine wp_consequence (fun _ M2 h2 => ?_) (fun _ _ h => h.elim)
    (mod_correct xb xp mb mp M1.next [] xs ms 0 0 _ (Mem.wf_allocate hwf1 _)
      (bigIntAt_frame hx hwf hfA) (bigIntAt_frame hm hwf hfA) hwx hwm (by cxx_omega) (by cxx_omega) hms0
      u0 u1 hu)
  obtain ⟨bs, sb, hb2, hwb, hvb, hwf2, hn2, hf2, hs2, -⟩ := h2
  simp only [Mem.allocate_next] at hn2 hf2 hs2
  have hsb : sb = 0 := sign_zero_of_nonneg bs sb hwb (by
    rw [hvb, toInt_zero, toInt_zero, tmod_nat]; exact Int.natCast_nonneg _)
  subst hsb
  have hvb' : value bs = value xs % value ms := by
    rw [toInt_zero, toInt_zero, toInt_zero, tmod_nat] at hvb; exact_mod_cast hvb
  have hfr2 : ∀ b, b < m.next → M2.val b = m.val b := fun b hb => by
    rw [hf2 b (by cxx_omega) (by cxx_omega), hfA b hb]
  have oR2 : ObjIn M2 m.next os 0 (m.next + 1) M1.next :=
    (show ObjIn M1 m.next os 0 (m.next + 1) M1.next from ⟨ho, fun d hd c hc =>
      ⟨hs1 c ⟨d, hd, hc⟩, vectorData_blk_lt ho.1 hd hwf1 c hc⟩⟩).keep
      (fun c hc => by rw [hf2 c (by cxx_omega) (by cxx_omega), hA1 c (by cxx_omega)])
  -- `exponent(n)` at `X = M2.next`
  refine wp_consequence (fun _ M3 h3 => ?_) (fun _ _ h => h.elim)
    (new_copy_correct M2 hwf2 eb ep es 0 (bigIntAt_frame he hwf hfr2))
  obtain ⟨hX3, hwf3, hn3, hf3, hs3⟩ := h3
  have hfr3 : ∀ b, b < m.next → M3.val b = m.val b := fun b hb => by rw [hf3 b (by cxx_omega), hfr2 b hb]
  have oR3 : ObjIn M3 m.next os 0 (m.next + 1) M1.next := oR2.keep (fun c hc => hf3 c (by cxx_omega))
  have oB3 : ObjIn M3 M1.next bs 0 (M1.next + 1) M2.next :=
    (show ObjIn M2 M1.next bs 0 (M1.next + 1) M2.next from ⟨hb2, fun d hd c hc =>
      ⟨hs2 d hd c hc, vectorData_blk_lt hb2.1 hd hwf2 c hc⟩⟩).keep (fun c hc => hf3 c (by cxx_omega))
  have oX3 : ObjIn M3 M2.next es 0 (M2.next + 1) M3.next := ⟨hX3, fun d hd c hc =>
    ⟨hs3 c ⟨d, hd, hc⟩, vectorData_blk_lt hX3.1 hd hwf3 c hc⟩⟩
  refine is_zero_correct M1.next [] bs M3 oB3.1.1 _ _ ⟨fun hz => ?_, fun hz => ?_⟩
  · -- `base == 0`: `BigInt()`.
    have hb0 : bs = [] := by simpa using hz
    have hxm : value xs % value ms = 0 := by rw [← hvb', hb0]; rfl
    have hret3 : M3.read (.loc rb rp) = some (.struct [v0, v1]) := by
      rw [Mem.read_of_val_eq (hfr3 rb hrb)]; exact hret
    obtain ⟨z0, z1, hz0⟩ := bigint_zero_eq
    obtain ⟨m5, hw5⟩ := Mem.write_exists M3 rb rp CppClass.yabil.bigint.BigInt.zero _ hret3
    refine ⟨m5, hw5, ?_⟩
    have hr5 : m5.read (.loc rb rp) = some (.struct [z0, z1]) := by rw [Mem.read_write_same _ _ _ _ _ hw5, hz0]
    have hf5 : ∀ b, b ≠ rb → m5.val b = M3.val b := fun b hb => Mem.val_write_other _ _ _ _ _ _ hw5 (Ne.symm hb)
    refine wp_consequence (fun _ m6 h6 => ?_) (fun _ _ h => h.elim)
      (ctor_default_correct rb rp m5 (Mem.wf_write hwf3 hw5) z0 z1 hr5)
    obtain ⟨hz6, he6, hwf6, hn6, hf6, hp6⟩ := h6
    have k6 : ∀ c, c ≠ rb → m6.val c = M3.val c := fun c hc => by rw [hf6 c hc, hf5 c hc]
    refine wp_consequence (fun _ m7 h => ⟨h.1, ?_⟩) (fun _ _ h => h)
      (dtor_band hwf6 (oX3.keep (fun c hc => k6 c (by cxx_omega))) (by cxx_omega) _)
    obtain ⟨hwf7, hn7, hf7⟩ := h.2
    generalize m7.deallocate M2.next = M7 at hwf7 hn7 hf7 ⊢
    refine wp_consequence (fun _ m8 h => ⟨h.1, ?_⟩) (fun _ _ h => h)
      (dtor_band hwf7 ((oB3.keep (fun c hc => k6 c (by cxx_omega))).keep (fun c hc => hf7 c (by cxx_omega) (by cxx_omega)))
        (by cxx_omega) _)
    obtain ⟨hwf8, hn8, hf8⟩ := h.2
    generalize m8.deallocate M1.next = M8 at hwf8 hn8 hf8 ⊢
    refine wp_consequence (fun _ m9 h => ⟨h.1, ?_⟩) (fun _ _ h => h)
      (dtor_band hwf8 (((oR3.keep (fun c hc => k6 c (by cxx_omega))).keep (fun c hc => hf7 c (by cxx_omega) (by cxx_omega))).keep
        (fun c hc => hf8 c (by cxx_omega) (by cxx_omega))) (by cxx_omega) _)
    obtain ⟨hwf9, hn9, hf9⟩ := h.2
    generalize m9.deallocate m.next = M9 at hwf9 hn9 hf9 ⊢
    have hk9 : ∀ b, b < m.next → M9.val b = m6.val b := fun b hb => by
      rw [hf9 b (by cxx_omega) (Or.inl (by cxx_omega)), hf8 b (by cxx_omega) (Or.inl (by cxx_omega)),
        hf7 b (by cxx_omega) (Or.inl (by cxx_omega))]
    have hrv : M9.val rb = m6.val rb := hk9 rb hrb
    refine ⟨0, ⟨[], 0, bigIntAt_congr hz6 hrv (fun d hd b hb => by rw [vectorData_null_block he6 hd] at hb; simp at hb),
      ⟨by simp [Normalized], fun _ => rfl, Or.inl rfl⟩, by simp [toInt, value], hwf9,
      by rw [hn9, hn8, hn7, hn6, Mem.write_next _ _ _ _ hw5]; cxx_omega,
      fun b hb hne => ?_, fun d hd b hb => ?_, fun q hq => by
        rw [Mem.read_of_val_eq hrv, hp6 q hq, Mem.read_write_other _ _ _ _ _ _ _ hw5 (Or.inr hq),
          Mem.read_of_val_eq (hfr3 rb hrb)]⟩, ?_⟩
    · rw [hk9 b hb, k6 b hne, hfr3 b hb]
    · rw [vectorData_null_block he6 ((vectorData_iff hrv _ d).1 hd)] at hb; simp at hb
    · rw [Nat.pow_mod, hxm, Nat.zero_pow hE0, Nat.zero_mod]; rfl
  · -- the loop, then `return result;` and the destructors of `exponent`, `base`, `result`
    have hb0 : bs ≠ [] := by simpa using hz
    have hbv0 : 0 < value bs := Nat.pos_of_ne_zero fun e => hb0 ((eq_nil_iff_val_eq_zero bs hwb.1).mpr e)
    have hM2 : 2 ≤ value ms := by
      refine Nat.lt_of_le_of_ne hM0 fun e => ?_
      rw [hvb', ← e, Nat.mod_one] at hbv0; cxx_omega
    have hN : value es < 2 ^ (W * 2 ^ 52) := Nat.lt_of_lt_of_le (Limbs.value_lt es)
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by cxx_omega)))
    refine pow_mod_loop_correct mb mp ms m hwf hm hwm hms0 hml m.next M1.next M2.next (value es)
      (value xs ^ value es % value ms) hN (Nat.le_refl _) (by cxx_omega) (by cxx_omega) M3
      ⟨os, bs, es, oR3.1, hwo, oB3.1, hwb, hX3, hwe, by cxx_omega, by rw [hvb']; exact Nat.mod_lt _ hM0, Nat.le_refl _,
        by rw [hvo', Nat.one_mul, hvb', ← Nat.pow_mod], hwf3, by cxx_omega, hfr3, fun o c ho hc => ?_,
        fun c h1 h2 => ?_, fun c h1 h2 => ?_, fun c h1 h2 => ?_⟩ _ _ (fun mc hd => ?_)
    · rcases ho with h | h | h <;> rw [h] at hc
      · have := oR3.2 _ hc.choose_spec.1 c hc.choose_spec.2; cxx_omega
      · have := oB3.2 _ hc.choose_spec.1 c hc.choose_spec.2; cxx_omega
      · have := oX3.2 _ hc.choose_spec.1 c hc.choose_spec.2; cxx_omega
    · have := oR3.2 _ h1.choose_spec.1 c h1.choose_spec.2; have := oB3.2 _ h2.choose_spec.1 c h2.choose_spec.2
      cxx_omega
    · have := oR3.2 _ h1.choose_spec.1 c h1.choose_spec.2; have := oX3.2 _ h2.choose_spec.1 c h2.choose_spec.2
      cxx_omega
    · have := oB3.2 _ h1.choose_spec.1 c h1.choose_spec.2; have := oX3.2 _ h2.choose_spec.1 c h2.choose_spec.2
      cxx_omega
    obtain ⟨rs, bs', es', hRc, hwR, hBc, hXc, hvR, hwfc, hXn, hfrc, hst, hRB', hRX', hBX'⟩ := hd
    have hretc : mc.read (.loc rb rp) = some (.struct [v0, v1]) := by
      rw [Mem.read_of_val_eq (hfrc rb hrb)]; exact hret
    refine wp_consequence (fun _ m5 h5 => ?_) (fun _ _ h => h.elim)
      (ctor_move_paths rb rp m.next [] rs 0 mc hwfc hRc v0 v1 hretc (by cxx_omega)
        (fun d hd e => by have := (hst _ rb (Or.inl rfl) ⟨d, hd, e⟩).1; cxx_omega))
    obtain ⟨hz5, he5, ⟨⟨-, hs5⟩, -⟩, hvd5, hf5, hwf5, hn5, hpT5, -⟩ := h5
    have hX5 : bigIntAt m5 M2.next [] es' 0 := keep_obj hXc (fun c hc => by
      rcases hc with hc | hc
      · rw [hc]; exact hf5 _ (by cxx_omega) (by cxx_omega)
      · have := hst _ c (Or.inr (Or.inr rfl)) hc; exact hf5 _ (by cxx_omega) this.2.1)
    have hXs5 : ∀ c, StoreIn m5 M2.next c ↔ StoreIn mc M2.next c := StoreIn_congr (hf5 _ (by cxx_omega) (by cxx_omega))
    refine wp_consequence (fun _ m6 h => ⟨h.1, ?_⟩) (fun _ _ h => h)
      (dtor_obj hwf5 hX5 (fun h => (hst _ _ (Or.inr (Or.inr rfl)) ((hXs5 _).1 h)).2.2.2 rfl) _)
    obtain ⟨hwf6, hn6, hf6⟩ := h.2
    generalize m6.deallocate M2.next = M6 at hwf6 hn6 hf6 ⊢
    have hf6' : ∀ b, b ≠ M2.next → ¬StoreIn mc M2.next b → M6.val b = m5.val b := fun b h1 h2 =>
      hf6 b h1 (fun h => h2 ((hXs5 b).1 h))
    have hBv6 : M6.val M1.next = mc.val M1.next := by
      rw [hf6' _ (by cxx_omega) (fun h => (hst _ _ (Or.inr (Or.inr rfl)) h).2.2.1 rfl), hf5 _ (by cxx_omega) (by cxx_omega)]
    have hB6 : bigIntAt M6 M1.next [] bs' 0 := keep_obj hBc (fun c hc => by
      rcases hc with hc | hc
      · rw [hc]; exact hBv6
      · have := hst _ c (Or.inr (Or.inl rfl)) hc
        rw [hf6' c this.2.2.2 (hBX' c hc), hf5 _ (by cxx_omega) this.2.1])
    have hBs6 : ∀ c, StoreIn M6 M1.next c ↔ StoreIn mc M1.next c := StoreIn_congr hBv6
    refine wp_consequence (fun _ m7 h => ⟨h.1, ?_⟩) (fun _ _ h => h)
      (dtor_obj hwf6 hB6 (fun h => (hst _ _ (Or.inr (Or.inl rfl)) ((hBs6 _).1 h)).2.2.1 rfl) _)
    obtain ⟨hwf7, hn7, hf7⟩ := h.2
    generalize m7.deallocate M1.next = M7 at hwf7 hn7 hf7 ⊢
    have hf7' : ∀ b, b ≠ M1.next → ¬StoreIn mc M1.next b → M7.val b = M6.val b := fun b h1 h2 =>
      hf7 b h1 (fun h => h2 ((hBs6 b).1 h))
    have hRv7 : M7.val m.next = m5.val m.next := by
      rw [hf7' _ (by cxx_omega) (fun h => (hst _ _ (Or.inr (Or.inl rfl)) h).2.1 rfl),
        hf6' _ (by cxx_omega) (fun h => (hst _ _ (Or.inr (Or.inr rfl)) h).2.1 rfl)]
    refine wp_consequence (fun _ m8 h => ⟨h.1, ?_⟩) (fun _ _ h => h) (empty_dtor_free hwf7
      (by rw [Mem.read_of_val_eq hRv7]; exact he5) (by rw [Mem.read_of_val_eq hRv7]; exact hs5)
      (fun M' => M'.wf ∧ M'.next = M7.next ∧ ∀ b, b ≠ m.next → M'.val b = M7.val b) _ (fun M' a b c => ⟨a, b, c⟩))
    obtain ⟨hwf8, hn8, hf8⟩ := h.2
    generalize m8.deallocate m.next = M8 at hwf8 hn8 hf8 ⊢
    -- `ret` holds `result`'s old storage.
    obtain ⟨dR, hdR⟩ := vectorAt_data hRc.1
    have hdret := hvd5 dR hdR
    have hk8 : ∀ b, b ≠ m.next → b ≠ M1.next → b ≠ M2.next → ¬StoreIn mc M1.next b → ¬StoreIn mc M2.next b →
        M8.val b = m5.val b := fun b h1 h2 h3 h4 h5 => by rw [hf8 b h1, hf7' b h2 h4, hf6' b h3 h5]
    have hrv8 : M8.val rb = m5.val rb := hk8 rb (by cxx_omega) (by cxx_omega) (by cxx_omega)
      (fun h => by have := (hst _ rb (Or.inr (Or.inl rfl)) h).1; cxx_omega)
      (fun h => by have := (hst _ rb (Or.inr (Or.inr rfl)) h).1; cxx_omega)
    refine ⟨((value xs ^ value es % value ms : Nat) : Int), ⟨rs, 0, bigIntAt_congr hz5 hrv8 (fun d hd c e => ?_), hwR,
      by rw [toInt_zero, hvR], hwf8, by cxx_omega, fun b hb hne => ?_, fun d hd c e => ?_,
      fun q hq => by rw [Mem.read_of_val_eq hrv8, hpT5 q hq, Mem.read_of_val_eq (hfrc rb hrb)]⟩, rfl⟩
    · rw [vectorData_unique hd hdret] at e
      have := hst _ c (Or.inl rfl) ⟨dR, hdR, e⟩
      exact hk8 c this.2.1 this.2.2.1 this.2.2.2 (fun h => hRB' c ⟨dR, hdR, e⟩ h) (fun h => hRX' c ⟨dR, hdR, e⟩ h)
    · rw [hk8 b (by cxx_omega) (by cxx_omega) (by cxx_omega)
        (fun h => by have := (hst _ b (Or.inr (Or.inl rfl)) h).1; cxx_omega)
        (fun h => by have := (hst _ b (Or.inr (Or.inr rfl)) h).1; cxx_omega), hf5 b hne (by cxx_omega), hfrc b hb]
    · rw [vectorData_unique ((vectorData_iff hrv8 _ d).1 hd) hdret] at e
      exact (hst _ c (Or.inl rfl) ⟨dR, hdR, e⟩).1

/-- **`math::pow(number, n, mod)` with a negative argument** throws `std::invalid_argument`: the exception object is
the only new block and no existing block (`ret` among them) changes. -/
theorem pow_mod_throws_neg (xb : Nat) (xp : List Nat) (eb : Nat) (ep : List Nat) (mb : Nat) (mp : List Nat)
    (rb : Nat) (rp : List Nat) (xs es ms : List (BitVec W)) (sx se sm : BitVec 8) (m : Mem) (hwf : m.wf)
    (hx : bigIntAt m xb xp xs sx) (he : bigIntAt m eb ep es se) (hm : bigIntAt m mb mp ms sm)
    (hwx : WellFormed xs sx) (hwe : WellFormed es se) (hwm : WellFormed ms sm)
    (hneg : toInt xs sx < 0 ∨ toInt es se < 0 ∨ toInt ms sm < 0) :
    wp (cxx_fn% yabil.math.pow "const yabil::bigint::BigInt &, const yabil::bigint::BigInt &, const"
      (.loc xb xp) (.loc eb ep) (.loc mb mp) (.loc rb rp)) (fun _ _ => False)
      (fun e m' => e.type = "std::invalid_argument" ∧ m'.wf ∧ m'.next = m.next + 1 ∧
        ∀ b, b < m.next → m'.val b = m.val b) m := by
  cxx_vcgen [cxx_fn% yabil.math.pow "const yabil::bigint::BigInt &, const yabil::bigint::BigInt &, const"]
  refine is_negative_correct xb xp xs sx m hx hwx _ _
    ⟨fun h1 => ?_, fun _ => ctor_literal_frame m hwf _ _ _ (fun M' a b c => ⟨a, b, c⟩)⟩
  have h1' : ¬toInt xs sx < 0 := by simpa using h1
  refine is_negative_correct eb ep es se m he hwe _ _
    ⟨fun h2 => ?_, fun _ => ctor_literal_frame m hwf _ _ _ (fun M' a b c => ⟨a, b, c⟩)⟩
  have h2' : ¬toInt es se < 0 := by simpa using h2
  have h3 : toInt ms sm < 0 := by cxx_omega
  exact is_negative_correct mb mp ms sm m hm hwm _ _
    ⟨fun _ => ctor_literal_frame m hwf _ _ _ (fun M' a b c => ⟨a, b, c⟩), fun h => absurd h3 (by simpa using h)⟩

/-- **`x % other` for `other == 0`** throws `std::invalid_argument`: the exception object is the only new block and
no existing block changes. -/
theorem mod_throws_zero (tb : Nat) (tp : List Nat) (ob : Nat) (op : List Nat) (rb : Nat) (rp : List Nat) (m : Mem)
    (hwf : m.wf) (hy : vectorAt 64 m (.loc ob (op ++ [0])) (([] : List (BitVec W)).map Storable.toVal))
    (Q : Unit → Mem → Prop) (E : Exn → Mem → Prop)
    (hE : ∀ e M', e.type = "std::invalid_argument" → M'.wf → M'.next = m.next + 1 →
      (∀ b, b < m.next → M'.val b = m.val b) → E e M') :
    wp (Cpp.yabil.bigint.BigInt.«operator%(const BigInt &) const» (.loc tb tp) (.loc ob op) (.loc rb rp)) Q E m := by
  cxx_vcgen [Cpp.yabil.bigint.BigInt.«operator%(const BigInt &) const»]
  refine is_zero_correct ob op [] m hy _ _ ⟨fun _ => ?_, fun h => absurd (by decide) h⟩
  exact ctor_literal_frame m hwf _ _ _ (fun M' a b c => hE _ M' rfl a b c)

/-- **`math::pow(number, n, mod)` for `mod == 0`** (`number`, `n` not negative): `BigInt(1) % mod` or
`number % mod` throws `std::invalid_argument`, after which the temporary or `result` is destroyed and its block freed.
The memory is well-formed, has more blocks than before, and the blocks below `m.next` (`ret` among them) keep their
values. -/
theorem pow_mod_throws_zero (xb : Nat) (xp : List Nat) (eb : Nat) (ep : List Nat) (mb : Nat) (mp : List Nat)
    (rb : Nat) (rp : List Nat) (xs es : List (BitVec W)) (sx se : BitVec 8) (m : Mem) (hwf : m.wf)
    (hx : bigIntAt m xb xp xs sx) (he : bigIntAt m eb ep es se) (hm : bigIntAt m mb mp [] 0)
    (hwx : WellFormed xs sx) (hwe : WellFormed es se) (hx0 : 0 ≤ toInt xs sx) (he0 : 0 ≤ toInt es se) :
    wp (cxx_fn% yabil.math.pow "const yabil::bigint::BigInt &, const yabil::bigint::BigInt &, const"
      (.loc xb xp) (.loc eb ep) (.loc mb mp) (.loc rb rp)) (fun _ _ => False)
      (fun e m' => e.type = "std::invalid_argument" ∧ m'.wf ∧ m.next < m'.next ∧
        ∀ b, b < m.next → m'.val b = m.val b) m := by
  have hw0 : WellFormed ([] : List (BitVec W)) 0 := ⟨by simp [Normalized], fun _ => rfl, Or.inl rfl⟩
  cxx_vcgen [cxx_fn% yabil.math.pow "const yabil::bigint::BigInt &, const yabil::bigint::BigInt &, const"]
  refine is_negative_correct xb xp xs sx m hx hwx _ _ ⟨fun _ => ?_, fun h => absurd hx0 (by simpa using h)⟩
  refine is_negative_correct eb ep es se m he hwe _ _ ⟨fun _ => ?_, fun h => absurd he0 (by simpa using h)⟩
  refine is_negative_correct mb mp [] 0 m hm hw0 _ _ ⟨fun h => absurd h (by decide), fun _ => ?_⟩
  obtain ⟨v, sv, hBi⟩ := bigint_ind_eq
  have hmod : ∀ M : Mem, (∀ b, b < m.next → M.val b = m.val b) →
      vectorAt 64 M (.loc mb (mp ++ [0])) (([] : List (BitVec W)).map Storable.toVal) := fun M h =>
    vectorAt_frame hm.1 hwf h
  -- After the throw: `~BigInt()` of the object made by `BigInt(1)` in the new block `m.next`, then its free.
  have hD : ∀ M1, CtorPost (m.allocate CppClass.yabil.bigint.BigInt.indeterminate) m.next [] (1#32).toInt M1 →
      ∀ (e : Exn) (M' : Mem), e.type = "std::invalid_argument" → M'.wf → m.next < M'.next →
      (∀ b, b < M1.next → M'.val b = M1.val b) →
      wp (Cpp.yabil.bigint.BigInt.dtor (.loc m.next []))
        (fun _ M3 => (M3.val m.next).isSome = true ∧ (e.type = "std::invalid_argument" ∧
          (M3.deallocate m.next).wf ∧ m.next < (M3.deallocate m.next).next ∧
          ∀ b, b < m.next → (M3.deallocate m.next).val b = m.val b)) (fun _ _ => False) M' := by
    intro M1 h1 e M' he' hwf' hlt' hf'
    obtain ⟨ys, sy, hY, -, -, hwf1, hn1, hfr1, hs1, -⟩ := h1
    simp only [Mem.allocate_next] at hn1 hs1 hfr1
    have hs' : ∀ d, vectorData M' (.loc m.next ([] ++ [0])) d → ∀ b', d.block = some b' → m.next + 1 ≤ b' :=
      fun d hd b' e' => hs1 d ((vectorData_iff (hf' m.next (by cxx_omega)) _ d).1 hd) _ e'
    exact dtor_free_temp hwf' (bigIntAt_frame hY hwf1 hf') (fun d hd e' => by have := hs' d hd _ e'; cxx_omega)
      (fun M => e.type = "std::invalid_argument" ∧ M.wf ∧ m.next < M.next ∧ ∀ b, b < m.next → M.val b = m.val b) _
      (fun M'' hwf'' hn'' hfr'' => ⟨he', hwf'', by cxx_omega, fun b hb => by
        rw [hfr'' b (by cxx_omega)
          (fun d hd e' => by have := hs' d hd _ e'; cxx_omega), hf' b (by cxx_omega),
          hfr1 b (by cxx_omega) (by cxx_omega), alloc_val _ _ b hb]⟩)
  have hfm : ∀ M1 v, CtorPost (m.allocate CppClass.yabil.bigint.BigInt.indeterminate) m.next [] v M1 →
      M1.wf ∧ m.next + 1 ≤ M1.next ∧ ∀ b, b < m.next → M1.val b = m.val b := fun M1 v h1 => by
    obtain ⟨-, -, -, -, -, hwf1, hn1, hf1, -⟩ := h1
    simp only [Mem.allocate_next] at hn1 hf1
    exact ⟨hwf1, hn1, fun b hb => by rw [hf1 b (by cxx_omega) (by cxx_omega), alloc_val _ _ b hb]⟩
  refine is_zero_correct eb ep es m he.1 _ _ ⟨fun _ => ?_, fun _ => ?_⟩
  · -- `n == 0`: `BigInt(1) % mod` into `ret`.
    refine wp_consequence (fun _ M1 h1 => ?_) (fun _ _ h => h.elim)
      (ctor_int_correct m.next [] 1#32 _ (Mem.wf_allocate hwf _) v sv (by simp [Mem.read_loc, Mem.val_allocate, hBi]))
    exact mod_throws_zero m.next [] mb mp rb rp M1 (hfm M1 _ h1).1 (hmod M1 (hfm M1 _ h1).2.2) _ _
      (fun e M' he' hwf' hn' hf' => hD M1 h1 e M' he' hwf' (by have := (hfm M1 _ h1).2.1; cxx_omega) hf')
  · -- `BigInt result(1); BigInt base(number % mod);`
    refine wp_consequence (fun _ M1 h1 => ?_) (fun _ _ h => h.elim)
      (ctor_int_correct m.next [] 1#32 _ (Mem.wf_allocate hwf _) v sv (by simp [Mem.read_loc, Mem.val_allocate, hBi]))
    obtain ⟨hwf1, hn1, hf1⟩ := hfm M1 _ h1
    exact mod_throws_zero xb xp mb mp M1.next [] (M1.allocate CppClass.yabil.bigint.BigInt.indeterminate)
      (Mem.wf_allocate hwf1 _) (hmod _ (fun b hb => by rw [alloc_val _ _ b (by cxx_omega), hf1 b hb])) _ _
      (fun e M' he' hwf' hn' hf' => ⟨by rw [hf' _ (by simp)]; simp [Mem.val_allocate],
        hD M1 h1 e (M'.deallocate M1.next) he' (Mem.wf_deallocate hwf' (b := M1.next) (by simp at hn'; cxx_omega))
          (by simp at hn' ⊢; cxx_omega)
          (fun b hb => by
            rw [Mem.val_deallocate_ne (by cxx_omega), hf' b (by simp; cxx_omega), alloc_val _ _ b hb])⟩)

end PowModProofs
