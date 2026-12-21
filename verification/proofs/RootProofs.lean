/-
Proofs about `math::root(n, k)` of libs/math/src/Math.cpp (from line 232), for 64- and 32-bit limbs.
-/
import Gen.Bigint
import CxxTactic
import PowProofs
import SqrtProofs

open Cxx CxxStd
namespace RootProofs
open BigIntBasics BigIntMembers CompareProofs CtorProofs DivOperatorProofs DivUnbalancedProofs DivideProofs Limbs
  OperatorMulProofs OperatorPlusProofs PowModProofs PowProofs SqrtProofs

/-! ### Integer facts -/

/-- The tangent line of `x ↦ x^(m+1)` at `t` lies below it at `s`. -/
theorem tangent (s t : Nat) : ∀ m : Nat, (m + 1) * s * t ^ m ≤ s ^ (m + 1) + m * t ^ (m + 1)
  | 0 => by simp
  | m + 1 => by
    have ih := tangent s t m
    have H1 := Nat.mul_le_mul_right s ih
    have H2 := Nat.mul_le_mul_right ((m + 1) * t ^ m) (two_mul_le s t)
    have e1 : t ^ (m + 1) = t ^ m * t := by rw [Nat.pow_succ]
    have e2 : t ^ (m + 1 + 1) = t ^ m * t * t := by rw [Nat.pow_succ, Nat.pow_succ]
    have e3 : s ^ (m + 1 + 1) = s ^ (m + 1) * s := by rw [Nat.pow_succ]
    rw [e2, e3]
    rw [e1] at H1 ⊢
    generalize t ^ m = X at *
    generalize s ^ (m + 1) = Y at *
    grind

/-- Every number has an integer `k`-th root. -/
theorem exists_root (k : Nat) (hk : k ≠ 0) : ∀ n : Nat, ∃ s, s ^ k ≤ n ∧ n < (s + 1) ^ k
  | 0 => ⟨0, by simp [Nat.zero_pow (Nat.pos_of_ne_zero hk)]⟩
  | n + 1 => by
    obtain ⟨s, h1, h2⟩ := exists_root k hk n
    by_cases h : n + 1 < (s + 1) ^ k
    · exact ⟨s, by cxx_omega, h⟩
    · have := Nat.pow_lt_pow_left (show s + 1 < s + 1 + 1 by cxx_omega) hk
      exact ⟨s + 1, by cxx_omega, by cxx_omega⟩

/-- One integer Newton step for the `(m+1)`-th root stays at or above the root. -/
theorem root_step_ge (n s t m : Nat) (hs : s ^ (m + 1) ≤ n) (ht : 0 < t) :
    s ≤ (m * t + n / t ^ m) / (m + 1) := by
  have hp : 0 < t ^ m := Nat.pow_pos ht
  have h1 := Nat.lt_mul_div_succ n hp
  have h2 := tangent s t m
  apply Classical.byContradiction
  intro hlt
  have hlt' : m * t + n / t ^ m + 1 ≤ (m + 1) * s := by
    have := (Nat.div_lt_iff_lt_mul (show 0 < m + 1 by cxx_omega)).mp (by cxx_omega : (m * t + n / t ^ m) / (m + 1) < s)
    rw [Nat.mul_comm s (m + 1)] at this; cxx_omega
  have h3 : t ^ m * (n / t ^ m + 1) + t ^ m * (m * t) ≤ t ^ m * ((m + 1) * s) := by
    rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by cxx_omega)
  have e1 : t ^ (m + 1) = t ^ m * t := by rw [Nat.pow_succ]
  rw [e1] at h2
  have e2 : t ^ m * (m * t) = m * (t ^ m * t) := by
    rw [← Nat.mul_assoc, Nat.mul_comm (t ^ m) m, Nat.mul_assoc]
  have e3 : t ^ m * ((m + 1) * s) = (m + 1) * s * t ^ m := by
    rw [Nat.mul_comm]
  cxx_omega

/-- Above the root the Newton step for the `(m+1)`-th root decreases. -/
theorem root_step_lt (n s t m : Nat) (hs1 : n < (s + 1) ^ (m + 1)) (hst : s < t) :
    (m * t + n / t ^ m) / (m + 1) < t := by
  have ht : 0 < t := by cxx_omega
  have hp : 0 < t ^ m := Nat.pow_pos ht
  have h1 : (s + 1) ^ (m + 1) ≤ t ^ (m + 1) := Nat.pow_le_pow_left (by cxx_omega) _
  have e1 : t ^ (m + 1) = t * t ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
  have h2 : n / t ^ m < t := (Nat.div_lt_iff_lt_mul hp).mpr (by cxx_omega)
  apply (Nat.div_lt_iff_lt_mul (by cxx_omega)).mpr
  rw [Nat.mul_succ]
  have : m * t = t * m := Nat.mul_comm _ _
  cxx_omega

/-! ### The Newton loop -/

/-- Block `b` holds the storage of the limbs of the object at `(ob, op)`. -/
def StoreIn' (M : Mem) (ob : Nat) (op : List Nat) (b : Nat) : Prop :=
  ∃ d, vectorData M (.loc ob (op ++ [0])) d ∧ d.block = some b

/-- `tmp` (at `m.next`), `one` (at `O`) and `result` (in `ret`) during the loop: the blocks below `m.next` other than
`ret`'s as in `m`; the storages of the three above `m.next`, outside `tmp` and `one`, and apart. -/
def RtFrame (m : Mem) (O rb : Nat) (rp : List Nat) (mc : Mem) : Prop :=
  mc.wf ∧ O < mc.next ∧ (∀ b, b < m.next → b ≠ rb → mc.val b = m.val b) ∧
    (∀ c, StoreIn mc m.next c → m.next < c ∧ c ≠ O) ∧ (∀ c, StoreIn mc O c → m.next < c ∧ c ≠ O) ∧
    (∀ c, StoreIn mc m.next c → ¬StoreIn mc O c) ∧
    (∀ d, vectorData mc (.loc rb (rp ++ [0])) d → ∀ c, d.block = some c →
      m.next < c ∧ c ≠ O ∧ ¬StoreIn mc m.next c ∧ ¬StoreIn mc O c)

/-- The loop invariant: `tmp` holds `t` with `s ≤ t ≤ N`; `result` holds anything; `one` holds 1. -/
def RtInv (m : Mem) (O rb : Nat) (rp : List Nat) (os : List (BitVec W)) (so : BitVec 8) (N s : Nat)
    (mc : Mem) : Prop :=
  ∃ (ts rl : List (BitVec W)) (rs : BitVec 8), bigIntAt mc m.next [] ts 0 ∧ WellFormed ts 0 ∧ s ≤ value ts ∧
    value ts ≤ N ∧ bigIntAt mc rb rp rl rs ∧ bigIntAt mc O [] os so ∧ RtFrame m O rb rp mc

/-- After the loop: `result` holds `s`. -/
def RtDone (m : Mem) (O rb : Nat) (rp : List Nat) (os : List (BitVec W)) (so : BitVec 8) (s : Nat)
    (mc : Mem) : Prop :=
  ∃ ts rl : List (BitVec W), bigIntAt mc m.next [] ts 0 ∧ bigIntAt mc rb rp rl 0 ∧ WellFormed rl 0 ∧ value rl = s ∧
    bigIntAt mc O [] os so ∧ RtFrame m O rb rp mc

/-- Four new `BigInt` blocks. -/
def alloc4b (m : Mem) : Mem :=
  alloc2 (alloc2 m)

theorem alloc4b_facts (m : Mem) (hwf : m.wf) : (alloc4b m).wf ∧ (alloc4b m).next = m.next + 4 ∧
    (∀ b, b < m.next → (alloc4b m).val b = m.val b) ∧
    (∃ v0 v1, (alloc4b m).read (.loc m.next []) = some (.struct [v0, v1])) ∧
    (∃ v0 v1, (alloc4b m).read (.loc (m.next + 1) []) = some (.struct [v0, v1])) ∧
    (∃ v0 v1, (alloc4b m).read (.loc (m.next + 2) []) = some (.struct [v0, v1])) ∧
    (∃ v0 v1, (alloc4b m).read (.loc (m.next + 3) []) = some (.struct [v0, v1])) := by
  obtain ⟨hw1, hn1, hf1, ⟨a0, a1, ha⟩, ⟨b0, b1, hb⟩⟩ := alloc2_facts m hwf
  obtain ⟨hw2, hn2, hf2, ⟨c0, c1, hc⟩, ⟨d0, d1, hd⟩⟩ := alloc2_facts (alloc2 m) hw1
  rw [hn1] at hn2 hc hd
  refine ⟨hw2, by unfold alloc4b; cxx_omega, fun b hb => by unfold alloc4b; rw [hf2 b (by cxx_omega), hf1 b hb],
    ⟨a0, a1, ?_⟩, ⟨b0, b1, ?_⟩, ⟨c0, c1, hc⟩, ⟨d0, d1, by rw [show m.next + 3 = m.next + 2 + 1 by cxx_omega]; exact hd⟩⟩
  · unfold alloc4b; rw [Mem.read_of_val_eq (hf2 _ (by cxx_omega))]; exact ha
  · unfold alloc4b; rw [Mem.read_of_val_eq (hf2 _ (by cxx_omega))]; exact hb

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
/-- **The loop of `root`** (`do { result = tmp; tmp = ((k - one) * result + n / pow(result, k - one)) / k; } while
(tmp < result);`) for `n = N > 0` and `k = K + 1 ≥ 1`: it ends with `result = ⌊N^(1/(K+1))⌋`. -/
theorem root_loop_correct (nb : Nat) (np : List Nat) (kb : Nat)
    (kp : List Nat) (rb : Nat) (rp : List Nat) (xs ks os : List (BitVec W)) (so : BitVec 8) (K : Nat) (m : Mem)
    (hwf : m.wf)
    (hx : bigIntAt m nb np xs 0) (hk : bigIntAt m kb kp ks 0) (hwx : WellFormed xs 0) (hwk : WellFormed ks 0)
    (hK : value ks = K + 1) (hxl : xs.length < 2 ^ 51) (hkl : ks.length < 2 ^ 51)
    (hfit : value xs ^ (2 * K) < 2 ^ (W * 2 ^ 52)) (hrn : rb ≠ nb) (hrk : rb ≠ kb)
    (hsn : ∀ c, StoreIn' m nb np c → c ≠ rb) (hsk : ∀ c, StoreIn' m kb kp c → c ≠ rb) (hrb : rb < m.next)
    (O s : Nat) (hwo : WellFormed os so)
    (hvo : toInt os so = 1)
    (hs : s ^ (K + 1) ≤ value xs) (hs1 : value xs < (s + 1) ^ (K + 1)) (hsp : 0 < s) (hO : m.next < O) (mc0 : Mem)
    (h0 : RtInv m O rb rp os so (value xs) s mc0) (Q : PUnit → Mem → Prop) (E : Exn → Mem → Prop)
    (hQ : ∀ mc, RtDone m O rb rp os so s mc → Q PUnit.unit mc) :
    wp (forIn forever PUnit.unit fun _ _ => do
      let _ ← Cpp.yabil.bigint.BigInt.«operator=(const BigInt &)» (Ptr.loc rb rp) (Ptr.loc m.next [])
      let t6 ← alloc CppClass.yabil.bigint.BigInt.indeterminate
      let t7 ← alloc CppClass.yabil.bigint.BigInt.indeterminate
      let t8 ← alloc CppClass.yabil.bigint.BigInt.indeterminate
      let t9 ← alloc CppClass.yabil.bigint.BigInt.indeterminate
      onThrow (Cpp.yabil.bigint.BigInt.«operator-(const BigInt &) const» (Ptr.loc kb kp) (Ptr.loc O []) t9) do
        free t9
        free t8
        free t7
        free t6
      onThrow (Cpp.yabil.bigint.BigInt.«operator*» t9 (Ptr.loc rb rp) t8) do
        Cpp.yabil.bigint.BigInt.dtor t9
        free t9
        free t8
        free t7
        free t6
      let t11 ← alloc CppClass.yabil.bigint.BigInt.indeterminate
      let t13 ← alloc CppClass.yabil.bigint.BigInt.indeterminate
      let t15 ← alloc CppClass.yabil.bigint.BigInt.indeterminate
      onThrow (Cpp.yabil.bigint.BigInt.«operator-(const BigInt &) const» (Ptr.loc kb kp) (Ptr.loc O []) t15) do
        free t15
        free t13
        free t11
        Cpp.yabil.bigint.BigInt.dtor t8
        free t8
        Cpp.yabil.bigint.BigInt.dtor t9
        free t9
        free t7
        free t6
      onThrow ((cxx_fn% yabil.math.pow : Ptr → Ptr → Ptr → CxxM Unit) (Ptr.loc rb rp) t15 t13) do
        Cpp.yabil.bigint.BigInt.dtor t15
        free t15
        free t13
        free t11
        Cpp.yabil.bigint.BigInt.dtor t8
        free t8
        Cpp.yabil.bigint.BigInt.dtor t9
        free t9
        free t7
        free t6
      onThrow (Cpp.yabil.bigint.BigInt.«operator/» (Ptr.loc nb np) t13 t11) do
        Cpp.yabil.bigint.BigInt.dtor t13
        free t13
        Cpp.yabil.bigint.BigInt.dtor t15
        free t15
        free t11
        Cpp.yabil.bigint.BigInt.dtor t8
        free t8
        Cpp.yabil.bigint.BigInt.dtor t9
        free t9
        free t7
        free t6
      onThrow (Cpp.yabil.bigint.BigInt.«operator+» t8 t11 t7) do
        Cpp.yabil.bigint.BigInt.dtor t11
        free t11
        Cpp.yabil.bigint.BigInt.dtor t13
        free t13
        Cpp.yabil.bigint.BigInt.dtor t15
        free t15
        Cpp.yabil.bigint.BigInt.dtor t8
        free t8
        Cpp.yabil.bigint.BigInt.dtor t9
        free t9
        free t7
        free t6
      onThrow (Cpp.yabil.bigint.BigInt.«operator/» t7 (Ptr.loc kb kp) t6) do
        Cpp.yabil.bigint.BigInt.dtor t7
        free t7
        Cpp.yabil.bigint.BigInt.dtor t11
        free t11
        Cpp.yabil.bigint.BigInt.dtor t13
        free t13
        Cpp.yabil.bigint.BigInt.dtor t15
        free t15
        Cpp.yabil.bigint.BigInt.dtor t8
        free t8
        Cpp.yabil.bigint.BigInt.dtor t9
        free t9
        free t6
      let _ ← Cpp.yabil.bigint.BigInt.«operator=(BigInt &&)» (Ptr.loc m.next []) t6
      Cpp.yabil.bigint.BigInt.dtor t6
      free t6
      Cpp.yabil.bigint.BigInt.dtor t7
      free t7
      Cpp.yabil.bigint.BigInt.dtor t11
      free t11
      Cpp.yabil.bigint.BigInt.dtor t13
      free t13
      Cpp.yabil.bigint.BigInt.dtor t15
      free t15
      Cpp.yabil.bigint.BigInt.dtor t8
      free t8
      Cpp.yabil.bigint.BigInt.dtor t9
      free t9
      let t20 ← Cpp.yabil.bigint.BigInt.«operator<» (Ptr.loc m.next []) (Ptr.loc rb rp)
      if t20 = false then pure (ForInStep.done PUnit.unit) else pure (ForInStep.yield PUnit.unit)) Q E mc0 := by
  apply wp_forever _ _ (fun _ mc => RtInv m O rb rp os so (value xs) s mc) (fun _ mc => otherVal m.next mc) _ _ _ h0
  rintro _ mc ⟨ts, rl, rs, hT, hwT, hsT, hTN, hRc, hOc, hwfc, hOn, hfrc, hsTc, hsOc, hapc, hsRc⟩
  cxx_vcgen
  simp only [Mem.allocate_next]
  have hTn : m.next < mc.next := by cxx_omega
  have hnb : nb < m.next := Mem.blk_lt_of_read hwf hx.2
  have hkb : kb < m.next := Mem.blk_lt_of_read hwf hk.2
  -- `n` and `k` below `m.next`, outside `ret`.
  have hlowNK : ∀ M' : Mem, (∀ b, b < m.next → b ≠ rb → M'.val b = m.val b) →
      bigIntAt M' nb np xs 0 ∧ bigIntAt M' kb kp ks 0 := fun M' h =>
    ⟨bigIntAt_congr hx (h nb hnb (Ne.symm hrn)) (fun d hd c e =>
        h c (vectorData_blk_lt hx.1 hd hwf c e) (hsn c ⟨d, hd, e⟩)),
      bigIntAt_congr hk (h kb hkb (Ne.symm hrk)) (fun d hd c e =>
        h c (vectorData_blk_lt hk.1 hd hwf c e) (hsk c ⟨d, hd, e⟩))⟩
  have hxc := (hlowNK mc hfrc).1
  have hkc := (hlowNK mc hfrc).2
  have hTl : ts.length ≤ xs.length := length_le_of_value_le ts xs hwT.1 hTN
  have hts0 : ts ≠ [] := fun e => by rw [e] at hsT; simp [value] at hsT; cxx_omega
  have htp : 0 < value ts := by cxx_omega
  have hTst : ∀ c, StoreIn mc m.next c → m.next < c ∧ c ≠ O ∧ c < mc.next := fun c hc =>
    ⟨(hsTc c hc).1, (hsTc c hc).2, by obtain ⟨d, hd, e⟩ := hc; exact vectorData_blk_lt hT.1 hd hwfc c e⟩
  have hOst : ∀ c, StoreIn mc O c → m.next < c ∧ c ≠ O ∧ c < mc.next := fun c hc =>
    ⟨(hsOc c hc).1, (hsOc c hc).2, by obtain ⟨d, hd, e⟩ := hc; exact vectorData_blk_lt hOc.1 hd hwfc c e⟩
  -- `result = tmp`
  refine wp_consequence (fun _ m1 h1 => ?_) (fun _ _ h => h.elim)
    (copy_assign_correct rb rp m.next [] rl ts rs 0 mc hwfc hRc hT (by cxx_omega) (by cxx_omega)
      (fun d hd e => by have := (hTst rb ⟨d, hd, e⟩).1; cxx_omega)
      (fun d₀ hd₀ b hb => ⟨by have := (hsRc d₀ hd₀ b hb).1; cxx_omega,
        fun d hd e => (hsRc d₀ hd₀ b hb).2.2.1 ⟨d, hd, e⟩⟩))
  obtain ⟨-, hR1, hT1, hwf1, hn1, hf1, hold1, -⟩ := h1
  have hRold : ∀ c, (∀ d₀, vectorData mc (.loc rb (rp ++ [0])) d₀ → d₀.block ≠ some c) ↔
      ¬∃ d₀, vectorData mc (.loc rb (rp ++ [0])) d₀ ∧ d₀.block = some c :=
    fun c => ⟨fun h ⟨d, hd, e⟩ => h d hd e, fun h d hd e => h ⟨d, hd, e⟩⟩
  -- Below `mc.next`, only `ret`'s block and its old storage changed; `ret`'s storage is new or the old one.
  have hfr1 : ∀ b, b < m.next → b ≠ rb → m1.val b = m.val b := fun b hb hne => by
    rw [hf1 b (by cxx_omega) hne (fun d hd e => by have := (hsRc d hd b e).1; cxx_omega), hfrc b hb hne]
  have hTv1 : m1.val m.next = mc.val m.next :=
    hf1 _ (by cxx_omega) (by cxx_omega) (fun d hd e => by have := (hsRc d hd _ e).1; cxx_omega)
  have hOv1 : m1.val O = mc.val O := hf1 _ (by cxx_omega) (by cxx_omega) (fun d hd e => (hsRc d hd _ e).2.1 rfl)
  have hO1 : bigIntAt m1 O [] os so := keep_obj hOc (fun c hc => by
    rcases hc with hc | hc
    · rw [hc]; exact hOv1
    · have := hOst c hc
      exact hf1 c this.2.2 (by cxx_omega) (fun d hd e => (hsRc d hd c e).2.2.2 hc))
  have hRst1 : ∀ d, vectorData m1 (.loc rb (rp ++ [0])) d → ∀ c, d.block = some c →
      m.next < c ∧ c ≠ O ∧ ¬StoreIn mc m.next c ∧ ¬StoreIn mc O c ∧ c < m1.next := by
    intro d hd c e
    have hcl := vectorData_blk_lt hR1.1 hd hwf1 c e
    by_cases hc : c < mc.next
    · have := hsRc d (hold1 d c hd e hc) c e
      exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2, hcl⟩
    · exact ⟨by cxx_omega, by cxx_omega, fun h => by have := (hTst c h).2.2; cxx_omega,
        fun h => by have := (hOst c h).2.2; cxx_omega, hcl⟩
  have hlo1 : ∀ c, c < m1.next → ∀ M : Mem, (∀ b, b < m1.next → M.val b = m1.val b) → M.val c = m1.val c :=
    fun c hc M h => h c hc
  rw [show (((m1.allocate CppClass.yabil.bigint.BigInt.indeterminate).allocate
    CppClass.yabil.bigint.BigInt.indeterminate).allocate CppClass.yabil.bigint.BigInt.indeterminate).allocate
    CppClass.yabil.bigint.BigInt.indeterminate = alloc4b m1 from rfl]
  simp only [show m1.next + 1 + 1 + 1 = m1.next + 3 from rfl, show m1.next + 1 + 1 = m1.next + 2 from rfl]
  obtain ⟨hwfA, hnA, hfA, ⟨a60, a61, hr6⟩, ⟨a70, a71, hr7⟩, ⟨a80, a81, hr8⟩, ⟨a90, a91, hr9⟩⟩ :=
    alloc4b_facts m1 hwf1
  generalize alloc4b m1 = A at hwfA hnA hfA hr6 hr7 hr8 hr9 ⊢
  have hlA : ∀ b, b < m1.next → A.val b = m1.val b := hfA
  have hfrA : ∀ b, b < m.next → b ≠ rb → A.val b = m.val b := fun b hb hne => by
    rw [hlA b (by cxx_omega), hfr1 b hb hne]
  -- `k - one` into `__t9`
  have hOA := bigIntAt_frame hO1 hwf1 hlA
  have hRA := bigIntAt_frame hR1 hwf1 hlA
  have hkA := (hlowNK A hfrA).2
  have hKO : 1 ≤ value ks := by cxx_omega
  have hol : os.length ≤ 1 := length_le_of_value_lt_pow os hwo.1 1 (by
    have := natAbs_toInt os so; rw [hvo] at this
    rw [← this]; exact Nat.lt_of_lt_of_le (by decide) (Limbs.two_le_pow (w := W * 1) (by decide)))
  have hsO : ∀ d, vectorData A (.loc O ([] ++ [0])) d → ∀ c, d.block = some c → c < m1.next := fun d hd c e =>
    vectorData_blk_lt hO1.1 ((vectorData_iff (hlA O (by cxx_omega)) _ d).1 hd) hwf1 c e
  have hsK : ∀ d, vectorData A (.loc kb (kp ++ [0])) d → ∀ c, d.block = some c → c < m1.next := fun d hd c e =>
    have := vectorData_blk_lt hk.1 ((vectorData_iff ((hfrA kb hkb (Ne.symm hrk))) _ d).1 hd) hwf c e; by cxx_omega
  have hsR : ∀ d, vectorData A (.loc rb (rp ++ [0])) d → ∀ c, d.block = some c → c < m1.next := fun d hd c e =>
    (hRst1 d ((vectorData_iff (hlA rb (by cxx_omega)) _ d).1 hd) c e).2.2.2.2
  refine wp_consequence (fun _ M3 h3 => ?_) (fun _ _ h => h.elim)
    (operator_minus_correct kb kp O [] (m1.next + 3) [] ks os 0 so A hwfA hkA hOA hwk.1 hwo.1 (Or.inl rfl) hwo.2.2
      (by cxx_omega) (by cxx_omega) a90 a91 hr9 (by cxx_omega) (by cxx_omega) (Or.inl (by cxx_omega))
      (fun d hd e => by have := hsK d hd _ e; cxx_omega) (fun d hd e => by have := hsO d hd _ e; cxx_omega))
  obtain ⟨z9, s9, hz9, hw9, hv9, -, -, hk3, hs3⟩ := h3
  have hwf3 := hk3.wf
  have hn3 := hk3.next_le
  have hf3 := hk3.val
  have hv9' : toInt z9 s9 = (K : Int) := by rw [hv9, toInt_zero, hvo, hK]; push_cast; cxx_omega
  have hs9 : s9 = 0 := sign_zero_of_nonneg z9 s9 hw9 (by rw [hv9']; exact Int.natCast_nonneg _)
  subst hs9
  have hvz9 : value z9 = K := by rw [toInt_zero] at hv9'; exact_mod_cast hv9'
  have hz9l : z9.length ≤ ks.length := length_le_of_value_le z9 ks hw9.1 (by cxx_omega)
  have hl3 : ∀ b, b < m1.next → M3.val b = m1.val b := fun b hb => by
    rw [hf3 b (by cxx_omega) (by cxx_omega), hlA b hb]
  -- `(k - one) * result` into `__t8`
  refine wp_consequence (fun _ M4 h4 => ?_) (fun _ _ h => h.elim)
    (operator_mul_correct (m1.next + 3) [] rb rp (m1.next + 2) [] z9 ts 0 0 M3 hwf3
      hz9 (bigIntAt_frame hR1 hwf1 hl3)
      (Or.inl rfl) (Or.inl rfl) (by cxx_omega) (by cxx_omega) a80 a81
      (by rw [Mem.read_of_val_eq (hf3 _ (by cxx_omega) (by cxx_omega))]; exact hr8) (by cxx_omega) (by cxx_omega)
      (fun d hd e => by have := hs3 d hd _ e; cxx_omega)
      (fun d hd e => by have := hsR d ((vectorData_iff ((hf3 rb (by cxx_omega) (by cxx_omega))) _ d).1 hd) _ e; cxx_omega))
  obtain ⟨z8, s8, hz8, hw8, hv8, -, -, hwf4, hn4, hf4, hs4⟩ := h4
  have hs8 : s8 = 0 := sign_zero_of_nonneg z8 s8 hw8 (by
    rw [hv8, toInt_zero, toInt_zero]; exact Int.mul_nonneg (Int.natCast_nonneg _)
      (Int.natCast_nonneg _))
  subst hs8
  have hvz8 : value z8 = K * value ts := by
    rw [toInt_zero, toInt_zero, toInt_zero, hvz9] at hv8; exact_mod_cast hv8
  have hl4 : ∀ b, b < m1.next → M4.val b = m1.val b := fun b hb => by
    rw [hf4 b (by cxx_omega) (by cxx_omega), hl3 b hb]
  rw [show ((M4.allocate CppClass.yabil.bigint.BigInt.indeterminate).allocate
    CppClass.yabil.bigint.BigInt.indeterminate).allocate CppClass.yabil.bigint.BigInt.indeterminate = alloc3 M4
    from rfl]
  simp only [show M4.next + 1 + 1 = M4.next + 2 from rfl]
  obtain ⟨hwfB, hnB, hfB, ⟨b10, b11, hr11⟩, ⟨b30, b31, hr13⟩, ⟨b50, b51, hr15⟩⟩ := alloc3_facts M4 hwf4
  generalize alloc3 M4 = B at hwfB hnB hfB hr11 hr13 hr15 ⊢
  have hlB : ∀ b, b < m1.next → B.val b = m1.val b := fun b hb => by rw [hfB b (by cxx_omega), hl4 b hb]
  have hlowB : ∀ b, b < m.next → b ≠ rb → B.val b = m.val b := fun b hb hne => by
    rw [hlB b (by cxx_omega), hfr1 b hb hne]
  -- `k - one` into `__t15`
  refine wp_consequence (fun _ M6 h6 => ?_) (fun _ _ h => h.elim)
    (operator_minus_correct kb kp O [] (M4.next + 2) [] ks os 0 so B hwfB (hlowNK B hlowB).2
      (bigIntAt_frame hO1 hwf1 hlB) hwk.1 hwo.1 (Or.inl rfl) hwo.2.2 (by cxx_omega) (by cxx_omega) b50 b51 hr15 (by cxx_omega)
      (by cxx_omega) (Or.inl (by cxx_omega))
      (fun d hd e => by
        have := vectorData_blk_lt hk.1 ((vectorData_iff (hlowB kb hkb (Ne.symm hrk)) _ d).1 hd) hwf _ e; cxx_omega)
      (fun d hd e => by
        have := vectorData_blk_lt hO1.1 ((vectorData_iff (hlB O (by cxx_omega)) _ d).1 hd) hwf1 _ e; cxx_omega))
  obtain ⟨z15, s15, hz15, hw15, hv15, -, -, hk6, hs6⟩ := h6
  have hwf6 := hk6.wf
  have hn6 := hk6.next_le
  have hf6 := hk6.val
  have hv15' : toInt z15 s15 = (K : Int) := by rw [hv15, toInt_zero, hvo, hK]; push_cast; cxx_omega
  have hs15 : s15 = 0 := sign_zero_of_nonneg z15 s15 hw15 (by rw [hv15']; exact Int.natCast_nonneg _)
  subst hs15
  have hvz15 : value z15 = K := by rw [toInt_zero] at hv15'; exact_mod_cast hv15'
  have hl6 : ∀ b, b < m1.next → M6.val b = m1.val b := fun b hb => by
    rw [hf6 b (by cxx_omega) (by cxx_omega), hlB b hb]
  have hlow6 : ∀ b, b < m.next → b ≠ rb → M6.val b = m.val b := fun b hb hne => by
    rw [hl6 b (by cxx_omega), hfr1 b hb hne]
  -- `pow(result, k - one)` into `__t13`
  have hR6 := bigIntAt_frame hR1 hwf1 hl6
  have hR6s : ∀ d, vectorData M6 (.loc rb (rp ++ [0])) d → ∀ c, d.block = some c → c < m1.next := fun d hd c e =>
    (hRst1 d ((vectorData_iff (hl6 rb (by cxx_omega)) _ d).1 hd) c e).2.2.2.2
  have hz15l : z15.length < 2 ^ 60 := by
    have := length_le_of_value_le z15 ks hw15.1 (by cxx_omega); cxx_omega
  have htK : value ts ^ K ≤ value xs ^ (2 * K) := Nat.le_trans (Nat.pow_le_pow_left hTN K)
    (pow_le_pow_of_pos (by cxx_omega) (Or.inr (by cxx_omega)))
  have hW55 : 2 ^ (W * 2 ^ 52) ≤ 2 ^ (W * 2 ^ 55) :=
    Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by decide))
  have hxv : value xs < 2 ^ (W * 2 ^ 55) := Nat.lt_of_lt_of_le (Limbs.value_lt xs)
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by cxx_omega)))
  have hfitT : PowFits (value ts) (value z15) := by
    rw [hvz15]
    exact ⟨Nat.lt_of_le_of_lt hTN hxv,
      Nat.lt_of_le_of_lt (Nat.pow_le_pow_left hTN _) (Nat.lt_of_lt_of_le hfit hW55)⟩
  refine wp_consequence (fun _ M7 h7 => ?_) (fun _ _ h => h.elim)
    (pow_correct rb rp (M4.next + 2) [] (M4.next + 1) [] ts z15 0 0 M6 hwf6 hR6 hz15 hwT hw15
      (by simp [toInt]) hfitT (by cxx_omega) b30 b31
      (by rw [Mem.read_of_val_eq (hf6 _ (by cxx_omega) (by cxx_omega))]; exact hr13) (by cxx_omega)
      (fun d hd e => by have := hR6s d hd _ e; cxx_omega))
  obtain ⟨z13, s13, hz13, hw13, hv13, hwf7, hn7, hf7, hs7⟩ := h7
  rw [toInt_zero, toInt_zero, Int.toNat_natCast, hvz15] at hv13
  have hs13 : s13 = 0 := sign_zero_of_nonneg z13 s13 hw13 (by rw [hv13]; exact Int.pow_nonneg (by cxx_omega))
  subst hs13
  have hvz13 : value z13 = value ts ^ K := by rw [toInt_zero] at hv13; exact_mod_cast hv13
  have hz13p : 0 < value z13 := by rw [hvz13]; exact Nat.pow_pos htp
  have hz130 : z13 ≠ [] := fun e => by rw [e] at hz13p; simp [value] at hz13p
  have hz13l : z13.length ≤ 2 ^ 52 := length_le_of_value_lt_pow z13 hw13.1 _ (by
    rw [hvz13]; exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.pow_le_pow_left hTN K)
      (pow_le_pow_of_pos (by cxx_omega) (Or.inr (by cxx_omega)))) hfit)
  have hl7 : ∀ b, b < m1.next → M7.val b = m1.val b := fun b hb => by
    rw [hf7 b (by cxx_omega) (by cxx_omega), hl6 b hb]
  have hlow7 : ∀ b, b < m.next → b ≠ rb → M7.val b = m.val b := fun b hb hne => by
    rw [hl7 b (by cxx_omega), hfr1 b hb hne]
  -- `n / pow(...)` into `__t11`
  refine wp_consequence (fun _ M8 h8 => ?_) (fun _ _ h => h.elim)
    (div_correct nb np (M4.next + 1) [] M4.next [] xs z13 0 0 M7 hwf7
      (hlowNK M7 hlow7).1 hz13 hwx hw13 (by cxx_omega) (by cxx_omega) hz130 b10 b11
      (by rw [Mem.read_of_val_eq (hf7 _ (by cxx_omega) (by cxx_omega)), Mem.read_of_val_eq (hf6 _ (by cxx_omega) (by cxx_omega))]
          exact hr11))
  obtain ⟨z11, s11, hz11, hw11, hv11, hwf8, hn8, hf8, hs8⟩ := h8
  rw [toInt_zero, toInt_zero, ← Int.ofNat_tdiv] at hv11
  have hs11 : s11 = 0 := sign_zero_of_nonneg z11 s11 hw11 (by rw [hv11]; exact Int.natCast_nonneg _)
  subst hs11
  have hvz11 : value z11 = value xs / value z13 := by rw [toInt_zero] at hv11; exact_mod_cast hv11
  have hl8 : ∀ b, b < m1.next → M8.val b = m1.val b := fun b hb => by
    rw [hf8 b (by cxx_omega) (by cxx_omega), hl7 b hb]
  -- `(k - one) * result + n / pow(...)` into `__t7`
  have hv884 : M8.val (m1.next + 2) = M4.val (m1.next + 2) := by
    rw [hf8 _ (by cxx_omega) (by cxx_omega), hf7 _ (by cxx_omega) (by cxx_omega), hf6 _ (by cxx_omega) (by cxx_omega), hfB _ (by cxx_omega)]
  have hz8_8 : bigIntAt M8 (m1.next + 2) [] z8 0 := keep_obj hz8 (fun c hc => by
    rcases hc with hc | hc
    · rw [hc, hf8 _ (by cxx_omega) (by cxx_omega), hf7 _ (by cxx_omega) (by cxx_omega), hf6 _ (by cxx_omega) (by cxx_omega),
        hfB _ (by cxx_omega)]
    · obtain ⟨d, hd, e⟩ := hc
      have h1 := hs4 d hd c e
      have h2 := vectorData_blk_lt hz8.1 hd hwf4 c e
      rw [hf8 _ (by cxx_omega) (by cxx_omega), hf7 _ (by cxx_omega) (by cxx_omega), hf6 _ (by cxx_omega) (by cxx_omega), hfB _ (by cxx_omega)])
  have hz8l : z8.length < 2 ^ 59 := by
    have := Limbs.value_lt z8
    refine Nat.lt_of_le_of_lt (length_le_of_value_lt_pow z8 hw8.1 (ks.length + xs.length) ?_) (by cxx_omega)
    rw [hvz8, Nat.mul_add, Nat.pow_add]
    exact Nat.mul_lt_mul_of_lt_of_le (Nat.lt_of_lt_of_le (by cxx_omega : K < value ks) (Nat.le_of_lt (Limbs.value_lt ks)))
      (Nat.le_trans hTN (Nat.le_of_lt (Limbs.value_lt xs))) (Nat.two_pow_pos _)
  refine wp_consequence (fun _ M9 h9 => ?_) (fun _ _ h => h.elim)
    (operator_plus_correct (m1.next + 2) [] M4.next [] (m1.next + 1) [] z8 z11 0 0 M8 hwf8 hz8_8 hz11 hw8.1 hw11.1
      (Or.inl rfl) (Or.inl rfl) hz8l (by have := length_le_of_value_le z11 xs hw11.1 (by
        rw [hvz11]; exact Nat.div_le_self _ _); cxx_omega) a70 a71
      (by rw [Mem.read_of_val_eq (hf8 _ (by cxx_omega) (by cxx_omega)), Mem.read_of_val_eq (hf7 _ (by cxx_omega) (by cxx_omega)),
          Mem.read_of_val_eq (hf6 _ (by cxx_omega) (by cxx_omega)), Mem.read_of_val_eq (hfB _ (by cxx_omega)),
          Mem.read_of_val_eq (hf4 _ (by cxx_omega) (by cxx_omega)), Mem.read_of_val_eq (hf3 _ (by cxx_omega) (by cxx_omega))]
          exact hr7) (by cxx_omega) (by cxx_omega) (Or.inl (by cxx_omega))
      (fun d hd e => by have := hs4 d ((vectorData_iff hv884 _ d).1 hd) _ e; cxx_omega)
      (fun d hd e => by have := hs8 d hd _ e; cxx_omega))
  obtain ⟨z7, s7, hz7, hw7, hv7, hz8_9, hz11_9, hk9, hs9⟩ := h9
  have hwf9 := hk9.wf
  have hn9 := hk9.next_le
  have hf9 := hk9.val
  have hs7 : s7 = 0 := sign_zero_of_nonneg z7 s7 hw7 (by
    rw [hv7, toInt_zero, toInt_zero]; cxx_omega)
  subst hs7
  have hvz7 : value z7 = K * value ts + value xs / value ts ^ K := by
    rw [toInt_zero, toInt_zero, toInt_zero, hvz8, hvz11, hvz13] at hv7
    exact_mod_cast hv7
  have hl9 : ∀ b, b < m1.next → M9.val b = m1.val b := fun b hb => by
    rw [hf9 b (by cxx_omega) (by cxx_omega), hl8 b hb]
  have hlow9 : ∀ b, b < m.next → b ≠ rb → M9.val b = m.val b := fun b hb hne => by
    rw [hl9 b (by cxx_omega), hfr1 b hb hne]
  have hz7l : z7.length < 2 ^ 53 := by
    have h1 : value z7 < 2 ^ (W * (ks.length + xs.length + 1)) := by
      rw [hvz7, Nat.mul_add W _ 1, Nat.pow_add, Nat.mul_add, Nat.pow_add]
      have hK' : K < 2 ^ (W * ks.length) := Nat.lt_of_lt_of_le (by cxx_omega) (Nat.le_of_lt (Limbs.value_lt ks))
      have hT' : value ts < 2 ^ (W * xs.length) := Nat.lt_of_le_of_lt hTN (Limbs.value_lt xs)
      have hq' : value xs / value ts ^ K < 2 ^ (W * xs.length) :=
        Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (Limbs.value_lt xs)
      have h2 : 2 ≤ 2 ^ W := Limbs.two_le_pow (by decide)
      have hm := Nat.mul_lt_mul_of_lt_of_le hK' (Nat.le_of_lt hT') (Nat.two_pow_pos (W * xs.length))
      generalize 2 ^ (W * ks.length) = P at *
      generalize 2 ^ (W * xs.length) = R at *
      generalize 2 ^ W = S at *
      have : P * R * 2 ≤ P * R * S := Nat.mul_le_mul_left _ h2
      have : 1 ≤ P := by cxx_omega
      have : R ≤ P * R := Nat.le_mul_of_pos_left R (by cxx_omega)
      cxx_omega
    have := length_le_of_value_lt_pow z7 hw7.1 _ h1; cxx_omega
  -- `(...) / k` into `__t6`
  refine wp_consequence (fun _ M10 h10 => ?_) (fun _ _ h => h.elim)
    (div_correct (m1.next + 1) [] kb kp m1.next [] z7 ks 0 0 M9 hwf9
      hz7 (hlowNK M9 hlow9).2 hw7 hwk hz7l (by cxx_omega) (fun e => by rw [e] at hK; simp [value] at hK) a60 a61
      (by rw [Mem.read_of_val_eq (hf9 _ (by cxx_omega) (by cxx_omega)), Mem.read_of_val_eq (hf8 _ (by cxx_omega) (by cxx_omega)),
          Mem.read_of_val_eq (hf7 _ (by cxx_omega) (by cxx_omega)), Mem.read_of_val_eq (hf6 _ (by cxx_omega) (by cxx_omega)),
          Mem.read_of_val_eq (hfB _ (by cxx_omega)), Mem.read_of_val_eq (hf4 _ (by cxx_omega) (by cxx_omega)),
          Mem.read_of_val_eq (hf3 _ (by cxx_omega) (by cxx_omega))]
          exact hr6))
  obtain ⟨z6, s6, hz6, hw6, hv6, hwf10, hn10, hf10, hs10⟩ := h10
  rw [toInt_zero, toInt_zero, ← Int.ofNat_tdiv, hvz7, hK] at hv6
  have hs6 : s6 = 0 := sign_zero_of_nonneg z6 s6 hw6 (by rw [hv6]; exact Int.natCast_nonneg _)
  subst hs6
  have hvz6 : value z6 = (K * value ts + value xs / value ts ^ K) / (K + 1) := by
    rw [toInt_zero] at hv6; exact_mod_cast hv6
  have hl10 : ∀ b, b < m1.next → M10.val b = m1.val b := fun b hb => by
    rw [hf10 b (by cxx_omega) (by cxx_omega), hl9 b hb]
  -- `tmp = std::move(__t6)`
  have hT10 : bigIntAt M10 m.next [] ts 0 := bigIntAt_frame hT1 hwf1 hl10
  have hTv10 : M10.val m.next = mc.val m.next := by rw [hl10 _ (by cxx_omega), hTv1]
  have hTold : ∀ c, StoreIn M10 m.next c → StoreIn mc m.next c := fun c hc => (StoreIn_congr hTv10 c).1 hc
  refine wp_consequence (fun _ M11 h11 => ?_) (fun _ _ h => h.elim)
    (move_assign_correct m.next [] m1.next [] ts z6 0 0 M10 hwf10 hT10 hz6 (by cxx_omega)
      (fun d hd e => by have := hs10 d hd _ e; cxx_omega)
      (fun d₀ hd₀ b hb => ⟨by have := (hTst b (hTold b ⟨d₀, hd₀, hb⟩)).2.2; cxx_omega,
        fun d hd e => by have := (hTst b (hTold b ⟨d₀, hd₀, hb⟩)).2.2; have := hs10 d hd b e; cxx_omega⟩))
  obtain ⟨-, hT11, he11, hsg11, hvd11, hf11, hwf11, hn11, -, -⟩ := h11
  have hf11' : ∀ c, c ≠ m.next → c ≠ m1.next → (m.next < c → c < mc.next → ¬StoreIn mc m.next c) →
      M11.val c = M10.val c := fun c h1 h2 h3 => hf11 c h1 h2 (fun d₀ hd₀ e => by
    have hc := hTold c ⟨d₀, hd₀, e⟩
    exact h3 (hTst c hc).1 (hTst c hc).2.2 hc)
  obtain ⟨d6, hd6⟩ := vectorAt_data hz6.1
  have oT11 : ObjIn M11 m.next z6 0 M9.next M10.next := ⟨hT11, fun d hd c hc => by
    rw [vectorData_unique hd (hvd11 d6 hd6)] at hc
    exact ⟨hs10 d6 hd6 c hc, vectorData_blk_lt hz6.1 hd6 hwf10 c hc⟩⟩
  -- the temporaries' storages, then their destructors
  have ob : ∀ (t : Nat) (zs : List (BitVec W)) (M : Mem) (lo hi : Nat), bigIntAt M t [] zs 0 → M.wf →
      (∀ d, vectorData M (.loc t ([] ++ [0])) d → ∀ c, d.block = some c → lo ≤ c) → hi = M.next →
      ObjIn M t zs 0 lo hi := fun t zs M lo hi h hw hs he => ⟨h, fun d hd c hc =>
        ⟨hs d hd c hc, he ▸ vectorData_blk_lt h.1 hd hw c hc⟩⟩
  have k11 : ∀ c, m1.next < c → c < M10.next → c ≠ m1.next + 0 → M11.val c = M10.val c := fun c h1 h2 _ =>
    hf11' c (by cxx_omega) (by cxx_omega) (fun _ h => by cxx_omega)
  have o7 : ObjIn M11 (m1.next + 1) z7 0 M8.next M9.next :=
    ((ob _ _ M9 _ _ hz7 hwf9 hs9 rfl).keep (fun c hc => hf10 c (by cxx_omega) (by cxx_omega))).keep
      (fun c hc => k11 c (by cxx_omega) (by cxx_omega) (by cxx_omega))
  have o11 : ObjIn M11 M4.next z11 0 M7.next M8.next :=
    (((ob _ _ M8 _ _ hz11 hwf8 hs8 rfl).keep (fun c hc => hf9 c (by cxx_omega) (by cxx_omega))).keep
      (fun c hc => hf10 c (by cxx_omega) (by cxx_omega))).keep (fun c hc => k11 c (by cxx_omega) (by cxx_omega) (by cxx_omega))
  have o13 : ObjIn M11 (M4.next + 1) z13 0 M6.next M7.next :=
    ((((ob _ _ M7 _ _ hz13 hwf7 hs7 rfl).keep (fun c hc => hf8 c (by cxx_omega) (by cxx_omega))).keep
      (fun c hc => hf9 c (by cxx_omega) (by cxx_omega))).keep (fun c hc => hf10 c (by cxx_omega) (by cxx_omega))).keep
      (fun c hc => k11 c (by cxx_omega) (by cxx_omega) (by cxx_omega))
  have o15 : ObjIn M11 (M4.next + 2) z15 0 B.next M6.next :=
    (((((ob _ _ M6 _ _ hz15 hwf6 hs6 rfl).keep (fun c hc => hf7 c (by cxx_omega) (by cxx_omega))).keep
      (fun c hc => hf8 c (by cxx_omega) (by cxx_omega))).keep (fun c hc => hf9 c (by cxx_omega) (by cxx_omega))).keep
      (fun c hc => hf10 c (by cxx_omega) (by cxx_omega))).keep (fun c hc => k11 c (by cxx_omega) (by cxx_omega) (by cxx_omega))
  have hk84 : ∀ c, c < M4.next → M8.val c = M4.val c := fun c hc => by
    rw [hf8 c (by cxx_omega) (by cxx_omega), hf7 c (by cxx_omega) (by cxx_omega), hf6 c (by cxx_omega) (by cxx_omega), hfB c hc]
  have o8 : ObjIn M11 (m1.next + 2) z8 0 M3.next M4.next :=
    ((((ob _ _ M4 _ _ hz8 hwf4 hs4 rfl).keep (fun c hc => hk84 c (by cxx_omega))).keep
      (fun c hc => hf9 c (by cxx_omega) (by cxx_omega))).keep (fun c hc => hf10 c (by cxx_omega) (by cxx_omega))).keep
      (fun c hc => k11 c (by cxx_omega) (by cxx_omega) (by cxx_omega))
  have o9 : ObjIn M11 (m1.next + 3) z9 0 A.next M3.next :=
    (((((ob _ _ M3 _ _ hz9 hwf3 hs3 rfl).keep (fun c hc => hf4 c (by cxx_omega) (by cxx_omega))).keep
      (fun c hc => hk84 c (by cxx_omega))).keep (fun c hc => hf9 c (by cxx_omega) (by cxx_omega))).keep
      (fun c hc => hf10 c (by cxx_omega) (by cxx_omega))).keep (fun c hc => k11 c (by cxx_omega) (by cxx_omega) (by cxx_omega))
  refine wp_consequence (fun _ d1 h => ⟨h.1, ?_⟩) (fun _ _ h => h) (empty_dtor_free hwf11 he11 hsg11
    (fun M => M.wf ∧ M.next = M11.next ∧ ∀ b, b ≠ m1.next → M.val b = M11.val b) E (fun M a b c => ⟨a, b, c⟩))
  obtain ⟨hwD1, hnD1, hfD1⟩ := h.2
  generalize d1.deallocate m1.next = D1 at hwD1 hnD1 hfD1 ⊢
  refine wp_consequence (fun _ d2 h => ⟨h.1, ?_⟩) (fun _ _ h => h)
    (dtor_band hwD1 (o7.keep (fun c hc => hfD1 c (by cxx_omega))) (by cxx_omega) E)
  obtain ⟨hwD2, hnD2, hfD2⟩ := h.2
  generalize d2.deallocate (m1.next + 1) = D2 at hwD2 hnD2 hfD2 ⊢
  refine wp_consequence (fun _ d3 h => ⟨h.1, ?_⟩) (fun _ _ h => h)
    (dtor_band hwD2 ((o11.keep (fun c hc => hfD1 c (by cxx_omega))).keep (fun c hc => hfD2 c (by cxx_omega) (by cxx_omega)))
      (by cxx_omega) E)
  obtain ⟨hwD3, hnD3, hfD3⟩ := h.2
  generalize d3.deallocate M4.next = D3 at hwD3 hnD3 hfD3 ⊢
  refine wp_consequence (fun _ d4 h => ⟨h.1, ?_⟩) (fun _ _ h => h)
    (dtor_band hwD3 (((o13.keep (fun c hc => hfD1 c (by cxx_omega))).keep (fun c hc => hfD2 c (by cxx_omega) (by cxx_omega))).keep
      (fun c hc => hfD3 c (by cxx_omega) (by cxx_omega))) (by cxx_omega) E)
  obtain ⟨hwD4, hnD4, hfD4⟩ := h.2
  generalize d4.deallocate (M4.next + 1) = D4 at hwD4 hnD4 hfD4 ⊢
  refine wp_consequence (fun _ d5 h => ⟨h.1, ?_⟩) (fun _ _ h => h)
    (dtor_band hwD4 ((((o15.keep (fun c hc => hfD1 c (by cxx_omega))).keep (fun c hc => hfD2 c (by cxx_omega) (by cxx_omega))).keep
      (fun c hc => hfD3 c (by cxx_omega) (by cxx_omega))).keep (fun c hc => hfD4 c (by cxx_omega) (by cxx_omega))) (by cxx_omega) E)
  obtain ⟨hwD5, hnD5, hfD5⟩ := h.2
  generalize d5.deallocate (M4.next + 2) = D5 at hwD5 hnD5 hfD5 ⊢
  refine wp_consequence (fun _ d6 h => ⟨h.1, ?_⟩) (fun _ _ h => h)
    (dtor_band hwD5 (((((o8.keep (fun c hc => hfD1 c (by cxx_omega))).keep (fun c hc => hfD2 c (by cxx_omega) (by cxx_omega))).keep
      (fun c hc => hfD3 c (by cxx_omega) (by cxx_omega))).keep (fun c hc => hfD4 c (by cxx_omega) (by cxx_omega))).keep
      (fun c hc => hfD5 c (by cxx_omega) (by cxx_omega))) (by cxx_omega) E)
  obtain ⟨hwD6, hnD6, hfD6⟩ := h.2
  generalize d6.deallocate (m1.next + 2) = D6 at hwD6 hnD6 hfD6 ⊢
  refine wp_consequence (fun _ d7 h => ⟨h.1, ?_⟩) (fun _ _ h => h)
    (dtor_band hwD6 ((((((o9.keep (fun c hc => hfD1 c (by cxx_omega))).keep
      (fun c hc => hfD2 c (by cxx_omega) (by cxx_omega))).keep (fun c hc => hfD3 c (by cxx_omega) (by cxx_omega))).keep
      (fun c hc => hfD4 c (by cxx_omega) (by cxx_omega))).keep (fun c hc => hfD5 c (by cxx_omega) (by cxx_omega))).keep
      (fun c hc => hfD6 c (by cxx_omega) (by cxx_omega))) (by cxx_omega) E)
  obtain ⟨hwD7, hnD7, hfD7⟩ := h.2
  generalize d7.deallocate (m1.next + 3) = D7 at hwD7 hnD7 hfD7 ⊢
  -- What survives: blocks other than the temporaries, outside the bands from `A.next` to `M9.next`.
  have kD : ∀ c, c ≠ m1.next → c ≠ m1.next + 1 → c ≠ m1.next + 2 → c ≠ m1.next + 3 → c ≠ M4.next →
      c ≠ M4.next + 1 → c ≠ M4.next + 2 → (c < A.next ∨ M9.next ≤ c) → D7.val c = M11.val c :=
    fun c h1 h2 h3 h4 h5 h6 h7 h8 => by
      rw [hfD7 c h4 (by cxx_omega), hfD6 c h3 (by cxx_omega), hfD5 c h7 (by cxx_omega), hfD4 c h6 (by cxx_omega),
        hfD3 c h5 (by cxx_omega), hfD2 c h2 (by cxx_omega), hfD1 c h1]
  have oT : ObjIn D7 m.next z6 0 M9.next M10.next := oT11.keep (fun c hc => kD c (by cxx_omega) (by cxx_omega) (by cxx_omega)
    (by cxx_omega) (by cxx_omega) (by cxx_omega) (by cxx_omega) (by cxx_omega))
  -- `ret`'s block and storage, `one` stay from `m1`.
  have hlo : ∀ c, c < m1.next → c ≠ m.next → (m.next < c → c < mc.next → ¬StoreIn mc m.next c) →
      D7.val c = m1.val c := fun c hc h1 h2 => by
    rw [kD c (by cxx_omega) (by cxx_omega) (by cxx_omega) (by cxx_omega) (by cxx_omega) (by cxx_omega) (by cxx_omega) (Or.inl (by cxx_omega)),
      hf11' c h1 (by cxx_omega) h2, hl10 c hc]
  have hRv : D7.val rb = m1.val rb := hlo rb (by cxx_omega) (by cxx_omega) (fun h => by cxx_omega)
  have hR7 : bigIntAt D7 rb rp ts 0 := bigIntAt_congr hR1 hRv (fun d hd c e => by
    have := hRst1 d hd c e
    exact hlo c this.2.2.2.2 (by cxx_omega) (fun _ _ => this.2.2.1))
  have hOv : D7.val O = m1.val O := hlo O (by cxx_omega) (by cxx_omega) (fun _ _ h => (hTst O h).2.1 rfl)
  have hO7 : bigIntAt D7 O [] os so := keep_obj hO1 (fun c hc => by
    rcases hc with hc | hc
    · rw [hc]; exact hOv
    · have := hOst c ((StoreIn_congr hOv1 c).1 hc)
      exact hlo c (by cxx_omega) (by cxx_omega) (fun _ _ h => hapc c h ((StoreIn_congr hOv1 c).1 hc)))
  have hfr7 : ∀ b, b < m.next → b ≠ rb → D7.val b = m.val b := fun b hb hne => by
    rw [hlo b (by cxx_omega) (by cxx_omega) (fun h => by cxx_omega), hfr1 b hb hne]
  refine wp_consequence (fun r M12 h12 => ?_) (fun _ _ h => h.elim)
    (CompareProofs.operator_lt_correct m.next [] rb rp z6 ts 0 0 D7 hwD7 oT.1 hR7 hw6 hwT)
  obtain ⟨hiff, hwf12, hn12, hf12⟩ := h12
  have oT12 : ObjIn M12 m.next z6 0 M9.next M10.next := oT.keep (fun c hc => hf12 c (by cxx_omega))
  have hRv12 : M12.val rb = m1.val rb := by rw [hf12 rb (by cxx_omega), hRv]
  have hO12 : bigIntAt M12 O [] os so := bigIntAt_frame hO7 hwD7 hf12
  have hR12 : bigIntAt M12 rb rp ts 0 := bigIntAt_frame hR7 hwD7 hf12
  have hOv12 : M12.val O = mc.val O := by rw [hf12 O (by cxx_omega), hOv, hOv1]
  have hF : RtFrame m O rb rp M12 := ⟨hwf12, by cxx_omega,
    fun b hb hne => by rw [hf12 b (by cxx_omega), hfr7 b hb hne],
    fun c hc => by have := oT12.2 _ hc.choose_spec.1 c hc.choose_spec.2; cxx_omega,
    fun c hc => hsOc c ((StoreIn_congr hOv12 c).1 hc),
    fun c hT hO => by
      have h1 := oT12.2 _ hT.choose_spec.1 c hT.choose_spec.2
      have := (hOst c ((StoreIn_congr hOv12 c).1 hO)).2.2; cxx_omega,
    fun d hd c e => by
      have := hRst1 d ((vectorData_iff hRv12 _ d).1 hd) c e
      refine ⟨this.1, this.2.1, fun hT => ?_, fun hO => this.2.2.2.1 ((StoreIn_congr hOv12 c).1 hO)⟩
      have := oT12.2 _ hT.choose_spec.1 c hT.choose_spec.2; cxx_omega⟩
  have hge := root_step_ge (value xs) s (value ts) K hs htp
  refine ⟨fun hr => ?_, fun hr => ?_⟩
  · -- `tmp >= result`: `result` holds the root.
    have hnlt : ¬ value z6 < value ts := fun h => by
      have := hiff.2 (by rw [toInt_zero, toInt_zero]; exact_mod_cast h); simp [hr] at this
    have hts : value ts = s := by
      refine Nat.le_antisymm (Nat.le_of_not_lt fun hlt => hnlt ?_) hsT
      rw [hvz6]; exact root_step_lt (value xs) s (value ts) K hs1 hlt
    exact hQ M12 ⟨z6, ts, oT12.1, hR12, hwT, hts, hO12, hF⟩
  · -- `tmp < result`: another step.
    have hlt : value z6 < value ts := by
      have := hiff.1 (by simpa using hr); rw [toInt_zero, toInt_zero] at this; exact_mod_cast this
    refine ⟨⟨z6, ts, 0, oT12.1, hw6, by rw [hvz6]; exact hge, by cxx_omega, hR12, hO12, hF⟩, ?_⟩
    rw [otherVal_eq oT12.1, otherVal_eq hT]; exact hlt

/-! ### `math::root` -/

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
/-- **`math::root(n, k)`** for canonical `n ≥ 0` and `k ≥ 1` (fewer than `2^51` limbs each, `n^(2(k-1))` of fewer than
`2^52` limbs; `ret` in another block than `n` and `k`, outside their storages):
`⌊n^(1/k)⌋`, built in `ret` with fresh storage. -/
theorem root_correct (nb : Nat) (np : List Nat) (kb : Nat) (kp : List Nat)
    (rb : Nat) (rp : List Nat) (xs ks : List (BitVec W)) (sx sk : BitVec 8) (m : Mem) (hwf : m.wf)
    (hx : bigIntAt m nb np xs sx) (hk : bigIntAt m kb kp ks sk) (hwx : WellFormed xs sx) (hwk : WellFormed ks sk)
    (hnn : 0 ≤ toInt xs sx) (hk1 : 1 ≤ toInt ks sk) (hxl : xs.length < 2 ^ 51) (hkl : ks.length < 2 ^ 51)
    (hfit : value xs ^ (2 * ((toInt ks sk).toNat - 1)) < 2 ^ (W * 2 ^ 52)) (hrn : rb ≠ nb) (hrk : rb ≠ kb)
    (hsn : ∀ c, StoreIn' m nb np c → c ≠ rb) (hsk : ∀ c, StoreIn' m kb kp c → c ≠ rb)
    (v0 v1 : Val) (hret : m.read (.loc rb rp) = some (.struct [v0, v1])) :
    wpOk (Cpp.yabil.math.root (.loc nb np) (.loc kb kp) (.loc rb rp)) (fun _ m' => ∃ v, CtorPost m rb rp v m' ∧
      0 ≤ v ∧ v ^ (toInt ks sk).toNat ≤ toInt xs sx ∧ toInt xs sx < (v + 1) ^ (toInt ks sk).toNat) m := by
  have hsx : sx = 0 := sign_zero_of_nonneg xs sx hwx hnn
  have hsk0 : sk = 0 := sign_zero_of_nonneg ks sk hwk (by cxx_omega)
  subst hsx hsk0
  obtain ⟨K, hK⟩ : ∃ K, value ks = K + 1 := ⟨value ks - 1, by rw [toInt_zero] at hk1; cxx_omega⟩
  have hKn : (toInt ks 0).toNat = K + 1 := by rw [toInt_zero, Int.toNat_natCast, hK]
  rw [hKn] at hfit ⊢
  simp only [Nat.add_sub_cancel] at hfit
  have hrb : rb < m.next := Mem.blk_lt_of_read hwf hret
  have hnb : nb < m.next := Mem.blk_lt_of_read hwf hx.2
  cxx_vcgen [Cpp.yabil.math.root]
  refine is_zero_correct nb np xs m hx.1 _ _ ⟨fun hz => ?_, fun hz => ?_⟩
  · -- `n == 0`: `BigInt()`.
    have hx0 : xs = [] := by simpa using hz
    subst hx0
    obtain ⟨z0, z1, hz0⟩ := bigint_zero_eq
    obtain ⟨m1, hw1⟩ := Mem.write_exists m rb rp CppClass.yabil.bigint.BigInt.zero _ hret
    refine ⟨m1, hw1, ?_⟩
    have hr1 : m1.read (.loc rb rp) = some (.struct [z0, z1]) := by rw [Mem.read_write_same _ _ _ _ _ hw1, hz0]
    have hf1 : ∀ b, b ≠ rb → m1.val b = m.val b := fun b hb => Mem.val_write_other _ _ _ _ _ _ hw1 (Ne.symm hb)
    refine wp_consequence (fun _ m2 h2 => ?_) (fun _ _ h => h.elim)
      (ctor_default_correct rb rp m1 (Mem.wf_write hwf hw1) z0 z1 hr1)
    obtain ⟨hz2, he2, hwf2, hn2, hf2⟩ := h2
    refine ⟨0, ⟨[], 0, hz2, ⟨by simp [Normalized], fun _ => rfl, Or.inl rfl⟩, by simp [toInt, value], hwf2,
      by rw [hn2, Mem.write_next _ _ _ _ hw1]; exact Nat.le_refl _, fun b _ hne => by rw [hf2 b hne, hf1 b hne],
      fun d hd b hb => by
        rw [vectorData_null_block he2 hd] at hb; simp at hb⟩, Int.le_refl _, ?_, ?_⟩
    · simp [toInt, value, Int.zero_pow (show K + 1 ≠ 0 by cxx_omega)]
    · simp [toInt, value, Int.one_pow]
  have hx0 : xs ≠ [] := by simpa using hz
  have hN0 : 0 < value xs := Nat.pos_of_ne_zero fun e => hx0 ((eq_nil_iff_val_eq_zero xs hwx.1).mpr e)
  refine is_negative_correct nb np xs 0 m hx hwx _ _ ⟨fun h => absurd h (by simp [toInt]), fun _ => ?_⟩
  -- `tmp(n)` at `T = m.next`, `result` is `ret`, `one(1)` at `O = M2.next`
  refine wp_consequence (fun _ M1 h1 => ?_) (fun _ _ h => h.elim) (new_copy_correct m hwf nb np xs 0 hx)
  obtain ⟨hT1, hwf1, hn1, hf1, hs1⟩ := h1
  refine wp_consequence (fun _ M2 h2 => ?_) (fun _ _ h => h.elim)
    (ctor_default_correct rb rp M1 hwf1 v0 v1 (by rw [Mem.read_of_val_eq (hf1 rb hrb)]; exact hret))
  obtain ⟨hR2, he2, hwf2, hn2, hf2⟩ := h2
  refine wp_consequence (fun _ M3 h3 => ?_) (fun _ _ h => h.elim) (new_int_correct M2 hwf2 1#32)
  obtain ⟨os, so, ⟨hO3, hwf3, hn3, hf3, hs3⟩, hwo, hvo⟩ := h3
  have hvo1 : toInt os so = 1 := by rw [hvo]; decide
  have hTv3 : M3.val m.next = M1.val m.next := by rw [hf3 _ (by cxx_omega), hf2 _ (by cxx_omega)]
  have hRv3 : M3.val rb = M2.val rb := hf3 _ (by cxx_omega)
  obtain ⟨s, hsr, hsr1⟩ := exists_root (K + 1) (by cxx_omega) (value xs)
  have hsp : 0 < s := Nat.pos_of_ne_zero fun e => by subst e; simp at hsr1; cxx_omega
  have hsle : s ≤ value xs := Nat.le_trans (Nat.le_self_pow (by cxx_omega) s) hsr
  refine root_loop_correct nb np kb kp rb rp xs ks os so K m hwf hx hk hwx hwk hK hxl hkl hfit
    hrn hrk hsn hsk hrb M2.next s hwo hvo1 hsr hsr1 hsp (by cxx_omega) M3
    ⟨xs, [], 0, keep_obj hT1 (fun c hc => by
        rcases hc with hc | hc
        · rw [hc]; exact hTv3
        · have := hs1 c hc
          rw [hf3 _ (by have := vectorData_blk_lt hT1.1 hc.choose_spec.1 hwf1 c hc.choose_spec.2; cxx_omega),
            hf2 _ (by cxx_omega)]), hwx, hsle, Nat.le_refl _,
      bigIntAt_congr hR2 hRv3 (fun d hd b hb => by rw [vectorData_null_block he2 hd] at hb; simp at hb), hO3,
      hwf3, by cxx_omega, fun b hb hne => by rw [hf3 b (by cxx_omega), hf2 b hne, hf1 b hb], fun c hc => ?_,
      fun c hc => by have := hs3 c hc; cxx_omega, fun c hT hO => ?_, fun d hd c e => ?_⟩ _ _ (fun mc hd => ?_)
  · have hc1 := (StoreIn_congr hTv3 c).1 hc
    have := hs1 c hc1
    have := vectorData_blk_lt hT1.1 hc1.choose_spec.1 hwf1 c hc1.choose_spec.2
    cxx_omega
  · have hc1 := (StoreIn_congr hTv3 c).1 hT
    have := vectorData_blk_lt hT1.1 hc1.choose_spec.1 hwf1 c hc1.choose_spec.2
    have := hs3 c hO; cxx_omega
  · rw [vectorData_null_block (by rw [Mem.read_of_val_eq hRv3]; exact he2) hd] at e; simp at e
  -- after the loop: `~BigInt()` of `one` and `tmp`
  obtain ⟨ts, rl, hTc, hRc, hwR, hvR, hOc, hwfc, hOn, hfrc, hsTc, hsOc, hapc, hsRc⟩ := hd
  refine wp_consequence (fun _ d1 h => ⟨h.1, ?_⟩) (fun _ _ h => h)
    (dtor_obj hwfc hOc (fun h => (hsOc _ h).2 rfl) _)
  obtain ⟨hwD1, hnD1, hfD1⟩ := h.2
  generalize d1.deallocate M2.next = D1 at hwD1 hnD1 hfD1 ⊢
  have hTvD1 : D1.val m.next = mc.val m.next := hfD1 _ (by cxx_omega) (fun h => by have := (hsOc _ h).1; cxx_omega)
  have hTD1 : bigIntAt D1 m.next [] ts 0 := keep_obj hTc (fun c hc => by
    rcases hc with hc | hc
    · rw [hc]; exact hTvD1
    · exact hfD1 c (hsTc c hc).2 (hapc c hc))
  refine wp_consequence (fun _ d2 h => ⟨h.1, ?_⟩) (fun _ _ h => h)
    (dtor_obj hwD1 hTD1 (fun h => by have := (hsTc _ ((StoreIn_congr hTvD1 _).1 h)).1; cxx_omega) _)
  obtain ⟨hwD2, hnD2, hfD2⟩ := h.2
  generalize d2.deallocate m.next = D2 at hwD2 hnD2 hfD2 ⊢
  have kD : ∀ c, c ≠ M2.next → c ≠ m.next → ¬StoreIn mc M2.next c → ¬StoreIn mc m.next c → D2.val c = mc.val c :=
    fun c h1 h2 h3 h4 => by rw [hfD2 c h2 (fun h => h4 ((StoreIn_congr hTvD1 c).1 h)), hfD1 c h1 h3]
  have hrv : D2.val rb = mc.val rb := kD rb (by cxx_omega) (by cxx_omega) (fun h => by have := (hsOc _ h).1; cxx_omega)
    (fun h => by have := (hsTc _ h).1; cxx_omega)
  refine ⟨(s : Int), ⟨rl, 0, bigIntAt_congr hRc hrv (fun d hd c e => by
      have := hsRc d hd c e; exact kD c this.2.1 (by cxx_omega) this.2.2.2 this.2.2.1), hwR,
    by rw [toInt_zero, hvR], hwD2, by cxx_omega, fun b hb hne => ?_, fun d hd c e => ?_⟩,
    Int.natCast_nonneg _, ?_, ?_⟩
  · rw [kD b (by cxx_omega) (by cxx_omega) (fun h => by have := (hsOc _ h).1; cxx_omega)
      (fun h => by have := (hsTc _ h).1; cxx_omega), hfrc b hb hne]
  · have := hsRc d ((vectorData_iff hrv _ d).1 hd) c e; cxx_omega
  · rw [toInt_zero]; exact_mod_cast hsr
  · rw [toInt_zero]; exact_mod_cast hsr1

/-- **`math::root(n, k)` for `n < 0`** throws `std::invalid_argument` before touching memory. -/
theorem root_throws_neg (nb : Nat) (np : List Nat) (kb : Nat) (kp : List Nat) (rb : Nat) (rp : List Nat)
    (xs : List (BitVec W)) (sx : BitVec 8) (m : Mem) (hx : bigIntAt m nb np xs sx)
    (hwx : WellFormed xs sx) (hneg : toInt xs sx < 0) :
    wp (Cpp.yabil.math.root (.loc nb np) (.loc kb kp) (.loc rb rp))
      (fun _ _ => False) (fun e _ => e.type = "std::invalid_argument") m := by
  have hx0 : xs ≠ [] := fun e => by subst e; simp [toInt, value] at hneg
  cxx_vcgen [Cpp.yabil.math.root]
  refine is_zero_correct nb np xs m hx.1 _ _ ⟨fun hz => absurd (by simpa using hz) hx0, fun _ => ?_⟩
  refine is_negative_correct nb np xs sx m hx hwx _ _ ⟨fun _ => ?_, fun h => absurd hneg (by simpa using h)⟩
  exact ctor_literal_new m _ _

/-- After a throw in the loop of `root`: `tmp`, `result` and `one` still there, as in the loop. -/
def RtThrown (m : Mem) (O rb : Nat) (rp : List Nat) (os : List (BitVec W)) (so : BitVec 8) (mc : Mem) : Prop :=
  ∃ (ts rl : List (BitVec W)) (rs : BitVec 8), bigIntAt mc m.next [] ts 0 ∧ bigIntAt mc rb rp rl rs ∧
    bigIntAt mc O [] os so ∧ RtFrame m O rb rp mc

set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
/-- **The loop of `root` for `k ≤ 0`**: in its first step `pow(result, k - one)` throws; `__t15`, `__t8`, `__t9` are
destroyed. -/
theorem root_loop_throws (nb : Nat) (np : List Nat) (kb : Nat)
    (kp : List Nat) (rb : Nat) (rp : List Nat) (xs ks os : List (BitVec W)) (sk so : BitVec 8) (m : Mem)
    (hwf : m.wf)
    (hx : bigIntAt m nb np xs 0) (hk : bigIntAt m kb kp ks sk) (hwk : WellFormed ks sk)
    (hk0 : toInt ks sk ≤ 0) (hxl : xs.length < 2 ^ 51) (hkl : ks.length < 2 ^ 51) (hrn : rb ≠ nb) (hrk : rb ≠ kb)
    (hsn : ∀ c, StoreIn' m nb np c → c ≠ rb) (hsk : ∀ c, StoreIn' m kb kp c → c ≠ rb) (hrb : rb < m.next)
    (O : Nat) (hwo : WellFormed os so)
    (hvo : toInt os so = 1) (hO : m.next < O) (mc0 : Mem) (h0 : RtInv m O rb rp os so (value xs) 1 mc0)
    (Q : PUnit → Mem → Prop) (E : Exn → Mem → Prop)
    (hE : ∀ e mc, e.type = "std::invalid_argument" → RtThrown m O rb rp os so mc → E e mc) :
    wp (forIn forever PUnit.unit fun _ _ => do
      let _ ← Cpp.yabil.bigint.BigInt.«operator=(const BigInt &)» (Ptr.loc rb rp) (Ptr.loc m.next [])
      let t6 ← alloc CppClass.yabil.bigint.BigInt.indeterminate
      let t7 ← alloc CppClass.yabil.bigint.BigInt.indeterminate
      let t8 ← alloc CppClass.yabil.bigint.BigInt.indeterminate
      let t9 ← alloc CppClass.yabil.bigint.BigInt.indeterminate
      onThrow (Cpp.yabil.bigint.BigInt.«operator-(const BigInt &) const» (Ptr.loc kb kp) (Ptr.loc O []) t9) do
        free t9
        free t8
        free t7
        free t6
      onThrow (Cpp.yabil.bigint.BigInt.«operator*» t9 (Ptr.loc rb rp) t8) do
        Cpp.yabil.bigint.BigInt.dtor t9
        free t9
        free t8
        free t7
        free t6
      let t11 ← alloc CppClass.yabil.bigint.BigInt.indeterminate
      let t13 ← alloc CppClass.yabil.bigint.BigInt.indeterminate
      let t15 ← alloc CppClass.yabil.bigint.BigInt.indeterminate
      onThrow (Cpp.yabil.bigint.BigInt.«operator-(const BigInt &) const» (Ptr.loc kb kp) (Ptr.loc O []) t15) do
        free t15
        free t13
        free t11
        Cpp.yabil.bigint.BigInt.dtor t8
        free t8
        Cpp.yabil.bigint.BigInt.dtor t9
        free t9
        free t7
        free t6
      onThrow ((cxx_fn% yabil.math.pow : Ptr → Ptr → Ptr → CxxM Unit) (Ptr.loc rb rp) t15 t13) do
        Cpp.yabil.bigint.BigInt.dtor t15
        free t15
        free t13
        free t11
        Cpp.yabil.bigint.BigInt.dtor t8
        free t8
        Cpp.yabil.bigint.BigInt.dtor t9
        free t9
        free t7
        free t6
      onThrow (Cpp.yabil.bigint.BigInt.«operator/» (Ptr.loc nb np) t13 t11) do
        Cpp.yabil.bigint.BigInt.dtor t13
        free t13
        Cpp.yabil.bigint.BigInt.dtor t15
        free t15
        free t11
        Cpp.yabil.bigint.BigInt.dtor t8
        free t8
        Cpp.yabil.bigint.BigInt.dtor t9
        free t9
        free t7
        free t6
      onThrow (Cpp.yabil.bigint.BigInt.«operator+» t8 t11 t7) do
        Cpp.yabil.bigint.BigInt.dtor t11
        free t11
        Cpp.yabil.bigint.BigInt.dtor t13
        free t13
        Cpp.yabil.bigint.BigInt.dtor t15
        free t15
        Cpp.yabil.bigint.BigInt.dtor t8
        free t8
        Cpp.yabil.bigint.BigInt.dtor t9
        free t9
        free t7
        free t6
      onThrow (Cpp.yabil.bigint.BigInt.«operator/» t7 (Ptr.loc kb kp) t6) do
        Cpp.yabil.bigint.BigInt.dtor t7
        free t7
        Cpp.yabil.bigint.BigInt.dtor t11
        free t11
        Cpp.yabil.bigint.BigInt.dtor t13
        free t13
        Cpp.yabil.bigint.BigInt.dtor t15
        free t15
        Cpp.yabil.bigint.BigInt.dtor t8
        free t8
        Cpp.yabil.bigint.BigInt.dtor t9
        free t9
        free t6
      let _ ← Cpp.yabil.bigint.BigInt.«operator=(BigInt &&)» (Ptr.loc m.next []) t6
      Cpp.yabil.bigint.BigInt.dtor t6
      free t6
      Cpp.yabil.bigint.BigInt.dtor t7
      free t7
      Cpp.yabil.bigint.BigInt.dtor t11
      free t11
      Cpp.yabil.bigint.BigInt.dtor t13
      free t13
      Cpp.yabil.bigint.BigInt.dtor t15
      free t15
      Cpp.yabil.bigint.BigInt.dtor t8
      free t8
      Cpp.yabil.bigint.BigInt.dtor t9
      free t9
      let t20 ← Cpp.yabil.bigint.BigInt.«operator<» (Ptr.loc m.next []) (Ptr.loc rb rp)
      if t20 = false then pure (ForInStep.done PUnit.unit) else pure (ForInStep.yield PUnit.unit)) Q E mc0 := by
  apply wp_forever _ _ (fun _ mc => mc = mc0) (fun _ _ => 0) _ _ _ rfl
  rintro _ mc rfl
  obtain ⟨ts, rl, rs, hT, hwT, hsT, hTN, hRc, hOc, hwfc, hOn, hfrc, hsTc, hsOc, hapc, hsRc⟩ := h0
  cxx_vcgen
  simp only [Mem.allocate_next]
  have hTn : m.next < mc.next := by cxx_omega
  have hnb : nb < m.next := Mem.blk_lt_of_read hwf hx.2
  have hkb : kb < m.next := Mem.blk_lt_of_read hwf hk.2
  -- `n` and `k` below `m.next`, outside `ret`.
  have hlowNK : ∀ M' : Mem, (∀ b, b < m.next → b ≠ rb → M'.val b = m.val b) →
      bigIntAt M' nb np xs 0 ∧ bigIntAt M' kb kp ks sk := fun M' h =>
    ⟨bigIntAt_congr hx (h nb hnb (Ne.symm hrn)) (fun d hd c e =>
        h c (vectorData_blk_lt hx.1 hd hwf c e) (hsn c ⟨d, hd, e⟩)),
      bigIntAt_congr hk (h kb hkb (Ne.symm hrk)) (fun d hd c e =>
        h c (vectorData_blk_lt hk.1 hd hwf c e) (hsk c ⟨d, hd, e⟩))⟩
  have hxc := (hlowNK mc hfrc).1
  have hkc := (hlowNK mc hfrc).2
  have hTl : ts.length ≤ xs.length := length_le_of_value_le ts xs hwT.1 hTN
  have hts0 : ts ≠ [] := fun e => by rw [e] at hsT; simp [value] at hsT
  have htp : 0 < value ts := by cxx_omega
  have hTst : ∀ c, StoreIn mc m.next c → m.next < c ∧ c ≠ O ∧ c < mc.next := fun c hc =>
    ⟨(hsTc c hc).1, (hsTc c hc).2, by obtain ⟨d, hd, e⟩ := hc; exact vectorData_blk_lt hT.1 hd hwfc c e⟩
  have hOst : ∀ c, StoreIn mc O c → m.next < c ∧ c ≠ O ∧ c < mc.next := fun c hc =>
    ⟨(hsOc c hc).1, (hsOc c hc).2, by obtain ⟨d, hd, e⟩ := hc; exact vectorData_blk_lt hOc.1 hd hwfc c e⟩
  -- `result = tmp`
  refine wp_consequence (fun _ m1 h1 => ?_) (fun _ _ h => h.elim)
    (copy_assign_correct rb rp m.next [] rl ts rs 0 mc hwfc hRc hT (by cxx_omega) (by cxx_omega)
      (fun d hd e => by have := (hTst rb ⟨d, hd, e⟩).1; cxx_omega)
      (fun d₀ hd₀ b hb => ⟨by have := (hsRc d₀ hd₀ b hb).1; cxx_omega,
        fun d hd e => (hsRc d₀ hd₀ b hb).2.2.1 ⟨d, hd, e⟩⟩))
  obtain ⟨-, hR1, hT1, hwf1, hn1, hf1, hold1, -⟩ := h1
  have hRold : ∀ c, (∀ d₀, vectorData mc (.loc rb (rp ++ [0])) d₀ → d₀.block ≠ some c) ↔
      ¬∃ d₀, vectorData mc (.loc rb (rp ++ [0])) d₀ ∧ d₀.block = some c :=
    fun c => ⟨fun h ⟨d, hd, e⟩ => h d hd e, fun h d hd e => h ⟨d, hd, e⟩⟩
  -- Below `mc.next`, only `ret`'s block and its old storage changed; `ret`'s storage is new or the old one.
  have hfr1 : ∀ b, b < m.next → b ≠ rb → m1.val b = m.val b := fun b hb hne => by
    rw [hf1 b (by cxx_omega) hne (fun d hd e => by have := (hsRc d hd b e).1; cxx_omega), hfrc b hb hne]
  have hTv1 : m1.val m.next = mc.val m.next :=
    hf1 _ (by cxx_omega) (by cxx_omega) (fun d hd e => by have := (hsRc d hd _ e).1; cxx_omega)
  have hOv1 : m1.val O = mc.val O := hf1 _ (by cxx_omega) (by cxx_omega) (fun d hd e => (hsRc d hd _ e).2.1 rfl)
  have hO1 : bigIntAt m1 O [] os so := keep_obj hOc (fun c hc => by
    rcases hc with hc | hc
    · rw [hc]; exact hOv1
    · have := hOst c hc
      exact hf1 c this.2.2 (by cxx_omega) (fun d hd e => (hsRc d hd c e).2.2.2 hc))
  have hRst1 : ∀ d, vectorData m1 (.loc rb (rp ++ [0])) d → ∀ c, d.block = some c →
      m.next < c ∧ c ≠ O ∧ ¬StoreIn mc m.next c ∧ ¬StoreIn mc O c ∧ c < m1.next := by
    intro d hd c e
    have hcl := vectorData_blk_lt hR1.1 hd hwf1 c e
    by_cases hc : c < mc.next
    · have := hsRc d (hold1 d c hd e hc) c e
      exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2, hcl⟩
    · exact ⟨by cxx_omega, by cxx_omega, fun h => by have := (hTst c h).2.2; cxx_omega,
        fun h => by have := (hOst c h).2.2; cxx_omega, hcl⟩
  have hlo1 : ∀ c, c < m1.next → ∀ M : Mem, (∀ b, b < m1.next → M.val b = m1.val b) → M.val c = m1.val c :=
    fun c hc M h => h c hc
  rw [show (((m1.allocate CppClass.yabil.bigint.BigInt.indeterminate).allocate
    CppClass.yabil.bigint.BigInt.indeterminate).allocate CppClass.yabil.bigint.BigInt.indeterminate).allocate
    CppClass.yabil.bigint.BigInt.indeterminate = alloc4b m1 from rfl]
  simp only [show m1.next + 1 + 1 + 1 = m1.next + 3 from rfl, show m1.next + 1 + 1 = m1.next + 2 from rfl]
  obtain ⟨hwfA, hnA, hfA, ⟨a60, a61, hr6⟩, ⟨a70, a71, hr7⟩, ⟨a80, a81, hr8⟩, ⟨a90, a91, hr9⟩⟩ :=
    alloc4b_facts m1 hwf1
  generalize alloc4b m1 = A at hwfA hnA hfA hr6 hr7 hr8 hr9 ⊢
  have hlA : ∀ b, b < m1.next → A.val b = m1.val b := hfA
  have hfrA : ∀ b, b < m.next → b ≠ rb → A.val b = m.val b := fun b hb hne => by
    rw [hlA b (by cxx_omega), hfr1 b hb hne]
  -- `k - one` into `__t9`
  have hOA := bigIntAt_frame hO1 hwf1 hlA
  have hRA := bigIntAt_frame hR1 hwf1 hlA
  have hkA := (hlowNK A hfrA).2
  have hol : os.length ≤ 1 := length_le_of_value_lt_pow os hwo.1 1 (by
    have := natAbs_toInt os so; rw [hvo] at this
    rw [← this]; exact Nat.lt_of_lt_of_le (by decide) (Limbs.two_le_pow (w := W * 1) (by decide)))
  have hsO : ∀ d, vectorData A (.loc O ([] ++ [0])) d → ∀ c, d.block = some c → c < m1.next := fun d hd c e =>
    vectorData_blk_lt hO1.1 ((vectorData_iff (hlA O (by cxx_omega)) _ d).1 hd) hwf1 c e
  have hsK : ∀ d, vectorData A (.loc kb (kp ++ [0])) d → ∀ c, d.block = some c → c < m1.next := fun d hd c e =>
    have := vectorData_blk_lt hk.1 ((vectorData_iff ((hfrA kb hkb (Ne.symm hrk))) _ d).1 hd) hwf c e; by cxx_omega
  have hsR : ∀ d, vectorData A (.loc rb (rp ++ [0])) d → ∀ c, d.block = some c → c < m1.next := fun d hd c e =>
    (hRst1 d ((vectorData_iff (hlA rb (by cxx_omega)) _ d).1 hd) c e).2.2.2.2
  refine wp_consequence (fun _ M3 h3 => ?_) (fun _ _ h => h.elim)
    (operator_minus_correct kb kp O [] (m1.next + 3) [] ks os sk so A hwfA hkA hOA hwk.1 hwo.1 hwk.2.2 hwo.2.2
      (by cxx_omega) (by cxx_omega) a90 a91 hr9 (by cxx_omega) (by cxx_omega) (Or.inl (by cxx_omega))
      (fun d hd e => by have := hsK d hd _ e; cxx_omega) (fun d hd e => by have := hsO d hd _ e; cxx_omega))
  obtain ⟨z9, s9, hz9, hw9, hv9, -, -, hk3, hs3⟩ := h3
  have hwf3 := hk3.wf
  have hn3 := hk3.next_le
  have hf3 := hk3.val
  have hv9' : toInt z9 s9 = toInt ks sk - 1 := by rw [hv9, hvo]
  have hz9l : z9.length ≤ ks.length + 1 := length_le_of_value_lt_pow z9 hw9.1 _ (by
    have h1 := natAbs_toInt z9 s9
    have h2 := natAbs_toInt ks sk
    have h3 := Limbs.value_lt ks
    have hW1 : 1 ≤ W := by simp [W, CppType.yabil.bigint.bigint_base_t.width]
    have h4 : 2 ^ (W * ks.length) * 2 ≤ 2 ^ (W * (ks.length + 1)) := by
      rw [Nat.mul_add, Nat.pow_add, Nat.mul_one]
      exact Nat.mul_le_mul_left _ (Nat.le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hW1))
    have h5 : value z9 = value ks + 1 := by rw [hv9'] at h1; cxx_omega
    have := Nat.two_pow_pos (W * ks.length)
    cxx_omega)
  have hl3 : ∀ b, b < m1.next → M3.val b = m1.val b := fun b hb => by
    rw [hf3 b (by cxx_omega) (by cxx_omega), hlA b hb]
  -- `(k - one) * result` into `__t8`
  refine wp_consequence (fun _ M4 h4 => ?_) (fun _ _ h => h.elim)
    (operator_mul_correct (m1.next + 3) [] rb rp (m1.next + 2) [] z9 ts s9 0 M3 hwf3
      hz9 (bigIntAt_frame hR1 hwf1 hl3)
      hw9.2.2 (Or.inl rfl) (by cxx_omega) (by cxx_omega) a80 a81
      (by rw [Mem.read_of_val_eq (hf3 _ (by cxx_omega) (by cxx_omega))]; exact hr8) (by cxx_omega) (by cxx_omega)
      (fun d hd e => by have := hs3 d hd _ e; cxx_omega)
      (fun d hd e => by have := hsR d ((vectorData_iff ((hf3 rb (by cxx_omega) (by cxx_omega))) _ d).1 hd) _ e; cxx_omega))
  obtain ⟨z8, s8, hz8, hw8, hv8, -, -, hwf4, hn4, hf4, hs4⟩ := h4
  have hl4 : ∀ b, b < m1.next → M4.val b = m1.val b := fun b hb => by
    rw [hf4 b (by cxx_omega) (by cxx_omega), hl3 b hb]
  rw [show ((M4.allocate CppClass.yabil.bigint.BigInt.indeterminate).allocate
    CppClass.yabil.bigint.BigInt.indeterminate).allocate CppClass.yabil.bigint.BigInt.indeterminate = alloc3 M4
    from rfl]
  simp only [show M4.next + 1 + 1 = M4.next + 2 from rfl]
  obtain ⟨hwfB, hnB, hfB, ⟨b10, b11, hr11⟩, ⟨b30, b31, hr13⟩, ⟨b50, b51, hr15⟩⟩ := alloc3_facts M4 hwf4
  generalize alloc3 M4 = B at hwfB hnB hfB hr11 hr13 hr15 ⊢
  have hlB : ∀ b, b < m1.next → B.val b = m1.val b := fun b hb => by rw [hfB b (by cxx_omega), hl4 b hb]
  have hlowB : ∀ b, b < m.next → b ≠ rb → B.val b = m.val b := fun b hb hne => by
    rw [hlB b (by cxx_omega), hfr1 b hb hne]
  -- `k - one` into `__t15`
  refine wp_consequence (fun _ M6 h6 => ?_) (fun _ _ h => h.elim)
    (operator_minus_correct kb kp O [] (M4.next + 2) [] ks os sk so B hwfB (hlowNK B hlowB).2
      (bigIntAt_frame hO1 hwf1 hlB) hwk.1 hwo.1 hwk.2.2 hwo.2.2 (by cxx_omega) (by cxx_omega) b50 b51 hr15 (by cxx_omega)
      (by cxx_omega) (Or.inl (by cxx_omega))
      (fun d hd e => by
        have := vectorData_blk_lt hk.1 ((vectorData_iff (hlowB kb hkb (Ne.symm hrk)) _ d).1 hd) hwf _ e; cxx_omega)
      (fun d hd e => by
        have := vectorData_blk_lt hO1.1 ((vectorData_iff (hlB O (by cxx_omega)) _ d).1 hd) hwf1 _ e; cxx_omega))
  obtain ⟨z15, s15, hz15, hw15, hv15, -, -, hk6, hs6⟩ := h6
  have hwf6 := hk6.wf
  have hn6 := hk6.next_le
  have hf6 := hk6.val
  have hv15' : toInt z15 s15 < 0 := by rw [hv15, hvo]; cxx_omega
  have o15 : ObjIn M6 (M4.next + 2) z15 s15 B.next M6.next :=
    ⟨hz15, fun d hd c ec => ⟨hs6 d hd c ec, vectorData_blk_lt hz15.1 hd hwf6 c ec⟩⟩
  have o8 : ObjIn M4 (m1.next + 2) z8 s8 M3.next M4.next :=
    ⟨hz8, fun d hd c ec => ⟨hs4 d hd c ec, vectorData_blk_lt hz8.1 hd hwf4 c ec⟩⟩
  have o9 : ObjIn M3 (m1.next + 3) z9 s9 A.next M3.next :=
    ⟨hz9, fun d hd c ec => ⟨hs3 d hd c ec, vectorData_blk_lt hz9.1 hd hwf3 c ec⟩⟩
  -- `pow(result, k - one)` throws; `__t15`, `__t8`, `__t9` are destroyed.
  refine pow_throws_neg rb rp (M4.next + 2) [] (M4.next + 1) [] z15 s15 M6 hwf6 hz15 hw15 hv15' _ _
    (fun e M' he hwf' hn' hf' => ?_)
  have k6 : ∀ c, c < M4.next → M'.val c = M4.val c := fun c hc => by
    rw [hf' c (by cxx_omega), hf6 c (by cxx_omega) (by cxx_omega), hfB c hc]
  -- The blocks of `__t13`, `__t11`, `__t7` and `__t6`, which hold no object yet: their values are still there.
  have kB : ∀ c, c < M4.next + 2 → M'.val c = B.val c := fun c hc => by
    rw [hf' c (by cxx_omega), hf6 c (by cxx_omega) (by cxx_omega)]
  have kA : ∀ c, c < m1.next + 2 → M'.val c = A.val c := fun c hc => by
    rw [k6 c (by cxx_omega), hf4 c (by cxx_omega) (by cxx_omega), hf3 c (by cxx_omega) (by cxx_omega)]
  refine wp_consequence (fun _ d1 h => ⟨h.1, ?_⟩) (fun _ _ h => h)
    (dtor_band hwf' (o15.keep (fun c hc => hf' c (by cxx_omega))) (by cxx_omega) _)
  obtain ⟨hwD1, hnD1, hfD1⟩ := h.2
  generalize d1.deallocate (M4.next + 2) = D1 at hwD1 hnD1 hfD1 ⊢
  -- `free(__t13)`, `free(__t11)`.
  refine ⟨by rw [hfD1 _ (by cxx_omega) (Or.inl (by cxx_omega)), kB _ (by cxx_omega)]; exact Mem.val_isSome_of_read hr13, ?_⟩
  have hwE1 := Mem.wf_deallocate hwD1 (b := M4.next + 1) (by cxx_omega)
  have hnE1 : (D1.deallocate (M4.next + 1)).next = D1.next := by simp
  have hfE1 : ∀ c, c ≠ M4.next + 1 → (D1.deallocate (M4.next + 1)).val c = D1.val c := fun c hc => Mem.val_deallocate_ne hc
  generalize D1.deallocate (M4.next + 1) = E1 at hwE1 hnE1 hfE1 ⊢
  refine ⟨by
    rw [hfE1 _ (by cxx_omega), hfD1 _ (by cxx_omega) (Or.inl (by cxx_omega)), kB _ (by cxx_omega)]; exact Mem.val_isSome_of_read hr11, ?_⟩
  have hwE2 := Mem.wf_deallocate hwE1 (b := M4.next) (by cxx_omega)
  have hnE2 : (E1.deallocate M4.next).next = E1.next := by simp
  have hfE2 : ∀ c, c ≠ M4.next → (E1.deallocate M4.next).val c = E1.val c := fun c hc => Mem.val_deallocate_ne hc
  generalize E1.deallocate M4.next = E2 at hwE2 hnE2 hfE2 ⊢
  refine wp_consequence (fun _ d2 h => ⟨h.1, ?_⟩) (fun _ _ h => h)
    (dtor_band hwE2 ((((o8.keep (fun c hc => k6 c (by cxx_omega))).keep (fun c hc => hfD1 c (by cxx_omega) (by cxx_omega))).keep
      (fun c hc => hfE1 c (by cxx_omega))).keep (fun c hc => hfE2 c (by cxx_omega))) (by cxx_omega) _)
  obtain ⟨hwD2, hnD2, hfD2⟩ := h.2
  generalize d2.deallocate (m1.next + 2) = D2 at hwD2 hnD2 hfD2 ⊢
  refine wp_consequence (fun _ d3 h => ⟨h.1, ?_⟩) (fun _ _ h => h)
    (dtor_band hwD2 ((((((o9.keep (fun c hc => hf4 c (by cxx_omega) (by cxx_omega))).keep (fun c hc => k6 c (by cxx_omega))).keep
      (fun c hc => hfD1 c (by cxx_omega) (by cxx_omega))).keep (fun c hc => hfE1 c (by cxx_omega))).keep
      (fun c hc => hfE2 c (by cxx_omega))).keep (fun c hc => hfD2 c (by cxx_omega) (by cxx_omega))) (by cxx_omega) _)
  obtain ⟨hwD3, hnD3, hfD3⟩ := h.2
  generalize d3.deallocate (m1.next + 3) = D3 at hwD3 hnD3 hfD3 ⊢
  -- `free(__t7)`, `free(__t6)`.
  have kD3 : ∀ c, c < m1.next + 2 → D3.val c = M'.val c := fun c hc => by
    rw [hfD3 c (by cxx_omega) (Or.inl (by cxx_omega)), hfD2 c (by cxx_omega) (Or.inl (by cxx_omega)), hfE2 c (by cxx_omega),
      hfE1 c (by cxx_omega), hfD1 c (by cxx_omega) (Or.inl (by cxx_omega))]
  refine ⟨by rw [kD3 _ (by cxx_omega), kA _ (by cxx_omega)]; exact Mem.val_isSome_of_read hr7, ?_⟩
  have hwF1 := Mem.wf_deallocate hwD3 (b := m1.next + 1) (by cxx_omega)
  have hnF1 : (D3.deallocate (m1.next + 1)).next = D3.next := by simp
  have hfF1 : ∀ c, c ≠ m1.next + 1 → (D3.deallocate (m1.next + 1)).val c = D3.val c := fun c hc => Mem.val_deallocate_ne hc
  generalize D3.deallocate (m1.next + 1) = F1 at hwF1 hnF1 hfF1 ⊢
  refine ⟨by rw [hfF1 _ (by cxx_omega), kD3 _ (by cxx_omega), kA _ (by cxx_omega)]; exact Mem.val_isSome_of_read hr6, ?_⟩
  have hwF2 := Mem.wf_deallocate hwF1 (b := m1.next) (by cxx_omega)
  have hnF2 : (F1.deallocate m1.next).next = F1.next := by simp
  have hfF2 : ∀ c, c ≠ m1.next → (F1.deallocate m1.next).val c = F1.val c := fun c hc => Mem.val_deallocate_ne hc
  generalize F1.deallocate m1.next = F2 at hwF2 hnF2 hfF2 ⊢
  -- `tmp`, `result` and `one` as in `m1`.
  have hlow : ∀ c, c < m1.next → F2.val c = m1.val c := fun c hc => by
    rw [hfF2 c (by cxx_omega), hfF1 c (by cxx_omega), kD3 c (by cxx_omega), k6 c (by cxx_omega), hl4 c hc]
  have hTv : F2.val m.next = mc.val m.next := by rw [hlow _ (by cxx_omega), hTv1]
  have hOv : F2.val O = mc.val O := by rw [hlow _ (by cxx_omega), hOv1]
  refine hE e F2 he ⟨ts, ts, 0, bigIntAt_frame hT1 hwf1 hlow, bigIntAt_frame hR1 hwf1 hlow,
    bigIntAt_frame hO1 hwf1 hlow, hwF2, by cxx_omega, fun b hb hne => by rw [hlow b (by cxx_omega), hfr1 b hb hne],
    fun c hc => hsTc c ((StoreIn_congr hTv c).1 hc), fun c hc => hsOc c ((StoreIn_congr hOv c).1 hc),
    fun c hT hO => hapc c ((StoreIn_congr hTv c).1 hT) ((StoreIn_congr hOv c).1 hO), fun d hd c ec => ?_⟩
  have := hRst1 d ((vectorData_iff (hlow rb (by cxx_omega)) _ d).1 hd) c ec
  exact ⟨this.1, this.2.1, fun h => this.2.2.1 ((StoreIn_congr hTv c).1 h),
    fun h => this.2.2.2.1 ((StoreIn_congr hOv c).1 h)⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
/-- **`math::root(n, k)` for `n > 0` and `k ≤ 0`** throws `std::invalid_argument` (`pow(result, k - 1)` in the first
step of the loop); `tmp`, `result` and `one` are destroyed: below `m.next` only `ret`'s block and its storage change. -/
theorem root_throws_knonpos (nb : Nat) (np : List Nat) (kb : Nat)
    (kp : List Nat) (rb : Nat) (rp : List Nat) (xs ks : List (BitVec W)) (sx sk : BitVec 8) (m : Mem) (hwf : m.wf)
    (hx : bigIntAt m nb np xs sx) (hk : bigIntAt m kb kp ks sk) (hwx : WellFormed xs sx) (hwk : WellFormed ks sk)
    (hpos : 0 < toInt xs sx) (hk0 : toInt ks sk ≤ 0) (hxl : xs.length < 2 ^ 51) (hkl : ks.length < 2 ^ 51)
    (hrn : rb ≠ nb) (hrk : rb ≠ kb) (hsn : ∀ c, StoreIn' m nb np c → c ≠ rb)
    (hsk : ∀ c, StoreIn' m kb kp c → c ≠ rb) (v0 v1 : Val) (hret : m.read (.loc rb rp) = some (.struct [v0, v1])) :
    wp (Cpp.yabil.math.root (.loc nb np) (.loc kb kp) (.loc rb rp)) (fun _ _ => False)
      (fun e m' => e.type = "std::invalid_argument" ∧ m'.wf ∧ ∀ b, b < m.next → b ≠ rb → m'.val b = m.val b) m := by
  have hsx : sx = 0 := sign_zero_of_nonneg xs sx hwx (by cxx_omega)
  subst hsx
  have hrb : rb < m.next := Mem.blk_lt_of_read hwf hret
  have hnb : nb < m.next := Mem.blk_lt_of_read hwf hx.2
  have hx0 : xs ≠ [] := fun e => by subst e; simp [toInt, value] at hpos
  have hN0 : 0 < value xs := by rw [toInt_zero] at hpos; cxx_omega
  cxx_vcgen [Cpp.yabil.math.root]
  refine is_zero_correct nb np xs m hx.1 _ _ ⟨fun hz => absurd (by simpa using hz) hx0, fun _ => ?_⟩
  refine is_negative_correct nb np xs 0 m hx hwx _ _ ⟨fun h => absurd h (by simp [toInt]), fun _ => ?_⟩
  -- `tmp(n)` at `T = m.next`, `result` is `ret`, `one(1)` at `O = M2.next`
  refine wp_consequence (fun _ M1 h1 => ?_) (fun _ _ h => h.elim) (new_copy_correct m hwf nb np xs 0 hx)
  obtain ⟨hT1, hwf1, hn1, hf1, hs1⟩ := h1
  refine wp_consequence (fun _ M2 h2 => ?_) (fun _ _ h => h.elim)
    (ctor_default_correct rb rp M1 hwf1 v0 v1 (by rw [Mem.read_of_val_eq (hf1 rb hrb)]; exact hret))
  obtain ⟨hR2, he2, hwf2, hn2, hf2⟩ := h2
  refine wp_consequence (fun _ M3 h3 => ?_) (fun _ _ h => h.elim) (new_int_correct M2 hwf2 1#32)
  obtain ⟨os, so, ⟨hO3, hwf3, hn3, hf3, hs3⟩, hwo, hvo⟩ := h3
  have hvo1 : toInt os so = 1 := by rw [hvo]; decide
  have hTv3 : M3.val m.next = M1.val m.next := by rw [hf3 _ (by cxx_omega), hf2 _ (by cxx_omega)]
  have hRv3 : M3.val rb = M2.val rb := hf3 _ (by cxx_omega)
  refine root_loop_throws nb np kb kp rb rp xs ks os sk so m hwf hx hk hwk hk0 hxl hkl
    hrn hrk hsn hsk hrb M2.next hwo hvo1 (by cxx_omega) M3
    ⟨xs, [], 0, keep_obj hT1 (fun c hc => by
        rcases hc with hc | hc
        · rw [hc]; exact hTv3
        · have := hs1 c hc
          rw [hf3 _ (by have := vectorData_blk_lt hT1.1 hc.choose_spec.1 hwf1 c hc.choose_spec.2; cxx_omega),
            hf2 _ (by cxx_omega)]), hwx, by cxx_omega, Nat.le_refl _,
      bigIntAt_congr hR2 hRv3 (fun d hd b hb => by rw [vectorData_null_block he2 hd] at hb; simp at hb), hO3,
      hwf3, by cxx_omega, fun b hb hne => by rw [hf3 b (by cxx_omega), hf2 b hne, hf1 b hb], fun c hc => ?_,
      fun c hc => by have := hs3 c hc; cxx_omega, fun c hT hO => ?_, fun d hd c e => ?_⟩ _ _ (fun e mc he hd => ?_)
  · have hc1 := (StoreIn_congr hTv3 c).1 hc
    have := hs1 c hc1
    have := vectorData_blk_lt hT1.1 hc1.choose_spec.1 hwf1 c hc1.choose_spec.2
    cxx_omega
  · have hc1 := (StoreIn_congr hTv3 c).1 hT
    have := vectorData_blk_lt hT1.1 hc1.choose_spec.1 hwf1 c hc1.choose_spec.2
    have := hs3 c hO; cxx_omega
  · rw [vectorData_null_block (by rw [Mem.read_of_val_eq hRv3]; exact he2) hd] at e; simp at e
  -- the throw: `~BigInt()` of `one`, `result` and `tmp`
  obtain ⟨ts, rl, rs, hTc, hRc, hOc, hwfc, hOn, hfrc, hsTc, hsOc, hapc, hsRc⟩ := hd
  refine wp_consequence (fun _ d1 h => ⟨h.1, ?_⟩) (fun _ _ h => h)
    (dtor_obj hwfc hOc (fun h => (hsOc _ h).2 rfl) _)
  obtain ⟨hwD1, hnD1, hfD1⟩ := h.2
  generalize d1.deallocate M2.next = D1 at hwD1 hnD1 hfD1 ⊢
  have hTvD1 : D1.val m.next = mc.val m.next := hfD1 _ (by cxx_omega) (fun h => by have := (hsOc _ h).1; cxx_omega)
  have hRvD1 : D1.val rb = mc.val rb := hfD1 _ (by cxx_omega) (fun h => by have := (hsOc _ h).1; cxx_omega)
  have hRD1 : bigIntAt D1 rb rp rl rs := bigIntAt_congr hRc hRvD1 (fun d hd c ec => by
    have := hsRc d hd c ec; exact hfD1 c this.2.1 this.2.2.2)
  have hrS : ∀ c, (∃ d, vectorData D1 (.loc rb (rp ++ [0])) d ∧ d.block = some c) →
      m.next < c ∧ ¬StoreIn mc m.next c := fun c ⟨d, hd, ec⟩ => by
    have := hsRc d ((vectorData_iff hRvD1 _ d).1 hd) c ec; exact ⟨this.1, this.2.2.1⟩
  have hTD1 : bigIntAt D1 m.next [] ts 0 := keep_obj hTc (fun c hc => by
    rcases hc with hc | hc
    · rw [hc]; exact hTvD1
    · exact hfD1 c (hsTc c hc).2 (hapc c hc))
  refine bigint_dtor hwD1 hRD1 _ _ (fun D2 hwD2 hnD2 hfD2 => ?_)
  have kD2 : ∀ c, (c = m.next ∨ StoreIn mc m.next c) → D2.val c = D1.val c := fun c hc =>
    hfD2 c (fun d hd ec => by
      have := hrS c ⟨d, hd, ec⟩
      rcases hc with hc | hc
      · cxx_omega
      · exact this.2 hc)
  have hTvD2 : D2.val m.next = mc.val m.next := by rw [kD2 _ (Or.inl rfl), hTvD1]
  have hTD2 : bigIntAt D2 m.next [] ts 0 := keep_obj hTD1 (fun c hc => kD2 c (by
    rcases hc with hc | hc
    · exact Or.inl hc
    · exact Or.inr ((StoreIn_congr hTvD1 c).1 hc)))
  refine wp_consequence (fun _ d3 h => ⟨h.1, he, ?_⟩) (fun _ _ h => h)
    (dtor_obj hwD2 hTD2 (fun h => by have := (hsTc _ ((StoreIn_congr hTvD2 _).1 h)).1; cxx_omega) _)
  obtain ⟨hwD3, hnD3, hfD3⟩ := h.2
  generalize d3.deallocate m.next = D3 at hwD3 hnD3 hfD3 ⊢
  refine ⟨hwD3, fun b hb hne => ?_⟩
  rw [hfD3 b (by cxx_omega) (fun h => by have := (hsTc _ ((StoreIn_congr hTvD2 _).1 h)).1; cxx_omega),
    hfD2 b (fun d hd ec => by have := (hrS b ⟨d, hd, ec⟩).1; cxx_omega),
    hfD1 b (by cxx_omega) (fun h => by have := (hsOc _ h).1; cxx_omega), hfrc b hb hne]

/-- **`math::root(0, k)`** for any `k`: `BigInt()` in `ret`. -/
theorem root_zero_correct (nb : Nat) (np : List Nat) (kb : Nat) (kp : List Nat) (rb : Nat) (rp : List Nat)
    (sx : BitVec 8) (m : Mem) (hwf : m.wf) (hx : bigIntAt m nb np [] sx) (v0 v1 : Val)
    (hret : m.read (.loc rb rp) = some (.struct [v0, v1])) :
    wpOk (Cpp.yabil.math.root (.loc nb np) (.loc kb kp) (.loc rb rp)) (fun _ m' => CtorPost m rb rp 0 m') m := by
  cxx_vcgen [Cpp.yabil.math.root]
  refine is_zero_correct nb np [] m hx.1 _ _ ⟨fun _ => ?_, fun hz => by simp at hz⟩
  obtain ⟨z0, z1, hz0⟩ := bigint_zero_eq
  obtain ⟨m1, hw1⟩ := Mem.write_exists m rb rp CppClass.yabil.bigint.BigInt.zero _ hret
  refine ⟨m1, hw1, ?_⟩
  have hr1 : m1.read (.loc rb rp) = some (.struct [z0, z1]) := by rw [Mem.read_write_same _ _ _ _ _ hw1, hz0]
  have hf1 : ∀ b, b ≠ rb → m1.val b = m.val b := fun b hb => Mem.val_write_other _ _ _ _ _ _ hw1 (Ne.symm hb)
  refine wp_consequence (fun _ m2 h2 => ?_) (fun _ _ h => h.elim)
    (ctor_default_correct rb rp m1 (Mem.wf_write hwf hw1) z0 z1 hr1)
  obtain ⟨hz2, he2, hwf2, hn2, hf2⟩ := h2
  exact ⟨[], 0, hz2, ⟨by simp [Normalized], fun _ => rfl, Or.inl rfl⟩, by simp [toInt, value], hwf2,
    by rw [hn2, Mem.write_next _ _ _ _ hw1]; exact Nat.le_refl _, fun b _ hne => by rw [hf2 b hne, hf1 b hne],
    fun d hd b hb => by rw [vectorData_null_block he2 hd] at hb; simp at hb⟩

end RootProofs
