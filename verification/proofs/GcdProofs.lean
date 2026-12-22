/-
Proofs about the gcd family of libs/math/src/Math.cpp (`gcd`, from line 139), for 64- and 32-bit limbs.
-/
import Gen.Bigint
import CxxTactic
import DivOperatorProofs

open Cxx CxxStd
namespace GcdProofs
open AbsNegProofs BigIntBasics ConversionProofs CtorProofs DivBasecaseProofs DivOperatorProofs DivUnbalancedProofs
  DivideProofs Limbs ShiftProofs

/-! ### `BigInt::operator=(BigInt &&)` -/

/-! ### The common power of two -/

/-- Dividing both numbers by a common power of two divides their gcd by it. -/
theorem gcd_div_pow (a b k : Nat) (ha : 2 ^ k ∣ a) (hb : 2 ^ k ∣ b) :
    Nat.gcd (a / 2 ^ k) (b / 2 ^ k) * 2 ^ k = Nat.gcd a b := by
  obtain ⟨a', rfl⟩ := ha
  obtain ⟨b', rfl⟩ := hb
  have hp : 0 < 2 ^ k := Nat.two_pow_pos k
  rw [Nat.mul_div_cancel_left _ hp, Nat.mul_div_cancel_left _ hp, Nat.gcd_mul_left, Nat.mul_comm]

/-- The trailing zeros the loops of `gcd` count: `k` zero limbs, then a limb divisible by `2^c` (`c ≤ W`). -/
theorem pow_dvd_val (xs : List (BitVec W)) (k c : Nat) (hk : k < xs.length) (hz : value (xs.take k) = 0)
    (hc : c ≤ W) (hd : 2 ^ c ∣ (xs[k]'hk).toNat) : 2 ^ (W * k + c) ∣ value xs := by
  have hs : value xs = value (xs.take k) + 2 ^ (W * k) * value (xs.drop k) := by
    have := value_append (xs.take k) (xs.drop k)
    rw [List.take_append_drop, List.length_take, Nat.min_eq_left (by cxx_omega)] at this
    exact this
  rw [hs, hz, Nat.zero_add, Nat.pow_add]
  refine Nat.mul_dvd_mul_left _ ?_
  rw [List.drop_eq_getElem_cons hk, value_cons]
  exact Nat.dvd_add hd (Nat.dvd_trans (Nat.pow_dvd_pow 2 hc) (Nat.dvd_mul_right _ _))

/-- A number whose limbs are all zero (`k = |xs|`) is divisible by every power of two. -/
theorem pow_dvd_val_all (xs : List (BitVec W)) (n : Nat) (hz : value (xs.take xs.length) = 0) : 2 ^ n ∣ value xs := by
  rw [List.take_length] at hz; rw [hz]; exact Nat.dvd_zero _

theorem length_eq_of_val_eq (a b : List (BitVec W)) (ha : Normalized a) (hb : Normalized b) (h : value a = value b) :
    a.length = b.length := by
  have h1 := length_le_of_value_lt a b ha
  have h2 := length_le_of_value_lt b a hb
  refine Nat.le_antisymm (Nat.le_of_not_lt fun hc => ?_) (Nat.le_of_not_lt fun hc => ?_)
  · have := value_lt_of_length_lt b a ha hc; cxx_omega
  · have := value_lt_of_length_lt a b hb hc; cxx_omega

theorem gcd_step (a b : Nat) : Nat.gcd b (a % b) = Nat.gcd a b := by
  rw [Nat.gcd_comm, ← Nat.gcd_rec, Nat.gcd_comm]

theorem tmod_nat (a b : Nat) : (a : Int).tmod (b : Int) = ((a % b : Nat) : Int) := by
  simp [Int.tmod]

theorem signExtend_cnt (x : BitVec W) : (BitVec.signExtend 64 (bit.countr_zero x)).toNat = (bit.countr_zero x).toNat ∧
    (bit.countr_zero x).toNat ≤ W ∧ (x = 0 ↔ (bit.countr_zero x).toNat = W) := by
  have hW32 : W < 2 ^ 32 := by simp [W, CppType.yabil.bigint.bigint_base_t.width]
  have hW64 : W ≤ 64 := by simp [W, CppType.yabil.bigint.bigint_base_t.width]
  have hle : (bit.countr_zero x).toNat ≤ W ∧ (x = 0 ↔ (bit.countr_zero x).toNat = W) := by
    by_cases hx : x = 0
    · subst hx; rw [bit.countr_zero_zero hW32]; exact ⟨Nat.le_refl _, iff_of_true rfl rfl⟩
    · have hl := BitVec.lt_of_getLsbD (bit.countr_zero_spec x hx hW32).2
      exact ⟨by cxx_omega, iff_of_false hx (by cxx_omega)⟩
  exact ⟨signExtend_small _ (by cxx_omega), hle⟩

/-- **The trailing-zero loop of `gcd`** (`for (digit : raw_data()) { c = countr_zero(digit); acc += c; if (c != W)
break; }`) over the limbs `xs` at `d`, with the iterator cells `bc` (begin) and `ec` (end) and the counter `acc`
(from 0): the counter ends at a `c` with `2^c ∣ |xs|`; only the cells `bc` and `acc` change. -/
theorem tz_loop_correct (d : Ptr) (xs : List (BitVec W)) (bc ec acc : Nat) (m : Mem) (hwf : m.wf)
    (hA : 0 < xs.length → arrayAt m d xs) (hdb : ∀ b, d.block = some b → b ≠ bc ∧ b ≠ acc)
    (hbe : bc ≠ ec) (hba : bc ≠ acc) (hea : ec ≠ acc) (hlen : W * xs.length < 2 ^ 64)
    (hb : m.read (.loc bc []) = some (Storable.toVal d))
    (he : m.read (.loc ec []) = some (Storable.toVal (d.offset (xs.length : Int))))
    (ha : m.read (.loc acc []) = some (Storable.toVal (0#64)))
    (Q : PUnit → Mem → Prop) (E : Exn → Mem → Prop)
    (hq : ∀ mc (c : BitVec 64), mc.wf → mc.next = m.next → (∀ b, b ≠ bc → b ≠ acc → mc.val b = m.val b) →
      (mc.val bc).isSome = true → mc.read (.loc acc []) = some (Storable.toVal c) → 2 ^ c.toNat ∣ value xs →
      c.toNat ≤ W * xs.length → Q PUnit.unit mc) :
    wp (forIn forever PUnit.unit fun _ _ => do
        let a : Ptr ← load (Ptr.loc bc [])
        let e : Ptr ← load (Ptr.loc ec [])
        let t ← Cxx.ptrEq a e
        if (!t) = false then pure (ForInStep.done PUnit.unit) else do
          let p : Ptr ← load (Ptr.loc bc [])
          checkObject p
          let x : BitVec W ← load p
          let s : BitVec 64 ← load (Ptr.loc acc [])
          store (Ptr.loc acc []) (s + BitVec.signExtend 64 (bit.countr_zero x))
          if (BitVec.signExtend 64 (bit.countr_zero x) != BitVec.ofNat 64 W) = true then
            pure (ForInStep.done PUnit.unit)
          else do
            let p : Ptr ← load (Ptr.loc bc [])
            let q ← ptrAdd p 1
            store (Ptr.loc bc []) q
            pure (ForInStep.yield PUnit.unit)) Q E m := by
  apply wp_forever _ _ (fun _ mc => ∃ i, i ≤ xs.length ∧ value (xs.take i) = 0 ∧
      mc.read (.loc acc []) = some (Storable.toVal (BitVec.ofNat 64 (W * i))) ∧
      mc.read (.loc bc []) = some (Storable.toVal (d.offset (i : Int))) ∧
      mc.read (.loc ec []) = some (Storable.toVal (d.offset (xs.length : Int))) ∧
      (∀ b, b ≠ bc → b ≠ acc → mc.val b = m.val b) ∧ mc.wf ∧ mc.next = m.next)
    (fun _ mc => match mc.read (.loc bc []) with
      | some (.ptr p) => (d.lastIndex + xs.length) - p.lastIndex
      | _ => 0)
  · exact ⟨0, by cxx_omega, by simp [value], by simpa using ha, by simpa using hb, he, fun _ _ _ => rfl, hwf, rfl⟩
  rintro _ mc ⟨i, hin, hz, hac, hrb, hre, hfr, hwfc, hnx⟩
  have hAc : 0 < xs.length → arrayAt mc d xs := fun hn =>
    arrayAt_congr (hA hn) (fun b hb => hfr b (hdb b hb).1 (hdb b hb).2)
  simp only [wp_bind, wp_load]
  refine ⟨_, hrb, _, Storable.ofVal_toVal _, _, hre, _, Storable.ofVal_toVal _, ?_⟩
  rw [wp_ptrEq_range hAc i xs.length hin (Nat.le_refl _)]
  by_cases hi : i = xs.length
  · subst hi
    simp only [decide_true, Bool.not_true, ite_true, wp_pure]
    refine hq mc _ hwfc hnx hfr (Mem.val_isSome_of_read hrb) hac (pow_dvd_val_all xs _ hz) ?_
    rw [toNat_ofNat_lt hlen]; exact Nat.le_refl _
  · have hil : i < xs.length := by cxx_omega
    have hA' := hAc (by cxx_omega)
    simp only [hi, decide_false, Bool.not_false, Bool.true_eq_false, ite_false, wp_bind, wp_load, wp_checkObject]
    refine ⟨_, hrb, _, Storable.ofVal_toVal _, ⟨_, read_offset_arrayAt hA' i hil⟩, _, read_offset_arrayAt hA' i hil, _,
      Storable.ofVal_toVal _, _, hac, _, Storable.ofVal_toVal _, ?_⟩
    obtain ⟨hse, hcle, hc0⟩ := signExtend_cnt xs[i]
    have hWi : W * i + W ≤ W * xs.length := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left W hil
    have hsum : (BitVec.ofNat 64 (W * i) + BitVec.signExtend 64 (bit.countr_zero xs[i])).toNat =
        W * i + (bit.countr_zero xs[i]).toNat := by
      rw [BitVec.toNat_add, hse, toNat_ofNat_lt (by cxx_omega)]; exact Nat.mod_eq_of_lt (by cxx_omega)
    simp only [wp_store]
    obtain ⟨m1, hw1⟩ := Mem.write_exists mc acc []
      (Storable.toVal (BitVec.ofNat 64 (W * i) + BitVec.signExtend 64 (bit.countr_zero xs[i]))) _ hac
    refine ⟨m1, hw1, ?_⟩
    have hf1 : ∀ b, b ≠ acc → m1.val b = mc.val b := fun b hb => Mem.val_write_other _ _ _ _ _ _ hw1 (Ne.symm hb)
    have hwf1 := Mem.wf_write hwfc hw1
    have hn1 : m1.next = m.next := by rw [Mem.write_next _ _ _ _ hw1, hnx]
    have hrb1 : m1.read (.loc bc []) = some (Storable.toVal (d.offset (i : Int))) := by
      rw [Mem.read_of_val_eq (hf1 _ hba)]; exact hrb
    have hW64 : W ≤ 64 := by simp [W, CppType.yabil.bigint.bigint_base_t.width]
    have hW32 : W < 2 ^ 32 := by simp [W, CppType.yabil.bigint.bigint_base_t.width]
    have hWv : (BitVec.ofNat 64 W).toNat = W := toNat_ofNat_lt (by cxx_omega)
    by_cases hx : xs[i] = 0
    · -- A zero limb: count `W`, go on with the next one.
      have hcW := hc0.mp hx
      have hne : (BitVec.signExtend 64 (bit.countr_zero xs[i]) != BitVec.ofNat 64 W) = false := by
        rw [bne_eq_false_iff_eq]; exact BitVec.eq_of_toNat_eq (by rw [hse, hcW, hWv])
      simp only [hne, Bool.false_eq_true, ite_false, wp_bind, wp_load]
      refine ⟨_, hrb1, _, Storable.ofVal_toVal _, ?_⟩
      have hA1 : arrayAt m1 d xs := arrayAt_congr hA' (fun b hb => hf1 b (hdb b hb).2)
      rw [wp_ptrAdd_offset_arrayAt hA1 i 1 (by cxx_omega) (by cxx_omega)]
      simp only [wp_store, wp_pure]
      have hi1 : ((i : Int) + 1) = ((i + 1 : Nat) : Int) := by cxx_omega
      rw [hi1]
      obtain ⟨m2, hw2⟩ := Mem.write_exists m1 bc [] (Storable.toVal (d.offset ((i + 1 : Nat) : Int))) _ hrb1
      have hf2 : ∀ b, b ≠ bc → m2.val b = m1.val b := fun b hb => Mem.val_write_other _ _ _ _ _ _ hw2 (Ne.symm hb)
      refine ⟨m2, hw2, ⟨i + 1, by cxx_omega, ?_, ?_, Mem.read_write_same _ _ _ _ _ hw2, ?_, fun b h1 h2 => ?_,
        Mem.wf_write hwf1 hw2, by rw [Mem.write_next _ _ _ _ hw2, hn1]⟩, ?_⟩
      · rw [List.take_add_one, List.getElem?_eq_getElem hil, Option.toList_some, value_append, hz, value_singleton, hx]
        simp
      · rw [Mem.read_of_val_eq (hf2 _ (Ne.symm hba)), Mem.read_write_same _ _ _ _ _ hw1]
        congr 2
        exact BitVec.eq_of_toNat_eq (by
          rw [hsum, hcW, toNat_ofNat_lt (by rw [Nat.mul_add_one]; cxx_omega), Nat.mul_add_one])
      · rw [Mem.read_of_val_eq (hf2 _ (Ne.symm hbe)), Mem.read_of_val_eq (hf1 _ hea)]; exact hre
      · rw [hf2 b h1, hf1 b h2]; exact hfr b h1 h2
      · rw [Mem.read_write_same _ _ _ _ _ hw2, hrb]
        obtain ⟨b, pre, j, es, hde, -⟩ := hA'
        have hoff : ∀ k : Nat, d.offset (k : Int) = .loc b (pre ++ [j + k]) := by
          intro k; rw [hde, Ptr.offset_elem]; congr
        show (d.lastIndex + xs.length - (d.offset ((i + 1 : Nat) : Int)).lastIndex) <
          (d.lastIndex + xs.length - (d.offset (i : Int)).lastIndex)
        rw [hoff, hoff, hde]
        simp [Ptr.lastIndex]
        cxx_omega
    · -- A non-zero limb: its trailing zeros end the count.
      have hlt : (bit.countr_zero xs[i]).toNat < W := by have := (not_congr hc0).mp hx; cxx_omega
      have hne : (BitVec.signExtend 64 (bit.countr_zero xs[i]) != BitVec.ofNat 64 W) = true := by
        rw [bne_iff_ne]; intro e; have := congrArg BitVec.toNat e; rw [hse, hWv] at this; cxx_omega
      simp only [hne, ite_true, wp_pure]
      refine hq m1 _ hwf1 hn1 (fun b h1 h2 => by rw [hf1 b h2]; exact hfr b h1 h2) (Mem.val_isSome_of_read hrb1)
        (Mem.read_write_same _ _ _ _ _ hw1) ?_ (by rw [hsum]; cxx_omega)
      rw [hsum]
      exact pow_dvd_val xs i _ hil hz hcle (Nat.dvd_of_mod_eq_zero (bit.countr_zero_spec _ hx hW32).1)

/-- **`x = x.abs()`** for a parameter object `x` at (`nb`, `[]`): `abs()` into a temporary at `M0.next`, the move
assignment, the temporary's destructor and free (the first statements of `gcd`). Afterwards `x` holds `|x|` (sign
`Plus`) in fresh storage; below `M0.next` only `x`'s block and its old storage change. -/
theorem abs_assign_correct (nb : Nat) (xs : List (BitVec W)) (sx : BitVec 8) (M0 : Mem) (hwf : M0.wf)
    (hx : bigIntAt M0 nb [] xs sx) (hxl : xs.length < 2 ^ 63) (K : Mem → Prop)
    (hK : ∀ m3 (zs : List (BitVec W)), (m3.deallocate M0.next).wf → M0.next + 1 ≤ m3.next →
      bigIntAt (m3.deallocate M0.next) nb [] zs 0 → WellFormed zs 0 → value zs = value xs →
      (∀ b, b < M0.next → b ≠ nb → (∀ d, vectorData M0 (.loc nb ([] ++ [0])) d → d.block ≠ some b) →
        (m3.deallocate M0.next).val b = M0.val b) →
      (∀ d, vectorData (m3.deallocate M0.next) (.loc nb ([] ++ [0])) d → ∀ b, d.block = some b → M0.next < b) →
      K m3) :
    wp (Cpp.yabil.bigint.BigInt.abs (.loc nb []) (.loc M0.next []))
      (fun _ m1 => wp (Cpp.yabil.bigint.BigInt.«operator=(BigInt &&)» (.loc nb []) (.loc M0.next []))
        (fun _ m2 => wp (Cpp.yabil.bigint.BigInt.dtor (.loc M0.next []))
          (fun _ m3 => (m3.val M0.next).isSome = true ∧ K m3) (fun _ _ => False) m2)
        (fun _ _ => False) m1)
      (fun _ _ => False) (M0.allocate CppClass.yabil.bigint.BigInt.indeterminate) := by
  have hnb : nb < M0.next := Mem.blk_lt_of_read hwf hx.2
  obtain ⟨dx, hdx⟩ := vectorAt_data hx.1
  have hdxl := vectorData_blk_lt hx.1 hdx hwf
  have hA : ∀ b, b < M0.next → (M0.allocate CppClass.yabil.bigint.BigInt.indeterminate).val b = M0.val b :=
    fun b hb => by simp [Mem.val_allocate, show b ≠ M0.next by cxx_omega]
  have hwf0 := Mem.wf_allocate hwf CppClass.yabil.bigint.BigInt.indeterminate
  have hx0 := bigIntAt_frame hx hwf hA
  have hdx0 : vectorData (M0.allocate CppClass.yabil.bigint.BigInt.indeterminate) (.loc nb ([] ++ [0])) dx :=
    vectorData_frame hdx (fun b hb => by simp [Ptr.block] at hb; subst hb; exact hA _ hnb)
  obtain ⟨v0, v1, hret⟩ : ∃ v0 v1, (M0.allocate CppClass.yabil.bigint.BigInt.indeterminate).read (.loc M0.next []) =
      some (.struct [v0, v1]) :=
    ⟨_, _, by simp [Mem.read_loc, CppClass.yabil.bigint.BigInt.indeterminate]; exact ⟨rfl, rfl⟩⟩
  refine wp_consequence (fun _ m1 h => ?_) (fun _ _ h => h)
    (abs_correct nb [] xs sx _ hwf0 hx0 hxl M0.next [] v0 v1 hret (fun d hd e => by
      rw [vectorData_unique hd hdx0] at e; have := hdxl _ e; cxx_omega))
  obtain ⟨zs, sz, hz, hwz, hval, hwf1, hn1, hfr1, hfresh1, -⟩ := h
  simp only [Mem.allocate_next] at hn1 hfr1 hfresh1
  have hx1 : bigIntAt m1 nb [] xs sx := bigIntAt_congr hx0 (hfr1 nb (by cxx_omega) (by cxx_omega))
    (fun d hd b hb => by
      rw [vectorData_unique hd hdx0] at hb; have := hdxl _ hb; rw [hfr1 b (by cxx_omega) (by cxx_omega), hA b this])
  have hdx1 : vectorData m1 (.loc nb ([] ++ [0])) dx :=
    vectorData_frame hdx0 (fun b hb => by simp [Ptr.block] at hb; subst hb; exact hfr1 _ (by cxx_omega) (by cxx_omega))
  obtain ⟨dz, hdz⟩ := vectorAt_data hz.1
  have hdzf := hfresh1 dz hdz
  refine wp_consequence (fun _ m2 h => ?_) (fun _ _ h => h)
    (CtorProofs.move_assign_correct nb [] M0.next [] xs zs sx sz m1 hwf1 hx1 hz (by cxx_omega)
      (fun d hd e => by rw [vectorData_unique hd hdz] at e; have := hdzf _ e; cxx_omega)
      (fun d₀ hd₀ b e => by
        rw [vectorData_unique hd₀ hdx1] at e
        have := hdxl _ e
        exact ⟨by cxx_omega, fun d hd e' => by rw [vectorData_unique hd hdz] at e'; have := hdzf _ e'; cxx_omega⟩))
  obtain ⟨-, hz2, he2, ⟨⟨-, hs2⟩, -⟩, hvd2, hfr2, hwf2, hn2, -, -⟩ := h
  refine wp_consequence (fun _ m3 h => ⟨h.1, ?_⟩) (fun _ _ h => h) (empty_dtor_free hwf2 he2 hs2
    (fun M => M.wf ∧ M.next = m2.next ∧ ∀ b, b ≠ M0.next → M.val b = m2.val b) _ (fun M a b c => ⟨a, b, c⟩))
  obtain ⟨hwfM, hnM, hfrM⟩ := h.2
  simp only [Mem.deallocate_next] at hnM
  have hsz : sz = 0 := sign_zero_of_nonneg zs sz hwz (by rw [hval]; cxx_omega)
  subst hsz
  have hdz2 := hvd2 dz hdz
  have hdzM : vectorData (m3.deallocate M0.next) (.loc nb ([] ++ [0])) dz :=
    vectorData_frame hdz2 (fun b hb => by simp [Ptr.block] at hb; subst hb; exact hfrM _ (by cxx_omega))
  refine hK m3 zs hwfM (by cxx_omega) (bigIntAt_congr hz2 (hfrM nb (by cxx_omega)) (fun d hd b hb => by
      rw [vectorData_unique hd hdz2] at hb; have := hdzf _ hb; exact hfrM b (by cxx_omega))) hwz
    (by have := hval; simp [toInt] at this; cxx_omega) (fun b hb hbn hbs => ?_) (fun d hd b hb => by
      rw [vectorData_unique hd hdzM] at hb; have := hdzf _ hb; cxx_omega)
  rw [hfrM b (by cxx_omega), hfr2 b hbn (by cxx_omega) (fun d₀ hd₀ e => by
      rw [vectorData_unique hd₀ hdx1] at e; exact hbs dx hdx e),
    hfr1 b (by cxx_omega) (by cxx_omega), hA b hb]

/-- `pair(BigInt &, BigInt &&)` has the body of `pair(const BigInt &, BigInt &&)` (each named by its parameters,
which both standard libraries spell alike). -/
theorem pair_ctor_ref_eq :
    (cxx_fn% std.«pair<yabil::bigint::BigInt, yabil::bigint::BigInt>».ctor
      "(yabil::bigint::BigInt &, yabil::bigint::BigInt &&)") =
    (cxx_fn% std.«pair<yabil::bigint::BigInt, yabil::bigint::BigInt>».ctor
      "(const yabil::bigint::BigInt &, yabil::bigint::BigInt &&)") := rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
/-- **The Euclid loop of `gcd`** (`while (!other.is_zero()) std::tie(number, other) = std::make_pair(other, number %
other);`) on non-negative canonical `number` (`nb`) and `other` (`ob`): `number` ends with the gcd of their values.
Below `m.next`, only the two objects and their old storages change; their storages stay apart. -/
theorem euclid_loop_correct (nb ob : Nat) (A0 B0 : List (BitVec W))
    (m : Mem) (hwf : m.wf)
    (hA : bigIntAt m nb [] A0 0) (hB : bigIntAt m ob [] B0 0) (hwA : WellFormed A0 0) (hwB : WellFormed B0 0)
    (hAl : A0.length < 2 ^ 53) (hBl : B0.length < 2 ^ 53) (hno : nb ≠ ob)
    (hsA : ∀ d, vectorData m (.loc nb ([] ++ [0])) d → ∀ b, d.block = some b → b ≠ ob)
    (hsB : ∀ d, vectorData m (.loc ob ([] ++ [0])) d → ∀ b, d.block = some b → b ≠ nb)
    (hap : StorageApart m (.loc nb ([] ++ [0])) (.loc ob ([] ++ [0])))
    (Q : PUnit → Mem → Prop) (E : Exn → Mem → Prop)
    (hq : ∀ mc (G : List (BitVec W)), mc.wf → m.next ≤ mc.next → bigIntAt mc nb [] G 0 → WellFormed G 0 →
      value G = Nat.gcd (value A0) (value B0) → G.length < 2 ^ 53 →
      (∀ b, b < m.next → b ≠ nb → b ≠ ob → (∀ d, vectorData m (.loc nb ([] ++ [0])) d → d.block ≠ some b) →
        (∀ d, vectorData m (.loc ob ([] ++ [0])) d → d.block ≠ some b) → mc.val b = m.val b) →
      (∀ d, vectorData mc (.loc nb ([] ++ [0])) d → ∀ b, d.block = some b → b ≠ nb ∧ b ≠ ob ∧
        ((∃ d0, vectorData m (.loc nb ([] ++ [0])) d0 ∧ d0.block = some b) ∨
          (∃ d0, vectorData m (.loc ob ([] ++ [0])) d0 ∧ d0.block = some b) ∨ m.next ≤ b)) →
      Q PUnit.unit mc) :
    wp (forIn forever PUnit.unit fun _ _ => do
      let t44 ← Cpp.yabil.bigint.BigInt.is_zero (Ptr.loc ob [])
      if (!t44) = false then pure (ForInStep.done PUnit.unit)
        else do
          let t45 ← alloc CppClass.std.tuple_ref_yabil__bigint__BigInt_ref_yabil__bigint__BigInt.indeterminate
          store (t45.field 0) (Ptr.loc nb [])
          store (t45.field 1) (Ptr.loc ob [])
          let t46 ← alloc CppClass.std.«pair<yabil::bigint::BigInt, yabil::bigint::BigInt>».indeterminate
          let t48 ← alloc CppClass.yabil.bigint.BigInt.indeterminate
          onThrow (Cpp.yabil.bigint.BigInt.«operator%(const BigInt &) const» (Ptr.loc nb []) (Ptr.loc ob []) t48) (do
            free t48
            free t46
            free t45)
          Cpp.std.«make_pair<yabil::bigint::BigInt &, yabil::bigint::BigInt>» (Ptr.loc ob []) t48 t46
          let t50 ← load (t45.field 0)
          let t51 ← load (t45.field 1)
          let _ ← Cpp.yabil.bigint.BigInt.«operator=(BigInt &&)» t50 (t46.field 0)
          let _ ← Cpp.yabil.bigint.BigInt.«operator=(BigInt &&)» t51 (t46.field 1)
          Cpp.std.«pair<yabil::bigint::BigInt, yabil::bigint::BigInt>».dtor t46
          free t46
          Cpp.yabil.bigint.BigInt.dtor t48
          free t48
          free t45
          pure (ForInStep.yield PUnit.unit)) Q E m := by
  -- `Old b`: `b` is a storage block of `number` or `other` in `m`.
  apply wp_forever _ _ (fun _ mc => ∃ A B : List (BitVec W), bigIntAt mc nb [] A 0 ∧ bigIntAt mc ob [] B 0 ∧
      WellFormed A 0 ∧ WellFormed B 0 ∧ Nat.gcd (value A) (value B) = Nat.gcd (value A0) (value B0) ∧
      A.length < 2 ^ 53 ∧ B.length < 2 ^ 53 ∧ mc.wf ∧ m.next ≤ mc.next ∧
      (∀ b, b < m.next → b ≠ nb → b ≠ ob → (∀ d, vectorData m (.loc nb ([] ++ [0])) d → d.block ≠ some b) →
        (∀ d, vectorData m (.loc ob ([] ++ [0])) d → d.block ≠ some b) → mc.val b = m.val b) ∧
      (∀ d, vectorData mc (.loc nb ([] ++ [0])) d → ∀ b, d.block = some b → b ≠ nb ∧ b ≠ ob ∧
        ((∃ d0, vectorData m (.loc nb ([] ++ [0])) d0 ∧ d0.block = some b) ∨
          (∃ d0, vectorData m (.loc ob ([] ++ [0])) d0 ∧ d0.block = some b) ∨ m.next ≤ b)) ∧
      (∀ d, vectorData mc (.loc ob ([] ++ [0])) d → ∀ b, d.block = some b → b ≠ nb ∧ b ≠ ob ∧
        ((∃ d0, vectorData m (.loc nb ([] ++ [0])) d0 ∧ d0.block = some b) ∨
          (∃ d0, vectorData m (.loc ob ([] ++ [0])) d0 ∧ d0.block = some b) ∨ m.next ≤ b)) ∧
      StorageApart mc (.loc nb ([] ++ [0])) (.loc ob ([] ++ [0])))
    (fun _ mc => otherVal ob mc)
  · refine ⟨A0, B0, hA, hB, hwA, hwB, rfl, hAl, hBl, hwf, Nat.le_refl _, fun _ _ _ _ _ _ => rfl,
      fun d hd b hb => ⟨fun e => vectorData_block_ne_self hA.1 hd (e ▸ hb), hsA d hd b hb, Or.inl ⟨d, hd, hb⟩⟩,
      fun d hd b hb => ⟨hsB d hd b hb, fun e => vectorData_block_ne_self hB.1 hd (e ▸ hb), Or.inr (Or.inl ⟨d, hd, hb⟩)⟩,
      hap⟩
  rintro _ mc ⟨A, B, hAc, hBc, hwAc, hwBc, hg, hAlc, hBlc, hwfc, hnc, hfrc, hsAc, hsBc, hapc⟩
  cxx_vcgen [Cpp.std.«make_pair<yabil::bigint::BigInt &, yabil::bigint::BigInt>»]
  refine is_zero_iff_correct ob [] B 0 mc hBc hwBc _ _ ⟨fun hz => ?_, fun hz => ?_⟩
  · -- `other` is zero: `number` holds the gcd.
    have hB0 : value B = 0 := by simp [toInt] at hz; cxx_omega
    refine hq mc A hwfc hnc hAc hwAc ?_ hAlc hfrc hsAc
    rw [← hg, hB0, Nat.gcd_zero_right]
  have hB0 : value B ≠ 0 := by simp [toInt] at hz; cxx_omega
  have hBne : B ≠ [] := fun e => hB0 (by rw [e]; rfl)
  simp only [Ptr.field_loc, List.nil_append]
  have hnbc : nb < mc.next := Mem.blk_lt_of_read hwfc hAc.2
  have hobc : ob < mc.next := Mem.blk_lt_of_read hwfc hBc.2
  obtain ⟨da, hda⟩ := vectorAt_data hAc.1
  obtain ⟨db, hdb⟩ := vectorAt_data hBc.1
  have hdal := vectorData_blk_lt hAc.1 hda hwfc
  have hdbl := vectorData_blk_lt hBc.1 hdb hwfc
  -- The tuple of references `std::tie(number, other)` at `T = mc.next`.
  have hT0 : (mc.allocate CppClass.std.tuple_ref_yabil__bigint__BigInt_ref_yabil__bigint__BigInt.indeterminate).read
      (.loc mc.next [0]) = some Val.indeterminate := by
    simp [Mem.read_loc, Mem.val_allocate,
      CppClass.std.tuple_ref_yabil__bigint__BigInt_ref_yabil__bigint__BigInt.indeterminate]
  obtain ⟨m1, hw1⟩ := Mem.write_exists _ mc.next [0] (Storable.toVal (Ptr.loc nb [])) _ hT0
  have hT1 : m1.read (.loc mc.next [1]) = some Val.indeterminate := by
    rw [Mem.read_write_other _ _ _ _ _ _ _ hw1 (Or.inr (PathDisjoint.of_ne_head [] [] (by decide)))]
    simp [Mem.read_loc, Mem.val_allocate,
      CppClass.std.tuple_ref_yabil__bigint__BigInt_ref_yabil__bigint__BigInt.indeterminate]
  obtain ⟨m2, hw2⟩ := Mem.write_exists _ mc.next [1] (Storable.toVal (Ptr.loc ob [])) _ hT1
  refine ⟨m1, hw1, m2, hw2, ?_⟩
  have hm2v : ∀ b, b < mc.next → m2.val b = mc.val b := fun b hb => by
    rw [Mem.val_write_other _ _ _ _ _ _ hw2 (by cxx_omega), Mem.val_write_other _ _ _ _ _ _ hw1 (by cxx_omega)]
    simp [Mem.val_allocate, show b ≠ mc.next by cxx_omega]
  have hm2n : m2.next = mc.next + 1 := by rw [Mem.write_next _ _ _ _ hw2, Mem.write_next _ _ _ _ hw1]; simp
  have hm2wf : m2.wf := Mem.wf_write (Mem.wf_write (Mem.wf_allocate hwfc _) hw1) hw2
  have hm2T0 : m2.read (.loc mc.next [0]) = some (Storable.toVal (Ptr.loc nb [])) := by
    rw [Mem.read_write_other _ _ _ _ _ _ _ hw2 (Or.inr (PathDisjoint.of_ne_head [] [] (by decide)))]
    exact Mem.read_write_same _ _ _ _ _ hw1
  have hm2T1 : m2.read (.loc mc.next [1]) = some (Storable.toVal (Ptr.loc ob [])) := Mem.read_write_same _ _ _ _ _ hw2
  -- The pair at `P = mc.next + 1` and the remainder's temporary at `R = mc.next + 2`.
  generalize hM3 :
    (m2.allocate CppClass.std.«pair<yabil::bigint::BigInt, yabil::bigint::BigInt>».indeterminate).allocate
      CppClass.yabil.bigint.BigInt.indeterminate = M3
  have hM3n : M3.next = mc.next + 3 := by rw [← hM3]; simp; cxx_omega
  have hM3v : ∀ b, b < mc.next → M3.val b = mc.val b := fun b hb => by
    rw [← hM3]; simp [Mem.val_allocate, show b ≠ m2.next by cxx_omega, show b ≠ m2.next + 1 by cxx_omega, hm2v b hb]
  have hM3wf : M3.wf := by rw [← hM3]; exact Mem.wf_allocate (Mem.wf_allocate hm2wf _) _
  have hRn : (m2.allocate CppClass.std.«pair<yabil::bigint::BigInt, yabil::bigint::BigInt>».indeterminate).next =
      mc.next + 2 := by simp; cxx_omega
  rw [hRn, hm2n]
  have hA3 := bigIntAt_frame hAc hwfc hM3v
  have hB3 := bigIntAt_frame hBc hwfc hM3v
  obtain ⟨v0, v1, hR3⟩ : ∃ v0 v1, M3.read (.loc (mc.next + 2) []) = some (.struct [v0, v1]) := ⟨_, _, by
    rw [← hM3, show mc.next + 2 = (m2.allocate
      CppClass.std.«pair<yabil::bigint::BigInt, yabil::bigint::BigInt>».indeterminate).next by simp; cxx_omega]
    simp [Mem.read_loc, CppClass.yabil.bigint.BigInt.indeterminate]; exact ⟨rfl, rfl⟩⟩
  obtain ⟨a0, a1, c0, c1, hP3⟩ : ∃ a0 a1 c0 c1, M3.read (.loc (mc.next + 1) []) =
      some (.struct [.struct [a0, a1], .struct [c0, c1]]) := ⟨_, _, _, _, by
    rw [← hM3, Mem.read_loc, Mem.val_allocate, if_neg (by simp; cxx_omega), Mem.val_allocate, if_pos (by cxx_omega)]
    simp [CppClass.std.«pair<yabil::bigint::BigInt, yabil::bigint::BigInt>».indeterminate,
      CppClass.yabil.bigint.BigInt.indeterminate]; exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩⟩
  -- `number % other` into `R`.
  refine wp_consequence (fun _ M4 h => ?_) (fun _ _ h => h.elim)
    (mod_correct nb [] ob [] (mc.next + 2) [] A B 0 0 M3 hM3wf hA3 hB3 hwAc hwBc hAlc hBlc hBne
      v0 v1 hR3)
  obtain ⟨Rm, sr, hRm, hwRm, hvRm, hwf4, hn4, hfr4, hfresh4, -⟩ := h
  rw [toInt_zero, toInt_zero, tmod_nat] at hvRm
  have hsr : sr = 0 := sign_zero_of_nonneg Rm sr hwRm (by rw [hvRm]; cxx_omega)
  subst hsr
  have hvR : value Rm = value A % value B := by rw [toInt_zero] at hvRm; cxx_omega
  have hda3 : vectorData M3 (.loc nb ([] ++ [0])) da := vectorData_frame' hda hnbc hM3v
  have hdb3 : vectorData M3 (.loc ob ([] ++ [0])) db := vectorData_frame' hdb hobc hM3v
  have hA4 : bigIntAt M4 nb [] A 0 := bigIntAt_congr hA3 (hfr4 nb (by cxx_omega) (by cxx_omega)) (fun d hd b hb => by
    rw [vectorData_unique hd hda3] at hb; have := hdal b hb; exact hfr4 b (by cxx_omega) (by cxx_omega))
  have hB4 : bigIntAt M4 ob [] B 0 := bigIntAt_congr hB3 (hfr4 ob (by cxx_omega) (by cxx_omega)) (fun d hd b hb => by
    rw [vectorData_unique hd hdb3] at hb; have := hdbl b hb; exact hfr4 b (by cxx_omega) (by cxx_omega))
  have hda4 : vectorData M4 (.loc nb ([] ++ [0])) da :=
    vectorData_frame hda3 (fun b hb => by simp [Ptr.block] at hb; subst hb; exact hfr4 _ (by cxx_omega) (by cxx_omega))
  have hdb4 : vectorData M4 (.loc ob ([] ++ [0])) db :=
    vectorData_frame hdb3 (fun b hb => by simp [Ptr.block] at hb; subst hb; exact hfr4 _ (by cxx_omega) (by cxx_omega))
  have hP4 : M4.read (.loc (mc.next + 1) []) = some (.struct [.struct [a0, a1], .struct [c0, c1]]) := by
    rw [Mem.read_of_val_eq (hfr4 _ (by cxx_omega) (by cxx_omega))]; exact hP3
  obtain ⟨dr, hdr⟩ := vectorAt_data hRm.1
  have hdrf := hfresh4 dr hdr
  -- `std::make_pair(other, number % other)` into `P`: a copy of `other`, the remainder moved.
  rw [pair_ctor_ref_eq]
  refine wp_consequence (fun _ M5 h => ?_) (fun _ _ h => h.elim)
    (pair_ctor_copy_move_bigint_correct (mc.next + 1) [] ob [] (mc.next + 2) B Rm 0 0 M4 hwf4 a0 a1 c0 c1 hP4 hB4 hRm
      (by cxx_omega) (by cxx_omega) (fun d hd e => by rw [vectorData_unique hd hdb4] at e; have := hdbl _ e; cxx_omega)
      (fun d hd e => by rw [vectorData_unique hd hdr] at e; have := hdrf _ e; cxx_omega))
  obtain ⟨hP0, hP1, hRe, hRs, hP0f, hP1d, hfr5, hwf5, hn5, -⟩ := h
  have hM3T : M3.val mc.next = m2.val mc.next := by
    rw [← hM3]; simp only [Mem.val_allocate, Mem.allocate_next]; rw [if_neg (by cxx_omega), if_neg (by cxx_omega)]
  have hT5 : M5.val mc.next = m2.val mc.next := by
    rw [hfr5 _ (by cxx_omega) (by cxx_omega) (by cxx_omega), hfr4 _ (by cxx_omega) (by cxx_omega), hM3T]
  refine ⟨_, by rw [Mem.read_of_val_eq hT5]; exact hm2T0, _, Storable.ofVal_toVal _,
    _, by rw [Mem.read_of_val_eq hT5]; exact hm2T1, _, Storable.ofVal_toVal _, ?_⟩
  -- `number = std::move(pair.first)`.
  have hA5 : bigIntAt M5 nb [] A 0 := bigIntAt_congr hA4 (hfr5 nb (by cxx_omega) (by cxx_omega) (by cxx_omega))
    (fun d hd b hb => by
      rw [vectorData_unique hd hda4] at hb; have := hdal b hb; exact hfr5 b (by cxx_omega) (by cxx_omega) (by cxx_omega))
  have hda5 : vectorData M5 (.loc nb ([] ++ [0])) da := vectorData_frame hda4 (fun b hb => by
    simp [Ptr.block] at hb; subst hb; exact hfr5 _ (by cxx_omega) (by cxx_omega) (by cxx_omega))
  refine wp_consequence (fun _ M6 h => ?_) (fun _ _ h => h.elim)
    (move_assign_correct nb [] (mc.next + 1) [0] A B 0 0 M5 hwf5 hA5 hP0 (by cxx_omega)
      (fun d hd e => by have := hP0f d hd nb e; cxx_omega)
      (fun d₀ hd₀ b e => by
        rw [vectorData_unique hd₀ hda5] at e
        have := hdal b e
        exact ⟨by cxx_omega, fun d hd e' => by have := hP0f d hd b e'; cxx_omega⟩))
  obtain ⟨-, hA6, hP0e, ⟨⟨-, hP0s⟩, -⟩, hvd6, hfr6, hwf6, hn6, hpT6, hpO6⟩ := h
  -- `other = std::move(pair.second)`.
  have hnotA : ∀ b, da.block ≠ some b → ∀ d₀, vectorData M5 (.loc nb ([] ++ [0])) d₀ → d₀.block ≠ some b :=
    fun b h d₀ hd₀ => by rw [vectorData_unique hd₀ hda5]; exact h
  have hdb5 : vectorData M5 (.loc ob ([] ++ [0])) db := vectorData_frame hdb4 (fun b hb => by
    simp [Ptr.block] at hb; subst hb; exact hfr5 _ (by cxx_omega) (by cxx_omega) (by cxx_omega))
  have hB5 : bigIntAt M5 ob [] B 0 := bigIntAt_congr hB4 (hfr5 ob (by cxx_omega) (by cxx_omega) (by cxx_omega))
    (fun d hd b hb => by
      rw [vectorData_unique hd hdb4] at hb; have := hdbl b hb; exact hfr5 b (by cxx_omega) (by cxx_omega) (by cxx_omega))
  have hob6 : M6.val ob = M5.val ob := hfr6 ob (Ne.symm hno) (by cxx_omega)
    (hnotA ob (fun e => (hsAc da hda ob e).2.1 rfl))
  have hB6 : bigIntAt M6 ob [] B 0 := bigIntAt_congr hB5 hob6 (fun d hd b hb => by
    rw [vectorData_unique hd hdb5] at hb
    have := hdbl b hb
    exact hfr6 b (fun e => (hsBc db hdb b hb).1 e) (by cxx_omega)
      (hnotA b (fun e => hapc da db hda hdb b e hb)))
  have hdb6 : vectorData M6 (.loc ob ([] ++ [0])) db :=
    vectorData_frame hdb5 (fun b hb => by simp [Ptr.block] at hb; subst hb; exact hob6)
  obtain ⟨dr5, hdr5⟩ := vectorAt_data hP1.1
  have hdr5e : dr5 = dr := vectorData_unique hdr5 (hP1d dr hdr)
  rw [hdr5e] at hdr5
  have h01 : PathDisjoint [0] [1] := PathDisjoint.of_ne_head [] [] (by decide)
  have hP1_6 : bigIntAt M6 (mc.next + 1) [1] Rm 0 := ⟨vectorAt_of_read hP1.1 hdr5 (hpO6 _ (PathDisjoint.append_left h01.symm 0).symm) (fun b hb => by
      have := hdrf b hb
      exact hfr6 b (by cxx_omega) (by cxx_omega) (hnotA b (fun e => by
        have := hdal b e; cxx_omega))), by rw [hpO6 _ (PathDisjoint.append_left h01.symm 1).symm]; exact hP1.2⟩
  have hdr6 : vectorData M6 (.loc (mc.next + 1) ([1] ++ [0])) dr := by
    have h := hdr5; unfold vectorData at h ⊢; simp only [Ptr.field_loc] at h ⊢
    rw [hpO6 _ (PathDisjoint.append_left (PathDisjoint.append_left h01.symm 0) 0).symm]; exact h
  refine wp_consequence (fun _ M7 h => ?_) (fun _ _ h => h.elim)
    (move_assign_correct ob [] (mc.next + 1) [1] B Rm 0 0 M6 hwf6 hB6 hP1_6 (by cxx_omega)
      (fun d hd e => by rw [vectorData_unique hd hdr6] at e; have := hdrf ob e; cxx_omega)
      (fun d₀ hd₀ b e => by
        rw [vectorData_unique hd₀ hdb6] at e
        have := hdbl b e
        exact ⟨by cxx_omega, fun d hd e' => by rw [vectorData_unique hd hdr6] at e'; have := hdrf b e'; cxx_omega⟩))
  obtain ⟨-, hB7, hP1e, -, hvd7, hfr7, hwf7, hn7, -, hpO7⟩ := h
  -- `~pair()` (both members were moved from), the remainder's destructor, the frees.
  have hP0n7 : M7.read (.loc (mc.next + 1) ([0] ++ [0])) = some (.struct [.ptr .null, .bv 64 0, .bv 64 0]) := by
    rw [hpO7 _ (PathDisjoint.append_left h01 0).symm]; exact hP0e
  refine wp_consequence (fun _ m8 h => ⟨h.1, ?_⟩) (fun _ _ h => h)
    (bigint_pair_dtor_free hwf7 (vectorAt_empty_of_read hP0n7) (vectorAt_empty_of_read hP1e)
      (fun d0 _ h0 _ b hb => by rw [vectorData_null_block hP0n7 h0] at hb; simp at hb)
      (fun M => M.wf ∧ M.next = M7.next ∧ ∀ b, b ≠ mc.next + 1 → M.val b = M7.val b) _
      (fun M a b c => ⟨a, b, fun b' hb' => c b' hb' (fun d hd e => by
        rw [vectorData_null_block hP0n7 hd] at e; simp at e) (fun d hd e => by
        rw [vectorData_null_block hP1e hd] at e; simp at e)⟩))
  obtain ⟨hwf8, hn8, hfr8⟩ := h.2
  generalize hM8 : m8.deallocate (mc.next + 1) = M8 at hwf8 hn8 hfr8
  have hR6 : M6.val (mc.next + 2) = M5.val (mc.next + 2) :=
    hfr6 _ (by cxx_omega) (by cxx_omega) (hnotA _ (fun e => by have := hdal _ e; cxx_omega))
  have hR7 : M7.val (mc.next + 2) = M6.val (mc.next + 2) :=
    hfr7 _ (by cxx_omega) (by cxx_omega) (fun d hd e => by rw [vectorData_unique hd hdb6] at e; have := hdbl _ e; cxx_omega)
  have hR8 : M8.val (mc.next + 2) = M5.val (mc.next + 2) := by rw [hfr8 _ (by cxx_omega), hR7, hR6]
  refine wp_consequence (fun _ m9 h => ⟨h.1, ?_⟩) (fun _ _ h => h)
    (empty_dtor_free hwf8 (by rw [Mem.read_of_val_eq hR8]; exact hRe) (by rw [Mem.read_of_val_eq hR8]; exact hRs)
      (fun M => M.wf ∧ M.next = M8.next ∧ ∀ b, b ≠ mc.next + 2 → M.val b = M8.val b) _
      (fun M a b c => ⟨a, b, c⟩))
  obtain ⟨hwf9, hn9, hfr9⟩ := h.2
  generalize hM9 : m9.deallocate (mc.next + 2) = M9 at hwf9 hn9 hfr9
  -- What survives up to `M9`.
  have h97 : ∀ b, b ≠ mc.next + 1 → b ≠ mc.next + 2 → M9.val b = M7.val b := fun b h1 h2 => by
    rw [hfr9 b h2, hfr8 b h1]
  have h96 : ∀ b, b ≠ ob → b ≠ mc.next + 1 → b ≠ mc.next + 2 → db.block ≠ some b → M9.val b = M6.val b :=
    fun b h1 h2 h3 h4 => by
      rw [h97 b h2 h3, hfr7 b h1 h2 (fun d hd => by rw [vectorData_unique hd hdb6]; exact h4)]
  have h9c : ∀ b, b < mc.next → b ≠ nb → b ≠ ob → da.block ≠ some b → db.block ≠ some b → M9.val b = mc.val b :=
    fun b hb h1 h2 h3 h4 => by
      rw [h96 b h2 (by cxx_omega) (by cxx_omega) h4, hfr6 b h1 (by cxx_omega) (hnotA b h3),
        hfr5 b (by cxx_omega) (by cxx_omega) (by cxx_omega), hfr4 b (by cxx_omega) (by cxx_omega), hM3v b hb]
  have hT9 : (M9.val mc.next).isSome = true := by
    rw [h96 _ (by cxx_omega) (by cxx_omega) (by cxx_omega) (fun e => by have := hdbl _ e; cxx_omega),
      hfr6 _ (by cxx_omega) (by cxx_omega) (hnotA _ (fun e => by have := hdal _ e; cxx_omega)), hT5]
    exact Mem.val_isSome_of_read hm2T0
  obtain ⟨dP, hdP⟩ := vectorAt_data hP0.1
  have hdPf := hP0f dP hdP
  have hdP6 := hvd6 dP hdP
  have hdr7 := hvd7 dr hdr6
  have hdrl4 := vectorData_blk_lt hRm.1 hdr hwf4
  refine ⟨hT9, ?_⟩
  · have hF : ∀ b, b ≠ mc.next → (M9.deallocate mc.next).val b = M9.val b := fun b h => Mem.val_deallocate_ne h
    have hnbF : (M9.deallocate mc.next).val nb = M6.val nb := by
      rw [hF nb (by cxx_omega), h96 nb hno (by cxx_omega) (by cxx_omega) (fun e => (hsBc db hdb nb e).1 rfl)]
    have hobF : (M9.deallocate mc.next).val ob = M7.val ob := by
      rw [hF ob (by cxx_omega), h97 ob (by cxx_omega) (by cxx_omega)]
    have hdPF : vectorData (M9.deallocate mc.next) (.loc nb ([] ++ [0])) dP :=
      vectorData_frame hdP6 (fun b hb => by simp [Ptr.block] at hb; subst hb; exact hnbF)
    have hdrF : vectorData (M9.deallocate mc.next) (.loc ob ([] ++ [0])) dr :=
      vectorData_frame hdr7 (fun b hb => by simp [Ptr.block] at hb; subst hb; exact hobF)
    have hold : ∀ b, b < mc.next → b ≠ nb → b ≠ ob → da.block ≠ some b → db.block ≠ some b →
        (M9.deallocate mc.next).val b = mc.val b := fun b hb h1 h2 h3 h4 => by
      rw [hF b (by cxx_omega), h9c b hb h1 h2 h3 h4]
    have hAF : bigIntAt (M9.deallocate mc.next) nb [] B 0 := bigIntAt_congr hA6 hnbF (fun d hd b hb => by
      rw [vectorData_unique hd hdP6] at hb
      have := hdPf b hb
      rw [hF b (by cxx_omega), h96 b (by cxx_omega) (by cxx_omega) (by cxx_omega) (fun e => by have := hdbl b e; cxx_omega)])
    have hBF : bigIntAt (M9.deallocate mc.next) ob [] Rm 0 := bigIntAt_congr hB7 hobF (fun d hd b hb => by
      rw [vectorData_unique hd hdr7] at hb
      have := hdrf b hb
      rw [hF b (by cxx_omega), h97 b (by cxx_omega) (by cxx_omega)])
    have hvRB : value Rm < value B := by rw [hvR]; exact Nat.mod_lt _ (by cxx_omega)
    refine ⟨⟨B, Rm, hAF, hBF, hwBc, hwRm, ?_, hBlc, ?_,
      Mem.wf_deallocate hwf9 (by cxx_omega), by simp; cxx_omega, fun b hb h1 h2 h3 h4 => ?_,
      fun d hd b hb => ?_, fun d hd b hb => ?_, fun d0 d1 h0 h1 b hb => ?_⟩, ?_⟩
    · rw [hvR, gcd_step]; exact hg
    · have := length_le_of_value_lt Rm B hwRm.1 hvRB; cxx_omega
    · have hna : da.block ≠ some b := fun e => by
        rcases (hsAc da hda b e).2.2 with ⟨d0, hd0, e0⟩ | ⟨d0, hd0, e0⟩ | hle
        · exact h3 d0 hd0 e0
        · exact h4 d0 hd0 e0
        · cxx_omega
      have hnb : db.block ≠ some b := fun e => by
        rcases (hsBc db hdb b e).2.2 with ⟨d0, hd0, e0⟩ | ⟨d0, hd0, e0⟩ | hle
        · exact h3 d0 hd0 e0
        · exact h4 d0 hd0 e0
        · cxx_omega
      rw [hold b (by cxx_omega) h1 h2 hna hnb]; exact hfrc b hb h1 h2 h3 h4
    · rw [vectorData_unique hd hdPF] at hb
      have := hdPf b hb
      exact ⟨by cxx_omega, by cxx_omega, Or.inr (Or.inr (by cxx_omega))⟩
    · rw [vectorData_unique hd hdrF] at hb
      have := hdrf b hb
      exact ⟨by cxx_omega, by cxx_omega, Or.inr (Or.inr (by cxx_omega))⟩
    · rw [vectorData_unique h0 hdPF] at hb
      rw [vectorData_unique h1 hdrF]
      have := hdPf b hb
      intro e; have := hdrl4 b e; cxx_omega
    · show otherVal ob (M9.deallocate mc.next) < otherVal ob mc
      rw [otherVal_eq hBF, otherVal_eq hBc]; exact hvRB

set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
/-- **`math::gcd(number, other)`** (by-value parameters at `nb` and `ob`, result in the live `ret`): the canonical
non-negative gcd of the two values. Below `m.next`, only `ret`, the parameters and their storages change, and the
rest of `ret`'s block (the paths disjoint from `rp`) reads the same. -/
theorem gcd_correct (nb ob rb : Nat) (rp : List Nat)
    (xs ys : List (BitVec W)) (sx sy : BitVec 8) (m : Mem) (hwf : m.wf)
    (hx : bigIntAt m nb [] xs sx) (hy : bigIntAt m ob [] ys sy) (hwx : WellFormed xs sx) (hwy : WellFormed ys sy)
    (hxl : xs.length < 2 ^ 53) (hyl : ys.length < 2 ^ 53) (hno : nb ≠ ob) (hrn : rb ≠ nb) (hro : rb ≠ ob)
    (hdx : ∀ d, vectorData m (.loc nb ([] ++ [0])) d → ∀ b, d.block = some b → b ≠ rb ∧ b ≠ ob)
    (hdy : ∀ d, vectorData m (.loc ob ([] ++ [0])) d → ∀ b, d.block = some b → b ≠ rb ∧ b ≠ nb)
    (hap : StorageApart m (.loc nb ([] ++ [0])) (.loc ob ([] ++ [0])))
    (v0 v1 : Val) (hret : m.read (.loc rb rp) = some (.struct [v0, v1])) :
    wpOk (Cpp.yabil.math.gcd (.loc nb []) (.loc ob []) (.loc rb rp)) (fun _ m' =>
      ∃ zs : List (BitVec W), ∃ sz : BitVec 8, bigIntAt m' rb rp zs sz ∧ WellFormed zs sz ∧
        toInt zs sz = (Int.gcd (toInt xs sx) (toInt ys sy) : Int) ∧ m'.wf ∧ m.next ≤ m'.next ∧
        (∀ b, b < m.next → b ≠ rb → b ≠ nb → b ≠ ob →
          (∀ d, vectorData m (.loc nb ([] ++ [0])) d → d.block ≠ some b) →
          (∀ d, vectorData m (.loc ob ([] ++ [0])) d → d.block ≠ some b) → m'.val b = m.val b) ∧
        (∀ q, PathDisjoint rp q → m'.read (.loc rb q) = m.read (.loc rb q))) m := by
  cxx_vcgen [Cpp.yabil.math.gcd, Cpp.yabil.bigint.BigInt.raw_data]
  have hnb : nb < m.next := Mem.blk_lt_of_read hwf hx.2
  have hob : ob < m.next := Mem.blk_lt_of_read hwf hy.2
  have hrb : rb < m.next := Mem.blk_lt_of_read hwf hret
  obtain ⟨dx, hdxv⟩ := vectorAt_data hx.1
  obtain ⟨dy, hdyv⟩ := vectorAt_data hy.1
  have hdxl := vectorData_blk_lt hx.1 hdxv hwf
  have hdyl := vectorData_blk_lt hy.1 hdyv hwf
  -- `number = number.abs()`.
  refine abs_assign_correct nb xs sx m hwf hx (by cxx_omega) _ (fun m3 xa hwfA hnA hxA hwxA hvxA hfrA hfsA => ?_)
  replace hnA : m.next + 1 ≤ (m3.deallocate m.next).next := by simpa using hnA
  generalize hMA : m3.deallocate m.next = MA at hwfA hxA hfrA hfsA hnA
  have hobA : MA.val ob = m.val ob := hfrA _ hob (Ne.symm hno)
    (fun d hd e => by rw [vectorData_unique hd hdxv] at e; exact (hdx dx hdxv ob e).2 rfl)
  have hyA : bigIntAt MA ob [] ys sy := bigIntAt_congr hy hobA
    (fun d hd b hb => by
      rw [vectorData_unique hd hdyv] at hb
      exact hfrA b (hdyl b hb) (fun e => (hdy dy hdyv b hb).2 e) (fun d' hd' => by
        rw [vectorData_unique hd' hdxv]; exact fun e => hap dx dy hdxv hdyv b e hb))
  have hdyA : vectorData MA (.loc ob ([] ++ [0])) dy :=
    vectorData_frame hdyv (fun b hb => by simp [Ptr.block] at hb; subst hb; exact hobA)
  -- `other = other.abs()`.
  refine abs_assign_correct ob ys sy MA hwfA hyA (by cxx_omega) _ (fun m4 ya hwfB hnB hyB hwyB hvyB hfrB hfsB => ?_)
  replace hnB : MA.next + 1 ≤ (m4.deallocate MA.next).next := by simpa using hnB
  generalize hMB : m4.deallocate MA.next = MB at hwfB hyB hfrB hfsB hnB
  obtain ⟨da, hdaA⟩ := vectorAt_data hxA.1
  have hdaf := hfsA da hdaA
  have hdal := vectorData_blk_lt hxA.1 hdaA hwfA
  have hnbB : MB.val nb = MA.val nb := hfrB _ (by cxx_omega) hno
    (fun d hd e => by rw [vectorData_unique hd hdyA] at e; exact (hdy dy hdyv nb e).2 rfl)
  have hxB : bigIntAt MB nb [] xa 0 := bigIntAt_congr hxA hnbB
    (fun d hd b hb => by
      rw [vectorData_unique hd hdaA] at hb
      have := hdaf b hb
      exact hfrB b (hdal b hb) (by cxx_omega) (fun d' hd' e => by
        rw [vectorData_unique hd' hdyA] at e; have := hdyl b e; cxx_omega))
  have hdaB : vectorData MB (.loc nb ([] ++ [0])) da :=
    vectorData_frame hdaA (fun b hb => by simp [Ptr.block] at hb; subst hb; exact hnbB)
  obtain ⟨db, hdbB⟩ := vectorAt_data hyB.1
  have hdbf := hfsB db hdbB
  have hdbl := vectorData_blk_lt hyB.1 hdbB hwfB
  -- Back to `m`: the blocks other than the parameters and their old storages are unchanged.
  have hfrAB : ∀ b, b < m.next → b ≠ nb → b ≠ ob → (∀ d, vectorData m (.loc nb ([] ++ [0])) d → d.block ≠ some b) →
      (∀ d, vectorData m (.loc ob ([] ++ [0])) d → d.block ≠ some b) → MB.val b = m.val b := fun b hb h1 h2 h3 h4 => by
    rw [hfrB b (by cxx_omega) h2 (fun d hd => by rw [vectorData_unique hd hdyA]; exact h4 dy hdyv), hfrA b hb h1 h3]
  have hrbB : MB.val rb = m.val rb := hfrAB rb hrb hrn hro (fun d hd e => (hdx d hd rb e).1 rfl)
    (fun d hd e => (hdy d hd rb e).1 rfl)
  have hretB : MB.read (.loc rb rp) = some (.struct [v0, v1]) := by
    rw [Mem.read_of_val_eq hrbB]; exact hret
  have hvx : value xa = (toInt xs sx).natAbs := by rw [hvxA, natAbs_toInt]
  have hvy : value ya = (toInt ys sy).natAbs := by rw [hvyB, natAbs_toInt]
  -- The result frame, from the frame below `MB.next`.
  have hfin : ∀ m' : Mem, (∀ b, b < MB.next → b ≠ rb → b ≠ nb → b ≠ ob → m'.val b = MB.val b) →
      ∀ b, b < m.next → b ≠ rb → b ≠ nb → b ≠ ob →
        (∀ d, vectorData m (.loc nb ([] ++ [0])) d → d.block ≠ some b) →
        (∀ d, vectorData m (.loc ob ([] ++ [0])) d → d.block ≠ some b) → m'.val b = m.val b :=
    fun m' hf b hb h1 h2 h3 h4 h5 => by rw [hf b (by cxx_omega) h1 h2 h3, hfrAB b hb h2 h3 h4 h5]
  refine is_zero_iff_correct nb [] xa 0 MB hxB hwxA _ _ ⟨fun h0 => ?_, fun h0 => ?_⟩
  · -- `number` is zero: the result is `other` (moved).
    have hx0 : value xa = 0 := by simp [toInt] at h0; cxx_omega
    refine wp_consequence (fun _ m' h => ?_) (fun _ _ h => h)
      (ctor_move_paths rb rp ob [] ya 0 MB hwfB hyB v0 v1 hretB hro (fun d hd e => by
        rw [vectorData_unique hd hdbB] at e; have := hdbf _ e; cxx_omega))
    obtain ⟨hz, -, -, -, hfr', hwf', hn', hp', -⟩ := h
    refine ⟨ya, 0, hz, hwyB, ?_, hwf', by cxx_omega, hfin m' (fun b _ h1 _ h3 => hfr' b h1 h3),
      fun q hq => by rw [hp' q hq, Mem.read_of_val_eq hrbB]⟩
    rw [toInt_zero, hvy, Int.natAbs_eq_zero.mp (by cxx_omega : (toInt xs sx).natAbs = 0), Int.gcd_zero_left]
  have hxa0 : value xa ≠ 0 := by simp [toInt] at h0; cxx_omega
  refine is_zero_iff_correct ob [] ya 0 MB hyB hwyB _ _ ⟨fun h1 => ?_, fun h1 => ?_⟩
  · -- `other` is zero: the result is `number` (moved).
    have hy0 : value ya = 0 := by simp [toInt] at h1; cxx_omega
    refine wp_consequence (fun _ m' h => ?_) (fun _ _ h => h)
      (ctor_move_paths rb rp nb [] xa 0 MB hwfB hxB v0 v1 hretB hrn (fun d hd e => by
        rw [vectorData_unique hd hdaB] at e; have := hdaf _ e; cxx_omega))
    obtain ⟨hz, -, -, -, hfr', hwf', hn', hp', -⟩ := h
    refine ⟨xa, 0, hz, hwxA, ?_, hwf', by cxx_omega, hfin m' (fun b _ h1 h2 _ => hfr' b h1 h2),
      fun q hq => by rw [hp' q hq, Mem.read_of_val_eq hrbB]⟩
    rw [toInt_zero, hvx, Int.natAbs_eq_zero.mp (by cxx_omega : (toInt ys sy).natAbs = 0), Int.gcd_zero_right]
  have hya0 : value ya ≠ 0 := by simp [toInt] at h1; cxx_omega
  simp only [Ptr.field_loc, List.nil_append]
  -- The counters `power_of_two_divisor_number` at `MB.next`, `power_of_two_divisor_other` at `MB.next + 1`.
  generalize hM0 : (MB.allocate (Storable.toVal (0#64))).allocate (Storable.toVal (0#64)) = M0
  have hM0n : M0.next = MB.next + 2 := by rw [← hM0]; simp
  have hM0v : ∀ b, b < MB.next → M0.val b = MB.val b := fun b hb => by
    rw [← hM0]; simp [Mem.val_allocate, show b ≠ MB.next by cxx_omega, show b ≠ MB.next + 1 by cxx_omega]
  have hM0wf : M0.wf := by rw [← hM0]; exact Mem.wf_allocate (Mem.wf_allocate hwfB _) _
  have hP0 : M0.read (.loc MB.next []) = some (Storable.toVal (0#64)) := by
    rw [← hM0]; simp [Mem.read_loc, Mem.val_allocate]
  have hP1 : M0.read (.loc (MB.allocate (Storable.toVal (0#64))).next []) = some (Storable.toVal (0#64)) := by
    rw [← hM0]; simp [Mem.read_loc, Mem.val_allocate]
  have hxM0 : bigIntAt M0 nb [] xa 0 := bigIntAt_frame hxB hwfB hM0v
  have hyM0 : bigIntAt M0 ob [] ya 0 := bigIntAt_frame hyB hwfB hM0v
  have hdaM0 : vectorData M0 (.loc nb ([] ++ [0])) da := vectorData_frame' hdaB (by cxx_omega) hM0v
  have hdbM0 : vectorData M0 (.loc ob ([] ++ [0])) db := vectorData_frame' hdbB (by cxx_omega) hM0v
  have hdaM0l : ∀ b, da.block = some b → b < MB.next := fun b hb => by
    have := vectorData_blk_lt hxB.1 hdaB hwfB b hb; cxx_omega
  -- The first trailing-zero loop, over `number`.
  refine wp_vector_begin hxM0.1 _ _ (fun d hd => ?_)
  rw [vectorData_unique hd hdaM0]
  refine wp_vector_end (vectorAt_allocate hxM0.1 hM0wf _) _ _ (fun d' hd' => ?_)
  rw [← vectorData_unique (vectorData_allocate hxM0.1 hM0wf hdaM0 _) hd']
  simp only [List.length_map]
  have hxal : xa.length = xs.length := length_eq_of_val_eq xa xs hwxA.1 hwx.1 hvxA
  have hyal : ya.length = ys.length := length_eq_of_val_eq ya ys hwyB.1 hwy.1 hvyB
  have hWl : ∀ n, n < 2 ^ 53 → W * n < 2 ^ 64 := fun n hn => by
    have : W ≤ 64 := by simp [W, CppType.yabil.bigint.bigint_base_t.width]
    calc W * n ≤ 64 * n := Nat.mul_le_mul_right _ this
      _ < 2 ^ 64 := by cxx_omega
  generalize hMa : M0.allocate (Storable.toVal da) = Ma
  generalize hMb : Ma.allocate (Storable.toVal (da.offset (xa.length : Int))) = Mb
  have hMan : Ma.next = M0.next + 1 := by rw [← hMa]; simp
  have hMbn : Mb.next = M0.next + 2 := by rw [← hMb, ← hMa]; simp
  have hMbv : ∀ b, b < M0.next → Mb.val b = M0.val b := fun b hb => by
    rw [← hMb, ← hMa]; simp [Mem.val_allocate, show b ≠ M0.next by cxx_omega, show b ≠ M0.next + 1 by cxx_omega]
  have hMbwf : Mb.wf := by rw [← hMb, ← hMa]; exact Mem.wf_allocate (Mem.wf_allocate hM0wf _) _
  refine tz_loop_correct da xa M0.next Ma.next MB.next Mb hMbwf (fun hn => vectorAt_arrayAt
      (vectorAt_frame hxM0.1 hM0wf hMbv) (vectorData_frame' hdaM0 (by cxx_omega) hMbv) hn)
    (fun b hb => by have := hdaM0l b hb; cxx_omega) (by cxx_omega) (by cxx_omega) (by cxx_omega) (by rw [hxal]; exact hWl _ hxl)
    (by rw [← hMb, ← hMa]; simp [Mem.read_loc, Mem.val_allocate])
    (by rw [← hMb, ← hMa]; simp [Mem.read_loc, Mem.val_allocate])
    (by rw [Mem.read_of_val_eq (hMbv _ (by cxx_omega))]; exact hP0)
    _ _ (fun M1 c1 hwf1 hn1 hfr1 hbc1 hc1 hdv1 hcl1 => ?_)
  refine ⟨by rw [hfr1 _ (by cxx_omega) (by cxx_omega), ← hMb]; simp [Mem.val_allocate], by
    rw [Mem.val_deallocate, if_neg (by cxx_omega)]; exact hbc1, ?_⟩
  generalize hM2 : (M1.deallocate Ma.next).deallocate M0.next = M2
  have hM2n : M2.next = MB.next + 4 := by rw [← hM2]; simp; cxx_omega
  have hM2v : ∀ b, b < M0.next → b ≠ MB.next → M2.val b = M0.val b := fun b hb hb' => by
    rw [← hM2, Mem.val_deallocate, Mem.val_deallocate, if_neg (by cxx_omega), if_neg (by cxx_omega), hfr1 b (by cxx_omega) hb',
      hMbv b hb]
  have hM2wf : M2.wf := by rw [← hM2]; exact Mem.wf_deallocate (Mem.wf_deallocate hwf1 (by cxx_omega)) (by simp <;> cxx_omega)
  have hM2c : M2.read (.loc MB.next []) = some (Storable.toVal c1) := by
    rw [← hM2, Mem.read_loc, Mem.val_deallocate, Mem.val_deallocate, if_neg (by cxx_omega), if_neg (by cxx_omega),
      ← Mem.read_loc]; exact hc1
  have hM2v' : ∀ b, b < MB.next → M2.val b = MB.val b := fun b hb => by
    rw [hM2v b (by cxx_omega) (by cxx_omega), hM0v b hb]
  have hyM2 : bigIntAt M2 ob [] ya 0 := bigIntAt_frame hyB hwfB hM2v'
  have hdbM2 : vectorData M2 (.loc ob ([] ++ [0])) db := vectorData_frame' hdbB (by cxx_omega) hM2v'
  have hdbM2l : ∀ b, db.block = some b → b < MB.next := fun b hb => by
    have := vectorData_blk_lt hyB.1 hdbB hwfB b hb; cxx_omega
  -- The second trailing-zero loop, over `other`.
  refine wp_vector_begin hyM2.1 _ _ (fun d hd => ?_)
  rw [vectorData_unique hd hdbM2]
  refine wp_vector_end (vectorAt_allocate hyM2.1 hM2wf _) _ _ (fun d' hd' => ?_)
  rw [← vectorData_unique (vectorData_allocate hyM2.1 hM2wf hdbM2 _) hd']
  simp only [List.length_map]
  generalize hMc : M2.allocate (Storable.toVal db) = Mc
  generalize hMd : Mc.allocate (Storable.toVal (db.offset (ya.length : Int))) = Md
  have hMcn : Mc.next = M2.next + 1 := by rw [← hMc]; simp
  have hMdn : Md.next = M2.next + 2 := by rw [← hMd, ← hMc]; simp
  have hMdv : ∀ b, b < M2.next → Md.val b = M2.val b := fun b hb => by
    rw [← hMd, ← hMc]; simp [Mem.val_allocate, show b ≠ M2.next by cxx_omega, show b ≠ M2.next + 1 by cxx_omega]
  have hMdwf : Md.wf := by rw [← hMd, ← hMc]; exact Mem.wf_allocate (Mem.wf_allocate hM2wf _) _
  have hP1' : Md.read (.loc (MB.allocate (Storable.toVal (0#64))).next []) = some (Storable.toVal (0#64)) := by
    rw [Mem.read_of_val_eq (hMdv _ (by simp <;> cxx_omega)), Mem.read_of_val_eq (hM2v _ (by simp <;> cxx_omega) (by simp))]
    exact hP1
  refine tz_loop_correct db ya M2.next Mc.next (MB.allocate (Storable.toVal (0#64))).next Md hMdwf
    (fun hn => vectorAt_arrayAt (vectorAt_frame hyM2.1 hM2wf hMdv) (vectorData_frame' hdbM2 (by cxx_omega) hMdv) hn)
    (fun b hb => by have := hdbM2l b hb; simp; cxx_omega) (by cxx_omega) (by simp <;> cxx_omega) (by simp <;> cxx_omega)
    (by rw [hyal]; exact hWl _ hyl) (by rw [← hMd, ← hMc]; simp [Mem.read_loc, Mem.val_allocate])
    (by rw [← hMd, ← hMc]; simp [Mem.read_loc, Mem.val_allocate]) hP1'
    _ _ (fun M3 c2 hwf3 hn3 hfr3 hbc3 hc3 hdv3 hcl3 => ?_)
  refine ⟨by rw [hfr3 _ (by cxx_omega) (by simp <;> cxx_omega), ← hMd]; simp [Mem.val_allocate], by
    rw [Mem.val_deallocate, if_neg (by cxx_omega)]; exact hbc3, ?_⟩
  generalize hM4 : (M3.deallocate Mc.next).deallocate M2.next = M4
  have hM4n : M4.next = MB.next + 6 := by rw [← hM4]; simp; cxx_omega
  have hM4v : ∀ b, b < MB.next → M4.val b = MB.val b := fun b hb => by
    rw [← hM4, Mem.val_deallocate, Mem.val_deallocate, if_neg (by cxx_omega), if_neg (by cxx_omega),
      hfr3 b (by cxx_omega) (by simp <;> cxx_omega), hMdv b (by cxx_omega), hM2v' b hb]
  have hM4wf : M4.wf := by rw [← hM4]; exact Mem.wf_deallocate (Mem.wf_deallocate hwf3 (by cxx_omega)) (by simp <;> cxx_omega)
  have hM4c1 : M4.read (.loc MB.next []) = some (Storable.toVal c1) := by
    rw [← hM4, Mem.read_loc, Mem.val_deallocate, Mem.val_deallocate, if_neg (by cxx_omega), if_neg (by cxx_omega),
      hfr3 _ (by cxx_omega) (by simp <;> cxx_omega), hMdv _ (by cxx_omega), ← Mem.read_loc]; exact hM2c
  have hM4c2 : M4.read (.loc (MB.allocate (Storable.toVal (0#64))).next []) = some (Storable.toVal c2) := by
    rw [← hM4, Mem.read_loc, Mem.val_deallocate, Mem.val_deallocate, if_neg (by simp <;> cxx_omega),
      if_neg (by simp <;> cxx_omega),
      ← Mem.read_loc]; exact hc3
  rw [wp_min_lessU hM4c1 hM4c2]
  obtain ⟨k, hkM, hkx, hky, hkl⟩ : ∃ k : BitVec 64, M4.read (if c2.toNat < c1.toNat then
      Ptr.loc (MB.allocate (Storable.toVal (0#64))).next [] else Ptr.loc MB.next []) = some (Storable.toVal k) ∧
      2 ^ k.toNat ∣ value xa ∧ 2 ^ k.toNat ∣ value ya ∧ k.toNat ≤ W * xa.length := by
    by_cases hlt : c2.toNat < c1.toNat
    · simp only [hlt, ite_true]
      exact ⟨c2, hM4c2, Nat.dvd_trans (Nat.pow_dvd_pow 2 (by cxx_omega)) hdv1, hdv3, by cxx_omega⟩
    · simp only [hlt, ite_false]
      exact ⟨c1, hM4c1, hdv1, Nat.dvd_trans (Nat.pow_dvd_pow 2 (by cxx_omega)) hdv3, hcl1⟩
  refine ⟨_, hkM, k, Storable.ofVal_toVal _, ?_⟩
  have hxM4 : bigIntAt M4 nb [] xa 0 := bigIntAt_frame hxB hwfB hM4v
  have hyM4 : bigIntAt M4 ob [] ya 0 := bigIntAt_frame hyB hwfB hM4v
  have hdaM4 : vectorData M4 (.loc nb ([] ++ [0])) da := vectorData_frame' hdaB (by cxx_omega) hM4v
  have hdbM4 : vectorData M4 (.loc ob ([] ++ [0])) db := vectorData_frame' hdbB (by cxx_omega) hM4v
  have hdbl' : ∀ b, db.block = some b → MA.next < b ∧ b < MB.next := fun b hb => ⟨hdbf b hb, hdbl b hb⟩
  have hdal' : ∀ b, da.block = some b → m.next < b ∧ b < MA.next := fun b hb => ⟨hdaf b hb, hdal b hb⟩
  -- `number >>= k`.
  refine wp_consequence (fun _ M5 h => ?_) (fun _ _ h => h.elim)
    (shrAssign_correct nb [] xa 0 k M4 hM4wf hxM4 (Or.inl rfl) (by cxx_omega))
  obtain ⟨-, xb, sxb, hxb5, hwxb, hvxb, hwf5, hn5, hd5, hfr5, -⟩ := h
  simp only [show ¬((0 : BitVec 8) = 1) from by decide, ite_false] at hvxb
  have hsxb : sxb = 0 := sign_zero_of_nonneg xb sxb hwxb (by rw [hvxb]; exact Int.natCast_nonneg _)
  subst hsxb
  rw [toInt_zero] at hvxb
  have hvxb' : value xb = value xa / 2 ^ k.toNat := by exact_mod_cast hvxb
  have hdaM5 := hd5 da hdaM4
  have hyM5 : bigIntAt M5 ob [] ya 0 := bigIntAt_congr hyM4
    (hfr5 ob (by cxx_omega) (Ne.symm hno) (fun d hd => by
      rw [vectorData_unique hd hdaM4]; exact fun e => by have := hdal' ob e; cxx_omega))
    (fun d hd b hb => by
      rw [vectorData_unique hd hdbM4] at hb
      have := hdbl' b hb
      exact hfr5 b (by cxx_omega) (by cxx_omega) (fun d' hd' => by
        rw [vectorData_unique hd' hdaM4]; exact fun e => by have := hdal' b e; cxx_omega))
  have hdbM5 : vectorData M5 (.loc ob ([] ++ [0])) db :=
    vectorData_frame hdbM4 (fun b hb => by
      simp [Ptr.block] at hb; subst hb
      exact hfr5 ob (by cxx_omega) (Ne.symm hno) (fun d hd => by
        rw [vectorData_unique hd hdaM4]; exact fun e => by have := hdal' ob e; cxx_omega))
  -- `other >>= k`.
  refine wp_consequence (fun _ M6 h => ?_) (fun _ _ h => h.elim)
    (shrAssign_correct ob [] ya 0 k M5 hwf5 hyM5 (Or.inl rfl) (by cxx_omega))
  obtain ⟨-, yb, syb, hyb6, hwyb, hvyb, hwf6, hn6, hd6, hfr6, -⟩ := h
  simp only [show ¬((0 : BitVec 8) = 1) from by decide, ite_false] at hvyb
  have hsyb : syb = 0 := sign_zero_of_nonneg yb syb hwyb (by rw [hvyb]; exact Int.natCast_nonneg _)
  subst hsyb
  rw [toInt_zero] at hvyb
  have hvyb' : value yb = value ya / 2 ^ k.toNat := by exact_mod_cast hvyb
  have hdbM6 := hd6 db hdbM5
  have hnb6 : M6.val nb = M5.val nb := hfr6 nb (by cxx_omega) hno (fun d hd => by
    rw [vectorData_unique hd hdbM5]; exact fun e => by have := hdbl' nb e; cxx_omega)
  have hdaM6 : vectorData M6 (.loc nb ([] ++ [0])) da :=
    vectorData_frame hdaM5 (fun b hb => by simp [Ptr.block] at hb; subst hb; exact hnb6)
  have hxb6 : bigIntAt M6 nb [] xb 0 := bigIntAt_congr hxb5 hnb6 (fun d hd b hb => by
    rw [vectorData_unique hd hdaM5] at hb
    have := hdal' b hb
    exact hfr6 b (by cxx_omega) (by cxx_omega) (fun d' hd' => by
      rw [vectorData_unique hd' hdbM5]; exact fun e => by have := hdbl' b e; cxx_omega))
  -- Back to `m` from `M6`, and the counters.
  have hfrm6 : ∀ b, b < m.next → b ≠ nb → b ≠ ob → (∀ d, vectorData m (.loc nb ([] ++ [0])) d → d.block ≠ some b) →
      (∀ d, vectorData m (.loc ob ([] ++ [0])) d → d.block ≠ some b) → M6.val b = m.val b :=
    fun b hb h1 h2 h3 h4 => by
      rw [hfr6 b (by cxx_omega) h2 (fun d hd => by
          rw [vectorData_unique hd hdbM5]; exact fun e => by have := hdbl' b e; cxx_omega),
        hfr5 b (by cxx_omega) h1 (fun d hd => by
          rw [vectorData_unique hd hdaM4]; exact fun e => by have := hdal' b e; cxx_omega),
        hM4v b (by cxx_omega), hfrAB b hb h1 h2 h3 h4]
  have hkeep6 : ∀ b, MB.next ≤ b → b < M4.next → M6.val b = M4.val b := fun b h1 h2 => by
    rw [hfr6 b (by cxx_omega) (by cxx_omega) (fun d hd => by
        rw [vectorData_unique hd hdbM5]; exact fun e => by have := hdbl' b e; cxx_omega),
      hfr5 b (by cxx_omega) (by cxx_omega) (fun d hd => by
        rw [vectorData_unique hd hdaM4]; exact fun e => by have := hdal' b e; cxx_omega)]
  generalize hP1e : (MB.allocate (Storable.toVal (0#64))).next = P1 at hM4c2
  have hP1 : P1 = MB.next + 1 := by rw [← hP1e]; simp
  have hc1M6 : (M6.val MB.next).isSome = true := by rw [hkeep6 _ (by cxx_omega) (by cxx_omega)]; exact Mem.val_isSome_of_read hM4c1
  have hc2M6 : (M6.val P1).isSome = true := by rw [hkeep6 _ (by cxx_omega) (by cxx_omega)]; exact Mem.val_isSome_of_read hM4c2
  have hxbl : xb.length ≤ xa.length :=
    length_le_of_value_le xb xa hwxb.1 (by rw [hvxb']; exact Nat.div_le_self _ _)
  have hybl : yb.length ≤ ya.length :=
    length_le_of_value_le yb ya hwyb.1 (by rw [hvyb']; exact Nat.div_le_self _ _)
  have hkW : k.toNat / W ≤ xa.length := Nat.div_le_of_le_mul hkl
  -- The value of the result.
  have hres : ∀ G : List (BitVec W), value G = Nat.gcd (value xb) (value yb) →
      ((value G : Int) * 2 ^ k.toNat = ((Int.gcd (toInt xs sx) (toInt ys sy) : Nat) : Int)) := fun G hG => by
    rw [hG, hvxb', hvyb', show Int.gcd (toInt xs sx) (toInt ys sy) = Nat.gcd (value xa) (value ya) by
      rw [hvx, hvy]; rfl, ← gcd_div_pow _ _ _ hkx hky]
    simp [Int.natCast_mul, Int.natCast_pow]
  -- The Euclid loop and the shift back, shared by the two slow paths.
  have hloop : ∀ M : Mem, M.wf → M6.next ≤ M.next → (∀ b, b < M6.next → M.val b = M6.val b) →
      wp (forIn forever PUnit.unit fun _ _ => do
          let t44 ← Cpp.yabil.bigint.BigInt.is_zero (Ptr.loc ob [])
          if (!t44) = false then pure (ForInStep.done PUnit.unit)
            else do
              let t45 ← alloc CppClass.std.tuple_ref_yabil__bigint__BigInt_ref_yabil__bigint__BigInt.indeterminate
              store (t45.field 0) (Ptr.loc nb [])
              store (t45.field 1) (Ptr.loc ob [])
              let t46 ← alloc CppClass.std.«pair<yabil::bigint::BigInt, yabil::bigint::BigInt>».indeterminate
              let t48 ← alloc CppClass.yabil.bigint.BigInt.indeterminate
              onThrow (Cpp.yabil.bigint.BigInt.«operator%(const BigInt &) const» (Ptr.loc nb []) (Ptr.loc ob [])
                  t48) (do
                free t48
                free t46
                free t45)
              Cpp.std.«make_pair<yabil::bigint::BigInt &, yabil::bigint::BigInt>» (Ptr.loc ob []) t48 t46
              let t50 ← load (t45.field 0)
              let t51 ← load (t45.field 1)
              let _ ← Cpp.yabil.bigint.BigInt.«operator=(BigInt &&)» t50 (t46.field 0)
              let _ ← Cpp.yabil.bigint.BigInt.«operator=(BigInt &&)» t51 (t46.field 1)
              Cpp.std.«pair<yabil::bigint::BigInt, yabil::bigint::BigInt>».dtor t46
              free t46
              Cpp.yabil.bigint.BigInt.dtor t48
              free t48
              free t45
              pure (ForInStep.yield PUnit.unit))
        (fun _ m' => wp (Cpp.yabil.bigint.BigInt.«operator<<» (Ptr.loc nb []) k (Ptr.loc rb rp))
          (fun _ m' => (m'.val P1).isSome = true ∧ ((m'.deallocate P1).val MB.next).isSome = true ∧
            ∃ zs sz, bigIntAt ((m'.deallocate P1).deallocate MB.next) rb rp zs sz ∧ WellFormed zs sz ∧
              toInt zs sz = ↑((toInt xs sx).gcd (toInt ys sy)) ∧ ((m'.deallocate P1).deallocate MB.next).wf ∧
              m.next ≤ ((m'.deallocate P1).deallocate MB.next).next ∧
              (∀ b, b < m.next → b ≠ rb → b ≠ nb → b ≠ ob →
                (∀ d, vectorData m (.loc nb ([] ++ [0])) d → d.block ≠ some b) →
                (∀ d, vectorData m (.loc ob ([] ++ [0])) d → d.block ≠ some b) →
                ((m'.deallocate P1).deallocate MB.next).val b = m.val b) ∧
              (∀ q, PathDisjoint rp q → ((m'.deallocate P1).deallocate MB.next).read (.loc rb q) = m.read (.loc rb q)))
          (fun _ m' => (m'.val P1).isSome = true ∧ ((m'.deallocate P1).val MB.next).isSome = true ∧ False) m')
        (fun _ m' => (m'.val P1).isSome = true ∧ ((m'.deallocate P1).val MB.next).isSome = true ∧ False) M := by
    intro M hwfM hnM hfrM
    have hxM : bigIntAt M nb [] xb 0 := bigIntAt_frame hxb6 hwf6 hfrM
    have hyM : bigIntAt M ob [] yb 0 := bigIntAt_frame hyb6 hwf6 hfrM
    have hdaM : vectorData M (.loc nb ([] ++ [0])) da := vectorData_frame' hdaM6 (by cxx_omega) hfrM
    have hdbM : vectorData M (.loc ob ([] ++ [0])) db := vectorData_frame' hdbM6 (by cxx_omega) hfrM
    refine euclid_loop_correct nb ob xb yb M hwfM hxM hyM hwxb hwyb (by cxx_omega) (by cxx_omega) hno
      (fun d hd b hb => by rw [vectorData_unique hd hdaM] at hb; have := hdal' b hb; cxx_omega)
      (fun d hd b hb => by rw [vectorData_unique hd hdbM] at hb; have := hdbl' b hb; cxx_omega)
      (fun d0 d1 h0 h1 b hb => by
        rw [vectorData_unique h0 hdaM] at hb; rw [vectorData_unique h1 hdbM]
        intro e; have := hdal' b hb; have := hdbl' b e; cxx_omega)
      _ _ (fun mc G hwfc hnc hGc hwG hvG hGl hfrc hsGc => ?_)
    have hnotda : ∀ b, b < MB.next → b < m.next ∨ MA.next ≤ b →
        (∀ d, vectorData M (.loc nb ([] ++ [0])) d → d.block ≠ some b) := fun b _ hb d hd => by
      rw [vectorData_unique hd hdaM]; intro e; have := hdal' b e; cxx_omega
    have hrbc : mc.val rb = m.val rb := by
      rw [hfrc rb (by cxx_omega) hrn hro (hnotda rb (by cxx_omega) (Or.inl hrb))
        (fun d hd => by rw [vectorData_unique hd hdbM]; intro e; have := hdbl' rb e; cxx_omega),
        hfrM rb (by cxx_omega), hfrm6 rb hrb hrn hro (fun d hd e => (hdx d hd rb e).1 rfl)
          (fun d hd e => (hdy d hd rb e).1 rfl)]
    have hretc : mc.read (.loc rb rp) = some (.struct [v0, v1]) := by
      rw [Mem.read_of_val_eq hrbc]; exact hret
    have hrsx : ∀ d, vectorData mc (.loc nb ([] ++ [0])) d → d.block ≠ some rb := fun d hd e => by
      rcases (hsGc d hd rb e).2.2 with ⟨d0, hd0, e0⟩ | ⟨d0, hd0, e0⟩ | hle
      · rw [vectorData_unique hd0 hdaM] at e0; have := hdal' rb e0; cxx_omega
      · rw [vectorData_unique hd0 hdbM] at e0; have := hdbl' rb e0; cxx_omega
      · cxx_omega
    refine wp_consequence (fun _ m' h => ?_) (fun _ _ h => h.elim)
      (shl_correct nb [] rb rp G 0 k mc hwfc hGc (Or.inl rfl) (by cxx_omega) v0 v1 hretc hrn hrsx)
    obtain ⟨zs, sz, hz, hwz, hvz, -, hk', hfs', hp'⟩ := h
    have hwf' := hk'.wf
    have hn' := hk'.next_le
    have hfr' := hk'.val
    have hkeep : ∀ b, b < M6.next → b ≠ rb → b ≠ nb → b ≠ ob → (b < m.next ∨ MA.next ≤ b) →
        (∀ d, vectorData M (.loc ob ([] ++ [0])) d → d.block ≠ some b) → m'.val b = M6.val b :=
      fun b h1 h2 h3 h4 h5 h6 => by
        rw [hfr' b (by cxx_omega) h2, hfrc b (by cxx_omega) h3 h4 (fun d hd => by
          rw [vectorData_unique hd hdaM]; intro e; have := hdal' b e; cxx_omega) h6, hfrM b h1]
    have hdbne : ∀ b, MB.next ≤ b → ∀ d, vectorData M (.loc ob ([] ++ [0])) d → d.block ≠ some b :=
      fun b hb d hd => by rw [vectorData_unique hd hdbM]; intro e; have := hdbl' b e; cxx_omega
    refine ⟨?_, ?_, zs, sz, ?_, hwz, ?_, Mem.wf_deallocate (Mem.wf_deallocate hwf' (by cxx_omega)) (by simp; cxx_omega),
      by simp; cxx_omega, fun b hb h1 h2 h3 h4 h5 => ?_, fun q hq => by
        rw [Mem.read_deallocate_other (by cxx_omega), Mem.read_deallocate_other (by cxx_omega), hp' q hq,
          Mem.read_of_val_eq hrbc]⟩
    · rw [hkeep P1 (by cxx_omega) (by cxx_omega) (by cxx_omega) (by cxx_omega) (Or.inr (by cxx_omega)) (hdbne P1 (by cxx_omega))]
      exact hc2M6
    · rw [Mem.val_deallocate_ne (by cxx_omega), hkeep _ (by cxx_omega) (by cxx_omega) (by cxx_omega) (by cxx_omega) (Or.inr (by cxx_omega))
        (hdbne _ (by cxx_omega))]
      exact hc1M6
    · exact bigIntAt_congr hz (by rw [Mem.val_deallocate_ne (by cxx_omega), Mem.val_deallocate_ne (by cxx_omega)])
        (fun d hd b hb => by
          have := hfs' d hd b hb
          rw [Mem.val_deallocate_ne (by cxx_omega), Mem.val_deallocate_ne (by cxx_omega)])
    · rw [hvz, toInt_zero]; exact hres G hvG
    · rw [Mem.val_deallocate_ne (by cxx_omega), Mem.val_deallocate_ne (by cxx_omega), hkeep b (by cxx_omega) h1 h2 h3 (Or.inl hb)
        (fun d hd => by rw [vectorData_unique hd hdbM]; intro e; have := hdbl' b e; cxx_omega)]
      exact hfrm6 b hb h2 h3 h4 h5
  -- `if (number.is<int64_t>() && other.is<int64_t>())`.
  refine is_int64_correct nb [] xb 0 M6 hxb6 hwxb hwf6 (hWl _ (by cxx_omega)) _ _
    (fun M7 r hwf7 hfr7 hn7 hr => ⟨fun ht => ?_, fun _ => hloop M7 hwf7 hn7 hfr7⟩)
  have hyb7 := bigIntAt_frame hyb6 hwf6 hfr7
  refine is_int64_correct ob [] yb 0 M7 hyb7 hwyb hwf7 (hWl _ (by cxx_omega)) _ _
    (fun M8 r' hwf8 hfr8 hn8 hr' => ⟨fun ht' => ?_, fun _ => hloop M8 hwf8 (by cxx_omega)
      (fun b hb => by rw [hfr8 b (by cxx_omega), hfr7 b hb])⟩)
  -- The fast path: `std::gcd` of the two `int64_t`s, shifted back.
  have hfr86 : ∀ b, b < M6.next → M8.val b = M6.val b := fun b hb => by rw [hfr8 b (by cxx_omega), hfr7 b hb]
  have hxb8 := bigIntAt_frame hxb6 hwf6 hfr86
  have hyb8 := bigIntAt_frame hyb6 hwf6 hfr86
  have hix := hr.mp ht
  have hiy := hr'.mp ht'
  have hix' : value xb < 2 ^ 63 := by have := hix.2; rw [toInt_zero] at this; cxx_omega
  have hiy' : value yb < 2 ^ 63 := by have := hiy.2; rw [toInt_zero] at this; cxx_omega
  refine to_int64_correct nb [] xb 0 _ (bigIntAt_frame hxb8 hwf8 (fun b hb => Mem.val_allocate_ne (Nat.ne_of_lt hb))) hwxb _ _ ?_
  refine to_int64_correct ob [] yb 0 _ (bigIntAt_frame hyb8 hwf8 (fun b hb => Mem.val_allocate_ne (Nat.ne_of_lt hb))) hwyb _ _ ?_
  rw [toInt_ofInt_i64 _ hix, toInt_ofInt_i64 _ hiy, toInt_zero, toInt_zero, Int.natAbs_natCast, Int.natAbs_natCast]
  refine ⟨⟨(numeric.representable_true_iff _ _).mpr hix', (numeric.representable_true_iff _ _).mpr hiy'⟩, ?_⟩
  have hxb0 : value xb ≠ 0 := by
    rw [hvxb']; intro e
    have := Nat.div_mul_cancel hkx
    rw [e, Nat.zero_mul] at this; exact hxa0 this.symm
  have hg : Nat.gcd (value xb) (value yb) ≤ value xb := Nat.gcd_le_left _ (Nat.pos_of_ne_zero hxb0)
  have hrM8 : M8.read (.loc rb rp) = some (.struct [v0, v1]) := by
    rw [Mem.read_of_val_eq (hfr86 rb (by cxx_omega)), Mem.read_of_val_eq (hfrm6 rb hrb hrn hro
      (fun d hd e => (hdx d hd rb e).1 rfl) (fun d hd e => (hdy d hd rb e).1 rfl))]; exact hret
  -- The temporary `BigInt(std::gcd(..))` at `M8.next`.
  refine wp_consequence (fun _ M9 h => ?_) (fun _ _ h => h.elim)
    (ctor_int64_correct M8.next [] _ _ (Mem.wf_allocate hwf8 _) _ _
      (by simp [Mem.read_loc, Mem.val_allocate, CppClass.yabil.bigint.BigInt.indeterminate]; exact ⟨rfl, rfl⟩))
  obtain ⟨ts, st, ht9, hwt, htt, hwf9, hn9, hfr9, hfs9, -⟩ := h
  simp only [Mem.allocate_next] at hn9 hfr9 hfs9
  rw [BitVec.toInt_eq_toNat_of_lt (by rw [BitVec.toNat_ofNat]; cxx_omega), BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by cxx_omega)] at htt
  have hst : st = 0 := sign_zero_of_nonneg ts st hwt (by rw [htt]; exact Int.natCast_nonneg _)
  subst hst
  rw [toInt_zero] at htt
  have hvts : value ts = Nat.gcd (value xb) (value yb) := by exact_mod_cast htt
  have htsl : ts.length ≤ xb.length := length_le_of_value_le ts xb hwt.1 (by cxx_omega)
  have hfr98 : ∀ b, b < M8.next → M9.val b = M8.val b := fun b hb => by
    rw [hfr9 b (by cxx_omega) (by cxx_omega)]; simp [Mem.val_allocate, show b ≠ M8.next by cxx_omega]
  obtain ⟨dt, hdt⟩ := vectorAt_data ht9.1
  have hdtb : ∀ b, dt.block = some b → M8.next + 1 ≤ b ∧ b < M9.next := fun b hb =>
    ⟨hfs9 dt hdt b hb, vectorData_blk_lt ht9.1 hdt hwf9 b hb⟩
  -- `temp << k` into the result.
  refine wp_consequence (fun _ M10 h => ?_) (fun _ _ h => h.elim)
    (shl_correct M8.next [] rb rp ts 0 k M9 hwf9 ht9 (Or.inl rfl) (by cxx_omega) v0 v1
      (by rw [Mem.read_of_val_eq (hfr98 rb (by cxx_omega))]; exact hrM8) (by cxx_omega)
      (fun d hd e => by rw [vectorData_unique hd hdt] at e; have := hdtb rb e; cxx_omega))
  obtain ⟨zs, sz, hz, hwz, hvz, ht10, hk10, hfs10, hp10⟩ := h
  have hwf10 := hk10.wf
  have hn10 := hk10.next_le
  have hfr10 := hk10.val
  have hdt10 : vectorData M10 (.loc M8.next ([] ++ [0])) dt :=
    vectorData_frame hdt (fun b hb => by simp [Ptr.block] at hb; subst hb; exact hfr10 _ (by cxx_omega) (by cxx_omega))
  -- `~BigInt()` of the temporary and its free.
  refine wp_consequence (fun _ m11 h => ⟨h.1, ?_⟩) (fun _ _ h => h)
    (dtor_free_temp hwf10 ht10 (fun d hd e => by rw [vectorData_unique hd hdt10] at e; have := hdtb _ e; cxx_omega)
      (fun M => M.wf ∧ M.next = M10.next ∧ ∀ b, b ≠ M8.next →
        (∀ d, vectorData M10 (.loc M8.next ([] ++ [0])) d → d.block ≠ some b) → M.val b = M10.val b) _
      (fun M a b c => ⟨a, b, c⟩))
  obtain ⟨hwf11, hn11, hfr11⟩ := h.2
  generalize hM11 : m11.deallocate M8.next = M11 at hwf11 hn11 hfr11
  have hnot : ∀ b, b < M8.next ∨ M9.next ≤ b → ∀ d, vectorData M10 (.loc M8.next ([] ++ [0])) d → d.block ≠ some b :=
    fun b hb d hd => by rw [vectorData_unique hd hdt10]; intro e; have := hdtb b e; cxx_omega
  have hkeepF : ∀ b, b < M6.next → b ≠ rb → M11.val b = M6.val b := fun b hb h1 => by
    rw [hfr11 b (by cxx_omega) (hnot b (Or.inl (by cxx_omega))), hfr10 b (by cxx_omega) h1, hfr98 b (by cxx_omega), hfr86 b hb]
  refine ⟨?_, ?_, zs, sz, ?_, hwz, ?_, Mem.wf_deallocate (Mem.wf_deallocate hwf11 (by cxx_omega)) (by simp; cxx_omega),
    by simp; cxx_omega, fun b hb h1 h2 h3 h4 h5 => ?_, fun q hq => by
      rw [Mem.read_deallocate_other (by cxx_omega), Mem.read_deallocate_other (by cxx_omega),
        Mem.read_of_val_eq (hfr11 rb (by cxx_omega) (hnot rb (Or.inl (by cxx_omega)))),
        hp10 q hq, Mem.read_of_val_eq (hfr98 rb (by cxx_omega)), Mem.read_of_val_eq (hfr86 rb (by cxx_omega)),
        Mem.read_of_val_eq (hfrm6 rb hrb hrn hro (fun d hd e => (hdx d hd rb e).1 rfl)
          (fun d hd e => (hdy d hd rb e).1 rfl))]⟩
  · rw [hkeepF P1 (by cxx_omega) (by cxx_omega)]; exact hc2M6
  · rw [Mem.val_deallocate_ne (by cxx_omega), hkeepF _ (by cxx_omega) (by cxx_omega)]; exact hc1M6
  · exact bigIntAt_congr hz (by
        rw [Mem.val_deallocate_ne (by cxx_omega), Mem.val_deallocate_ne (by cxx_omega), hfr11 rb (by cxx_omega) (hnot rb (Or.inl (by cxx_omega)))])
      (fun d hd b hb => by
        have := hfs10 d hd b hb
        rw [Mem.val_deallocate_ne (by cxx_omega), Mem.val_deallocate_ne (by cxx_omega), hfr11 b (by cxx_omega) (hnot b (Or.inr this))])
  · rw [hvz, toInt_zero]; exact hres ts hvts
  · rw [Mem.val_deallocate_ne (by cxx_omega), Mem.val_deallocate_ne (by cxx_omega), hkeepF b (by cxx_omega) h1]
    exact hfrm6 b hb h2 h3 h4 h5

end GcdProofs
