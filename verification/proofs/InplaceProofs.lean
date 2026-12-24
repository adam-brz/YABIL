/-
Proofs about `impl::inplace_plain_add` and `impl::inplace_plain_sub` (libs/bigint/src/impl/Arithmetic.cpp:69-97), the
in-place addition and subtraction `operator+=` and `operator-=` use, for 64- and 32-bit limbs: `add_arrays` or
`sub_arrays` with the result written over the vector, then `remove_trailing_zeros`.
-/
import Gen.Bigint
import CxxTactic
import OperatorPlusProofs

open Cxx CxxStd
namespace InplaceProofs
open ArrayAddSubProofs BigIntBasics Limbs OperatorPlusProofs

/-- Limbs whose top one is 0 plus limbs that are fewer: the sum fits in as many limbs. -/
theorem sum_fits (xs ys : List (BitVec W)) (hlast : xs.getLast? = some 0) (hyx : ys.length < xs.length) :
    value xs + value ys < 2 ^ (W * xs.length) := by
  obtain ⟨n, hn⟩ : ∃ n, xs.length = n + 1 := ⟨xs.length - 1, by cxx_omega⟩
  have hxl : xs[n]'(by cxx_omega) = 0 := by
    have hne : xs ≠ [] := fun h => by simp [h] at hn
    rw [List.getLast?_eq_some_getLast hne, List.getLast_eq_getElem] at hlast
    simp only [hn, Nat.add_sub_cancel, Option.some.injEq] at hlast; exact hlast
  have h1 := value_eq_take_last xs n hn
  rw [hxl] at h1
  have h2 := value_lt (xs.take n)
  have h3 := value_lt ys
  rw [List.length_take, Nat.min_eq_left (by cxx_omega)] at h2
  have h4 : 2 ^ (W * ys.length) ≤ 2 ^ (W * n) := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by cxx_omega))
  have h5 : 2 ^ (W * xs.length) = 2 ^ (W * n) * 2 ^ W := by rw [hn, Nat.mul_succ, Nat.pow_add]
  have h6 := two_le_pow W_pos
  simp at h1
  rw [h5]
  have : 2 ^ (W * n) * 2 ≤ 2 ^ (W * n) * 2 ^ W := Nat.mul_le_mul_left _ h6
  cxx_omega

/-- Limbs whose top one is 0, added to themselves: the sum fits in as many limbs. -/
theorem self_sum_fits (xs : List (BitVec W)) (hlast : xs.getLast? = some 0) :
    value xs + value xs < 2 ^ (W * xs.length) := by
  have hne : xs ≠ [] := by rintro rfl; simp at hlast
  have hxpos : 0 < xs.length := by cases xs with | nil => exact absurd rfl hne | cons _ _ => simp
  obtain ⟨n, hn⟩ : ∃ n, xs.length = n + 1 := ⟨xs.length - 1, by cxx_omega⟩
  have hxl : xs[n]'(by cxx_omega) = 0 := by
    rw [List.getLast?_eq_some_getLast hne, List.getLast_eq_getElem] at hlast
    simp only [hn, Nat.add_sub_cancel, Option.some.injEq] at hlast; exact hlast
  have h1 := value_eq_take_last xs n hn
  rw [hxl] at h1
  have h2 := value_lt (xs.take n)
  rw [List.length_take, Nat.min_eq_left (by cxx_omega)] at h2
  have h5 : 2 ^ (W * xs.length) = 2 ^ (W * n) * 2 ^ W := by rw [hn, Nat.mul_succ, Nat.pow_add]
  have h6 := two_le_pow W_pos
  simp at h1
  rw [h5]
  have : 2 ^ (W * n) * 2 ≤ 2 ^ (W * n) * 2 ^ W := Nat.mul_le_mul_left _ h6
  cxx_omega

/-! ## The array loops with all three arrays the same (`x += x`, `x -= x`) -/

/-- The state of both loops of `add_arrays_with_carry(a, …, a, …, a, c)` (one array for both operands and the result)
after `i` limbs: `a` holds `out`, equal to the old `la` from `i` on (each limb is read twice before it is written),
`out[0..i) + carry · 2^(W·i) = 2 · a[0..i) + c`, and the array of `a`'s block `rk` has the length it has in `m0`. -/
def AddInvSelf (m0 : Mem) (ib rk : Nat) (a : Ptr) (la : List (BitVec W)) (c0 : BitVec W) (lo hi : Nat)
    (cy : BitVec W) (m : Mem) : Prop :=
  ∃ i : BitVec 64, m.read (.loc ib []) = some (.bv 64 i) ∧ lo ≤ i.toNat ∧ i.toNat ≤ hi ∧ cy.toNat ≤ 1 ∧
    ∃ out : List (BitVec W), elemsAt m a out ∧ out.length = la.length ∧ out.drop i.toNat = la.drop i.toNat ∧
      value (out.take i.toNat) + 2 ^ (W * i.toNat) * cy.toNat =
        value (la.take i.toNat) + value (la.take i.toNat) + c0.toNat ∧
      ∀ es, m0.val rk = some (.array es) → ∃ es', m.val rk = some (.array es') ∧ es'.length = es.length

/-- **`add_arrays_with_carry(a, n, a, n, a, carry)`**, both operands and the result the same array: when `2·a + carry`
fits in `n` limbs, `a` ends up holding it; the memory is kept but for `a`'s block `rk`, whose array keeps its
length. -/
theorem add_arrays_with_carry_self_correct (a : Ptr) (la : List (BitVec W)) (na : BitVec 64) (c : BitVec W) (m : Mem)
    (hwf : m.wf) (ha : elemsAt m a la) (hla : la.length = na.toNat) (hc : c.toNat ≤ 1)
    (hfit : value la + value la + c.toNat < 2 ^ (W * la.length)) (rk : Nat) (hrk : ∀ b, a.block = some b → b = rk) :
    wpOk (Cpp.yabil.bigint.arithmetic.add_arrays_with_carry a na a na a c) (fun _ m' =>
      ∃ out : List (BitVec W), elemsAt m' a out ∧ out.length = na.toNat ∧
        value out = value la + value la + c.toNat ∧ KeepsExcept (· = rk) m m' ∧
        (∀ es, m.val rk = some (.array es) → ∃ es', m'.val rk = some (.array es') ∧ es'.length = es.length)) m := by
  cxx_vcgen [Cpp.yabil.bigint.arithmetic.add_arrays_with_carry]
  have hule : na.ule na = true := by simp [BitVec.ule]
  simp only [hule]
  refine ⟨fun _ => ?_, fun h => by simp at h⟩
  obtain ⟨m1, hw1⟩ := Mem.write_exists (m.allocate Val.indeterminate) m.next [] (Storable.toVal (0#64))
    Val.indeterminate (by simp [Mem.read_loc])
  refine ⟨m1, hw1, ?_⟩
  have hnext : ∀ {p : Ptr} {l : List (BitVec W)}, elemsAt m p l → 0 < l.length → p.block ≠ some m.next :=
    fun h => h.block_ne_next hwf
  have hm1 : ∀ {p : Ptr} {l : List (BitVec W)}, elemsAt m p l → elemsAt m1 p l := fun h =>
    elemsAt.write_other_block (fun hl => arrayAt_allocate (h hl) hwf _) m.next [] _ hw1 (hnext h)
  have hi1 : m1.read (.loc m.next []) = some (.bv 64 0) := Mem.read_write_same _ _ _ _ _ hw1
  have hk1 : Keeps m m1 := by cxx_kept
  have hl1 : ∀ es, m.val rk = some (.array es) → ∃ es', m1.val rk = some (.array es') ∧ es'.length = es.length :=
    fun es h => ⟨es, by rw [hk1.val rk (Mem.blk_lt_of_val hwf h)]; exact h, rfl⟩
  have hfree : ∀ M : Mem,
      (∀ es, m.val rk = some (.array es) → ∃ es', M.val rk = some (.array es') ∧ es'.length = es.length) →
      ∀ es, m.val rk = some (.array es) → ∃ es', (M.deallocate m.next).val rk = some (.array es') ∧
        es'.length = es.length := fun M hM es h => by
    obtain ⟨es', h', hl'⟩ := hM es h
    exact ⟨es', by rw [Mem.val_deallocate_ne (by have := Mem.blk_lt_of_val hwf h; cxx_omega)]; exact h', hl'⟩
  have hnil : ∀ M : Mem, elemsAt M a ([] : List (BitVec W)) := fun _ h => absurd h (by simp)
  apply wp_forever_rel (KeepsExcept (fun b => b = rk ∨ b = m.next)) (fun h₁ h₂ => h₁.trans h₂ fun _ _ h => h) _ _
    (fun ⟨cy⟩ => AddInvSelf m m.next rk a la c 0 na.toNat cy) (fun _ m' => na.toNat - cnt m' m.next) _ _ _ (KeepsExcept.refl _ hk1.wf)
  · exact ⟨0, hi1, by simp, by simp, hc, la, hm1 ha, rfl, rfl, by simp [value], hl1⟩
  · rintro ⟨cy⟩ m' ⟨i, hi, hlo, hhi, hcy, out, ha', hlen, hdrop, hsum, hl'⟩ hR
    cxx_vcgen
    have hnl := na.isLt
    refine ⟨_, hi, i, by simp, fun hge => ?_, fun hlt => ?_⟩
    · have hin : i.toNat = na.toNat := by simp [BitVec.ult] at hge; cxx_omega
      refine ⟨KeepsExcept.refl _ hR.wf, fun hR1 => ?_⟩
      apply wp_forever_rel (KeepsExcept (fun b => b = rk ∨ b = m.next)) (fun h₁ h₂ => h₁.trans h₂ fun _ _ h => h) _ _
        (fun ⟨cy⟩ => AddInvSelf m m.next rk a la c na.toNat na.toNat cy) (fun _ m' => na.toNat - cnt m' m.next) _ _ _
        (KeepsExcept.refl _ hR1.wf)
      · exact ⟨i, hi, by cxx_omega, by cxx_omega, hcy, out, ha', hlen, hdrop, hsum, hl'⟩
      · rintro ⟨cy⟩ m' ⟨i, hi, hlo, hhi, hcy, out, ha', hlen, hdrop, hsum, hl'⟩ hR2
        cxx_vcgen
        refine ⟨_, hi, i, by simp, fun hge => ?_, fun hlt => ?_⟩
        · have hin : i.toNat = na.toNat := by cxx_omega
          rw [hin, ← hla, List.take_of_length_le (Nat.le_refl _),
            List.take_of_length_le (by cxx_omega : out.length ≤ la.length)] at hsum
          have hsome := Mem.val_isSome_of_read hi
          have hc0 : cy = 0 := by
            rcases Nat.eq_zero_or_pos cy.toNat with h | h
            · exact BitVec.eq_of_toNat_eq (by simpa using h)
            · have := Nat.le_mul_of_pos_right (2 ^ (W * la.length)) h
              cxx_omega
          subst hc0
          refine ⟨KeepsExcept.refl _ hR2.wf, fun hR3 => ⟨fun hne => by simp at hne, fun _ => ?_⟩⟩
          refine ⟨hsome, out, ha'.deallocate _ (fun h => hnext ha (by cxx_omega)), by cxx_omega, by simpa using hsum,
            by cxx_kept, hfree _ hl'⟩
        · simp [BitVec.ult] at hlt; cxx_omega
    · have hk : i.toNat < na.toNat := by simp [BitVec.ult] at hlt; cxx_omega
      have hka : i.toNat < la.length := by cxx_omega
      have hko : i.toNat < out.length := by cxx_omega
      have hx := getElem_of_drop_eq hdrop hlen hka
      refine ⟨_, hi, i, by simp, ?_⟩
      rw [wp_ptrAdd_nat_arrayAt (ha' (by cxx_omega)) _ (Nat.le_of_lt hko)]
      refine ⟨_, read_offset_arrayAt (ha' (by cxx_omega)) _ hko, out[i.toNat], by simp, _, hi, i, by simp, ?_⟩
      rw [wp_ptrAdd_nat_arrayAt (ha' (by cxx_omega)) _ (Nat.le_of_lt hko)]
      refine ⟨_, read_offset_arrayAt (ha' (by cxx_omega)) _ hko, out[i.toNat], by simp, _, hi, i, by simp, ?_⟩
      rw [wp_ptrAdd_nat_arrayAt (ha' (by cxx_omega)) _ (Nat.le_of_lt hko)]
      cxx_unfold
      cxx_vcgen
      obtain ⟨m2, hw2, hi2, m3, hw3, hi3, -, -, hr3, hk3, hl3⟩ := iteration_mem hR.wf hi hrk hl' (hnil m') (hnil m')
        (ha' (by cxx_omega)) hko (fun h => absurd h (by simp)) (fun h => absurd h (by simp))
        (fun h => absurd h (by simp)) (fun h => absurd h (by simp)) (hnext ha (by cxx_omega))
        (out[i.toNat] + cy + out[i.toNat])
      have hi1 : (i + 1#64).toNat = i.toNat + 1 := by simp [BitVec.toNat_add]; cxx_omega
      obtain ⟨hstep, hco⟩ := addCarry_step W_pos cy out[i.toNat] out[i.toNat] hcy
      simp only [Arith.ofBool] at hstep hco
      refine ⟨m2, hw2, _, hi2, i, by simp, m3, hw3, hk3, ⟨i + 1#64, hi3, by cxx_omega, by cxx_omega, hco,
        out.set i.toNat _, hr3, by simpa using hlen, ?_, ?_, hl3⟩, ?_⟩
      · rw [hi1, drop_set_succ]; exact drop_succ_of_drop_eq hdrop
      · rw [hi1]
        refine addInv_arith out la la c cy _ _ i.toNat hko hka hsum ?_
        have : limbAt la i.toNat = la[i.toNat] := by simp [limbAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hka]
        rw [this, ← hx]; cxx_omega
      · rw [cnt_eq hi3, cnt_eq hi, hi1]; cxx_omega

/-- **`add_arrays(a, n, a, n, a)`** (`inplace_plain_add` of a vector and itself): `2·a`, when it fits in `n` limbs; the
memory is kept but for `a`'s block `rk`. -/
theorem add_arrays_self_correct (a : Ptr) (la : List (BitVec W)) (na : BitVec 64) (m : Mem)
    (hwf : m.wf) (ha : elemsAt m a la) (hla : la.length = na.toNat)
    (hfit : value la + value la < 2 ^ (W * la.length)) (rk : Nat) (hrk : ∀ b, a.block = some b → b = rk) :
    wpOk (Cpp.yabil.bigint.add_arrays a na a na a) (fun _ m' =>
      ∃ out : List (BitVec W), elemsAt m' a out ∧ out.length = na.toNat ∧
        value out = value la + value la ∧ KeepsExcept (· = rk) m m' ∧
        (∀ es, m.val rk = some (.array es) → ∃ es', m'.val rk = some (.array es') ∧ es'.length = es.length)) m := by
  cxx_vcgen [Cpp.yabil.bigint.add_arrays]
  refine wp_consequence (fun _ _ h => ?_) (fun _ _ h => h)
    (add_arrays_with_carry_self_correct a la na 0 m hwf ha hla (by simp) (by simpa using hfit) rk hrk)
  simpa using h

/-- The state of both loops of `sub_arrays_with_borrow(a, …, a, …, a, borrow)` (one array for both operands and the
result) after `i` limbs: `a` holds `out`, equal to the old `la` from `i` on,
`out[0..i) + a[0..i) + borrow_in = a[0..i) + borrow · 2^(W·i)`, and the array of `a`'s block `rk` has the length it has
in `m0`. -/
def SubInvSelf (m0 : Mem) (ib rk : Nat) (a : Ptr) (la : List (BitVec W)) (c0 : BitVec W) (lo hi : Nat)
    (cy : BitVec W) (m : Mem) : Prop :=
  ∃ i : BitVec 64, m.read (.loc ib []) = some (.bv 64 i) ∧ lo ≤ i.toNat ∧ i.toNat ≤ hi ∧ cy.toNat ≤ 1 ∧
    ∃ out : List (BitVec W), elemsAt m a out ∧ out.length = la.length ∧ out.drop i.toNat = la.drop i.toNat ∧
      value (out.take i.toNat) + value (la.take i.toNat) + c0.toNat =
        value (la.take i.toNat) + 2 ^ (W * i.toNat) * cy.toNat ∧
      ∀ es, m0.val rk = some (.array es) → ∃ es', m.val rk = some (.array es') ∧ es'.length = es.length

/-- **`sub_arrays_with_borrow(a, n, a, n, a, 0)`**, both operands and the result the same array: `a` ends up holding
`n` zero limbs; the memory is kept but for `a`'s block `rk`, whose array keeps its length. -/
theorem sub_arrays_with_borrow_self_correct (a : Ptr) (la : List (BitVec W)) (na : BitVec 64) (m : Mem)
    (hwf : m.wf) (ha : elemsAt m a la) (hla : la.length = na.toNat) (rk : Nat)
    (hrk : ∀ b, a.block = some b → b = rk) :
    wpOk (Cpp.yabil.bigint.arithmetic.sub_arrays_with_borrow a na a na a 0) (fun _ m' =>
      ∃ out : List (BitVec W), elemsAt m' a out ∧ out.length = na.toNat ∧ value out = 0 ∧ KeepsExcept (· = rk) m m' ∧
        (∀ es, m.val rk = some (.array es) → ∃ es', m'.val rk = some (.array es') ∧ es'.length = es.length)) m := by
  cxx_vcgen [Cpp.yabil.bigint.arithmetic.sub_arrays_with_borrow]
  have hule : na.ule na = true := by simp [BitVec.ule]
  simp only [hule]
  refine ⟨fun _ => ?_, fun h => by simp at h⟩
  obtain ⟨m1, hw1⟩ := Mem.write_exists (m.allocate Val.indeterminate) m.next [] (Storable.toVal (0#64))
    Val.indeterminate (by simp [Mem.read_loc])
  refine ⟨m1, hw1, ?_⟩
  have hnext : ∀ {p : Ptr} {l : List (BitVec W)}, elemsAt m p l → 0 < l.length → p.block ≠ some m.next :=
    fun h => h.block_ne_next hwf
  have hm1 : ∀ {p : Ptr} {l : List (BitVec W)}, elemsAt m p l → elemsAt m1 p l := fun h =>
    elemsAt.write_other_block (fun hl => arrayAt_allocate (h hl) hwf _) m.next [] _ hw1 (hnext h)
  have hnil : ∀ M : Mem, elemsAt M a ([] : List (BitVec W)) := fun _ h => absurd h (by simp)
  have hi1 : m1.read (.loc m.next []) = some (.bv 64 0) := Mem.read_write_same _ _ _ _ _ hw1
  have hk1 : Keeps m m1 := by cxx_kept
  have hl1 : ∀ es, m.val rk = some (.array es) → ∃ es', m1.val rk = some (.array es') ∧ es'.length = es.length :=
    fun es h => ⟨es, by rw [hk1.val rk (Mem.blk_lt_of_val hwf h)]; exact h, rfl⟩
  have hfree : ∀ M : Mem,
      (∀ es, m.val rk = some (.array es) → ∃ es', M.val rk = some (.array es') ∧ es'.length = es.length) →
      ∀ es, m.val rk = some (.array es) → ∃ es', (M.deallocate m.next).val rk = some (.array es') ∧
        es'.length = es.length := fun M hM es h => by
    obtain ⟨es', h', hl'⟩ := hM es h
    exact ⟨es', by rw [Mem.val_deallocate_ne (by have := Mem.blk_lt_of_val hwf h; cxx_omega)]; exact h', hl'⟩
  apply wp_forever_rel (KeepsExcept (fun b => b = rk ∨ b = m.next)) (fun h₁ h₂ => h₁.trans h₂ fun _ _ h => h) _ _
    (fun ⟨cy⟩ => SubInvSelf m m.next rk a la 0 0 na.toNat cy) (fun _ m' => na.toNat - cnt m' m.next) _ _ _ (KeepsExcept.refl _ hk1.wf)
  · exact ⟨0, hi1, by simp, by simp, by simp, la, hm1 ha, rfl, rfl, by simp [value], hl1⟩
  · rintro ⟨cy⟩ m' ⟨i, hi, hlo, hhi, hcy, out, hr', hlen, hdrop, hsum, hl'⟩ hR
    cxx_vcgen
    have hnl := na.isLt
    refine ⟨_, hi, i, by simp, fun hge => ?_, fun hlt => ?_⟩
    · have hin : i.toNat = na.toNat := by simp [BitVec.ult] at hge; cxx_omega
      refine ⟨KeepsExcept.refl _ hR.wf, fun hR1 => ?_⟩
      apply wp_forever_rel (KeepsExcept (fun b => b = rk ∨ b = m.next)) (fun h₁ h₂ => h₁.trans h₂ fun _ _ h => h) _ _
        (fun ⟨cy⟩ => SubInvSelf m m.next rk a la 0 na.toNat na.toNat cy) (fun _ m' => na.toNat - cnt m' m.next) _ _ _
        (KeepsExcept.refl _ hR1.wf)
      · exact ⟨i, hi, by cxx_omega, by cxx_omega, hcy, out, hr', hlen, hdrop, hsum, hl'⟩
      · rintro ⟨cy⟩ m' ⟨i, hi, hlo, hhi, hcy, out, hr', hlen, hdrop, hsum, hl'⟩ hR2
        cxx_vcgen
        refine ⟨_, hi, i, by simp, fun hge => ?_, fun hlt => ?_⟩
        · have hin : i.toNat = na.toNat := by cxx_omega
          rw [hin, ← hla, List.take_of_length_le (Nat.le_refl _),
            List.take_of_length_le (by cxx_omega : out.length ≤ la.length)] at hsum
          refine ⟨KeepsExcept.refl _ hR2.wf, fun hR3 => ?_⟩
          refine ⟨Mem.val_isSome_of_read hi, out, hr'.deallocate _ (fun _ => hnext ha (by cxx_omega)), by cxx_omega, ?_,
            by cxx_kept, hfree _ hl'⟩
          -- The final borrow is 0: a borrow of 1 would make `out ≥ 2^(W·n)`.
          have hlt := value_lt out
          rw [hlen] at hlt
          have hcy0 : cy.toNat = 0 := by
            rcases (by cxx_omega : cy.toNat = 0 ∨ cy.toNat = 1) with h | h
            · exact h
            · rw [h] at hsum; simp at hsum; cxx_omega
          rw [hcy0] at hsum
          simp at hsum; cxx_omega
        · simp [BitVec.ult] at hlt; cxx_omega
    · have hk : i.toNat < na.toNat := by simp [BitVec.ult] at hlt; cxx_omega
      have hka : i.toNat < la.length := by cxx_omega
      have hko : i.toNat < out.length := by cxx_omega
      have hx := getElem_of_drop_eq hdrop hlen hka
      refine ⟨_, hi, i, by simp, ?_⟩
      rw [wp_ptrAdd_nat_arrayAt (hr' (by cxx_omega)) _ (Nat.le_of_lt hko)]
      refine ⟨_, read_offset_arrayAt (hr' (by cxx_omega)) _ hko, out[i.toNat], by simp, _, hi, i, by simp, ?_⟩
      rw [wp_ptrAdd_nat_arrayAt (hr' (by cxx_omega)) _ (Nat.le_of_lt hko)]
      refine ⟨_, read_offset_arrayAt (hr' (by cxx_omega)) _ hko, out[i.toNat], by simp, _, hi, i, by simp, ?_⟩
      rw [wp_ptrAdd_nat_arrayAt (hr' (by cxx_omega)) _ (Nat.le_of_lt hko)]
      cxx_unfold
      cxx_vcgen
      obtain ⟨m2, hw2, hi2, m3, hw3, hi3, -, -, hr3, hk3, hl3⟩ := iteration_mem hR.wf hi hrk hl' (hnil m') (hnil m')
        (hr' (by cxx_omega)) hko (fun h => absurd h (by simp)) (fun h => absurd h (by simp))
        (fun h => absurd h (by simp)) (fun h => absurd h (by simp)) (hnext ha (by cxx_omega))
        (out[i.toNat] - out[i.toNat] - cy)
      have hi1 : (i + 1#64).toNat = i.toNat + 1 := by simp [BitVec.toNat_add]; cxx_omega
      obtain ⟨hstep, hco⟩ := subBorrow_step W_pos cy out[i.toNat] out[i.toNat] hcy
      simp only [Arith.ofBool] at hstep hco
      refine ⟨m2, hw2, _, hi2, i, by simp, m3, hw3, hk3, ⟨i + 1#64, hi3, by cxx_omega, by cxx_omega, hco,
        out.set i.toNat _, hr3, by simpa using hlen, by rw [hi1, drop_set_succ]; exact drop_succ_of_drop_eq hdrop, ?_,
        hl3⟩, ?_⟩
      · rw [hi1]
        refine subInv_arith out la la 0 cy _ _ i.toNat hko hka hsum ?_
        have : limbAt la i.toNat = la[i.toNat] := by
          simp [limbAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hka]
        rw [this, ← hx]; exact hstep
      · rw [cnt_eq hi3, cnt_eq hi, hi1]; cxx_omega

/-- **`sub_arrays(a, n, a, n, a)`** (`inplace_plain_sub` of a vector and itself): `n` zero limbs over `a`; the memory is
kept but for `a`'s block `rk`. -/
theorem sub_arrays_self_correct (a : Ptr) (la : List (BitVec W)) (na : BitVec 64) (m : Mem)
    (hwf : m.wf) (ha : elemsAt m a la) (hla : la.length = na.toNat) (rk : Nat) (hrk : ∀ b, a.block = some b → b = rk) :
    wpOk (Cpp.yabil.bigint.sub_arrays a na a na a) (fun _ m' =>
      ∃ out : List (BitVec W), elemsAt m' a out ∧ out.length = na.toNat ∧ value out = 0 ∧ KeepsExcept (· = rk) m m' ∧
        (∀ es, m.val rk = some (.array es) → ∃ es', m'.val rk = some (.array es') ∧ es'.length = es.length)) m := by
  cxx_vcgen [Cpp.yabil.bigint.sub_arrays]
  exact sub_arrays_with_borrow_self_correct a la na m hwf ha hla rk hrk

/-- **`add_arrays(a, a_size, b, b_size, a)`** with the result over `a`, and `b` no longer and apart from `a`, or `b` the
same array as `a` (both cases of `inplace_plain_add`): the sum, when it fits in `a_size` limbs; the memory is kept but
for `a`'s block `rk`. -/
theorem add_arrays_over_correct (a b : Ptr) (la lb : List (BitVec W)) (na nb : BitVec 64) (m : Mem)
    (hwf : m.wf) (ha : elemsAt m a la) (hb : elemsAt m b lb) (hla : la.length = na.toNat) (hlb : lb.length = nb.toNat)
    (hcase : (nb.toNat ≤ na.toNat ∧ (0 < lb.length → Apart a b)) ∨ (b = a ∧ lb = la ∧ nb = na))
    (hfit : value la + value lb < 2 ^ (W * la.length)) (rk : Nat) (hrk : ∀ b, a.block = some b → b = rk) :
    wpOk (Cpp.yabil.bigint.add_arrays a na b nb a) (fun _ m' =>
      ∃ out : List (BitVec W), elemsAt m' a out ∧ out.length = na.toNat ∧ value out = value la + value lb ∧
        KeepsExcept (· = rk) m m' ∧
        (∀ es, m.val rk = some (.array es) → ∃ es', m'.val rk = some (.array es') ∧ es'.length = es.length)) m := by
  rcases hcase with ⟨hab, hrb⟩ | ⟨rfl, rfl, rfl⟩
  · exact wp_consequence (fun _ _ ⟨out, h1, h2, h3, _, h5, h6⟩ => ⟨out, h1, h2, h3, h5, h6⟩) (fun _ _ h => h)
      (add_arrays_inplace_correct a b la lb na nb m hwf ha hb hla hlb hab hrb hfit rk hrk)
  · exact add_arrays_self_correct _ _ _ m hwf ha hla hfit rk hrk

/-- **`sub_arrays(L, |L|, S, |S|, d)`** in the cases of `sub_arrays_over_correct`, or with `L`, `S` and `d` the same
array (`inplace_plain_sub` of a vector and itself): `L - S` over `d`; the memory is kept but for `d`'s block `rk`. -/
theorem sub_arrays_any_correct (pL pS d : Ptr) (lL lS : List (BitVec W)) (nL nS : BitVec 64) (m : Mem)
    (hwf : m.wf) (hL : elemsAt m pL lL) (hS : elemsAt m pS lS)
    (hla : lL.length = nL.toNat) (hlb : lS.length = nS.toNat) (hab : nS.toNat ≤ nL.toNat) (hle : value lS ≤ value lL)
    (hcase : (d = pL ∧ (0 < lS.length → Apart pL pS)) ∨ (d = pS ∧ nS.toNat = nL.toNat ∧ (0 < lL.length → Apart pS pL)) ∨
      (d = pL ∧ pS = pL ∧ lS = lL ∧ nS = nL))
    (rk : Nat) (hrk : ∀ b, d.block = some b → b = rk) :
    wpOk (Cpp.yabil.bigint.sub_arrays pL nL pS nS d) (fun _ m' =>
      ∃ out : List (BitVec W), elemsAt m' d out ∧ out.length = nL.toNat ∧ value out = value lL - value lS ∧
        KeepsExcept (· = rk) m m' ∧ (∀ es, m.val rk = some (.array es) → ∃ es', m'.val rk = some (.array es') ∧ es'.length = es.length)) m := by
  rcases hcase with hcase | hcase | ⟨rfl, rfl, rfl, rfl⟩
  · exact sub_arrays_over_correct pL pS d lL lS nL nS m hwf hL hS hla hlb hab hle (.inl hcase) rk hrk
  · exact sub_arrays_over_correct pL pS d lL lS nL nS m hwf hL hS hla hlb hab hle (.inr hcase) rk hrk
  · exact wp_consequence (fun _ _ ⟨out, h1, h2, h3, h4, h5⟩ => ⟨out, h1, h2, by rw [h3]; simp, h4, h5⟩) (fun _ _ h => h)
      (sub_arrays_self_correct _ _ _ m hwf hL hla rk hrk)

/-- **`impl::inplace_plain_add(a, b)`** on a vector `a` of `xs` whose top limb is 0 and a span `b` of fewer limbs `ys`
(elsewhere than `a`'s storage), or of `a`'s own storage (`ys = xs`): `a` holds the normalized sum. -/
theorem inplace_plain_add_or_self_correct (pb : Nat) (pp : List Nat) (b db : Ptr) (xs ys : List (BitVec W)) (m : Mem)
    (hwf : m.wf) (hx : vectorAt 64 m (.loc pb pp) (xs.map Storable.toVal)) (hy : spanAt 64 m b db ys)
    (hlast : xs.getLast? = some 0)
    (hcase : (ys.length < xs.length ∧ ∀ d, vectorData m (.loc pb pp) d → 0 < ys.length → Apart d db) ∨
      (ys = xs ∧ vectorData m (.loc pb pp) db))
    (hdp : ∀ d, vectorData m (.loc pb pp) d → d.block ≠ some pb) :
    wpOk (Cpp.yabil.bigint.impl.inplace_plain_add (.loc pb pp) b) (fun r m' => r = .loc pb pp ∧
      ∃ zs : List (BitVec W), vectorAt 64 m' (.loc pb pp) (zs.map Storable.toVal) ∧ value zs = value xs + value ys ∧
        Normalized zs ∧ zs.length ≤ xs.length ∧ m'.wf ∧ m.next ≤ m'.next ∧
        (∀ b', b' < m.next → b' ≠ pb → (∀ d, vectorData m (.loc pb pp) d → d.block ≠ some b') → m'.val b' = m.val b') ∧
        (∀ q, PathDisjoint pp q → m'.read (.loc pb q) = m.read (.loc pb q)) ∧
        (∀ d, vectorData m (.loc pb pp) d → vectorData m' (.loc pb pp) d)) m := by
  have hxl := vectorAt_length_lt hx
  simp only [List.length_map] at hxl
  have hyl := hy.2.1
  have hne : xs ≠ [] := by rintro rfl; simp at hlast
  have hxpos : 0 < xs.length := by cases xs with | nil => exact absurd rfl hne | cons _ _ => simp
  have hyx : ys.length ≤ xs.length := by rcases hcase with ⟨h, -⟩ | ⟨rfl, -⟩ <;> cxx_omega
  obtain ⟨d, hd⟩ := vectorAt_data hx
  have hA := vectorAt_arrayAt hx hd (by cxx_omega)
  unfold Cpp.yabil.bigint.impl.inplace_plain_add
  cxx_vcgen
  rw [wp_vector_size hx]
  simp only [List.length_map]
  have hult : (0#64).ult (BitVec.ofNat 64 xs.length) = true := by
    simp [BitVec.ult, toNat_ofNat_lt hxl]; cxx_omega
  refine ⟨fun _ => ?_, fun h => absurd hult h⟩
  refine wp_vector_back hx (by simp; cxx_omega) _ _ (fun d' hd' => ?_)
  rw [← vectorData_unique hd hd']
  have hlast' : xs[xs.length - 1]'(by cxx_omega) = 0 := by
    rw [List.getLast?_eq_some_getLast hne, List.getLast_eq_getElem] at hlast; exact Option.some.inj hlast
  simp only [List.length_map]
  refine ⟨_, read_offset_arrayAt hA _ (by cxx_omega), _, Storable.ofVal_toVal _, ?_⟩
  refine ⟨fun _ => ?_, fun h => by simp [hlast'] at h⟩
  refine wp_vector_data hx _ _ (fun d1 hd1 => ?_)
  rw [← vectorData_unique hd hd1, wp_vector_size hx, wp_span_data hy, wp_span_size hy]
  refine wp_vector_data hx _ _ (fun d2 hd2 => ?_)
  rw [← vectorData_unique hd hd2]
  simp only [List.length_map]
  -- The block of `a`'s storage; one that `m` does not have when it has none.
  obtain ⟨rk, hrk, hrkne⟩ : ∃ rk, (∀ b', d.block = some b' → b' = rk) ∧ ∀ b', b' < m.next → d.block ≠ some b' → b' ≠ rk := by
    cases h : d.block with
    | none => exact ⟨m.next, by simp, fun b' hb' _ => by cxx_omega⟩
    | some b0 => exact ⟨b0, by simp, fun b' _ hne e => hne (by rw [e])⟩
  refine wp_consequence (fun _ m3 h => ?_) (fun _ _ h => h.elim)
    (add_arrays_over_correct d db xs ys _ _ m hwf (fun _ => hA) hy.2.2 (toNat_ofNat_lt hxl).symm
      (toNat_ofNat_lt hyl).symm (by
        rcases hcase with ⟨_, hsep⟩ | ⟨rfl, hdb⟩
        · exact .inl ⟨by rw [toNat_ofNat_lt hxl, toNat_ofNat_lt hyl]; cxx_omega, hsep d hd⟩
        · exact .inr ⟨vectorData_unique hdb hd, rfl, rfl⟩)
      (by rcases hcase with ⟨hyx, -⟩ | ⟨rfl, -⟩
          · exact sum_fits xs ys hlast hyx
          · exact self_sum_fits _ hlast) rk hrk)
  obtain ⟨out, hout, hlo, hval, hk3, hsh3⟩ := h
  have hwf3 := hk3.wf
  have hn3 := hk3.next_le
  have hfr3 : ∀ b', b' < m.next → d.block ≠ some b' → m3.val b' = m.val b' := fun b' hb' hne =>
    hk3.val b' hb' (hrkne b' hb' hne)
  rw [toNat_ofNat_lt hxl] at hlo
  have hpb : pb < m.next := by obtain ⟨_, _, he, h⟩ := vectorAt_blk_lt hx hwf; simp at he; cxx_omega
  have hk : m3.val pb = m.val pb := hfr3 pb hpb (hdp d hd)
  have hv3 : vectorAt 64 m3 (.loc pb pp) (out.map Storable.toVal) :=
    vectorAt_of_storage (xs := out) hx (fun b' hb' => by
      simp only [Ptr.block, Option.some.injEq] at hb'; subst hb'; exact hk) (by simp; cxx_omega)
    (fun d' hd' => by
      have := vectorData_unique hd hd'; subst this
      exact ⟨fun _ => hout (by cxx_omega), fun b' es hb' hv => by obtain rfl := hrk b' hb'; exact hsh3 es hv⟩)
  have hvd3 : vectorData m3 (.loc pb pp) d :=
    vectorData_frame hd (fun b' hb' => by simp only [Ptr.block, Option.some.injEq] at hb'; subst hb'; exact hk)
  refine wp_consequence (fun _ m4 h => ?_) (fun _ _ h => h.elim) (remove_trailing_zeros_correct _ out m3 hwf3 hv3)
  obtain ⟨zs, hz, hzv, hzn, hzl, hk4, hvd4, hpath4⟩ := h
  have hwf4 := hk4.wf
  have hn4 := hk4.next_le
  have hfr4 := vectorBlocks_val hk4
  refine ⟨zs, hz, by rw [hzv, hval], hzn, by cxx_omega, hwf4, by cxx_omega, fun b' hb' hne hnd => ?_, fun q hq => ?_,
    fun d' hd' => by rw [vectorData_unique hd' hd]; exact hvd4 d hvd3⟩
  · rw [hfr4 b' (by cxx_omega) (by simp [Ptr.block]; exact Ne.symm hne) (fun d' hd' => by
      rw [vectorData_unique hd' hvd3]; exact hnd d hd), hfr3 b' hb' (hnd d hd)]
  · rw [hpath4 pb pp rfl q hq, Mem.read_of_val_eq hk]

/-- **`impl::inplace_plain_add(a, b)`** on a vector `a` of `xs` whose top limb is 0 and a span `b` of fewer limbs `ys`
(elsewhere than `a`'s storage): `a` holds the normalized sum. -/
theorem inplace_plain_add_correct (pb : Nat) (pp : List Nat) (b db : Ptr) (xs ys : List (BitVec W)) (m : Mem)
    (hwf : m.wf) (hx : vectorAt 64 m (.loc pb pp) (xs.map Storable.toVal)) (hy : spanAt 64 m b db ys)
    (hlast : xs.getLast? = some 0) (hyx : ys.length < xs.length)
    (hsep : ∀ d, vectorData m (.loc pb pp) d → 0 < ys.length → Apart d db)
    (hdp : ∀ d, vectorData m (.loc pb pp) d → d.block ≠ some pb) :
    wpOk (Cpp.yabil.bigint.impl.inplace_plain_add (.loc pb pp) b) (fun r m' => r = .loc pb pp ∧
      ∃ zs : List (BitVec W), vectorAt 64 m' (.loc pb pp) (zs.map Storable.toVal) ∧ value zs = value xs + value ys ∧
        Normalized zs ∧ zs.length ≤ xs.length ∧ m'.wf ∧ m.next ≤ m'.next ∧
        (∀ b', b' < m.next → b' ≠ pb → (∀ d, vectorData m (.loc pb pp) d → d.block ≠ some b') → m'.val b' = m.val b') ∧
        (∀ q, PathDisjoint pp q → m'.read (.loc pb q) = m.read (.loc pb q)) ∧
        (∀ d, vectorData m (.loc pb pp) d → vectorData m' (.loc pb pp) d)) m :=
  inplace_plain_add_or_self_correct pb pp b db xs ys m hwf hx hy hlast (.inl ⟨hyx, hsep⟩) hdp

/-- `abs_lower` on the operands of `inplace_plain_sub`: `<` on values, when `b` is not longer and `a` is normalized
whenever it is longer. -/
theorem absLowerB_iff_of_le (a b : List (BitVec W)) (hba : b.length ≤ a.length) (hn : b.length < a.length → Normalized a) :
    absLowerB a b = true ↔ value a < value b := by
  unfold absLowerB
  rcases Nat.lt_or_ge b.length a.length with h | h
  · have := value_lt_of_length_lt b a (hn h) h
    simp only [show ¬ a.length < b.length by cxx_omega, show a.length ≠ b.length by cxx_omega, decide_false,
      Bool.false_or, Bool.false_and, Bool.false_eq_true, false_iff]
    cxx_omega
  · have h' : a.length = b.length := by cxx_omega
    have e := lex_iff_val_lt a.reverse b.reverse (by simp [h'])
    simp only [List.reverse_reverse] at e
    simp [h', e]

/-- An `if` whose branch runs `a; b` before the code that follows it in both branches. -/
theorem ite_seq_same {M : Type → Type} [Monad M] [LawfulMonad M] {α : Type} (c : Prop) [Decidable c]
    (a b : M PUnit) (r : M α) :
    (if c then (a >>= fun _ => b >>= fun _ => r) else r) = ((if c then (a >>= fun _ => b) else pure ()) >>= fun _ => r) := by
  split <;> simp

/-- **`impl::inplace_plain_sub(a, b, a_sign, b_sign)`** on a vector `a` of `xs` and a span `b` of no more limbs `ys`
(`xs` normalized when longer; `b` elsewhere than `a`'s storage, or `a`'s own storage with `ys = xs`), returning its
pair in the live object `ret`: `a` holds the normalized `|xs - ys|`, the pair's sign is `b_sign` when `abs_lower(a, b)`,
else `a_sign`. -/
theorem inplace_plain_sub_correct (pb : Nat) (pp : List Nat) (b db : Ptr) (xs ys : List (BitVec W)) (sa sb : BitVec 8)
    (rb : Nat) (rp : List Nat) (v0 v1 : Val) (m : Mem)
    (hwf : m.wf) (hx : vectorAt 64 m (.loc pb pp) (xs.map Storable.toVal)) (hy : spanAt 64 m b db ys)
    (hyx : ys.length ≤ xs.length) (hnorm : ys.length < xs.length → Normalized xs)
    (hsep : (∀ d, vectorData m (.loc pb pp) d → 0 < ys.length → Apart d db) ∨ (ys = xs ∧ vectorData m (.loc pb pp) db))
    (hdp : ∀ d, vectorData m (.loc pb pp) d → d.block ≠ some pb)
    (hr0 : m.read (.loc rb (rp ++ [0])) = some v0) (hr1 : m.read (.loc rb (rp ++ [1])) = some v1) (hrp : rb ≠ pb)
    (hrd : ∀ d, vectorData m (.loc pb pp) d → d.block ≠ some rb) :
    wpOk (Cpp.yabil.bigint.impl.inplace_plain_sub (.loc pb pp) b sa sb (.loc rb rp)) (fun _ m' =>
      ∃ zs : List (BitVec W), vectorAt 64 m' (.loc pb pp) (zs.map Storable.toVal) ∧
        value zs = (if absLowerB xs ys then value ys - value xs else value xs - value ys) ∧ Normalized zs ∧
        zs.length ≤ xs.length ∧
        m'.read (.loc rb (rp ++ [1])) = some (.bv 8 (if absLowerB xs ys then sb else sa)) ∧ m'.wf ∧ m.next ≤ m'.next ∧
        (∀ b', b' < m.next → b' ≠ pb → b' ≠ rb → (∀ d, vectorData m (.loc pb pp) d → d.block ≠ some b') →
          m'.val b' = m.val b') ∧
        (∀ q, PathDisjoint pp q → m'.read (.loc pb q) = m.read (.loc pb q)) ∧
        (∀ d, vectorData m (.loc pb pp) d → vectorData m' (.loc pb pp) d)) m := by
  have hxl := vectorAt_length_lt hx
  simp only [List.length_map] at hxl
  have hyl := hy.2.1
  obtain ⟨d, hd⟩ := vectorAt_data hx
  have hdl := vectorData_blk_lt hx hd hwf
  unfold Cpp.yabil.bigint.impl.inplace_plain_sub
  simp only [wp_bind, wp_alloc, wp_tryFinally]
  refine wp_span_ctor_vector m.next [] _ xs _ (vectorAt_allocate hx hwf _) _
    (by simp [Mem.read_loc, Mem.val_allocate]; rfl) (fun d' hd' e => ?_) _ _ (fun m1 d1 hs1 hd1 hcm1 => ?_)
  · rw [vectorData_unique hd' (vectorData_allocate hx hwf hd _)] at e; have := hdl _ e; cxx_omega
  have hf1 := hcm1.val_ne
  have hwf1 := hcm1.wf (Mem.wf_allocate hwf _)
  have hn1 := hcm1.next_eq
  simp only [ite_seq_same, Mem.allocate_next]
  have hdd1 : d1 = d := vectorData_unique hd1 (vectorData_allocate hx hwf hd _)
  subst hdd1
  have hm1 : m1.next = m.next + 1 := by simp [hn1]
  have hm1m : ∀ b', b' < m.next → m1.val b' = m.val b' := fun b' hb' => by
    rw [hf1 b' (by cxx_omega)]; simp [Mem.val_allocate]; cxx_omega
  generalize hM0 : ((m1.allocate (Storable.toVal (Ptr.loc m.next []))).allocate (Storable.toVal b)).allocate
    (Storable.toVal sa) = M0
  have hwfM0 : M0.wf := hM0 ▸ Mem.wf_allocate (Mem.wf_allocate (Mem.wf_allocate hwf1 _) _) _
  have hM0n : M0.next = m1.next + 1 + 1 + 1 := by rw [← hM0]; simp
  have hM0v : ∀ b', b' < m1.next → M0.val b' = m1.val b' := fun b' hb' => by
    rw [← hM0]; simp [Mem.val_allocate, show b' ≠ m1.next by cxx_omega, show b' ≠ m1.next + 1 by cxx_omega,
      show b' ≠ m1.next + 1 + 1 by cxx_omega]
  have hM0m : ∀ b', b' < m.next → M0.val b' = m.val b' := fun b' hb' => by rw [hM0v b' (by cxx_omega), hm1m b' hb']
  have hx0 : vectorAt 64 M0 (.loc pb pp) (xs.map Storable.toVal) := vectorAt_frame hx hwf hM0m
  have hd0 : vectorData M0 (.loc pb pp) d1 := vectorData_frame hd (fun b' hb' => by
    simp [Ptr.block] at hb'; subst hb'; exact hM0m _ (by obtain ⟨_, _, he, h⟩ := vectorAt_blk_lt hx hwf; simp at he; cxx_omega))
  rw [← hM0n]
  refine wp_span_ctor_vector M0.next [] _ xs _ (vectorAt_allocate hx0 hwfM0 _) _
    (by simp [Mem.read_loc, Mem.val_allocate]; rfl) (fun d' hd' e => ?_) _ _ (fun m2 d2 hs2 hd2 hcm2 => ?_)
  · rw [vectorData_unique hd' (vectorData_allocate hx0 hwfM0 hd0 _)] at e; have := hdl _ e; cxx_omega
  have hf2 := hcm2.val_ne
  have hwf2 := hcm2.wf (Mem.wf_allocate hwfM0 _)
  have hn2 := hcm2.next_eq
  have hdd2 : d2 = d1 := vectorData_unique hd2 (vectorData_allocate hx0 hwfM0 hd0 _)
  subst hdd2
  have hm2M0 : ∀ b', b' < M0.next → m2.val b' = M0.val b' := fun b' hb' => by
    rw [hf2 b' (by cxx_omega)]; simp [Mem.val_allocate]; cxx_omega
  have hy2 : spanAt 64 m2 b db ys := spanAt_frame hy hwf (fun b' hb' => by rw [hm2M0 b' (by cxx_omega), hM0m b' hb'])
  refine wp_consequence (fun r m3 h => ?_) (fun _ _ h => h.elim) (impl_abs_lower_correct _ b _ db xs ys m2 hwf2 hs2 hy2)
  obtain ⟨rfl, hwf3, hn3, hf3⟩ := h
  rw [wp_free_loc]
  refine ⟨?_, ?_⟩
  · have h := hs2.1; rw [Mem.read_loc, ← hf3 _ (by rw [hn2]; simp)] at h
    cases e : m3.val M0.next <;> simp_all
  rw [wp_bind]
  have hm4 : ∀ b', b' < m1.next → (m3.deallocate M0.next).val b' = m1.val b' := fun b' hb' => by
    rw [Mem.val_deallocate, ite_eq_right (by cxx_omega), hf3 b' (by rw [hn2]; simp; cxx_omega), hm2M0 b' (by cxx_omega), hM0v b' hb']
  have hwf4 : (m3.deallocate M0.next).wf := Mem.wf_deallocate hwf3 (by rw [hn2] at hn3; simp at hn3; cxx_omega)
  have hm4' : ∀ b', b' < M0.next → (m3.deallocate M0.next).val b' = M0.val b' := fun b' hb' => by
    rw [Mem.val_deallocate, ite_eq_right (by cxx_omega), hf3 b' (by rw [hn2]; simp; cxx_omega), hm2M0 b' hb']
  have hL4 : (m3.deallocate M0.next).read (.loc m1.next []) = some (Storable.toVal (Ptr.loc m.next [])) := by
    rw [Mem.read_of_val_eq (hm4' _ (by cxx_omega)), ← hM0]; simp [Mem.read_loc, Mem.val_allocate]
  have hS4 : (m3.deallocate M0.next).read (.loc (m1.next + 1) []) = some (Storable.toVal b) := by
    rw [Mem.read_of_val_eq (hm4' _ (by cxx_omega)), ← hM0]; simp [Mem.read_loc, Mem.val_allocate]
  have hG4 : (m3.deallocate M0.next).read (.loc (m1.next + 1 + 1) []) = some (Storable.toVal sa) := by
    rw [Mem.read_of_val_eq (hm4' _ (by cxx_omega)), ← hM0]; simp [Mem.read_loc, Mem.val_allocate]
  have hn4 : M0.next + 1 ≤ (m3.deallocate M0.next).next := by
    simp only [Mem.deallocate_next]; rw [hn2] at hn3; simp at hn3; cxx_omega
  generalize m3.deallocate M0.next = m4 at hm4 hwf4 hm4' hL4 hS4 hG4 hn4 ⊢
  refine wp_consequence (Q := fun _ M => M.wf ∧ M.next = m4.next ∧ (∀ b', b' < m1.next → M.val b' = m1.val b') ∧
      M.read (.loc m1.next []) = some (Storable.toVal (if absLowerB xs ys then b else .loc m.next [])) ∧
      M.read (.loc (m1.next + 1) []) = some (Storable.toVal (if absLowerB xs ys then .loc m.next [] else b)) ∧
      M.read (.loc (m1.next + 1 + 1) []) = some (Storable.toVal (if absLowerB xs ys then sb else sa)))
    (fun _ M h => ?_) (fun _ _ h => h) ?_
  rotate_left
  · by_cases hc : absLowerB xs ys = true
    · simp only [hc, if_true]
      cxx_vcgen [algorithm.swap, Cxx.loadDefined]
      simp only [toVal_ptr] at hL4 hS4 ⊢
      simp only [hL4, hS4, Option.some.injEq, exists_eq_left', wp_pure]
      have hLv : m4.val m1.next = some (.ptr (.loc m.next [])) := by
        rw [hm4' _ (by cxx_omega), ← hM0]; simp [Mem.val_allocate]
      have hSv : m4.val (m1.next + 1) = some (.ptr b) := by rw [hm4' _ (by cxx_omega), ← hM0]; simp [Mem.val_allocate]
      have hGv : m4.val (m1.next + 1 + 1) = some (.bv 8 sa) := by rw [hm4' _ (by cxx_omega), ← hM0]; simp [Mem.val_allocate]
      cxx_frame [hLv, hSv, hGv]
      refine ⟨Mem.wf_setVal (Mem.wf_setVal (Mem.wf_setVal hwf4 (by cxx_omega)) (by simp; cxx_omega)) (by simp; cxx_omega),
        fun b' hb' => ?_⟩
      rw [ite_eq_right (by cxx_omega), ite_eq_right (by cxx_omega), ite_eq_right (by cxx_omega), hm4 b' hb']
    · simp only [hc, Bool.false_eq_true, if_false, wp_pure]
      exact ⟨hwf4, trivial, hm4, hL4, hS4, hG4⟩
  obtain ⟨hwfM, hnM, hfM, hLM, hSM, hGM⟩ := h
  have hMm : ∀ b', b' < m.next → M.val b' = m.val b' := fun b' hb' => by rw [hfM b' (by cxx_omega), hm1m b' hb']
  have hvM : vectorAt 64 M (.loc pb pp) (xs.map Storable.toVal) := vectorAt_frame hx hwf hMm
  have hpbm : pb < m.next := by obtain ⟨_, _, he, h⟩ := vectorAt_blk_lt hx hwf; simp at he; cxx_omega
  have hdM : vectorData M (.loc pb pp) d2 := vectorData_frame hd (fun b' hb' => by
    simp [Ptr.block] at hb'; subst hb'; exact hMm _ hpbm)
  have hsV : spanAt 64 M (.loc m.next []) d2 xs := spanAt_frame hs1 hwf1 (fun b' hb' => hfM b' hb')
  have hsB : spanAt 64 M b db ys := spanAt_frame hy hwf hMm
  have hceq : absLowerB xs ys = true → xs.length = ys.length := fun h => by
    unfold absLowerB at h; simp at h; cxx_omega
  have hsL : spanAt 64 M (if absLowerB xs ys then b else .loc m.next []) (if absLowerB xs ys then db else d2)
      (if absLowerB xs ys then ys else xs) := by split <;> assumption
  have hsS : spanAt 64 M (if absLowerB xs ys then .loc m.next [] else b) (if absLowerB xs ys then d2 else db)
      (if absLowerB xs ys then xs else ys) := by split <;> assumption
  have hlL : (if absLowerB xs ys then ys else xs).length = xs.length := by split <;> simp_all
  have hlS : (if absLowerB xs ys then xs else ys).length = ys.length := by split <;> simp_all
  have hiff := absLowerB_iff_of_le xs ys hyx hnorm
  have hle : value (if absLowerB xs ys then xs else ys) ≤ value (if absLowerB xs ys then ys else xs) := by
    split <;> simp_all <;> cxx_omega
  have hcase : (d2 = (if absLowerB xs ys then db else d2) ∧
        (0 < (if absLowerB xs ys then xs else ys).length → Apart (if absLowerB xs ys then db else d2)
          (if absLowerB xs ys then d2 else db))) ∨
      (d2 = (if absLowerB xs ys then d2 else db) ∧
        (BitVec.ofNat 64 (if absLowerB xs ys then xs else ys).length).toNat =
          (BitVec.ofNat 64 (if absLowerB xs ys then ys else xs).length).toNat ∧
        (0 < (if absLowerB xs ys then ys else xs).length → Apart (if absLowerB xs ys then d2 else db)
          (if absLowerB xs ys then db else d2))) ∨
      (d2 = (if absLowerB xs ys then db else d2) ∧ (if absLowerB xs ys then d2 else db) = (if absLowerB xs ys then db else d2) ∧
        (if absLowerB xs ys then xs else ys) = (if absLowerB xs ys then ys else xs) ∧
        BitVec.ofNat 64 (if absLowerB xs ys then xs else ys).length =
          BitVec.ofNat 64 (if absLowerB xs ys then ys else xs).length) := by
    by_cases hc : absLowerB xs ys = true
    · simp only [hc, ↓reduceIte]
      refine .inr (.inl ⟨trivial, by rw [hceq hc], fun h => ?_⟩)
      rcases hsep with hsep | ⟨hyx', -⟩
      · exact hsep d2 hd h
      · subst hyx'; exact absurd (hiff.1 hc) (Nat.lt_irrefl _)
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
      rcases hsep with hsep | ⟨hyx', hdb⟩
      · exact .inl ⟨trivial, fun h => hsep d2 hd h⟩
      · subst hyx'; exact .inr (.inr ⟨trivial, vectorData_unique hdb hd, rfl, rfl⟩)
  generalize (if absLowerB xs ys then b else .loc m.next []) = pL at hsL hLM
  generalize (if absLowerB xs ys then .loc m.next [] else b) = pS at hsS hSM
  cxx_vcgen
  rw [wp_vector_size hvM]
  refine ⟨_, hLM, _, Storable.ofVal_toVal _, ⟨_, hsL.1⟩, ?_⟩
  rw [wp_span_size hsL, hlL]
  simp only [List.length_map, beq_self_eq_true, Arith.toBool]
  refine ⟨fun _ => ?_, fun h => by simp at h⟩
  refine ⟨_, hLM, _, Storable.ofVal_toVal _, ⟨_, hsL.1⟩, ?_⟩
  rw [wp_span_data hsL]
  refine ⟨_, hLM, _, Storable.ofVal_toVal _, ⟨_, hsL.1⟩, ?_⟩
  rw [wp_span_size hsL]
  refine ⟨_, hSM, _, Storable.ofVal_toVal _, ⟨_, hsS.1⟩, ?_⟩
  rw [wp_span_data hsS]
  refine ⟨_, hSM, _, Storable.ofVal_toVal _, ⟨_, hsS.1⟩, ?_⟩
  rw [wp_span_size hsS]
  refine wp_vector_data hvM _ _ (fun d' hd' => ?_)
  rw [← vectorData_unique hdM hd']
  -- The block of `a`'s storage; one that `M` does not have when it has none.
  obtain ⟨rk, hrk, hrkne⟩ : ∃ rk, (∀ b', d2.block = some b' → b' = rk) ∧ ∀ b', b' < M.next → d2.block ≠ some b' → b' ≠ rk := by
    cases h : d2.block with
    | none => exact ⟨M.next, by simp, fun b' hb' _ => by cxx_omega⟩
    | some b0 => exact ⟨b0, by simp, fun b' _ hne e => hne (by rw [e])⟩
  refine wp_consequence (fun _ M2 h => ?_) (fun _ _ h => h.elim)
    (sub_arrays_any_correct _ _ d2 _ _ _ _ M hwfM hsL.2.2 hsS.2.2 (toNat_ofNat_lt hsL.2.1).symm
      (toNat_ofNat_lt hsS.2.1).symm (by rw [toNat_ofNat_lt hsL.2.1, toNat_ofNat_lt hsS.2.1, hlL, hlS]; exact hyx)
      hle hcase rk hrk)
  obtain ⟨out, hout, hlo, hval, hk2', hsh2'⟩ := h
  have hwf2' := hk2'.wf
  have hn2' := hk2'.next_le
  have hfr2' : ∀ b', b' < M.next → d2.block ≠ some b' → M2.val b' = M.val b' := fun b' hb' hne =>
    hk2'.val b' hb' (hrkne b' hb' hne)
  rw [toNat_ofNat_lt (by rw [hlL]; exact hxl), hlL] at hlo
  have hk : M2.val pb = M.val pb := hfr2' pb (by cxx_omega) (hdp d2 hd)
  have hv2 : vectorAt 64 M2 (.loc pb pp) (out.map Storable.toVal) :=
    vectorAt_of_storage (xs := out) hvM (fun b' hb' => by
      simp only [Ptr.block, Option.some.injEq] at hb'; subst hb'; exact hk) (by simp; cxx_omega)
    (fun d' hd' => by
      have := vectorData_unique hdM hd'; subst this
      exact ⟨fun h => hout (by rw [hlo]; simpa using h), fun b' es hb' hv => by obtain rfl := hrk b' hb'; exact hsh2' es hv⟩)
  have hvd2 : vectorData M2 (.loc pb pp) d2 :=
    vectorData_frame hdM (fun b' hb' => by simp only [Ptr.block, Option.some.injEq] at hb'; subst hb'; exact hk)
  refine wp_consequence (fun _ M3 h => ?_) (fun _ _ h => h.elim) (remove_trailing_zeros_correct _ out M2 hwf2' hv2)
  obtain ⟨zs, hz, hzv, hzn, hzl, hk3', hvd3', hpath3'⟩ := h
  have hwf3' := hk3'.wf
  have hn3' := hk3'.next_le
  have hfr3' := vectorBlocks_val hk3'
  cxx_vcgen [cxx_fn% std.ref, cxx_fn% std.reference_wrapper.ctor]
  cxx_unfold_classes
  simp only [Ptr.field_loc, List.nil_append]
  have hsome : ∀ {M' : Mem} {b' : Nat} {q : List Nat} {v : Val}, M'.read (.loc b' q) = some v →
      (M'.val b').isSome = true := fun {M'} {b'} {q} {v} h => by
    rw [Mem.read_loc] at h; cases e : M'.val b' <;> simp_all
  have hrbm : rb < m.next := Mem.blk_lt_of_read hwf hr0
  have hn2'' := hn2'
  have hM3 : ∀ b', b' < M.next → b' ≠ pb → d2.block ≠ some b' → M3.val b' = M.val b' := fun b' hb' h1 h2 => by
    rw [hfr3' b' (by cxx_omega) (by simp [Ptr.block]; exact Ne.symm h1) (fun d' hd' => by
      rw [vectorData_unique hd' hvd2]; exact h2), hfr2' b' hb' h2]
  have hcell : ∀ b', m.next ≤ b' → b' < M.next → M3.val b' = M.val b' := fun b' h1 h2 =>
    hM3 b' h2 (by cxx_omega) (fun e => by have := hdl _ e; cxx_omega)
  have hrbM3 : M3.val rb = m.val rb := by rw [hM3 rb (by cxx_omega) hrp (hrd d2 hd), hMm rb hrbm]
  obtain ⟨A1, hA1⟩ := Mem.write_exists (M3.allocate (.struct [.indeterminate])) M3.next [0]
    (Storable.toVal (Ptr.loc pb pp)) .indeterminate (by rw [Mem.read_loc, Mem.val_allocate, ite_eq_left rfl]; rfl)
  have hA1r : A1.read (.loc M3.next []) = some (.struct [Storable.toVal (Ptr.loc pb pp)]) := by
    have := Mem.write_field _ _ (Ptr.loc M3.next []) [.indeterminate] 0 _
      (by rw [Mem.read_loc, Mem.val_allocate, ite_eq_left rfl]; rfl) hA1
    simpa using this
  have hA1v : ∀ b', b' ≠ M3.next → A1.val b' = M3.val b' := fun b' h => by
    rw [Mem.val_write_other _ _ _ _ _ _ hA1 (Ne.symm h), Mem.val_allocate, ite_eq_right h]
  obtain ⟨A2, hA2⟩ := Mem.write_exists A1 rb (rp ++ [0]) (.struct [Storable.toVal (Ptr.loc pb pp)]) v0
    (by rw [Mem.read_of_val_eq (hA1v rb (by cxx_omega)), Mem.read_of_val_eq hrbM3]; exact hr0)
  have hA2v : ∀ b', b' ≠ rb → A2.val b' = A1.val b' := fun b' h => Mem.val_write_other _ _ _ _ _ _ hA2 (Ne.symm h)
  have hA2G : A2.read (.loc (m1.next + 1 + 1) []) = some (Storable.toVal (if absLowerB xs ys then sb else sa)) := by
    rw [Mem.read_of_val_eq (hA2v _ (by cxx_omega)), Mem.read_of_val_eq (hA1v _ (by cxx_omega)),
      Mem.read_of_val_eq (hcell _ (by cxx_omega) (by cxx_omega))]
    exact hGM
  refine ⟨A1, hA1, _, hA1r, A2, hA2, _, hA2G, _, Storable.ofVal_toVal _, ?_⟩
  obtain ⟨A3, hA3⟩ := Mem.write_exists A2 rb (rp ++ [1]) (Storable.toVal (if absLowerB xs ys then sb else sa)) v1
    (by rw [Mem.read_write_other _ _ _ _ _ _ _ hA2 (.inr (PathDisjoint.append_singleton (by decide))),
      Mem.read_of_val_eq (hA1v rb (by cxx_omega)), Mem.read_of_val_eq hrbM3]; exact hr1)
  have hA3r1 := Mem.read_write_same _ _ _ _ _ hA3
  have hA3v : ∀ b', b' ≠ rb → b' ≠ M3.next → A3.val b' = M3.val b' := fun b' h1 h2 => by
    rw [Mem.val_write_other _ _ _ _ _ _ hA3 (Ne.symm h1), hA2v b' h1, hA1v b' h2]
  have hA3n : A3.next = M3.next + 1 := by
    rw [Mem.write_next _ _ _ _ hA3, Mem.write_next _ _ _ _ hA2, Mem.write_next _ _ _ _ hA1]; simp
  have hA3wf : A3.wf := Mem.wf_write (Mem.wf_write (Mem.wf_write (Mem.wf_allocate hwf3' _) hA1) hA2) hA3
  refine ⟨A3, hA3, ?_, ?_⟩
  · rw [Mem.val_write_other _ _ _ _ _ _ hA3 (by cxx_omega), Mem.val_write_other _ _ _ _ _ _ hA2 (by cxx_omega)]
    exact hsome hA1r
  have hF : ∀ b', b' < m.next → b' ≠ rb → (((((A3.deallocate M3.next).deallocate (m1.next + 1 + 1)).deallocate
      (m1.next + 1)).deallocate m1.next).deallocate m.next).val b' = M3.val b' := fun b' h1 h2 => by
    simp only [Mem.val_deallocate]
    rw [ite_eq_right (by cxx_omega), ite_eq_right (by cxx_omega), ite_eq_right (by cxx_omega), ite_eq_right (by cxx_omega), ite_eq_right (by cxx_omega),
      hA3v b' h2 (by cxx_omega)]
  have hcs : ∀ b', m.next ≤ b' → b' < M.next → ∀ q v, M.read (.loc b' q) = some v → (A3.val b').isSome = true :=
    fun b' h1 h2 q v h => by rw [hA3v b' (by cxx_omega) (by cxx_omega), hcell b' h1 h2]; exact hsome h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [Mem.val_deallocate]; rw [ite_eq_right (by cxx_omega)]; exact hcs _ (by cxx_omega) (by cxx_omega) _ _ hGM
  · simp only [Mem.val_deallocate]; rw [ite_eq_right (by cxx_omega), ite_eq_right (by cxx_omega)]
    exact hcs _ (by cxx_omega) (by cxx_omega) _ _ hSM
  · simp only [Mem.val_deallocate]; rw [ite_eq_right (by cxx_omega), ite_eq_right (by cxx_omega), ite_eq_right (by cxx_omega)]
    exact hcs _ (by cxx_omega) (by cxx_omega) _ _ hLM
  · simp only [Mem.val_deallocate]; rw [ite_eq_right (by cxx_omega), ite_eq_right (by cxx_omega), ite_eq_right (by cxx_omega), ite_eq_right (by cxx_omega)]
    exact hcs _ (by cxx_omega) (by cxx_omega) _ _ hsV.1
  refine ⟨zs, ?_, by rw [hzv, hval]; cases absLowerB xs ys <;> rfl, hzn, by cxx_omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact vectorAt_congr hz (hvd3' d2 hvd2)
      (fun b' hb' => by simp [Ptr.block] at hb'; subst hb'; exact hF _ hpbm (Ne.symm hrp))
      (fun b' hb' => hF b' (hdl _ hb') (fun e => hrd d2 hd (e ▸ hb')))
  · rw [Mem.read_deallocate_other (by cxx_omega), Mem.read_deallocate_other (by cxx_omega),
      Mem.read_deallocate_other (by cxx_omega), Mem.read_deallocate_other (by cxx_omega),
      Mem.read_deallocate_other (by cxx_omega), hA3r1, toVal_bv]
  · exact Mem.wf_deallocate (Mem.wf_deallocate (Mem.wf_deallocate (Mem.wf_deallocate (Mem.wf_deallocate hA3wf
      (by cxx_omega)) (by simp only [Mem.deallocate_next]; cxx_omega)) (by simp only [Mem.deallocate_next]; cxx_omega))
      (by simp only [Mem.deallocate_next]; cxx_omega)) (by simp only [Mem.deallocate_next]; cxx_omega)
  · simp only [Mem.deallocate_next]; cxx_omega
  · exact fun b' hb' h1 h2 hnd => by rw [hF b' hb' h2, hM3 b' (by cxx_omega) h1 (hnd d2 hd), hMm b' hb']
  · exact fun q hq => by
      rw [Mem.read_of_val_eq (hF pb hpbm (Ne.symm hrp)), hpath3' pb pp rfl q hq, Mem.read_of_val_eq hk,
        Mem.read_of_val_eq (hMm pb hpbm)]
  · exact fun d' hd' => by
      rw [vectorData_unique hd' hd]
      exact vectorData_frame (hvd3' d2 hvd2) (fun b' hb' => by
        simp [Ptr.block] at hb'; subst hb'; exact hF _ hpbm (Ne.symm hrp))

end InplaceProofs
