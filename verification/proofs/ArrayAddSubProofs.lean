/-
Proofs about `add_arrays` and `sub_arrays` (libs/bigint/src/add_sub/AddSubCppImpl.cpp) and the
loops under them (libs/bigint/src/arithmetic/ArrayAddSub.cpp), for every array length. The same
script is checked for 64- and 32-bit limbs (the configurations limb64 and limb32).
-/
import Gen.Bigint
import CxxTactic
import Limbs

open Cxx

namespace ArrayAddSubProofs

open Limbs

/-! ## `add_carry_simple` and `sub_borrow_simple` -/

/-- What `add_carry_simple(carry, a, b, destination)` does: it stores `a + carry + b` (wrapping)
at `destination` and returns the carry out. -/
@[cxx_spec] theorem wp_add_carry_simple (c x y : BitVec W) (d : Ptr) (Q : BitVec W → Mem → Prop)
    (E : Exn → Mem → Prop) (m : Mem) :
    wp (Cpp.yabil.bigint.arithmetic.anonymous.«GenericArithProvider<false>».add_carry_simple c x y d) Q E m ↔
      ∃ m', m.write d (.bv W (x + c + y)) = some m' ∧
        Q (Arith.ofBool W (BitVec.ult (x + c) c) + Arith.ofBool W (BitVec.ult (x + c + y) (x + c))) m' := by
  cxx_vcgen [Cpp.yabil.bigint.arithmetic.anonymous.«GenericArithProvider<false>».add_carry_simple]
  exact Iff.rfl

/-- What `sub_borrow_simple(borrow, a, b, destination)` does: it stores `a - b - borrow`
(wrapping) at `destination` and returns the borrow out. -/
@[cxx_spec] theorem wp_sub_borrow_simple (c x y : BitVec W) (d : Ptr) (Q : BitVec W → Mem → Prop)
    (E : Exn → Mem → Prop) (m : Mem) :
    wp (Cpp.yabil.bigint.arithmetic.anonymous.«GenericArithProvider<false>».sub_borrow_simple c x y d) Q E m ↔
      ∃ m', m.write d (.bv W (x - y - c)) = some m' ∧
        Q (if (x != y) = true then Arith.ofBool W (BitVec.ult x y) else c) m' := by
  cxx_vcgen [Cpp.yabil.bigint.arithmetic.anonymous.«GenericArithProvider<false>».sub_borrow_simple]
  by_cases h : (x != y) = true <;> simp only [h, ite_true, ite_false, Bool.false_eq_true] <;>
    exact ⟨fun ⟨m', hw, hq⟩ => ⟨m', hw, by simp_all⟩, fun ⟨m', hw, hq⟩ => ⟨m', hw, by simp_all⟩⟩

/-- The sum after one more limb: `r[i] = d` with `d + 2^W · carry_out = carry + a[i] + b[i]`. -/
theorem addInv_arith (out la lb : List (BitVec W)) (c0 cy d co : BitVec W) (i : Nat)
    (hi : i < out.length) (hia : i < la.length)
    (hsum : value (out.take i) + 2 ^ (W * i) * cy.toNat = value (la.take i) + value (lb.take i) + c0.toNat)
    (hstep : d.toNat + 2 ^ W * co.toNat = cy.toNat + la[i].toNat + (limbAt lb i).toNat) :
    value ((out.set i d).take (i + 1)) + 2 ^ (W * (i + 1)) * co.toNat =
      value (la.take (i + 1)) + value (lb.take (i + 1)) + c0.toNat := by
  rw [value_take_set_succ out i d hi, value_take_succ la i hia, value_take_succ_limbAt lb i]
  have hP : 2 ^ (W * (i + 1)) = 2 ^ (W * i) * 2 ^ W := by rw [Nat.mul_succ, Nat.pow_add]
  rw [hP]
  have hmul := congrArg (2 ^ (W * i) * ·) hstep
  simp only [Nat.mul_add] at hmul
  rw [Nat.mul_assoc]
  cxx_omega

/-! ## `add_arrays_with_carry` -/

/-- The state of both loops of `add_arrays_with_carry` after `i` limbs (`lo ≤ i ≤ hi`): the
counter `i` (in block `ib`), the operands unchanged, a carry of 0 or 1, the extra limb
`r[a_size]` still 0, `r[0..i) + carry · 2^(W·i) = a[0..i) + b[0..i) + carry_in`, and the array of `r`'s block
`rk` has the length it has in `m0`. -/
def AddInv (m0 : Mem) (ib rk : Nat) (a b r : Ptr) (la lb : List (BitVec W)) (c0 : BitVec W) (lo hi : Nat)
    (cy : BitVec W) (m : Mem) : Prop :=
  ∃ i : BitVec 64, m.read (.loc ib []) = some (.bv 64 i) ∧ lo ≤ i.toNat ∧ i.toNat ≤ hi ∧
    cy.toNat ≤ 1 ∧ elemsAt m a la ∧ elemsAt m b lb ∧
    ∃ out : List (BitVec W), elemsAt m r out ∧ out.length = la.length + 1 ∧
      out[la.length]? = some 0 ∧
      value (out.take i.toNat) + 2 ^ (W * i.toNat) * cy.toNat =
        value (la.take i.toNat) + value (lb.take i.toNat) + c0.toNat ∧
      ∀ es, m0.val rk = some (.array es) → ∃ es', m.val rk = some (.array es') ∧ es'.length = es.length

/-- **`arithmetic::add_arrays_with_carry(a, a_size, b, b_size, r, carry)`** for `b_size ≤ a_size`, an output array `r`
of `a_size + 1` limbs apart from `a` and `b` whose last limb is 0, and a carry of 0 or 1: `r` ends up holding
`a + b + carry`; `a` and `b` are unchanged, and the memory is kept but for `r`'s block `rk` (`KeepsExcept`), whose
array keeps its length. -/
theorem add_arrays_with_carry_correct (a b r : Ptr) (la lb lr : List (BitVec W)) (na nb : BitVec 64)
    (c : BitVec W) (m : Mem)
    (hwf : m.wf) (ha : elemsAt m a la) (hb : elemsAt m b lb) (hr : arrayAt m r lr)
    (hla : la.length = na.toNat) (hlb : lb.length = nb.toNat) (hlr : lr.length = na.toNat + 1)
    (hz : lr[na.toNat]? = some 0) (hab : nb.toNat ≤ na.toNat) (hc : c.toNat ≤ 1)
    (hra : 0 < la.length → Apart r a) (hrb : 0 < lb.length → Apart r b) (rk : Nat)
    (hrk : ∀ b, r.block = some b → b = rk) :
    wpOk (Cpp.yabil.bigint.arithmetic.add_arrays_with_carry a na b nb r c) (fun _ m' =>
      ∃ out : List (BitVec W), arrayAt m' r out ∧ out.length = na.toNat + 1 ∧
        value out = value la + value lb + c.toNat ∧ elemsAt m' a la ∧ elemsAt m' b lb ∧ KeepsExcept (· = rk) m m' ∧
        (∀ es, m.val rk = some (.array es) → ∃ es', m'.val rk = some (.array es') ∧ es'.length = es.length)) m := by
  cxx_vcgen [Cpp.yabil.bigint.arithmetic.add_arrays_with_carry]
  have hule : nb.ule na = true := by simp [BitVec.ule]; cxx_omega
  simp only [hule]
  refine ⟨fun _ => ?_, fun h => by simp at h⟩
  obtain ⟨m1, hw1⟩ := Mem.write_exists (m.allocate Val.indeterminate) m.next [] (Storable.toVal (0#64))
    Val.indeterminate (by simp [Mem.read_loc])
  refine ⟨m1, hw1, ?_⟩
  -- The counter lives in the new block `m.next`; the arrays are in older blocks.
  have hnext : ∀ {p : Ptr} {l : List (BitVec W)}, elemsAt m p l → 0 < l.length → p.block ≠ some m.next :=
    fun h => h.block_ne_next hwf
  have hm1 : ∀ {p : Ptr} {l : List (BitVec W)}, elemsAt m p l → elemsAt m1 p l := fun h =>
    elemsAt.write_other_block (fun hl => arrayAt_allocate (h hl) hwf _) m.next [] _ hw1 (hnext h)
  have hr0 : elemsAt m r lr := fun _ => hr
  have hi1 : m1.read (.loc m.next []) = some (.bv 64 0) := Mem.read_write_same _ _ _ _ _ hw1
  have hk1 : Keeps m m1 := by cxx_kept
  have hl1 : ∀ es, m.val rk = some (.array es) → ∃ es', m1.val rk = some (.array es') ∧ es'.length = es.length :=
    fun es h => ⟨es, by rw [hk1.val rk (Mem.blk_lt_of_val hwf h)]; exact h, rfl⟩
  -- Freeing the counter keeps the length of `rk`'s array.
  have hfree : ∀ M : Mem,
      (∀ es, m.val rk = some (.array es) → ∃ es', M.val rk = some (.array es') ∧ es'.length = es.length) →
      ∀ es, m.val rk = some (.array es) → ∃ es', (M.deallocate m.next).val rk = some (.array es') ∧
        es'.length = es.length := fun M hM es h => by
    obtain ⟨es', h', hl'⟩ := hM es h
    exact ⟨es', by rw [Mem.val_deallocate_ne (by have := Mem.blk_lt_of_val hwf h; cxx_omega)]; exact h', hl'⟩
  apply wp_forever_rel (KeepsExcept (fun b => b = rk ∨ b = m.next)) (fun h₁ h₂ => h₁.trans h₂ fun _ _ h => h) _ _
    (fun ⟨cy⟩ => AddInv m m.next rk a b r la lb c 0 nb.toNat cy) (fun _ m' => nb.toNat - cnt m' m.next) _ _ _ (KeepsExcept.refl _ hk1.wf)
  · exact ⟨0, hi1, by simp, by simp, hc, hm1 ha, hm1 hb, lr, hm1 hr0, by cxx_omega, by rw [hla]; exact hz,
      by simp [value], hl1⟩
  · rintro ⟨cy⟩ m' ⟨i, hi, hlo, hhi, hcy, ha', hb', out, hr', hlen, hz', hsum, hl'⟩ hR
    cxx_vcgen
    have hnl := nb.isLt
    refine ⟨_, hi, i, by simp, fun hge => ?_, fun hlt => ?_⟩
    · have hin : i.toNat = nb.toNat := by simp [BitVec.ult] at hge; cxx_omega
      refine ⟨KeepsExcept.refl _ hR.wf, fun hR1 => ?_⟩
      apply wp_forever_rel (KeepsExcept (fun b => b = rk ∨ b = m.next)) (fun h₁ h₂ => h₁.trans h₂ fun _ _ h => h) _ _
        (fun ⟨cy⟩ => AddInv m m.next rk a b r la lb c nb.toNat na.toNat cy) (fun _ m' => na.toNat - cnt m' m.next) _ _ _
        (KeepsExcept.refl _ hR1.wf)
      · exact ⟨i, hi, by cxx_omega, by cxx_omega, hcy, ha', hb', out, hr', hlen, hz', hsum, hl'⟩
      · rintro ⟨cy⟩ m' ⟨i, hi, hlo, hhi, hcy, ha', hb', out, hr', hlen, hz', hsum, hl'⟩ hR2
        cxx_vcgen
        have hnl := na.isLt
        refine ⟨_, hi, i, by simp, fun hge => ?_, fun hlt => ?_⟩
        · have hin : i.toNat = na.toNat := by simp [BitVec.ult] at hge; cxx_omega
          rw [hin, ← hla, List.take_of_length_le (Nat.le_refl _),
            List.take_of_length_le (by cxx_omega : lb.length ≤ la.length)] at hsum
          have hsome := Mem.val_isSome_of_read hi
          -- `cxx_vcgen` splits `if (carry)` into the two implications.
          refine ⟨KeepsExcept.refl _ hR2.wf, fun hR3 => ⟨fun hne => ?_, fun hc0' => ?_⟩⟩
          rotate_left
          · have hc0 : cy = 0 := by simpa using hc0'
            subst hc0
            refine ⟨hsome, out, arrayAt_deallocate (hr' (by cxx_omega)) _ (hnext hr0 (by cxx_omega)), by cxx_omega, ?_,
              ha'.deallocate _ (hnext ha), hb'.deallocate _ (hnext hb), by cxx_kept, hfree _ hl'⟩
            rw [value_eq_take_last out la.length hlen]
            have : out[la.length] = 0 := by
              rw [List.getElem?_eq_getElem (by cxx_omega)] at hz'; exact Option.some.inj hz'
            rw [this]; simpa using hsum
          · try cxx_vcgen
            have hko : la.length < out.length := by cxx_omega
            refine ⟨_, hi, i, by simp, ?_⟩
            rw [hin, ← hla, wp_ptrAdd_nat_arrayAt (hr' (by cxx_omega)) _ (Nat.le_of_lt hko)]
            have hrA := hr' (by cxx_omega)
            obtain ⟨m2, hw2⟩ := arrayAt_write_exists hrA _ hko (Storable.toVal cy)
            have hr2 := arrayAt_write hrA _ hko cy hw2
            obtain ⟨rb, rq, hrq, hrblk⟩ := arrayAt_loc hrA (la.length : Int)
            have hw2' := hw2
            rw [hrq] at hw2'
            have ha2 := ha'.write_other_block rb rq _ hw2' (fun hl => hra hl rb hrblk)
            have hb2 := hb'.write_other_block rb rq _ hw2' (fun hl => hrb hl rb hrblk)
            have hrbib : rb ≠ m.next := fun e => hnext hr0 (by cxx_omega) (hrblk.trans (by rw [e]))
            have hrbk : rb = rk := hrk rb hrblk
            have hi2 : m2.read (.loc m.next []) = some (.bv 64 i) := by
              rw [Mem.read_write_other m' m2 rb rq _ m.next [] hw2' (Or.inl hrbib), hi]
            -- The write of the carry into `r[a_size]` keeps the length of `rk`'s array.
            have hl2 : ∀ es, m.val rk = some (.array es) → ∃ es', m2.val rk = some (.array es') ∧
                es'.length = es.length := fun es h => by
              obtain ⟨e1, h1, l1⟩ := hl' es h
              obtain ⟨b0, pre, j, _, hre, -⟩ := hrA
              obtain rfl := hrk b0 (by rw [hre]; rfl)
              rw [hre, Ptr.offset_elem] at hw2
              obtain ⟨e2, h2, l2⟩ := Mem.write_array_length _ _ _ _ _ (by simp) hw2 e1 h1
              exact ⟨e2, h2, l2.trans l1⟩
            refine ⟨m2, hw2, Mem.val_isSome_of_read hi2, out.set la.length cy, arrayAt_deallocate hr2 _ (hnext hr0 (by cxx_omega)),
              by simp; cxx_omega, ?_, ha2.deallocate _ (hnext ha), hb2.deallocate _ (hnext hb), by cxx_kept, hfree _ hl2⟩
            rw [value_eq_take_last _ la.length (by simpa using hlen), List.take_set_of_le (Nat.le_refl _)]
            simp only [List.getElem_set_self]
            cxx_omega
        · have hk : i.toNat < na.toNat := by simp [BitVec.ult] at hlt; cxx_omega
          have hka : i.toNat < la.length := by cxx_omega
          have hko : i.toNat < out.length := by cxx_omega
          refine ⟨_, hi, i, by simp, ?_⟩
          rw [wp_ptrAdd_nat_arrayAt (ha' (by cxx_omega)) _ (Nat.le_of_lt hka)]
          refine ⟨_, read_offset_arrayAt (ha' (by cxx_omega)) _ hka, la[i.toNat], by simp, _, hi, i, by simp, ?_⟩
          rw [wp_ptrAdd_nat_arrayAt (hr' (by cxx_omega)) _ (Nat.le_of_lt hko)]
          cxx_unfold
          cxx_vcgen
          obtain ⟨m2, hw2, hi2, m3, hw3, hi3, ha3, hb3, hr3, hk3, hl3⟩ := iteration_mem hR2.wf hi hrk hl' ha' hb' (hr' (by cxx_omega)) hko hra hrb
            (hnext ha) (hnext hb) (hnext hr0 (by cxx_omega)) (la[i.toNat] + cy + 0#W)
          have hi1 : (i + 1#64).toNat = i.toNat + 1 := by simp [BitVec.toNat_add]; cxx_omega
          obtain ⟨hstep, hco⟩ := addCarry_step W_pos cy la[i.toNat] 0#W hcy
          simp only [Arith.ofBool] at hstep hco
          refine ⟨m2, hw2, _, hi2, i, by simp, m3, hw3, hk3, ⟨i + 1#64, hi3, by cxx_omega, by cxx_omega, hco, ha3, hb3,
            out.set i.toNat _, hr3, by simpa using hlen, ?_, ?_,
            hl3⟩, ?_⟩
          · rw [List.getElem?_set_ne (by cxx_omega)]; exact hz'
          · rw [hi1]
            refine addInv_arith out la lb c cy _ _ i.toNat hko hka hsum ?_
            have : limbAt lb i.toNat = 0#W := by
              simp [limbAt, List.getD_eq_getElem?_getD, List.getElem?_eq_none_iff.mpr (by cxx_omega : lb.length ≤ i.toNat)]
            rw [this]; exact hstep
          · rw [cnt_eq hi3, cnt_eq hi, hi1]; cxx_omega
    · have hk : i.toNat < nb.toNat := by simp [BitVec.ult] at hlt; cxx_omega
      have hka : i.toNat < la.length := by cxx_omega
      have hkb : i.toNat < lb.length := by cxx_omega
      have hko : i.toNat < out.length := by cxx_omega
      refine ⟨_, hi, i, by simp, ?_⟩
      rw [wp_ptrAdd_nat_arrayAt (ha' (by cxx_omega)) _ (Nat.le_of_lt hka)]
      refine ⟨_, read_offset_arrayAt (ha' (by cxx_omega)) _ hka, la[i.toNat], by simp, _, hi, i, by simp, ?_⟩
      rw [wp_ptrAdd_nat_arrayAt (hb' (by cxx_omega)) _ (Nat.le_of_lt hkb)]
      refine ⟨_, read_offset_arrayAt (hb' (by cxx_omega)) _ hkb, lb[i.toNat], by simp, _, hi, i, by simp, ?_⟩
      rw [wp_ptrAdd_nat_arrayAt (hr' (by cxx_omega)) _ (Nat.le_of_lt hko)]
      cxx_unfold
      cxx_vcgen
      obtain ⟨m2, hw2, hi2, m3, hw3, hi3, ha3, hb3, hr3, hk3, hl3⟩ := iteration_mem hR.wf hi hrk hl' ha' hb' (hr' (by cxx_omega)) hko hra hrb
        (hnext ha) (hnext hb) (hnext hr0 (by cxx_omega)) (la[i.toNat] + cy + lb[i.toNat])
      have hi1 : (i + 1#64).toNat = i.toNat + 1 := by simp [BitVec.toNat_add]; cxx_omega
      obtain ⟨hstep, hco⟩ := addCarry_step W_pos cy la[i.toNat] lb[i.toNat] hcy
      simp only [Arith.ofBool] at hstep hco
      refine ⟨m2, hw2, _, hi2, i, by simp, m3, hw3, hk3, ⟨i + 1#64, hi3, by cxx_omega, by cxx_omega, hco, ha3, hb3,
        out.set i.toNat _, hr3, by simpa using hlen, ?_, ?_,
            hl3⟩, ?_⟩
      · rw [List.getElem?_set_ne (by cxx_omega)]; exact hz'
      · rw [hi1]
        refine addInv_arith out la lb c cy _ _ i.toNat hko hka hsum ?_
        have : limbAt lb i.toNat = lb[i.toNat] := by simp [limbAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkb]
        rw [this]; cxx_omega
      · rw [cnt_eq hi3, cnt_eq hi, hi1]; cxx_omega

/-- **`add_arrays(a, a_size, b, b_size, r)`**, the addition `operator+` and `+=` use: for any `a`,
any `b` with `b_size ≤ a_size` and any output array `r` of `a_size + 1` limbs that does not
overlap them and ends with a 0 limb, `r` ends up holding `a + b`; the memory is kept but for `r`'s block `rk`. -/
theorem add_arrays_correct (a b r : Ptr) (la lb lr : List (BitVec W)) (na nb : BitVec 64) (m : Mem)
    (hwf : m.wf) (ha : elemsAt m a la) (hb : elemsAt m b lb) (hr : arrayAt m r lr)
    (hla : la.length = na.toNat) (hlb : lb.length = nb.toNat) (hlr : lr.length = na.toNat + 1)
    (hz : lr[na.toNat]? = some 0) (hab : nb.toNat ≤ na.toNat)
    (hra : 0 < la.length → Apart r a) (hrb : 0 < lb.length → Apart r b) (rk : Nat)
    (hrk : ∀ b, r.block = some b → b = rk) :
    wpOk (Cpp.yabil.bigint.add_arrays a na b nb r) (fun _ m' =>
      ∃ out : List (BitVec W), arrayAt m' r out ∧ out.length = na.toNat + 1 ∧
        value out = value la + value lb ∧ elemsAt m' a la ∧ elemsAt m' b lb ∧ KeepsExcept (· = rk) m m' ∧
        (∀ es, m.val rk = some (.array es) → ∃ es', m'.val rk = some (.array es') ∧ es'.length = es.length)) m := by
  cxx_vcgen [Cpp.yabil.bigint.add_arrays]
  refine wp_consequence (fun _ _ h => ?_) (fun _ _ h => h)
    (add_arrays_with_carry_correct a b r la lb lr na nb 0 m hwf ha hb hr hla hlb hlr hz hab (by simp) hra hrb rk hrk)
  simpa using h

/-! ## `sub_arrays_with_borrow` -/

/-- The difference after one more limb: `r[i] = d` with `d + b[i] + borrow = a[i] + 2^W · borrow_out`. -/
theorem subInv_arith (out la lb : List (BitVec W)) (c0 cy d co : BitVec W) (i : Nat)
    (hi : i < out.length) (hia : i < la.length)
    (hsum : value (out.take i) + value (lb.take i) + c0.toNat = value (la.take i) + 2 ^ (W * i) * cy.toNat)
    (hstep : d.toNat + (limbAt lb i).toNat + cy.toNat = la[i].toNat + 2 ^ W * co.toNat) :
    value ((out.set i d).take (i + 1)) + value (lb.take (i + 1)) + c0.toNat =
      value (la.take (i + 1)) + 2 ^ (W * (i + 1)) * co.toNat := by
  rw [value_take_set_succ out i d hi, value_take_succ la i hia, value_take_succ_limbAt lb i]
  have hP : 2 ^ (W * (i + 1)) = 2 ^ (W * i) * 2 ^ W := by rw [Nat.mul_succ, Nat.pow_add]
  rw [hP]
  have hmul := congrArg (2 ^ (W * i) * ·) hstep
  simp only [Nat.mul_add] at hmul
  rw [Nat.mul_assoc]
  cxx_omega

/-- The state of both loops of `sub_arrays_with_borrow` after `i` limbs (`lo ≤ i ≤ hi`): the
counter, the operands unchanged, a borrow of 0 or 1, `r[0..i) + b[0..i) + borrow_in = a[0..i) + borrow · 2^(W·i)`,
and the array of `r`'s block `rk` has the length it has in `m0`. -/
def SubInv (m0 : Mem) (ib rk : Nat) (a b r : Ptr) (la lb : List (BitVec W)) (c0 : BitVec W) (lo hi : Nat)
    (cy : BitVec W) (m : Mem) : Prop :=
  ∃ i : BitVec 64, m.read (.loc ib []) = some (.bv 64 i) ∧ lo ≤ i.toNat ∧ i.toNat ≤ hi ∧
    cy.toNat ≤ 1 ∧ elemsAt m a la ∧ elemsAt m b lb ∧
    ∃ out : List (BitVec W), elemsAt m r out ∧ out.length = la.length ∧
      value (out.take i.toNat) + value (lb.take i.toNat) + c0.toNat =
        value (la.take i.toNat) + 2 ^ (W * i.toNat) * cy.toNat ∧
      ∀ es, m0.val rk = some (.array es) → ∃ es', m.val rk = some (.array es') ∧ es'.length = es.length

/-- **`sub_arrays_with_borrow(a, a_size, b, b_size, r, borrow)`** for any `a`, any `b` with
`b_size ≤ a_size` (its `assert`), and any output array `r` of `a_size` limbs that does not overlap
them: `r` ends up holding `a - b - borrow` modulo `2^(W·a_size)`, that is `r + b + borrow` is `a` plus
the final borrow (0 or 1) times `2^(W·a_size)`. The memory is kept but for `r`'s block `rk` (`KeepsExcept`). -/
theorem sub_arrays_with_borrow_wrap_correct (a b r : Ptr) (la lb lr : List (BitVec W)) (na nb : BitVec 64)
    (c : BitVec W) (m : Mem)
    (hwf : m.wf) (ha : elemsAt m a la) (hb : elemsAt m b lb) (hr : elemsAt m r lr)
    (hla : la.length = na.toNat) (hlb : lb.length = nb.toNat) (hlr : lr.length = na.toNat)
    (hab : nb.toNat ≤ na.toNat) (hc : c.toNat ≤ 1)
    (hra : 0 < la.length → Apart r a) (hrb : 0 < lb.length → Apart r b) (rk : Nat)
    (hrk : ∀ b, r.block = some b → b = rk) :
    wpOk (Cpp.yabil.bigint.arithmetic.sub_arrays_with_borrow a na b nb r c) (fun _ m' =>
      ∃ out : List (BitVec W), elemsAt m' r out ∧ out.length = na.toNat ∧
        (∃ k, k ≤ 1 ∧ value out + value lb + c.toNat = value la + 2 ^ (W * na.toNat) * k) ∧
        elemsAt m' a la ∧ elemsAt m' b lb ∧ KeepsExcept (· = rk) m m' ∧
        (∀ es, m.val rk = some (.array es) → ∃ es', m'.val rk = some (.array es') ∧ es'.length = es.length)) m := by
  cxx_vcgen [Cpp.yabil.bigint.arithmetic.sub_arrays_with_borrow]
  have hule : nb.ule na = true := by simp [BitVec.ule]; cxx_omega
  simp only [hule]
  refine ⟨fun _ => ?_, fun h => by simp at h⟩
  obtain ⟨m1, hw1⟩ := Mem.write_exists (m.allocate Val.indeterminate) m.next [] (Storable.toVal (0#64))
    Val.indeterminate (by simp [Mem.read_loc])
  refine ⟨m1, hw1, ?_⟩
  have hnext : ∀ {p : Ptr} {l : List (BitVec W)}, elemsAt m p l → 0 < l.length → p.block ≠ some m.next :=
    fun h => h.block_ne_next hwf
  have hm1 : ∀ {p : Ptr} {l : List (BitVec W)}, elemsAt m p l → elemsAt m1 p l := fun h =>
    elemsAt.write_other_block (fun hl => arrayAt_allocate (h hl) hwf _) m.next [] _ hw1 (hnext h)
  have hr0 := hr
  have hi1 : m1.read (.loc m.next []) = some (.bv 64 0) := Mem.read_write_same _ _ _ _ _ hw1
  have hk1 : Keeps m m1 := by cxx_kept
  have hl1 : ∀ es, m.val rk = some (.array es) → ∃ es', m1.val rk = some (.array es') ∧ es'.length = es.length :=
    fun es h => ⟨es, by rw [hk1.val rk (Mem.blk_lt_of_val hwf h)]; exact h, rfl⟩
  -- Freeing the counter keeps the length of `rk`'s array.
  have hfree : ∀ M : Mem,
      (∀ es, m.val rk = some (.array es) → ∃ es', M.val rk = some (.array es') ∧ es'.length = es.length) →
      ∀ es, m.val rk = some (.array es) → ∃ es', (M.deallocate m.next).val rk = some (.array es') ∧
        es'.length = es.length := fun M hM es h => by
    obtain ⟨es', h', hl'⟩ := hM es h
    exact ⟨es', by rw [Mem.val_deallocate_ne (by have := Mem.blk_lt_of_val hwf h; cxx_omega)]; exact h', hl'⟩
  apply wp_forever_rel (KeepsExcept (fun b => b = rk ∨ b = m.next)) (fun h₁ h₂ => h₁.trans h₂ fun _ _ h => h) _ _
    (fun ⟨cy⟩ => SubInv m m.next rk a b r la lb c 0 nb.toNat cy) (fun _ m' => nb.toNat - cnt m' m.next) _ _ _ (KeepsExcept.refl _ hk1.wf)
  · exact ⟨0, hi1, by simp, by simp, hc, hm1 ha, hm1 hb, lr, hm1 hr, by cxx_omega, by simp [value], hl1⟩
  · rintro ⟨cy⟩ m' ⟨i, hi, hlo, hhi, hcy, ha', hb', out, hr', hlen, hsum, hl'⟩ hR
    cxx_vcgen
    have hnl := nb.isLt
    refine ⟨_, hi, i, by simp, fun hge => ?_, fun hlt => ?_⟩
    · have hin : i.toNat = nb.toNat := by simp [BitVec.ult] at hge; cxx_omega
      refine ⟨KeepsExcept.refl _ hR.wf, fun hR1 => ?_⟩
      apply wp_forever_rel (KeepsExcept (fun b => b = rk ∨ b = m.next)) (fun h₁ h₂ => h₁.trans h₂ fun _ _ h => h) _ _
        (fun ⟨cy⟩ => SubInv m m.next rk a b r la lb c nb.toNat na.toNat cy) (fun _ m' => na.toNat - cnt m' m.next) _ _ _
        (KeepsExcept.refl _ hR1.wf)
      · exact ⟨i, hi, by cxx_omega, by cxx_omega, hcy, ha', hb', out, hr', hlen, hsum, hl'⟩
      · rintro ⟨cy⟩ m' ⟨i, hi, hlo, hhi, hcy, ha', hb', out, hr', hlen, hsum, hl'⟩ hR2
        cxx_vcgen
        have hnl := na.isLt
        refine ⟨_, hi, i, by simp, fun hge => ?_, fun hlt => ?_⟩
        · have hin : i.toNat = na.toNat := by simp [BitVec.ult] at hge; cxx_omega
          rw [hin, ← hla, List.take_of_length_le (Nat.le_refl _),
            List.take_of_length_le (by cxx_omega : lb.length ≤ la.length),
            List.take_of_length_le (by cxx_omega : out.length ≤ la.length)] at hsum
          refine ⟨KeepsExcept.refl _ hR2.wf, fun hR3 => ?_⟩
          refine ⟨Mem.val_isSome_of_read hi, out, hr'.deallocate _ (fun _ => hnext hr0 (by cxx_omega)), by cxx_omega,
            ⟨cy.toNat, hcy, by rw [← hla]; exact hsum⟩, ha'.deallocate _ (hnext ha), hb'.deallocate _ (hnext hb),
            by cxx_kept, hfree _ hl'⟩
        · have hk : i.toNat < na.toNat := by simp [BitVec.ult] at hlt; cxx_omega
          have hka : i.toNat < la.length := by cxx_omega
          have hko : i.toNat < out.length := by cxx_omega
          refine ⟨_, hi, i, by simp, ?_⟩
          rw [wp_ptrAdd_nat_arrayAt (ha' (by cxx_omega)) _ (Nat.le_of_lt hka)]
          refine ⟨_, read_offset_arrayAt (ha' (by cxx_omega)) _ hka, la[i.toNat], by simp, _, hi, i, by simp, ?_⟩
          rw [wp_ptrAdd_nat_arrayAt (hr' (by cxx_omega)) _ (Nat.le_of_lt hko)]
          cxx_unfold
          cxx_vcgen
          obtain ⟨m2, hw2, hi2, m3, hw3, hi3, ha3, hb3, hr3, hk3, hl3⟩ := iteration_mem hR2.wf hi hrk hl' ha' hb' (hr' (by cxx_omega)) hko hra hrb
            (hnext ha) (hnext hb) (hnext hr0 (by cxx_omega)) (la[i.toNat] - 0#W - cy)
          have hi1 : (i + 1#64).toNat = i.toNat + 1 := by simp [BitVec.toNat_add]; cxx_omega
          obtain ⟨hstep, hco⟩ := subBorrow_step W_pos cy la[i.toNat] 0#W hcy
          simp only [Arith.ofBool] at hstep hco
          refine ⟨m2, hw2, _, hi2, i, by simp, m3, hw3, hk3, ⟨i + 1#64, hi3, by cxx_omega, by cxx_omega, hco, ha3, hb3,
            out.set i.toNat _, hr3, by simpa using hlen, ?_,
            hl3⟩, ?_⟩
          · rw [hi1]
            refine subInv_arith out la lb c cy _ _ i.toNat hko hka hsum ?_
            have : limbAt lb i.toNat = 0#W := by
              simp [limbAt, List.getD_eq_getElem?_getD, List.getElem?_eq_none_iff.mpr (by cxx_omega : lb.length ≤ i.toNat)]
            rw [this]; exact hstep
          · rw [cnt_eq hi3, cnt_eq hi, hi1]; cxx_omega
    · have hk : i.toNat < nb.toNat := by simp [BitVec.ult] at hlt; cxx_omega
      have hka : i.toNat < la.length := by cxx_omega
      have hkb : i.toNat < lb.length := by cxx_omega
      have hko : i.toNat < out.length := by cxx_omega
      refine ⟨_, hi, i, by simp, ?_⟩
      rw [wp_ptrAdd_nat_arrayAt (ha' (by cxx_omega)) _ (Nat.le_of_lt hka)]
      refine ⟨_, read_offset_arrayAt (ha' (by cxx_omega)) _ hka, la[i.toNat], by simp, _, hi, i, by simp, ?_⟩
      rw [wp_ptrAdd_nat_arrayAt (hb' (by cxx_omega)) _ (Nat.le_of_lt hkb)]
      refine ⟨_, read_offset_arrayAt (hb' (by cxx_omega)) _ hkb, lb[i.toNat], by simp, _, hi, i, by simp, ?_⟩
      rw [wp_ptrAdd_nat_arrayAt (hr' (by cxx_omega)) _ (Nat.le_of_lt hko)]
      cxx_unfold
      cxx_vcgen
      obtain ⟨m2, hw2, hi2, m3, hw3, hi3, ha3, hb3, hr3, hk3, hl3⟩ := iteration_mem hR.wf hi hrk hl' ha' hb' (hr' (by cxx_omega)) hko hra hrb
        (hnext ha) (hnext hb) (hnext hr0 (by cxx_omega)) (la[i.toNat] - lb[i.toNat] - cy)
      have hi1 : (i + 1#64).toNat = i.toNat + 1 := by simp [BitVec.toNat_add]; cxx_omega
      obtain ⟨hstep, hco⟩ := subBorrow_step W_pos cy la[i.toNat] lb[i.toNat] hcy
      simp only [Arith.ofBool] at hstep hco
      refine ⟨m2, hw2, _, hi2, i, by simp, m3, hw3, hk3, ⟨i + 1#64, hi3, by cxx_omega, by cxx_omega, hco, ha3, hb3,
        out.set i.toNat _, hr3, by simpa using hlen, ?_,
            hl3⟩, ?_⟩
      · rw [hi1]
        refine subInv_arith out la lb c cy _ _ i.toNat hko hka hsum ?_
        have : limbAt lb i.toNat = lb[i.toNat] := by
          simp [limbAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkb]
        rw [this]; exact hstep
      · rw [cnt_eq hi3, cnt_eq hi, hi1]; cxx_omega

/-- **`sub_arrays_with_borrow(a, a_size, b, b_size, r, borrow)`** for any `a`, any `b` with
`b_size ≤ a_size` (its `assert`) and `b + borrow ≤ a`, and any output array `r` of `a_size` limbs
that does not overlap them: `r` ends up holding `a - b - borrow`. -/
theorem sub_arrays_with_borrow_correct (a b r : Ptr) (la lb lr : List (BitVec W)) (na nb : BitVec 64)
    (c : BitVec W) (m : Mem)
    (hwf : m.wf) (ha : elemsAt m a la) (hb : elemsAt m b lb) (hr : elemsAt m r lr)
    (hla : la.length = na.toNat) (hlb : lb.length = nb.toNat) (hlr : lr.length = na.toNat)
    (hab : nb.toNat ≤ na.toNat) (hc : c.toNat ≤ 1) (hle : value lb + c.toNat ≤ value la)
    (hra : 0 < la.length → Apart r a) (hrb : 0 < lb.length → Apart r b) (rk : Nat)
    (hrk : ∀ b, r.block = some b → b = rk) :
    wpOk (Cpp.yabil.bigint.arithmetic.sub_arrays_with_borrow a na b nb r c) (fun _ m' =>
      ∃ out : List (BitVec W), elemsAt m' r out ∧ out.length = na.toNat ∧
        value out = value la - value lb - c.toNat ∧ elemsAt m' a la ∧ elemsAt m' b lb ∧ KeepsExcept (· = rk) m m' ∧
        (∀ es, m.val rk = some (.array es) → ∃ es', m'.val rk = some (.array es') ∧ es'.length = es.length)) m := by
  refine wp_consequence (fun _ _ h => ?_) (fun _ _ h => h)
    (sub_arrays_with_borrow_wrap_correct a b r la lb lr na nb c m hwf ha hb hr hla hlb hlr hab hc hra hrb rk hrk)
  obtain ⟨out, hr', hlen, ⟨k, hk, hs⟩, rest⟩ := h
  refine ⟨out, hr', hlen, ?_, rest⟩
  -- The final borrow is 0: a borrow of 1 would make `r ≥ 2^(W·a_size)`.
  have hlt := value_lt out
  rw [hlen] at hlt
  have hk0 : k = 0 := by
    rcases (by cxx_omega : k = 0 ∨ k = 1) with h | h
    · exact h
    · rw [h] at hs; cxx_omega
  rw [hk0] at hs
  cxx_omega

/-- **`sub_arrays(a, a_size, b, b_size, r)`**, the subtraction `operator+` and `-=` use: for any
`a ≥ b` with `b_size ≤ a_size` and any output array `r` of `a_size` limbs that does not overlap
them, `r` ends up holding `a - b`. -/
theorem sub_arrays_correct (a b r : Ptr) (la lb lr : List (BitVec W)) (na nb : BitVec 64) (m : Mem)
    (hwf : m.wf) (ha : elemsAt m a la) (hb : elemsAt m b lb) (hr : elemsAt m r lr)
    (hla : la.length = na.toNat) (hlb : lb.length = nb.toNat) (hlr : lr.length = na.toNat)
    (hab : nb.toNat ≤ na.toNat) (hle : value lb ≤ value la)
    (hra : 0 < la.length → Apart r a) (hrb : 0 < lb.length → Apart r b) (rk : Nat)
    (hrk : ∀ b, r.block = some b → b = rk) :
    wpOk (Cpp.yabil.bigint.sub_arrays a na b nb r) (fun _ m' =>
      ∃ out : List (BitVec W), elemsAt m' r out ∧ out.length = na.toNat ∧
        value out = value la - value lb ∧ elemsAt m' a la ∧ elemsAt m' b lb ∧ KeepsExcept (· = rk) m m' ∧
        (∀ es, m.val rk = some (.array es) → ∃ es', m'.val rk = some (.array es') ∧ es'.length = es.length)) m := by
  cxx_vcgen [Cpp.yabil.bigint.sub_arrays]
  refine wp_consequence (fun _ _ h => ?_) (fun _ _ h => h)
    (sub_arrays_with_borrow_correct a b r la lb lr na nb 0 m hwf ha hb hr hla hlb hlr hab (by simp)
      (by simpa using hle) hra hrb rk hrk)
  simpa using h

/-- **`sub_arrays(a, a_size, b, b_size, r)`** for any `a` and `b` with `b_size ≤ a_size` and any output array `r` of
`a_size` limbs that does not overlap them: `r` ends up holding `a - b` modulo `2^(W·a_size)`. -/
theorem sub_arrays_wrap_correct (a b r : Ptr) (la lb lr : List (BitVec W)) (na nb : BitVec 64) (m : Mem)
    (hwf : m.wf) (ha : elemsAt m a la) (hb : elemsAt m b lb) (hr : elemsAt m r lr)
    (hla : la.length = na.toNat) (hlb : lb.length = nb.toNat) (hlr : lr.length = na.toNat)
    (hab : nb.toNat ≤ na.toNat) (hra : 0 < la.length → Apart r a) (hrb : 0 < lb.length → Apart r b) (rk : Nat)
    (hrk : ∀ b, r.block = some b → b = rk) :
    wpOk (Cpp.yabil.bigint.sub_arrays a na b nb r) (fun _ m' =>
      ∃ out : List (BitVec W), elemsAt m' r out ∧ out.length = na.toNat ∧
        (value out + value lb) % 2 ^ (W * na.toNat) = value la ∧ elemsAt m' a la ∧ elemsAt m' b lb ∧
        KeepsExcept (· = rk) m m' ∧
        (∀ es, m.val rk = some (.array es) → ∃ es', m'.val rk = some (.array es') ∧ es'.length = es.length)) m := by
  cxx_vcgen [Cpp.yabil.bigint.sub_arrays]
  refine wp_consequence (fun _ _ h => ?_) (fun _ _ h => h)
    (sub_arrays_with_borrow_wrap_correct a b r la lb lr na nb 0 m hwf ha hb hr hla hlb hlr hab (by simp) hra hrb rk hrk)
  obtain ⟨out, hr', hlen, ⟨k, -, hs⟩, rest⟩ := h
  refine ⟨out, hr', hlen, ?_, rest⟩
  have hlt := value_lt la
  rw [hla] at hlt
  rw [show (0 : BitVec W).toNat = 0 from rfl, Nat.add_zero] at hs
  rw [hs, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

/-! ## In place: the result written over one operand (`inplace_plain_add`, `inplace_plain_sub`)

Each limb is read before the same limb of the result is written, so the operand the result overwrites holds, after
`i` limbs, the result's first `i` limbs and its own limbs from `i` on. -/

theorem getElem_of_drop_eq {α : Type} {out l : List α} {i : Nat} (h : out.drop i = l.drop i) (hlen : out.length = l.length)
    (hi : i < l.length) : out[i]'(by cxx_omega) = l[i] := by
  have := congrArg (fun l => l[0]?) h
  simp only [List.getElem?_drop, Nat.add_zero] at this
  rw [List.getElem?_eq_getElem (by cxx_omega), List.getElem?_eq_getElem hi] at this
  exact Option.some.inj this

theorem drop_succ_of_drop_eq {α : Type} {out l : List α} {i : Nat} (h : out.drop i = l.drop i) :
    out.drop (i + 1) = l.drop (i + 1) := by
  have := congrArg (List.drop 1) h
  simpa [List.drop_drop, Nat.add_comm] using this

theorem drop_set_succ {α : Type} (out : List α) (i : Nat) (d : α) : (out.set i d).drop (i + 1) = out.drop (i + 1) := by
  rw [List.drop_set]; simp

/-- The state of both loops of `add_arrays_with_carry(a, …, b, …, a, c)` (the result written over `a`) after `i`
limbs: `a` holds `out`, equal to the old `la` from `i` on, `out[0..i) + carry · 2^(W·i) = a[0..i) + b[0..i) + c`, and
the array of `a`'s block `rk` has the length it has in `m0`. -/
def AddInvIP (m0 : Mem) (ib rk : Nat) (a b : Ptr) (la lb : List (BitVec W)) (c0 : BitVec W) (lo hi : Nat)
    (cy : BitVec W) (m : Mem) : Prop :=
  ∃ i : BitVec 64, m.read (.loc ib []) = some (.bv 64 i) ∧ lo ≤ i.toNat ∧ i.toNat ≤ hi ∧
    cy.toNat ≤ 1 ∧ elemsAt m b lb ∧
    ∃ out : List (BitVec W), elemsAt m a out ∧ out.length = la.length ∧ out.drop i.toNat = la.drop i.toNat ∧
      value (out.take i.toNat) + 2 ^ (W * i.toNat) * cy.toNat =
        value (la.take i.toNat) + value (lb.take i.toNat) + c0.toNat ∧
      ∀ es, m0.val rk = some (.array es) → ∃ es', m.val rk = some (.array es') ∧ es'.length = es.length

/-- **`add_arrays_with_carry(a, a_size, b, b_size, a, carry)`**, the result written over `a` (as `inplace_plain_add`
does): when the sum fits in `a_size` limbs, `a` ends up holding it (no carry out, so `a[a_size]` is not written); the
memory is kept but for `a`'s block `rk` (`KeepsExcept`), whose array keeps its length. -/
theorem add_arrays_with_carry_inplace_correct (a b : Ptr) (la lb : List (BitVec W)) (na nb : BitVec 64)
    (c : BitVec W) (m : Mem)
    (hwf : m.wf) (ha : elemsAt m a la) (hb : elemsAt m b lb)
    (hla : la.length = na.toNat) (hlb : lb.length = nb.toNat) (hab : nb.toNat ≤ na.toNat) (hc : c.toNat ≤ 1)
    (hrb : 0 < lb.length → Apart a b) (hfit : value la + value lb + c.toNat < 2 ^ (W * la.length)) (rk : Nat)
    (hrk : ∀ b, a.block = some b → b = rk) :
    wpOk (Cpp.yabil.bigint.arithmetic.add_arrays_with_carry a na b nb a c) (fun _ m' =>
      ∃ out : List (BitVec W), elemsAt m' a out ∧ out.length = na.toNat ∧
        value out = value la + value lb + c.toNat ∧ elemsAt m' b lb ∧ KeepsExcept (· = rk) m m' ∧
        (∀ es, m.val rk = some (.array es) → ∃ es', m'.val rk = some (.array es') ∧ es'.length = es.length)) m := by
  cxx_vcgen [Cpp.yabil.bigint.arithmetic.add_arrays_with_carry]
  have hule : nb.ule na = true := by simp [BitVec.ule]; cxx_omega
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
  -- Freeing the counter keeps the length of `rk`'s array.
  have hfree : ∀ M : Mem,
      (∀ es, m.val rk = some (.array es) → ∃ es', M.val rk = some (.array es') ∧ es'.length = es.length) →
      ∀ es, m.val rk = some (.array es) → ∃ es', (M.deallocate m.next).val rk = some (.array es') ∧
        es'.length = es.length := fun M hM es h => by
    obtain ⟨es', h', hl'⟩ := hM es h
    exact ⟨es', by rw [Mem.val_deallocate_ne (by have := Mem.blk_lt_of_val hwf h; cxx_omega)]; exact h', hl'⟩
  have hnil : ∀ M : Mem, elemsAt M a ([] : List (BitVec W)) := fun _ h => absurd h (by simp)
  apply wp_forever_rel (KeepsExcept (fun b => b = rk ∨ b = m.next)) (fun h₁ h₂ => h₁.trans h₂ fun _ _ h => h) _ _
    (fun ⟨cy⟩ => AddInvIP m m.next rk a b la lb c 0 nb.toNat cy) (fun _ m' => nb.toNat - cnt m' m.next) _ _ _ (KeepsExcept.refl _ hk1.wf)
  · exact ⟨0, hi1, by simp, by simp, hc, hm1 hb, la, hm1 ha, rfl, rfl, by simp [value], hl1⟩
  · rintro ⟨cy⟩ m' ⟨i, hi, hlo, hhi, hcy, hb', out, ha', hlen, hdrop, hsum, hl'⟩ hR
    cxx_vcgen
    have hnl := nb.isLt
    refine ⟨_, hi, i, by simp, fun hge => ?_, fun hlt => ?_⟩
    · have hin : i.toNat = nb.toNat := by simp [BitVec.ult] at hge; cxx_omega
      refine ⟨KeepsExcept.refl _ hR.wf, fun hR1 => ?_⟩
      apply wp_forever_rel (KeepsExcept (fun b => b = rk ∨ b = m.next)) (fun h₁ h₂ => h₁.trans h₂ fun _ _ h => h) _ _
        (fun ⟨cy⟩ => AddInvIP m m.next rk a b la lb c nb.toNat na.toNat cy) (fun _ m' => na.toNat - cnt m' m.next) _ _ _
        (KeepsExcept.refl _ hR1.wf)
      · exact ⟨i, hi, by cxx_omega, by cxx_omega, hcy, hb', out, ha', hlen, hdrop, hsum, hl'⟩
      · rintro ⟨cy⟩ m' ⟨i, hi, hlo, hhi, hcy, hb', out, ha', hlen, hdrop, hsum, hl'⟩ hR2
        cxx_vcgen
        have hnl := na.isLt
        refine ⟨_, hi, i, by simp, fun hge => ?_, fun hlt => ?_⟩
        · have hin : i.toNat = na.toNat := by simp [BitVec.ult] at hge; cxx_omega
          rw [hin, ← hla, List.take_of_length_le (Nat.le_refl _),
            List.take_of_length_le (by cxx_omega : lb.length ≤ la.length),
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
            hb'.deallocate _ (hnext hb), by cxx_kept, hfree _ hl'⟩
        · have hk : i.toNat < na.toNat := by simp [BitVec.ult] at hlt; cxx_omega
          have hka : i.toNat < la.length := by cxx_omega
          have hko : i.toNat < out.length := by cxx_omega
          have hx := getElem_of_drop_eq hdrop hlen hka
          refine ⟨_, hi, i, by simp, ?_⟩
          rw [wp_ptrAdd_nat_arrayAt (ha' (by cxx_omega)) _ (Nat.le_of_lt hko)]
          refine ⟨_, read_offset_arrayAt (ha' (by cxx_omega)) _ hko, out[i.toNat], by simp, _, hi, i, by simp, ?_⟩
          rw [wp_ptrAdd_nat_arrayAt (ha' (by cxx_omega)) _ (Nat.le_of_lt hko)]
          cxx_unfold
          cxx_vcgen
          obtain ⟨m2, hw2, hi2, m3, hw3, hi3, -, hb3, hr3, hk3, hl3⟩ := iteration_mem hR2.wf hi hrk hl' (hnil m') hb' (ha' (by cxx_omega)) hko
            (fun h => absurd h (by simp)) hrb (fun h => absurd h (by simp)) (hnext hb) (hnext ha (by cxx_omega))
            (out[i.toNat] + cy + 0#W)
          have hi1 : (i + 1#64).toNat = i.toNat + 1 := by simp [BitVec.toNat_add]; cxx_omega
          obtain ⟨hstep, hco⟩ := addCarry_step W_pos cy out[i.toNat] 0#W hcy
          simp only [Arith.ofBool] at hstep hco
          refine ⟨m2, hw2, _, hi2, i, by simp, m3, hw3, hk3, ⟨i + 1#64, hi3, by cxx_omega, by cxx_omega, hco, hb3,
            out.set i.toNat _, hr3, by simpa using hlen, ?_, ?_,
            hl3⟩, ?_⟩
          · rw [hi1, drop_set_succ]; exact drop_succ_of_drop_eq hdrop
          · rw [hi1]
            refine addInv_arith out la lb c cy _ _ i.toNat hko hka hsum ?_
            have : limbAt lb i.toNat = 0#W := by
              simp [limbAt, List.getD_eq_getElem?_getD, List.getElem?_eq_none_iff.mpr (by cxx_omega : lb.length ≤ i.toNat)]
            rw [this, ← hx]; exact hstep
          · rw [cnt_eq hi3, cnt_eq hi, hi1]; cxx_omega
    · have hk : i.toNat < nb.toNat := by simp [BitVec.ult] at hlt; cxx_omega
      have hka : i.toNat < la.length := by cxx_omega
      have hkb : i.toNat < lb.length := by cxx_omega
      have hko : i.toNat < out.length := by cxx_omega
      have hx := getElem_of_drop_eq hdrop hlen hka
      refine ⟨_, hi, i, by simp, ?_⟩
      rw [wp_ptrAdd_nat_arrayAt (ha' (by cxx_omega)) _ (Nat.le_of_lt hko)]
      refine ⟨_, read_offset_arrayAt (ha' (by cxx_omega)) _ hko, out[i.toNat], by simp, _, hi, i, by simp, ?_⟩
      rw [wp_ptrAdd_nat_arrayAt (hb' (by cxx_omega)) _ (Nat.le_of_lt hkb)]
      refine ⟨_, read_offset_arrayAt (hb' (by cxx_omega)) _ hkb, lb[i.toNat], by simp, _, hi, i, by simp, ?_⟩
      rw [wp_ptrAdd_nat_arrayAt (ha' (by cxx_omega)) _ (Nat.le_of_lt hko)]
      cxx_unfold
      cxx_vcgen
      obtain ⟨m2, hw2, hi2, m3, hw3, hi3, -, hb3, hr3, hk3, hl3⟩ := iteration_mem hR.wf hi hrk hl' (hnil m') hb' (ha' (by cxx_omega)) hko
        (fun h => absurd h (by simp)) hrb (fun h => absurd h (by simp)) (hnext hb) (hnext ha (by cxx_omega))
        (out[i.toNat] + cy + lb[i.toNat])
      have hi1 : (i + 1#64).toNat = i.toNat + 1 := by simp [BitVec.toNat_add]; cxx_omega
      obtain ⟨hstep, hco⟩ := addCarry_step W_pos cy out[i.toNat] lb[i.toNat] hcy
      simp only [Arith.ofBool] at hstep hco
      refine ⟨m2, hw2, _, hi2, i, by simp, m3, hw3, hk3, ⟨i + 1#64, hi3, by cxx_omega, by cxx_omega, hco, hb3,
        out.set i.toNat _, hr3, by simpa using hlen, ?_, ?_,
            hl3⟩, ?_⟩
      · rw [hi1, drop_set_succ]; exact drop_succ_of_drop_eq hdrop
      · rw [hi1]
        refine addInv_arith out la lb c cy _ _ i.toNat hko hka hsum ?_
        have : limbAt lb i.toNat = lb[i.toNat] := by simp [limbAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkb]
        rw [this, ← hx]; cxx_omega
      · rw [cnt_eq hi3, cnt_eq hi, hi1]; cxx_omega

/-- The state of both loops of `sub_arrays_with_borrow(a, …, b, …, a, borrow)` (the result over `a`) after `i` limbs:
`a` holds `out`, equal to the old `la` from `i` on, `out[0..i) + b[0..i) + borrow_in = a[0..i) + borrow · 2^(W·i)`, and
the array of `a`'s block `rk` has the length it has in `m0`. -/
def SubInvL (m0 : Mem) (ib rk : Nat) (a b : Ptr) (la lb : List (BitVec W)) (c0 : BitVec W) (lo hi : Nat)
    (cy : BitVec W) (m : Mem) : Prop :=
  ∃ i : BitVec 64, m.read (.loc ib []) = some (.bv 64 i) ∧ lo ≤ i.toNat ∧ i.toNat ≤ hi ∧
    cy.toNat ≤ 1 ∧ elemsAt m b lb ∧
    ∃ out : List (BitVec W), elemsAt m a out ∧ out.length = la.length ∧ out.drop i.toNat = la.drop i.toNat ∧
      value (out.take i.toNat) + value (lb.take i.toNat) + c0.toNat =
        value (la.take i.toNat) + 2 ^ (W * i.toNat) * cy.toNat ∧
      ∀ es, m0.val rk = some (.array es) → ∃ es', m.val rk = some (.array es') ∧ es'.length = es.length

/-- **`sub_arrays_with_borrow(a, a_size, b, b_size, a, borrow)`**, the result written over `a` (`inplace_plain_sub`
when `|a| ≥ |b|`): `a` ends up holding `a - b - borrow`; the memory is kept but for `a`'s block `rk` (`KeepsExcept`),
whose array keeps its length. -/
theorem sub_arrays_with_borrow_inplace_left_correct (a b : Ptr) (la lb : List (BitVec W)) (na nb : BitVec 64)
    (c : BitVec W) (m : Mem)
    (hwf : m.wf) (ha : elemsAt m a la) (hb : elemsAt m b lb)
    (hla : la.length = na.toNat) (hlb : lb.length = nb.toNat)
    (hab : nb.toNat ≤ na.toNat) (hc : c.toNat ≤ 1) (hle : value lb + c.toNat ≤ value la)
    (hrb : 0 < lb.length → Apart a b) (rk : Nat) (hrk : ∀ b, a.block = some b → b = rk) :
    wpOk (Cpp.yabil.bigint.arithmetic.sub_arrays_with_borrow a na b nb a c) (fun _ m' =>
      ∃ out : List (BitVec W), elemsAt m' a out ∧ out.length = na.toNat ∧
        value out = value la - value lb - c.toNat ∧ elemsAt m' b lb ∧ KeepsExcept (· = rk) m m' ∧
        (∀ es, m.val rk = some (.array es) → ∃ es', m'.val rk = some (.array es') ∧ es'.length = es.length)) m := by
  cxx_vcgen [Cpp.yabil.bigint.arithmetic.sub_arrays_with_borrow]
  have hule : nb.ule na = true := by simp [BitVec.ule]; cxx_omega
  simp only [hule]
  refine ⟨fun _ => ?_, fun h => by simp at h⟩
  obtain ⟨m1, hw1⟩ := Mem.write_exists (m.allocate Val.indeterminate) m.next [] (Storable.toVal (0#64))
    Val.indeterminate (by simp [Mem.read_loc])
  refine ⟨m1, hw1, ?_⟩
  have hnext : ∀ {p : Ptr} {l : List (BitVec W)}, elemsAt m p l → 0 < l.length → p.block ≠ some m.next :=
    fun h => h.block_ne_next hwf
  have hm1 : ∀ {p : Ptr} {l : List (BitVec W)}, elemsAt m p l → elemsAt m1 p l := fun h =>
    elemsAt.write_other_block (fun hl => arrayAt_allocate (h hl) hwf _) m.next [] _ hw1 (hnext h)
  have hr0 := ha
  have hnil : ∀ M : Mem, elemsAt M a ([] : List (BitVec W)) := fun _ h => absurd h (by simp)
  have hi1 : m1.read (.loc m.next []) = some (.bv 64 0) := Mem.read_write_same _ _ _ _ _ hw1
  have hk1 : Keeps m m1 := by cxx_kept
  have hl1 : ∀ es, m.val rk = some (.array es) → ∃ es', m1.val rk = some (.array es') ∧ es'.length = es.length :=
    fun es h => ⟨es, by rw [hk1.val rk (Mem.blk_lt_of_val hwf h)]; exact h, rfl⟩
  -- Freeing the counter keeps the length of `rk`'s array.
  have hfree : ∀ M : Mem,
      (∀ es, m.val rk = some (.array es) → ∃ es', M.val rk = some (.array es') ∧ es'.length = es.length) →
      ∀ es, m.val rk = some (.array es) → ∃ es', (M.deallocate m.next).val rk = some (.array es') ∧
        es'.length = es.length := fun M hM es h => by
    obtain ⟨es', h', hl'⟩ := hM es h
    exact ⟨es', by rw [Mem.val_deallocate_ne (by have := Mem.blk_lt_of_val hwf h; cxx_omega)]; exact h', hl'⟩
  apply wp_forever_rel (KeepsExcept (fun b => b = rk ∨ b = m.next)) (fun h₁ h₂ => h₁.trans h₂ fun _ _ h => h) _ _
    (fun ⟨cy⟩ => SubInvL m m.next rk a b la lb c 0 nb.toNat cy) (fun _ m' => nb.toNat - cnt m' m.next) _ _ _ (KeepsExcept.refl _ hk1.wf)
  · exact ⟨0, hi1, by simp, by simp, hc, hm1 hb, la, hm1 ha, rfl, rfl, by simp [value], hl1⟩
  · rintro ⟨cy⟩ m' ⟨i, hi, hlo, hhi, hcy, hb', out, hr', hlen, hdrop, hsum, hl'⟩ hR
    cxx_vcgen
    have hnl := nb.isLt
    refine ⟨_, hi, i, by simp, fun hge => ?_, fun hlt => ?_⟩
    · have hin : i.toNat = nb.toNat := by simp [BitVec.ult] at hge; cxx_omega
      refine ⟨KeepsExcept.refl _ hR.wf, fun hR1 => ?_⟩
      apply wp_forever_rel (KeepsExcept (fun b => b = rk ∨ b = m.next)) (fun h₁ h₂ => h₁.trans h₂ fun _ _ h => h) _ _
        (fun ⟨cy⟩ => SubInvL m m.next rk a b la lb c nb.toNat na.toNat cy) (fun _ m' => na.toNat - cnt m' m.next) _ _ _
        (KeepsExcept.refl _ hR1.wf)
      · exact ⟨i, hi, by cxx_omega, by cxx_omega, hcy, hb', out, hr', hlen, hdrop, hsum, hl'⟩
      · rintro ⟨cy⟩ m' ⟨i, hi, hlo, hhi, hcy, hb', out, hr', hlen, hdrop, hsum, hl'⟩ hR2
        cxx_vcgen
        have hnl := na.isLt
        refine ⟨_, hi, i, by simp, fun hge => ?_, fun hlt => ?_⟩
        · have hin : i.toNat = na.toNat := by simp [BitVec.ult] at hge; cxx_omega
          rw [hin, ← hla, List.take_of_length_le (Nat.le_refl _),
            List.take_of_length_le (by cxx_omega : lb.length ≤ la.length),
            List.take_of_length_le (by cxx_omega : out.length ≤ la.length)] at hsum
          refine ⟨KeepsExcept.refl _ hR2.wf, fun hR3 => ?_⟩
          refine ⟨Mem.val_isSome_of_read hi, out, hr'.deallocate _ (fun _ => hnext hr0 (by cxx_omega)), by cxx_omega, ?_,
            hb'.deallocate _ (hnext hb), by cxx_kept, hfree _ hl'⟩
          -- The final borrow is 0: a borrow of 1 would make `r ≥ 2^(W·a_size)`.
          have hlt := value_lt out
          rw [hlen] at hlt
          have hcy0 : cy.toNat = 0 := by
            rcases (by cxx_omega : cy.toNat = 0 ∨ cy.toNat = 1) with h | h
            · exact h
            · rw [h] at hsum; cxx_omega
          rw [hcy0] at hsum
          cxx_omega
        · have hk : i.toNat < na.toNat := by simp [BitVec.ult] at hlt; cxx_omega
          have hka : i.toNat < la.length := by cxx_omega
          have hko : i.toNat < out.length := by cxx_omega
          have hx := getElem_of_drop_eq hdrop hlen hka
          refine ⟨_, hi, i, by simp, ?_⟩
          rw [wp_ptrAdd_nat_arrayAt (hr' (by cxx_omega)) _ (Nat.le_of_lt hko)]
          refine ⟨_, read_offset_arrayAt (hr' (by cxx_omega)) _ hko, out[i.toNat], by simp, _, hi, i, by simp, ?_⟩
          rw [wp_ptrAdd_nat_arrayAt (hr' (by cxx_omega)) _ (Nat.le_of_lt hko)]
          cxx_unfold
          cxx_vcgen
          obtain ⟨m2, hw2, hi2, m3, hw3, hi3, -, hb3, hr3, hk3, hl3⟩ := iteration_mem hR2.wf hi hrk hl' (hnil m') hb' (hr' (by cxx_omega)) hko
            (fun h => absurd h (by simp)) hrb (fun h => absurd h (by simp)) (hnext hb) (hnext hr0 (by cxx_omega)) (out[i.toNat] - 0#W - cy)
          have hi1 : (i + 1#64).toNat = i.toNat + 1 := by simp [BitVec.toNat_add]; cxx_omega
          obtain ⟨hstep, hco⟩ := subBorrow_step W_pos cy out[i.toNat] 0#W hcy
          simp only [Arith.ofBool] at hstep hco
          refine ⟨m2, hw2, _, hi2, i, by simp, m3, hw3, hk3, ⟨i + 1#64, hi3, by cxx_omega, by cxx_omega, hco, hb3,
            out.set i.toNat _, hr3, by simpa using hlen, by rw [hi1, drop_set_succ]; exact drop_succ_of_drop_eq hdrop, ?_,
            hl3⟩, ?_⟩
          · rw [hi1]
            refine subInv_arith out la lb c cy _ _ i.toNat hko hka hsum ?_
            have : limbAt lb i.toNat = 0#W := by
              simp [limbAt, List.getD_eq_getElem?_getD, List.getElem?_eq_none_iff.mpr (by cxx_omega : lb.length ≤ i.toNat)]
            rw [this, ← hx]; exact hstep
          · rw [cnt_eq hi3, cnt_eq hi, hi1]; cxx_omega
    · have hk : i.toNat < nb.toNat := by simp [BitVec.ult] at hlt; cxx_omega
      have hka : i.toNat < la.length := by cxx_omega
      have hkb : i.toNat < lb.length := by cxx_omega
      have hko : i.toNat < out.length := by cxx_omega
      have hx := getElem_of_drop_eq hdrop hlen hka
      refine ⟨_, hi, i, by simp, ?_⟩
      rw [wp_ptrAdd_nat_arrayAt (hr' (by cxx_omega)) _ (Nat.le_of_lt hko)]
      refine ⟨_, read_offset_arrayAt (hr' (by cxx_omega)) _ hko, out[i.toNat], by simp, _, hi, i, by simp, ?_⟩
      rw [wp_ptrAdd_nat_arrayAt (hb' (by cxx_omega)) _ (Nat.le_of_lt hkb)]
      refine ⟨_, read_offset_arrayAt (hb' (by cxx_omega)) _ hkb, lb[i.toNat], by simp, _, hi, i, by simp, ?_⟩
      rw [wp_ptrAdd_nat_arrayAt (hr' (by cxx_omega)) _ (Nat.le_of_lt hko)]
      cxx_unfold
      cxx_vcgen
      obtain ⟨m2, hw2, hi2, m3, hw3, hi3, -, hb3, hr3, hk3, hl3⟩ := iteration_mem hR.wf hi hrk hl' (hnil m') hb' (hr' (by cxx_omega)) hko
        (fun h => absurd h (by simp)) hrb (fun h => absurd h (by simp)) (hnext hb) (hnext hr0 (by cxx_omega)) (out[i.toNat] - lb[i.toNat] - cy)
      have hi1 : (i + 1#64).toNat = i.toNat + 1 := by simp [BitVec.toNat_add]; cxx_omega
      obtain ⟨hstep, hco⟩ := subBorrow_step W_pos cy out[i.toNat] lb[i.toNat] hcy
      simp only [Arith.ofBool] at hstep hco
      refine ⟨m2, hw2, _, hi2, i, by simp, m3, hw3, hk3, ⟨i + 1#64, hi3, by cxx_omega, by cxx_omega, hco, hb3,
        out.set i.toNat _, hr3, by simpa using hlen, by rw [hi1, drop_set_succ]; exact drop_succ_of_drop_eq hdrop, ?_,
            hl3⟩, ?_⟩
      · rw [hi1]
        refine subInv_arith out la lb c cy _ _ i.toNat hko hka hsum ?_
        have : limbAt lb i.toNat = lb[i.toNat] := by
          simp [limbAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkb]
        rw [this, ← hx]; exact hstep
      · rw [cnt_eq hi3, cnt_eq hi, hi1]; cxx_omega

/-- The state of the loops of `sub_arrays_with_borrow(a, …, b, …, b, borrow)` (the result over `b`) after `i` limbs:
`b` holds `out`, equal to the old `lb` from `i` on, `out[0..i) + b[0..i) + borrow_in = a[0..i) + borrow · 2^(W·i)`, and
the array of `b`'s block `rk` has the length it has in `m0`. -/
def SubInvR (m0 : Mem) (ib rk : Nat) (a b : Ptr) (la lb : List (BitVec W)) (c0 : BitVec W) (lo hi : Nat)
    (cy : BitVec W) (m : Mem) : Prop :=
  ∃ i : BitVec 64, m.read (.loc ib []) = some (.bv 64 i) ∧ lo ≤ i.toNat ∧ i.toNat ≤ hi ∧
    cy.toNat ≤ 1 ∧ elemsAt m a la ∧
    ∃ out : List (BitVec W), elemsAt m b out ∧ out.length = lb.length ∧ out.drop i.toNat = lb.drop i.toNat ∧
      value (out.take i.toNat) + value (lb.take i.toNat) + c0.toNat =
        value (la.take i.toNat) + 2 ^ (W * i.toNat) * cy.toNat ∧
      ∀ es, m0.val rk = some (.array es) → ∃ es', m.val rk = some (.array es') ∧ es'.length = es.length

/-- **`sub_arrays_with_borrow(a, n, b, n, b, borrow)`**, the result written over `b` (`inplace_plain_sub` when
`|a| < |b|`: the vector, padded to the length of the other operand, is the smaller one); the memory is kept but for
`b`'s block `rk` (`KeepsExcept`), whose array keeps its length. -/
theorem sub_arrays_with_borrow_inplace_right_correct (a b : Ptr) (la lb : List (BitVec W)) (na nb : BitVec 64)
    (c : BitVec W) (m : Mem)
    (hwf : m.wf) (ha : elemsAt m a la) (hb : elemsAt m b lb)
    (hla : la.length = na.toNat) (hlb : lb.length = nb.toNat)
    (hab : nb.toNat = na.toNat) (hc : c.toNat ≤ 1) (hle : value lb + c.toNat ≤ value la)
    (hra : 0 < la.length → Apart b a) (rk : Nat) (hrk : ∀ b', b.block = some b' → b' = rk) :
    wpOk (Cpp.yabil.bigint.arithmetic.sub_arrays_with_borrow a na b nb b c) (fun _ m' =>
      ∃ out : List (BitVec W), elemsAt m' b out ∧ out.length = na.toNat ∧
        value out = value la - value lb - c.toNat ∧ elemsAt m' a la ∧ KeepsExcept (· = rk) m m' ∧
        (∀ es, m.val rk = some (.array es) → ∃ es', m'.val rk = some (.array es') ∧ es'.length = es.length)) m := by
  cxx_vcgen [Cpp.yabil.bigint.arithmetic.sub_arrays_with_borrow]
  have hule : nb.ule na = true := by simp [BitVec.ule]; cxx_omega
  simp only [hule]
  refine ⟨fun _ => ?_, fun h => by simp at h⟩
  obtain ⟨m1, hw1⟩ := Mem.write_exists (m.allocate Val.indeterminate) m.next [] (Storable.toVal (0#64))
    Val.indeterminate (by simp [Mem.read_loc])
  refine ⟨m1, hw1, ?_⟩
  have hnext : ∀ {p : Ptr} {l : List (BitVec W)}, elemsAt m p l → 0 < l.length → p.block ≠ some m.next :=
    fun h => h.block_ne_next hwf
  have hm1 : ∀ {p : Ptr} {l : List (BitVec W)}, elemsAt m p l → elemsAt m1 p l := fun h =>
    elemsAt.write_other_block (fun hl => arrayAt_allocate (h hl) hwf _) m.next [] _ hw1 (hnext h)
  have hr0 := hb
  have hnil : ∀ M : Mem, elemsAt M b ([] : List (BitVec W)) := fun _ h => absurd h (by simp)
  have hi1 : m1.read (.loc m.next []) = some (.bv 64 0) := Mem.read_write_same _ _ _ _ _ hw1
  have hk1 : Keeps m m1 := by cxx_kept
  have hl1 : ∀ es, m.val rk = some (.array es) → ∃ es', m1.val rk = some (.array es') ∧ es'.length = es.length :=
    fun es h => ⟨es, by rw [hk1.val rk (Mem.blk_lt_of_val hwf h)]; exact h, rfl⟩
  -- Freeing the counter keeps the length of `rk`'s array.
  have hfree : ∀ M : Mem,
      (∀ es, m.val rk = some (.array es) → ∃ es', M.val rk = some (.array es') ∧ es'.length = es.length) →
      ∀ es, m.val rk = some (.array es) → ∃ es', (M.deallocate m.next).val rk = some (.array es') ∧
        es'.length = es.length := fun M hM es h => by
    obtain ⟨es', h', hl'⟩ := hM es h
    exact ⟨es', by rw [Mem.val_deallocate_ne (by have := Mem.blk_lt_of_val hwf h; cxx_omega)]; exact h', hl'⟩
  apply wp_forever_rel (KeepsExcept (fun b => b = rk ∨ b = m.next)) (fun h₁ h₂ => h₁.trans h₂ fun _ _ h => h) _ _
    (fun ⟨cy⟩ => SubInvR m m.next rk a b la lb c 0 nb.toNat cy) (fun _ m' => nb.toNat - cnt m' m.next) _ _ _ (KeepsExcept.refl _ hk1.wf)
  · exact ⟨0, hi1, by simp, by simp, hc, hm1 ha, lb, hm1 hb, rfl, rfl, by simp [value], hl1⟩
  · rintro ⟨cy⟩ m' ⟨i, hi, hlo, hhi, hcy, ha', out, hr', hlen, hdrop, hsum, hl'⟩ hR
    cxx_vcgen
    have hnl := nb.isLt
    refine ⟨_, hi, i, by simp, fun hge => ?_, fun hlt => ?_⟩
    · have hin : i.toNat = nb.toNat := by simp [BitVec.ult] at hge; cxx_omega
      refine ⟨KeepsExcept.refl _ hR.wf, fun hR1 => ?_⟩
      apply wp_forever_rel (KeepsExcept (fun b => b = rk ∨ b = m.next)) (fun h₁ h₂ => h₁.trans h₂ fun _ _ h => h) _ _
        (fun ⟨cy⟩ => SubInvR m m.next rk a b la lb c nb.toNat na.toNat cy) (fun _ m' => na.toNat - cnt m' m.next) _ _ _
        (KeepsExcept.refl _ hR1.wf)
      · exact ⟨i, hi, by cxx_omega, by cxx_omega, hcy, ha', out, hr', hlen, hdrop, hsum, hl'⟩
      · rintro ⟨cy⟩ m' ⟨i, hi, hlo, hhi, hcy, ha', out, hr', hlen, hdrop, hsum, hl'⟩ hR2
        cxx_vcgen
        have hnl := na.isLt
        refine ⟨_, hi, i, by simp, fun hge => ?_, fun hlt => ?_⟩
        · have hin : i.toNat = na.toNat := by simp [BitVec.ult] at hge; cxx_omega
          rw [hin, ← hla, List.take_of_length_le (Nat.le_refl _),
            List.take_of_length_le (by cxx_omega : lb.length ≤ la.length),
            List.take_of_length_le (by cxx_omega : out.length ≤ la.length)] at hsum
          refine ⟨KeepsExcept.refl _ hR2.wf, fun hR3 => ?_⟩
          refine ⟨Mem.val_isSome_of_read hi, out, hr'.deallocate _ (fun _ => hnext hr0 (by cxx_omega)), by cxx_omega, ?_,
            ha'.deallocate _ (hnext ha), by cxx_kept, hfree _ hl'⟩
          -- The final borrow is 0: a borrow of 1 would make `r ≥ 2^(W·a_size)`.
          have hlt := value_lt out
          rw [hlen, show lb.length = la.length by cxx_omega] at hlt
          have hcy0 : cy.toNat = 0 := by
            rcases (by cxx_omega : cy.toNat = 0 ∨ cy.toNat = 1) with h | h
            · exact h
            · rw [h] at hsum; cxx_omega
          rw [hcy0] at hsum
          cxx_omega
        · exfalso; simp [BitVec.ult] at hlt; cxx_omega
    · have hk : i.toNat < nb.toNat := by simp [BitVec.ult] at hlt; cxx_omega
      have hka : i.toNat < la.length := by cxx_omega
      have hkb : i.toNat < lb.length := by cxx_omega
      have hko : i.toNat < out.length := by cxx_omega
      have hx := getElem_of_drop_eq hdrop hlen hkb
      refine ⟨_, hi, i, by simp, ?_⟩
      rw [wp_ptrAdd_nat_arrayAt (ha' (by cxx_omega)) _ (Nat.le_of_lt hka)]
      refine ⟨_, read_offset_arrayAt (ha' (by cxx_omega)) _ hka, la[i.toNat], by simp, _, hi, i, by simp, ?_⟩
      rw [wp_ptrAdd_nat_arrayAt (hr' (by cxx_omega)) _ (Nat.le_of_lt hko)]
      refine ⟨_, read_offset_arrayAt (hr' (by cxx_omega)) _ hko, out[i.toNat], by simp, _, hi, i, by simp, ?_⟩
      rw [wp_ptrAdd_nat_arrayAt (hr' (by cxx_omega)) _ (Nat.le_of_lt hko)]
      cxx_unfold
      cxx_vcgen
      obtain ⟨m2, hw2, hi2, m3, hw3, hi3, ha3, -, hr3, hk3, hl3⟩ := iteration_mem hR.wf hi hrk hl' ha' (hnil m') (hr' (by cxx_omega)) hko
        hra (fun h => absurd h (by simp)) (hnext ha) (fun h => absurd h (by simp)) (hnext hr0 (by cxx_omega)) (la[i.toNat] - out[i.toNat] - cy)
      have hi1 : (i + 1#64).toNat = i.toNat + 1 := by simp [BitVec.toNat_add]; cxx_omega
      obtain ⟨hstep, hco⟩ := subBorrow_step W_pos cy la[i.toNat] out[i.toNat] hcy
      simp only [Arith.ofBool] at hstep hco
      refine ⟨m2, hw2, _, hi2, i, by simp, m3, hw3, hk3, ⟨i + 1#64, hi3, by cxx_omega, by cxx_omega, hco, ha3,
        out.set i.toNat _, hr3, by simpa using hlen, by rw [hi1, drop_set_succ]; exact drop_succ_of_drop_eq hdrop, ?_,
            hl3⟩, ?_⟩
      · rw [hi1]
        refine subInv_arith out la lb c cy _ _ i.toNat hko hka hsum ?_
        have : limbAt lb i.toNat = lb[i.toNat] := by
          simp [limbAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkb]
        rw [this, ← hx]; exact hstep
      · rw [cnt_eq hi3, cnt_eq hi, hi1]; cxx_omega

/-- **`add_arrays(a, a_size, b, b_size, a)`** (`inplace_plain_add`): the sum, when it fits in `a_size` limbs; the memory
is kept but for `a`'s block `rk`. -/
theorem add_arrays_inplace_correct (a b : Ptr) (la lb : List (BitVec W)) (na nb : BitVec 64) (m : Mem)
    (hwf : m.wf) (ha : elemsAt m a la) (hb : elemsAt m b lb)
    (hla : la.length = na.toNat) (hlb : lb.length = nb.toNat) (hab : nb.toNat ≤ na.toNat)
    (hrb : 0 < lb.length → Apart a b) (hfit : value la + value lb < 2 ^ (W * la.length)) (rk : Nat)
    (hrk : ∀ b, a.block = some b → b = rk) :
    wpOk (Cpp.yabil.bigint.add_arrays a na b nb a) (fun _ m' =>
      ∃ out : List (BitVec W), elemsAt m' a out ∧ out.length = na.toNat ∧
        value out = value la + value lb ∧ elemsAt m' b lb ∧ KeepsExcept (· = rk) m m' ∧
        (∀ es, m.val rk = some (.array es) → ∃ es', m'.val rk = some (.array es') ∧ es'.length = es.length)) m := by
  cxx_vcgen [Cpp.yabil.bigint.add_arrays]
  refine wp_consequence (fun _ _ h => ?_) (fun _ _ h => h)
    (add_arrays_with_carry_inplace_correct a b la lb na nb 0 m hwf ha hb hla hlb hab (by simp) hrb (by simpa using hfit)
      rk hrk)
  simpa using h

/-- **`sub_arrays(a, a_size, b, b_size, a)`** (`inplace_plain_sub`, `|a| ≥ |b|`): `a - b` over `a`; the memory is kept
but for `a`'s block `rk`. -/
theorem sub_arrays_inplace_left_correct (a b : Ptr) (la lb : List (BitVec W)) (na nb : BitVec 64) (m : Mem)
    (hwf : m.wf) (ha : elemsAt m a la) (hb : elemsAt m b lb)
    (hla : la.length = na.toNat) (hlb : lb.length = nb.toNat) (hab : nb.toNat ≤ na.toNat) (hle : value lb ≤ value la)
    (hrb : 0 < lb.length → Apart a b) (rk : Nat) (hrk : ∀ b, a.block = some b → b = rk) :
    wpOk (Cpp.yabil.bigint.sub_arrays a na b nb a) (fun _ m' =>
      ∃ out : List (BitVec W), elemsAt m' a out ∧ out.length = na.toNat ∧
        value out = value la - value lb ∧ elemsAt m' b lb ∧ KeepsExcept (· = rk) m m' ∧
        (∀ es, m.val rk = some (.array es) → ∃ es', m'.val rk = some (.array es') ∧ es'.length = es.length)) m := by
  cxx_vcgen [Cpp.yabil.bigint.sub_arrays]
  refine wp_consequence (fun _ _ h => ?_) (fun _ _ h => h)
    (sub_arrays_with_borrow_inplace_left_correct a b la lb na nb 0 m hwf ha hb hla hlb hab (by simp)
      (by simpa using hle) hrb rk hrk)
  simpa using h

/-- **`sub_arrays(a, n, b, n, b)`** (`inplace_plain_sub`, `|a| < |b|` before padding): `a - b` over `b`; the memory is
kept but for `b`'s block `rk`. -/
theorem sub_arrays_inplace_right_correct (a b : Ptr) (la lb : List (BitVec W)) (na nb : BitVec 64) (m : Mem)
    (hwf : m.wf) (ha : elemsAt m a la) (hb : elemsAt m b lb)
    (hla : la.length = na.toNat) (hlb : lb.length = nb.toNat) (hab : nb.toNat = na.toNat) (hle : value lb ≤ value la)
    (hra : 0 < la.length → Apart b a) (rk : Nat) (hrk : ∀ b', b.block = some b' → b' = rk) :
    wpOk (Cpp.yabil.bigint.sub_arrays a na b nb b) (fun _ m' =>
      ∃ out : List (BitVec W), elemsAt m' b out ∧ out.length = na.toNat ∧
        value out = value la - value lb ∧ elemsAt m' a la ∧ KeepsExcept (· = rk) m m' ∧
        (∀ es, m.val rk = some (.array es) → ∃ es', m'.val rk = some (.array es') ∧ es'.length = es.length)) m := by
  cxx_vcgen [Cpp.yabil.bigint.sub_arrays]
  refine wp_consequence (fun _ _ h => ?_) (fun _ _ h => h)
    (sub_arrays_with_borrow_inplace_right_correct a b la lb na nb 0 m hwf ha hb hla hlb hab (by simp)
      (by simpa using hle) hra rk hrk)
  simpa using h

/-- **`sub_arrays(L, |L|, S, |S|, d)`** with the result over one operand: over `L`, or over `S` when the lengths are equal
(both cases of `inplace_plain_sub`); the memory is kept but for `d`'s block `rk`. -/
theorem sub_arrays_over_correct (pL pS d : Ptr) (lL lS : List (BitVec W)) (nL nS : BitVec 64) (m : Mem)
    (hwf : m.wf) (hL : elemsAt m pL lL) (hS : elemsAt m pS lS)
    (hla : lL.length = nL.toNat) (hlb : lS.length = nS.toNat) (hab : nS.toNat ≤ nL.toNat) (hle : value lS ≤ value lL)
    (hcase : (d = pL ∧ (0 < lS.length → Apart pL pS)) ∨ (d = pS ∧ nS.toNat = nL.toNat ∧ (0 < lL.length → Apart pS pL)))
    (rk : Nat) (hrk : ∀ b, d.block = some b → b = rk) :
    wpOk (Cpp.yabil.bigint.sub_arrays pL nL pS nS d) (fun _ m' =>
      ∃ out : List (BitVec W), elemsAt m' d out ∧ out.length = nL.toNat ∧ value out = value lL - value lS ∧
        KeepsExcept (· = rk) m m' ∧ (∀ es, m.val rk = some (.array es) → ∃ es', m'.val rk = some (.array es') ∧ es'.length = es.length)) m := by
  rcases hcase with ⟨rfl, h⟩ | ⟨rfl, hn, h⟩
  · exact wp_consequence (fun _ _ ⟨out, h1, h2, h3, _, h5⟩ => ⟨out, h1, h2, h3, h5⟩) (fun _ _ h => h)
      (sub_arrays_inplace_left_correct _ pS lL lS nL nS m hwf hL hS hla hlb hab hle h rk hrk)
  · exact wp_consequence (fun _ _ ⟨out, h1, h2, h3, _, h5⟩ => ⟨out, h1, h2, h3, h5⟩) (fun _ _ h => h)
      (sub_arrays_inplace_right_correct pL _ lL lS nL nS m hwf hL hS hla hlb hn hle h rk hrk)

end ArrayAddSubProofs
