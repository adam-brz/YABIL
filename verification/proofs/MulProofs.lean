/-
Proofs about the multiplication of magnitudes (libs/bigint/src/arithmetic/Mul.cpp), for 64- and
32-bit limbs.
-/
import Gen.Bigint
import CxxTactic
import OperatorPlusProofs

open Cxx CxxStd

namespace MulProofs

open BigIntBasics Limbs OperatorPlusProofs

/-! ## Arithmetic of one step of the inner loop -/

/-- The value bookkeeping of one step: the limb `r` at `i + j` becomes `lo`, and the carry `c`
becomes `c'`, where `lo + P * c' = c + r + x * y`. -/
theorem row_step_val (Rv Rv' Rv'' A c c' r lo t x y Q Pj P : Nat)
    (hset : Rv'' + Q * Pj * r = Rv' + Q * Pj * lo)
    (hsum : Rv' + c * (Q * Pj) = Rv + y * A * Q)
    (ht : t = c + r + x * y) (hdiv : t = lo + P * c') :
    Rv'' + c' * (Q * Pj * P) = Rv + y * (A + Pj * x) * Q := by
  have h1 : Q * Pj * t = Q * Pj * lo + c' * (Q * Pj * P) := by
    rw [hdiv, Nat.mul_add]; congr 1
    simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  have h2 : Q * Pj * t = c * (Q * Pj) + Q * Pj * r + y * (Pj * x) * Q := by
    rw [ht, Nat.mul_add, Nat.mul_add, Nat.mul_comm (Q * Pj) c]; congr 1
    simp only [Nat.mul_comm, Nat.mul_left_comm]
  have h3 : y * (A + Pj * x) * Q = y * A * Q + y * (Pj * x) * Q := by
    rw [Nat.mul_add, Nat.add_mul]
  rw [h3]
  cxx_omega

/-- The sum of a carry, a limb and a product of two limbs fits in two limbs. -/
theorem carry_bound (P c r x y : Nat) (hP : 0 < P) (hc : c < P) (hr : r < P) (hx : x < P) (hy : y < P) :
    c + r + x * y < P * P := by
  obtain ⟨q, rfl⟩ : ∃ q, P = q + 1 := ⟨P - 1, by cxx_omega⟩
  have hxy : x * y ≤ q * q := Nat.mul_le_mul (by cxx_omega) (by cxx_omega)
  have : (q + 1) * (q + 1) = q * q + 2 * q + 1 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; cxx_omega
  cxx_omega

/-- The double-width sum of the inner loop is exact. -/
theorem bv_carry (W D : Nat) (hD : D = 2 * W) (c : BitVec D) (r x y : BitVec W) (hc : c.toNat < 2 ^ W) :
    (c + (BitVec.setWidth D r + BitVec.setWidth D x * BitVec.setWidth D y)).toNat =
      c.toNat + r.toNat + x.toNat * y.toNat := by
  have hPD : 2 ^ D = 2 ^ W * 2 ^ W := by rw [hD, Nat.two_mul, Nat.pow_add]
  have hWD : 2 ^ W ≤ 2 ^ D := by rw [hPD]; exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos W)
  have hr := r.isLt
  have hx := x.isLt
  have hy := y.isLt
  have hb := carry_bound (2 ^ W) c.toNat r.toNat x.toNat y.toNat (Nat.two_pow_pos W) hc hr hx hy
  have hxy : x.toNat * y.toNat < 2 ^ D := by rw [hPD]; exact Nat.mul_lt_mul'' hx hy
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hr hWD), Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hx hWD),
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hy hWD), Nat.mod_eq_of_lt hxy]
  have h1 : r.toNat + x.toNat * y.toNat < 2 ^ D := by rw [hPD]; cxx_omega
  rw [Nat.mod_eq_of_lt h1]
  have h2 : c.toNat + (r.toNat + x.toNat * y.toNat) < 2 ^ D := by rw [hPD]; cxx_omega
  rw [Nat.mod_eq_of_lt h2]
  cxx_omega

theorem ushr_toNat {D : Nat} (t : BitVec D) (k : Nat) : (t >>> k).toNat = t.toNat / 2 ^ k := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

/-- The carry out of a step is less than one limb. -/
theorem step_carry_lt {D : Nat} (hD : D = 2 * W) (sh : BitVec 32) (hsh : sh.toNat = W) (c : BitVec D)
    (r x y : BitVec W) (hc : c.toNat < 2 ^ W) :
    ((c + (BitVec.setWidth D r + BitVec.setWidth D x * BitVec.setWidth D y)) >>> sh.toNat).toNat < 2 ^ W := by
  rw [ushr_toNat, hsh, bv_carry W D hD c r x y hc]
  have := carry_bound (2 ^ W) c.toNat r.toNat x.toNat y.toNat (Nat.two_pow_pos W) hc r.isLt x.isLt y.isLt
  exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos W)).mpr this

/-- The invariant of the inner loop after a step. -/
theorem step_sum {D : Nat} (hD : D = 2 * W) (sh : BitVec 32) (hsh : sh.toNat = W) (R' L : List (BitVec W))
    (V k i j : Nat) (hk : k = i + j) (hkl : k < R'.length) (hj : j < L.length) (c : BitVec D) (y : BitVec W)
    (hc : c.toNat < 2 ^ W)
    (hsum : value R' + c.toNat * (2 ^ (W * i) * 2 ^ (W * j)) = V + y.toNat * value (L.take j) * 2 ^ (W * i)) :
    value (R'.set k (BitVec.setWidth W (c + (BitVec.setWidth D R'[k] + BitVec.setWidth D L[j] * BitVec.setWidth D y)))) +
        ((c + (BitVec.setWidth D R'[k] + BitVec.setWidth D L[j] * BitVec.setWidth D y)) >>> sh.toNat).toNat *
          (2 ^ (W * i) * 2 ^ (W * (j + 1))) =
      V + y.toNat * value (L.take (j + 1)) * 2 ^ (W * i) := by
  rw [ushr_toNat, hsh]
  have ht := bv_carry W D hD c R'[k] L[j] y hc
  have hset := value_set R' k (BitVec.setWidth W (c + (BitVec.setWidth D R'[k] + BitVec.setWidth D L[j] *
    BitVec.setWidth D y))) hkl
  rw [BitVec.toNat_setWidth] at hset
  have e1 : 2 ^ (W * k) = 2 ^ (W * i) * 2 ^ (W * j) := by rw [hk, Nat.mul_add, Nat.pow_add]
  have e2 : 2 ^ (W * (j + 1)) = 2 ^ (W * j) * 2 ^ W := by rw [Nat.mul_succ, Nat.pow_add]
  rw [e1] at hset
  rw [e2, value_take_succ L j hj]
  have h := row_step_val _ _ _ _ _ _ _ _ _ _ _ _ _ _ hset hsum ht (Nat.mod_add_div _ _).symm
  rwa [Nat.mul_assoc (2 ^ (W * i))] at h

/-- **`arithmetic::mul_unsigned_basecase(a, b)`** for spans `a` and `b` (fewer than `2^60` limbs in all), returning its
vector in the live object `ret`: `|a| + |b|` limbs worth `a * b`, in fresh storage; the memory is kept but for
`ret`'s block (`KeepsExcept`). -/
theorem mul_unsigned_basecase_correct (a b da db : Ptr) (xs ys : List (BitVec W)) (rb : Nat) (rp : List Nat)
    (m : Mem) (hwf : m.wf) (ha : spanAt 64 m a da xs) (hb : spanAt 64 m b db ys) (old : Val)
    (hret : m.read (.loc rb rp) = some old) (hlen : xs.length + ys.length < 2 ^ 60)
    (hsa : a.block ≠ some rb) (hsb : b.block ≠ some rb) (hsda : 0 < xs.length → da.block ≠ some rb)
    (hsdb : 0 < ys.length → db.block ≠ some rb) :
    wpOk (Cpp.yabil.bigint.arithmetic.mul_unsigned_basecase a b (.loc rb rp)) (fun _ m' =>
      ∃ zs : List (BitVec W), vectorAt 64 m' (.loc rb rp) (zs.map Storable.toVal) ∧
        zs.length = xs.length + ys.length ∧ value zs = value xs * value ys ∧ KeepsExcept (· = rb) m m' ∧
        (∀ d, vectorData m' (.loc rb rp) d → ∀ b', d.block = some b' → m.next ≤ b') ∧
        (∀ q, PathDisjoint rp q → m'.read (.loc rb q) = m.read (.loc rb q))) m := by
  cxx_vcgen [Cpp.yabil.bigint.arithmetic.mul_unsigned_basecase]
  rw [wp_span_size ha, wp_span_size hb]
  have hxl := ha.2.1
  have hyl := hb.2.1
  have hrb : rb < m.next := Mem.blk_lt_of_read hwf hret
  have hA : ∀ (v : Val) (M : Mem) b, b < M.next → (M.allocate v).val b = M.val b := by
    intro v M b hb; simp [Mem.val_allocate, show b ≠ M.next by cxx_omega]
  have hnn : (BitVec.ofNat 64 xs.length + BitVec.ofNat 64 ys.length).toNat = xs.length + ys.length := by
    rw [BitVec.toNat_add, toNat_ofNat_lt hxl, toNat_ofNat_lt hyl, Nat.mod_eq_of_lt (by cxx_omega)]
  cxx_step
  · exact max_size_ok (by rw [hnn]; exact hlen)
  refine ⟨_, by simp [Mem.read_loc], 0#W, Storable.ofVal_toVal _, ?_⟩
  have hret0 : (m.allocate (Storable.toVal (0#W))).read (.loc rb rp) = some old := by
    rw [Mem.read_of_val_eq (hA _ _ _ hrb)]; exact hret
  refine wp_vector_ctor_n 64 _ rb rp _ _ (Mem.wf_allocate hwf _) old hret0 _ _ ?_
  intro m2 hv2 hkm2 hfresh2 hpath2
  have hwf2 := hkm2.wf
  have hn2 := hkm2.next_le
  have hf2 := hkm2.val
  rw [hnn] at hv2
  simp only [Mem.allocate_next] at hn2 hf2 hfresh2
  have hk2 : ∀ b, b < m.next → b ≠ rb → m2.val b = m.val b := fun b hb hne => by
    rw [hf2 b (by cxx_omega) hne, hA _ _ _ hb]
  refine ⟨by rw [hf2 _ (by cxx_omega) (by cxx_omega)]; simp [Mem.val_allocate], ?_⟩
  have hMn : (m2.deallocate m.next).next = m2.next := by simp
  rw [hMn]
  have hk2' : ∀ b, b < m.next → b ≠ rb →
      ((m2.deallocate m.next).allocate Val.indeterminate).val b = m.val b := fun b hb hne => by
    simp [Mem.val_allocate, Mem.val_deallocate, show b ≠ m2.next by cxx_omega, show b ≠ m.next by cxx_omega, hk2 b hb hne]
  apply get_longer_shorter_spans a b da db xs ys m2.next _ (by cxx_wf)
    (spanAt_keep ha hwf rb (fun b hb hne => by
      simp [Mem.val_allocate, Mem.val_deallocate, show b ≠ m2.next by cxx_omega, show b ≠ m.next by cxx_omega,
        hk2 b hb hne]) hsa hsda)
    (spanAt_keep hb hwf rb (fun b hb hne => by
      simp [Mem.val_allocate, Mem.val_deallocate, show b ≠ m2.next by cxx_omega, show b ≠ m.next by cxx_omega,
        hk2 b hb hne]) hsb hsdb)
    (by simp [Mem.val_allocate]; rfl)
  intro m3 hr0 hr1 hk3'
  have hwf3 := hk3'.wf
  have hn3 := hk3'.next_le
  have hf3 := hk3'.val
  simp only [Mem.allocate_next, Mem.deallocate_next] at hn3 hf3
  -- The longer span `L` and the shorter `S`, as `get_longer_shorter` orders them.
  obtain ⟨pL, dL, lL, pS, dS, lS, hpL, hpS, hL, hS, hlenLS, hprod, hN, hLb, hSb, hLd, hSd⟩ :
      ∃ pL dL, ∃ lL : List (BitVec W), ∃ pS dS, ∃ lS : List (BitVec W),
        (if xs.length < ys.length then b else a) = pL ∧ (if xs.length < ys.length then a else b) = pS ∧
        spanAt 64 m pL dL lL ∧ spanAt 64 m pS dS lS ∧ lS.length ≤ lL.length ∧
        value lL * value lS = value xs * value ys ∧ lL.length + lS.length = xs.length + ys.length ∧
        pL.block ≠ some rb ∧ pS.block ≠ some rb ∧ (0 < lL.length → dL.block ≠ some rb) ∧
        (0 < lS.length → dS.block ≠ some rb) := by
    by_cases h : xs.length < ys.length
    · exact ⟨b, db, ys, a, da, xs, by simp [h], by simp [h], hb, ha, by cxx_omega, Nat.mul_comm _ _, by cxx_omega,
        hsb, hsa, hsdb, hsda⟩
    · exact ⟨a, da, xs, b, db, ys, by simp [h], by simp [h], ha, hb, by cxx_omega, rfl, rfl, hsa, hsb,
        hsda, hsdb⟩
  rw [hpL] at hr0
  rw [hpS] at hr1
  obtain ⟨d, hd⟩ := vectorAt_data hv2
  have hdfresh := hfresh2 d hd
  have hdlt := vectorData_blk_lt hv2 hd hwf2
  -- Blocks of `m` other than the result object's are as in `m` at the start of the loops.
  have hk3 : ∀ b, b < m.next → b ≠ rb → m3.val b = m.val b := fun b hb hne => by
    rw [hf3 b (by cxx_omega) (by cxx_omega)]
    simp [Mem.val_allocate, Mem.val_deallocate, show b ≠ m2.next by cxx_omega, show b ≠ m.next by cxx_omega,
      hk2 b hb hne]
  have hm3rb : m3.val rb = m2.val rb := by
    rw [hf3 _ (by cxx_omega) (by cxx_omega)]
    simp [Mem.val_allocate, Mem.val_deallocate, show rb ≠ m2.next by cxx_omega, show rb ≠ m.next by cxx_omega]
  have hres3 : vectorAt 64 m3 (.loc rb rp) ((List.replicate (xs.length + ys.length) (0#W)).map Storable.toVal) ∧
      vectorData m3 (.loc rb rp) d := by
    have hvb : ∀ b, (Ptr.loc rb rp).block = some b → m3.val b = m2.val b := fun b hb => by
      simp [Ptr.block] at hb; subst hb
      rw [hf3 _ (by cxx_omega) (by cxx_omega)]
      simp [Mem.val_allocate, Mem.val_deallocate, show rb ≠ m2.next by cxx_omega, show rb ≠ m.next by cxx_omega]
    refine ⟨vectorAt_congr (by rw [List.map_replicate]; exact hv2) hd hvb (fun b hb => ?_), vectorData_frame hd hvb⟩
    have := hdlt b hb; have := hdfresh b hb
    rw [hf3 _ (by cxx_omega) (by cxx_omega)]
    simp [Mem.val_allocate, Mem.val_deallocate, show b ≠ m2.next by cxx_omega, show b ≠ m.next by cxx_omega]
  -- The loops write only the result's storage, in the blocks the vector's constructor made.
  -- What every iteration reads: the two spans, the pair and the result's data pointer.
  have hops : ∀ mc, KeepsExcept (fun b => m.next ≤ b ∧ b < m2.next) m3 mc → spanAt 64 mc pL dL lL ∧ spanAt 64 mc pS dS lS ∧
      mc.read (.loc m2.next [0]) = some (.ptr pL) ∧ mc.read (.loc m2.next [1]) = some (.ptr pS) ∧
      vectorData mc (.loc rb rp) d := by
    intro mc hK
    have hf : ∀ b, b < m.next → b ≠ rb → mc.val b = m.val b := fun b hb hne => by
      rw [hK.val b (by cxx_omega) (by cxx_omega), hk3 b hb hne]
    have hpn : m2.next < m3.next := by cxx_omega
    exact ⟨spanAt_keep hL hwf rb hf hLb hLd, spanAt_keep hS hwf rb hf hSb hSd,
      by rw [Mem.read_of_val_eq (hK.val _ hpn (by cxx_omega))]; exact hr0,
      by rw [Mem.read_of_val_eq (hK.val _ hpn (by cxx_omega))]; exact hr1,
      vectorData_frame hres3.2 (fun b hb => by simp [Ptr.block] at hb; subst hb; exact hK.val _ (by cxx_omega) (by cxx_omega))⟩
  -- The rows: after row `i`, the result holds `L * S[0..i)`, and its limbs from `|L| + i` on are 0.
  apply wp_forever_rel (KeepsExcept (fun b => m.next ≤ b ∧ b < m2.next)) (fun h₁ h₂ => h₁.trans h₂ fun _ _ h => h) _ _ (fun (i : BitVec 64) mc => ∃ R : List (BitVec W),
      vectorAt 64 mc (.loc rb rp) (R.map Storable.toVal) ∧
      R.length = xs.length + ys.length ∧ i.toNat ≤ lS.length ∧ value R = value lL * value (lS.take i.toNat) ∧
      (∀ k (hk : k < R.length), lL.length + i.toNat ≤ k → R[k] = 0))
    (fun i _ => lS.length - i.toNat) _ _ _ (KeepsExcept.refl _ hwf3)
  · exact ⟨_, hres3.1, by simp, by simp,
      by rw [value_eq_zero_of_all_zero (List.replicate (xs.length + ys.length) (0#W))
        (fun x hx => (List.mem_replicate.mp hx).2)]; simp [value],
      fun k hk _ => by simp⟩
  rintro i mc ⟨R, hvR, hRl, hil, hval, hz⟩ hR
  obtain ⟨hLc, hSc, hp0, hp1, hdR⟩ := hops mc hR
  cxx_vcgen
  simp only [Ptr.field_loc, List.nil_append]
  have hSl := hS.2.1
  have hLl := hL.2.1
  have hpbn : m2.next < mc.next := by have := hR.next_le; cxx_omega
  have hpd : d.block ≠ some m2.next := fun e => by have := hdlt _ e; cxx_omega
  refine ⟨_, hp1, pS, rfl, ⟨_, hSc.1⟩, ?_⟩
  rw [wp_span_size hSc]
  have hult : ∀ (k : BitVec 64) (n : Nat), n < 2 ^ 64 → k.ult (BitVec.ofNat 64 n) = decide (k.toNat < n) := by
    intro k n hn; simp [BitVec.ult, toNat_ofNat_lt hn]
  rw [hult i _ hSl]
  refine ⟨fun hge => ?_, fun hlt => ?_⟩
  · -- All rows done: the result holds `L * S`.
    have hi : i.toNat = lS.length := by simp at hge; cxx_omega
    rw [hi, List.take_of_length_le (Nat.le_refl _), hprod] at hval
    have hdv : ∀ b, b ≠ m2.next → (mc.deallocate m2.next).val b = mc.val b := fun b hne => by
      simp [Mem.val_deallocate, hne]
    have hvd : vectorData (mc.deallocate m2.next) (.loc rb rp) d := vectorData_frame hdR (fun b hb => by
      simp [Ptr.block] at hb; subst hb; exact hdv _ (by cxx_omega))
    refine ⟨KeepsExcept.refl _ hR.wf, fun hR1 => ?_⟩
    refine ⟨Mem.val_isSome_of_read hp1, R, vectorAt_congr hvR hdR (fun b hb => by
      simp [Ptr.block] at hb; subst hb; exact hdv _ (by cxx_omega)) (fun b hb => hdv b (fun e => hpd (e ▸ hb))),
      hRl, hval, by cxx_kept, fun d' hd' b hb => ?_, fun q hq => ?_⟩
    · rw [vectorData_unique hd' hvd] at hb; have := hdfresh b hb; cxx_omega
    · rw [Mem.read_deallocate_other (by cxx_omega), Mem.read_of_val_eq (hR.val rb (by cxx_omega) (by cxx_omega)),
        Mem.read_of_val_eq hm3rb, hpath2.loc q hq, Mem.read_of_val_eq (hA _ _ _ hrb)]
  · -- Row `i`.
    have hi : i.toNat < lS.length := by simpa using hlt
    obtain ⟨m4, hw4⟩ := Mem.write_exists (mc.allocate Val.indeterminate) mc.next [] (Storable.toVal (0#64)) _
      (by simp [Mem.read_loc]; rfl)
    refine ⟨m4, hw4, ?_⟩
    have hj4 : m4.read (.loc mc.next []) = some (.bv 64 0) := Mem.read_write_same _ _ _ _ _ hw4
    have hn4 : m4.next = mc.next + 1 := by rw [Mem.write_next _ _ _ _ hw4]; simp
    have hf4 : ∀ b, b < mc.next → m4.val b = mc.val b := fun b hb => by
      rw [Mem.val_write_other _ _ _ _ _ _ hw4 (by cxx_omega)]; simp [Mem.val_allocate, show b ≠ mc.next by cxx_omega]
    have hv4 := vectorAt_frame hvR hR.wf hf4
    -- Row `i`, column `j`: the result plus the carry at `i + j` is the old result plus
    -- `S[i] * L[0..j)` at `i`; the limbs from `i + j` on are the old ones.
    apply wp_forever_rel (KeepsExcept (fun b => (m.next ≤ b ∧ b < m2.next) ∨ b = mc.next)) (fun h₁ h₂ => h₁.trans h₂ fun _ _ h => h) _ _
      (fun (c : BitVec (2 * W)) mj => ∃ (jv : BitVec 64) (R' : List (BitVec W)),
        mj.read (.loc mc.next []) = some (.bv 64 jv) ∧ jv.toNat ≤ lL.length ∧
        vectorAt 64 mj (.loc rb rp) (R'.map Storable.toVal) ∧
        R'.length = xs.length + ys.length ∧ c.toNat < 2 ^ W ∧
        value R' + c.toNat * (2 ^ (W * i.toNat) * 2 ^ (W * jv.toNat)) =
          value R + lS[i.toNat].toNat * value (lL.take jv.toNat) * 2 ^ (W * i.toNat) ∧
        (∀ k (hk : k < R'.length) (hk2 : k < R.length), i.toNat + jv.toNat ≤ k → R'[k] = R[k]))
      (fun _ mj => lL.length - cnt mj mc.next) _ _ _ (KeepsExcept.refl _ (by cxx_kept))
    · exact ⟨0, R, hj4, by simp, hv4, hRl, by simp; exact Nat.two_pow_pos W, by simp [value],
        fun _ _ _ _ => rfl⟩
    rintro c mj ⟨jv, R', hj, hjl, hv', hl', hc, hsum, hag⟩ hRj
    obtain ⟨hLj, hSj, hp0j, hp1j, hd'⟩ := hops mj (by cxx_kept)
    cxx_vcgen
    have hdrb : d.block ≠ some rb := fun e => by have := hdfresh rb e; cxx_omega
    have hdj : d.block ≠ some mc.next := fun e => by have := hdlt _ e; have := hR.next_le; cxx_omega
    refine ⟨_, hj, jv, by simp, _, hp0j, pL, rfl, ⟨_, hLj.1⟩, ?_⟩
    rw [wp_span_size hLj, hult jv _ hLl]
    refine ⟨fun hge => ?_, fun hlt => ?_⟩
    · -- End of the row: add the carry at `i + |L|`, which holds 0.
      have hjn' : jv.toNat = lL.length := by simp at hge; cxx_omega
      rw [hjn', List.take_of_length_le (Nat.le_refl _)] at hsum
      have hkn : i.toNat + lL.length < R'.length := by cxx_omega
      have hR0 : R'[i.toNat + lL.length] = 0 := by
        rw [hag _ hkn (by cxx_omega) (by cxx_omega)]; exact hz _ (by cxx_omega) (by cxx_omega)
      have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
        rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by simp; cxx_omega)]; simp
      have hvS := value_take_succ lS i.toNat hi
      refine ⟨KeepsExcept.refl _ hRj.wf, fun hRj' => ?_⟩
      suffices H : ∀ (R'' : List (BitVec W)) (m7 : Mem), vectorAt 64 m7 (.loc rb rp) (R''.map Storable.toVal) →
          R''.length = xs.length + ys.length →
          value R'' = value R' + 2 ^ (W * i.toNat) * 2 ^ (W * lL.length) * c.toNat →
          (∀ k (hk : k < R''.length) (hk2 : k < R'.length), i.toNat + lL.length < k → R''[k] = R'[k]) →
          KeepsExcept (fun b => (m.next ≤ b ∧ b < m2.next) ∨ b = mc.next) m4 m7 → (m7.val mc.next).isSome = true →
          (m7.val mc.next).isSome = true ∧ KeepsExcept (fun b => m.next ≤ b ∧ b < m2.next) mc (m7.deallocate mc.next) ∧
            (∃ R : List (BitVec W), vectorAt 64 (m7.deallocate mc.next) (Ptr.loc rb rp) (List.map Storable.toVal R) ∧
              R.length = xs.length + ys.length ∧
              (i + 1#64).toNat ≤ lS.length ∧ value R = value lL * value (List.take (i + 1#64).toNat lS) ∧
              (∀ (k : Nat) (hk : k < R.length), lL.length + (i + 1#64).toNat ≤ k → R[k] = 0)) ∧
            lS.length - (i + 1#64).toNat < lS.length - i.toNat by
        -- `cxx_vcgen` splits `if (carry)` into the two implications.
        refine ⟨fun hc0 => ?_, fun hc0 => ?_⟩
        rotate_left
        · have : c = 0 := by simpa only [bne_iff_ne, ne_eq, Decidable.not_not] using hc0
          subst this
          cxx_vcgen
          exact H R' mj hv' hl' (by simp) (fun _ _ _ _ => rfl) hRj' (Mem.val_isSome_of_read hj)
        · cxx_vcgen
          refine ⟨_, hp0j, pL, rfl, ⟨_, hLj.1⟩, ?_⟩
          rw [wp_span_size hLj]
          have hkk : (i + BitVec.ofNat 64 lL.length).toNat = i.toNat + lL.length := by
            rw [BitVec.toNat_add, toNat_ofNat_lt hLl, Nat.mod_eq_of_lt (by cxx_omega)]
          apply wp_vector_index hv' _ (by rw [hkk]; simpa using hkn)
          intro d3 hd3
          rw [vectorData_unique hd3 hd', hkk]
          have hA' := vectorAt_arrayAt hv' hd' (by cxx_omega)
          refine ⟨_, read_offset_arrayAt hA' _ hkn, _, Storable.ofVal_toVal _, ?_⟩
          obtain ⟨m7, hw7⟩ := arrayAt_write_exists hA' _ hkn
            (Storable.toVal (R'[i.toNat + lL.length] + BitVec.setWidth W c))
          obtain ⟨hv7, hd7, b7, q7, hq7, hb7⟩ := store_result hv' hd' hdrb hkn hw7
          refine ⟨m7, hw7, ?_⟩
          rw [hq7] at hw7
          have hb7j : b7 ≠ mc.next := fun e => hdj (hb7.trans (by rw [e]))
          have hj7 : m7.read (.loc mc.next []) = some (.bv 64 jv) := by
            rw [Mem.read_write_other _ _ _ _ _ _ _ hw7 (Or.inl hb7j)]; exact hj
          have := hdfresh _ hb7
          have := hdlt _ hb7
          refine H _ m7 hv7 (by simp [hl']) ?_ (fun k hk hk2 hlt => by
              rw [List.getElem_set_ne (by cxx_omega)]) (by cxx_kept) (Mem.val_isSome_of_read hj7)
          have hset := value_set R' _ (R'[i.toNat + lL.length] + BitVec.setWidth W c) hkn
          rw [hR0] at hset ⊢
          have hcv : (0 + BitVec.setWidth W c).toNat = c.toNat := by
            simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hc]
          rw [hcv, Nat.mul_add, Nat.pow_add] at hset
          simpa using hset
      intro R'' m7 hv7 hl7 hval7 hag7 hK7 hs7
      have hd7 := (hops m7 (by cxx_kept)).2.2.2.2
      have hdv : ∀ b, b ≠ mc.next → (m7.deallocate mc.next).val b = m7.val b := fun b hne => by
        simp [Mem.val_deallocate, hne]
      have hrbj : rb ≠ mc.next := by have := hR.next_le; cxx_omega
      have hvb : ∀ b, (Ptr.loc rb rp).block = some b → (m7.deallocate mc.next).val b = m7.val b := fun b hb => by
        simp [Ptr.block] at hb; subst hb; exact hdv _ hrbj
      refine ⟨hs7, by cxx_kept, ⟨R'', vectorAt_congr hv7 hd7 hvb (fun b hb => hdv b (fun e => hdj (e ▸ hb))),
        hl7, by cxx_omega, ?_, fun k hk hle => ?_⟩, by cxx_omega⟩
      · rw [hi1, hval7, hvS]
        have e1 : value lL * (value (List.take i.toNat lS) + 2 ^ (W * i.toNat) * lS[i.toNat].toNat) =
            value lL * value (List.take i.toNat lS) + lS[i.toNat].toNat * value lL * 2 ^ (W * i.toNat) := by
          rw [Nat.mul_add]; congr 1; simp only [Nat.mul_comm, Nat.mul_left_comm]
        rw [e1, ← hval, ← hsum, Nat.mul_comm (2 ^ (W * i.toNat) * 2 ^ (W * lL.length))]
      · rw [hag7 k hk (by cxx_omega) (by cxx_omega), hag k (by cxx_omega) (by cxx_omega) (by cxx_omega)]
        exact hz k (by cxx_omega) (by cxx_omega)
    · -- Column `jv`.
      have hjv : jv.toNat < lL.length := by simpa using hlt
      have hk : (i + jv).toNat = i.toNat + jv.toNat := by
        rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by cxx_omega)]
      have hkl : i.toNat + jv.toNat < R'.length := by cxx_omega
      refine ⟨_, hj, jv, by simp, ?_⟩
      apply wp_vector_index hv' _ (by rw [hk]; simpa using hkl)
      intro d1 hd1
      rw [vectorData_unique hd1 hd', hk]
      have hA' := vectorAt_arrayAt hv' hd' (by cxx_omega)
      refine ⟨_, read_offset_arrayAt hA' _ hkl, _, Storable.ofVal_toVal _, _, hp0j, pL, rfl, ⟨_, hLj.1⟩, _, hj, jv, by simp, ?_⟩
      rw [wp_span_index hLj jv hjv]
      refine ⟨_, read_offset_arrayAt (hLj.2.2 (by cxx_omega)) _ hjv, _, Storable.ofVal_toVal _, _, hp1j, pS, rfl, ⟨_, hSj.1⟩, ?_⟩
      rw [wp_span_index hSj i hi]
      refine ⟨_, read_offset_arrayAt (hSj.2.2 (by cxx_omega)) _ hi, _, Storable.ofVal_toVal _, ?_⟩
      cxx_unfold
      rw [wp_pure]
      refine ⟨_, hj, jv, by simp, ?_⟩
      apply wp_vector_index hv' _ (by rw [hk]; simpa using hkl)
      intro d2 hd2
      rw [vectorData_unique hd2 hd', hk]
      have hxL := lL[jv.toNat].isLt
      have hyS := lS[i.toNat].isLt
      have hrR := R'[i.toNat + jv.toNat].isLt
      have ht := bv_carry W (2 * W) rfl c R'[i.toNat + jv.toNat] lL[jv.toNat] lS[i.toNat] hc
      have htb := carry_bound (2 ^ W) c.toNat R'[i.toNat + jv.toNat].toNat lL[jv.toNat].toNat lS[i.toNat].toNat
        (Nat.two_pow_pos W) hc hrR hxL hyS
      obtain ⟨m5, hw5⟩ := arrayAt_write_exists hA' (i.toNat + jv.toNat) hkl
        (Storable.toVal (BitVec.setWidth W (c + (BitVec.setWidth (2 * W) R'[i.toNat + jv.toNat] +
          BitVec.setWidth (2 * W) lL[jv.toNat] * BitVec.setWidth (2 * W) lS[i.toNat]))))
      obtain ⟨hv5, hd5, b5, q5, hq5, hb5⟩ := store_result hv' hd' hdrb hkl hw5
      rw [hq5] at hw5
      have hb5j : b5 ≠ mc.next := fun e => hdj (hb5.trans (by rw [e]))
      have hj5 : m5.read (.loc mc.next []) = some (.bv 64 jv) := by
        rw [Mem.read_write_other _ _ _ _ _ _ _ hw5 (Or.inl hb5j)]; exact hj
      obtain ⟨m6, hw6⟩ := Mem.write_exists m5 mc.next [] (Storable.toVal (jv + 1#64)) _ hj5
      have hjv1 : (jv + 1#64).toNat = jv.toNat + 1 := by
        rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by simp; cxx_omega)]; simp
      have hf6 : ∀ b, b ≠ mc.next → m6.val b = m5.val b := fun b hne =>
        Mem.val_write_other _ _ _ _ _ _ hw6 (Ne.symm hne)
      have := hdfresh _ hb5
      have := hdlt _ hb5
      refine ⟨m5, by rw [hq5]; exact hw5, by decide, by decide, _, hj5, jv, by simp, m6, hw6, by cxx_kept,
        ⟨jv + 1#64, R'.set (i.toNat + jv.toNat) _, Mem.read_write_same _ _ _ _ _ hw6, by cxx_omega,
          vectorAt_congr hv5 hd5 (fun b hb => by
            simp [Ptr.block] at hb; subst hb; exact hf6 _ (by have := hR.next_le; cxx_omega))
            (fun b hb => hf6 b (fun e => hdj (e ▸ hb))),
          by simp [hl'], ?_, ?_, fun k' hk' hk2 hle => ?_⟩, ?_⟩
      · exact step_carry_lt rfl _ (by decide) c _ _ _ hc
      · rw [hjv1]
        exact step_sum rfl _ (by decide) R' lL (value R) _ i.toNat jv.toNat rfl hkl hjv c _ hc hsum
      · rw [hjv1] at hle
        rw [List.getElem_set_ne (by cxx_omega)]
        exact hag k' (by simpa using hk') hk2 (by cxx_omega)
      · rw [cnt_eq (Mem.read_write_same _ _ _ _ _ hw6), cnt_eq hj, hjv1]; cxx_omega

end MulProofs
