/-
Proofs about `extended_gcd` of libs/math/src/Math.cpp (from line 181), for 64- and 32-bit limbs, and the blocks of
`mod_inverse` (its theorems are in `ModInverseProofs`).
-/
import Gen.Bigint
import CxxTactic
import GcdProofs

open Cxx CxxStd
namespace ExtGcdProofs
open BigIntBasics BigIntMembers ConversionProofs CtorProofs DivBasecaseProofs DivOperatorProofs DivRecursiveProofs
  DivUnbalancedProofs DivideProofs GcdProofs KaratsubaProofs Limbs OperatorMulProofs OperatorPlusProofs

/-! ### `BigInt` objects in their own blocks -/

/-- A `BigInt` object in its own block: the block, the limbs and the sign. -/
abbrev Obj := Nat × List (BitVec W) × BitVec 8

theorem StoreIn_of {M : Mem} {ob b : Nat} {d : Ptr} (hd : vectorData M (.loc ob ([] ++ [0])) d) :
    StoreIn M ob b ↔ d.block = some b :=
  ⟨fun ⟨d', hd', e⟩ => by rw [vectorData_unique hd hd']; exact e, fun e => ⟨d, hd, e⟩⟩

/-- Canonical `BigInt` objects in their own blocks at or above `lo`, whose storages are at or above `lo`, outside the
objects' blocks and pairwise apart. -/
structure Objs (M : Mem) (lo : Nat) (os : List Obj) : Prop where
  live : ∀ o ∈ os, bigIntAt M o.1 [] o.2.1 o.2.2
  wf : ∀ o ∈ os, WellFormed o.2.1 o.2.2
  inj : ∀ o ∈ os, ∀ o' ∈ os, o.1 = o'.1 → o = o'
  blk : ∀ o ∈ os, lo ≤ o.1
  store_lo : ∀ o ∈ os, ∀ b, StoreIn M o.1 b → lo ≤ b
  store_obj : ∀ o ∈ os, ∀ o' ∈ os, ∀ b, StoreIn M o.1 b → b ≠ o'.1
  apart : ∀ o ∈ os, ∀ o' ∈ os, o.1 ≠ o'.1 → ∀ b, StoreIn M o.1 b → ¬ StoreIn M o'.1 b

/-- The objects survive a memory change that keeps their blocks and storages. -/
theorem Objs.keep {M M' : Mem} {lo : Nat} {os : List Obj} (h : Objs M lo os)
    (hfr : ∀ o ∈ os, M'.val o.1 = M.val o.1 ∧ ∀ b, StoreIn M o.1 b → M'.val b = M.val b) : Objs M' lo os where
  live o ho := bigIntAt_congr (h.live o ho) (hfr o ho).1 (fun d hd b hb => (hfr o ho).2 b ⟨d, hd, hb⟩)
  wf := h.wf
  inj := h.inj
  blk := h.blk
  store_lo o ho b hb := h.store_lo o ho b ((StoreIn_congr (hfr o ho).1 b).1 hb)
  store_obj o ho o' ho' b hb := h.store_obj o ho o' ho' b ((StoreIn_congr (hfr o ho).1 b).1 hb)
  apart o ho o' ho' hne b hb hb' := h.apart o ho o' ho' hne b ((StoreIn_congr (hfr o ho).1 b).1 hb)
    ((StoreIn_congr (hfr o' ho').1 b).1 hb')

/-- A part of the objects (in any order). -/
theorem Objs.mono {M : Mem} {lo : Nat} {os os' : List Obj} (h : Objs M lo os) (hs : ∀ o ∈ os', o ∈ os) :
    Objs M lo os' where
  live o ho := h.live o (hs o ho)
  wf o ho := h.wf o (hs o ho)
  inj o ho o' ho' := h.inj o (hs o ho) o' (hs o' ho')
  blk o ho := h.blk o (hs o ho)
  store_lo o ho := h.store_lo o (hs o ho)
  store_obj o ho o' ho' := h.store_obj o (hs o ho) o' (hs o' ho')
  apart o ho o' ho' := h.apart o (hs o ho) o' (hs o' ho')

theorem Objs.tail {M : Mem} {lo : Nat} {x : Obj} {os : List Obj} (h : Objs M lo (x :: os)) : Objs M lo os :=
  h.mono (fun _ ho => List.mem_cons_of_mem _ ho)

/-- One more object, in another block, with a storage outside the others' blocks and storages. -/
theorem Objs.cons {M : Mem} {lo : Nat} {os : List Obj} (h : Objs M lo os) {xb : Nat} {xs : List (BitVec W)}
    {sx : BitVec 8} (hx : bigIntAt M xb [] xs sx) (hw : WellFormed xs sx) (hlo : lo ≤ xb) (hxn : ∀ o ∈ os, o.1 ≠ xb)
    (hslo : ∀ b, StoreIn M xb b → lo ≤ b) (hsx : ∀ b, StoreIn M xb b → b ≠ xb ∧ ∀ o ∈ os, b ≠ o.1 ∧ ¬ StoreIn M o.1 b)
    (hso : ∀ o ∈ os, ∀ b, StoreIn M o.1 b → b ≠ xb) : Objs M lo ((xb, xs, sx) :: os) where
  live o ho := by
    rcases List.mem_cons.mp ho with rfl | ho
    · exact hx
    · exact h.live o ho
  wf o ho := by
    rcases List.mem_cons.mp ho with rfl | ho
    · exact hw
    · exact h.wf o ho
  inj o ho o' ho' e := by
    rcases List.mem_cons.mp ho with rfl | ho <;> rcases List.mem_cons.mp ho' with rfl | ho'
    · rfl
    · exact absurd e.symm (hxn o' ho')
    · exact absurd e (hxn o ho)
    · exact h.inj o ho o' ho' e
  blk o ho := by
    rcases List.mem_cons.mp ho with rfl | ho
    · exact hlo
    · exact h.blk o ho
  store_lo o ho := by
    rcases List.mem_cons.mp ho with rfl | ho
    · exact hslo
    · exact h.store_lo o ho
  store_obj o ho o' ho' b hb := by
    rcases List.mem_cons.mp ho with rfl | ho <;> rcases List.mem_cons.mp ho' with rfl | ho'
    · exact (hsx b hb).1
    · exact ((hsx b hb).2 o' ho').1
    · exact hso o ho b hb
    · exact h.store_obj o ho o' ho' b hb
  apart o ho o' ho' hne b hb hb' := by
    rcases List.mem_cons.mp ho with rfl | ho <;> rcases List.mem_cons.mp ho' with rfl | ho'
    · exact hne rfl
    · exact ((hsx b hb).2 o' ho').2 hb'
    · exact ((hsx b hb').2 o ho).2 hb
    · exact h.apart o ho o' ho' hne b hb hb'

/-- The objects' blocks and storages are below `M.next`. -/
theorem Objs.below {M : Mem} {lo : Nat} {os : List Obj} (h : Objs M lo os) (hwf : M.wf) :
    ∀ o ∈ os, o.1 < M.next ∧ ∀ b, StoreIn M o.1 b → b < M.next := fun o ho =>
  ⟨Mem.blk_lt_of_read hwf (h.live o ho).2, fun b ⟨d, hd, e⟩ => vectorData_blk_lt (h.live o ho).1 hd hwf b e⟩

/-- The objects survive a memory change that keeps the blocks below `M.next`, and a new object in a block at or above
`M.next` with fresh storage joins them. -/
theorem Objs.cons_fresh {M M' : Mem} {lo : Nat} {os : List Obj} (h : Objs M lo os) (hwf : M.wf)
    (hfr : ∀ b, b < M.next → M'.val b = M.val b) {xb : Nat} {xs : List (BitVec W)} {sx : BitVec 8}
    (hx : bigIntAt M' xb [] xs sx) (hw : WellFormed xs sx) (hlo : lo ≤ M.next) (hxb : M.next ≤ xb)
    (hst : ∀ b, StoreIn M' xb b → M.next ≤ b ∧ b ≠ xb) : Objs M' lo ((xb, xs, sx) :: os) := by
  have hb := h.below hwf
  have hk : ∀ o ∈ os, M'.val o.1 = M.val o.1 := fun o ho => hfr _ (hb o ho).1
  refine (h.keep (fun o ho => ⟨hk o ho, fun b hs => hfr b ((hb o ho).2 b hs)⟩)).cons hx hw (by cxx_omega)
    (fun o ho => by have := (hb o ho).1; cxx_omega) (fun b hs => by have := (hst b hs).1; cxx_omega)
    (fun b hs => ⟨(hst b hs).2, fun o ho => ⟨by have := (hst b hs).1; have := (hb o ho).1; cxx_omega, fun hs' => ?_⟩⟩)
    (fun o ho b hs => by have := (hb o ho).2 b ((StoreIn_congr (hk o ho) b).mp hs); cxx_omega)
  have := (hb o ho).2 b ((StoreIn_congr (hk o ho) b).mp hs')
  have := (hst b hs).1
  cxx_omega

/-- The first object takes a new value in storage at or above `M.next` (its block stays); the others keep their
blocks and storages. -/
theorem Objs.renew {M M' : Mem} {lo xb : Nat} {xs zs : List (BitVec W)} {sx sz : BitVec 8} {os : List Obj}
    (h : Objs M lo ((xb, xs, sx) :: os)) (hwf : M.wf) (hrx : ∀ o ∈ os, o.1 ≠ xb)
    (hfr : ∀ b, b < M.next → b ≠ xb → ¬ StoreIn M xb b → M'.val b = M.val b)
    (hz : bigIntAt M' xb [] zs sz) (hw : WellFormed zs sz) (hst : ∀ b, StoreIn M' xb b → M.next ≤ b) :
    Objs M' lo ((xb, zs, sz) :: os) := by
  have hb := h.below hwf
  have hxm : (xb, xs, sx) ∈ (xb, xs, sx) :: os := List.mem_cons_self
  have hom : ∀ o ∈ os, o ∈ (xb, xs, sx) :: os := fun o ho => List.mem_cons_of_mem _ ho
  have hk : ∀ o ∈ os, M'.val o.1 = M.val o.1 ∧ ∀ b, StoreIn M o.1 b → M'.val b = M.val b := fun o ho =>
    ⟨hfr _ (hb o (hom o ho)).1 (hrx o ho) (fun hs => h.store_obj _ hxm o (hom o ho) _ hs rfl),
      fun b hs => hfr b ((hb o (hom o ho)).2 b hs) (h.store_obj o (hom o ho) _ hxm b hs)
        (fun hs' => h.apart _ hxm o (hom o ho) (Ne.symm (hrx o ho)) b hs' hs)⟩
  have hlo := h.blk _ hxm
  have hxb := (hb _ hxm).1
  refine (h.tail.keep hk).cons hz hw hlo hrx (fun b hs => by have := hst b hs; cxx_omega) (fun b hs => ?_)
    (fun o ho b hs => h.store_obj o (hom o ho) _ hxm b ((StoreIn_congr (hk o ho).1 b).1 hs))
  have h1 := hst b hs
  refine ⟨by cxx_omega, fun o ho => ⟨by have := (hb o (hom o ho)).1; cxx_omega, fun hs' => ?_⟩⟩
  have := (hb o (hom o ho)).2 b ((StoreIn_congr (hk o ho).1 b).1 hs')
  cxx_omega

/-! ### One statement `std::tie(x, y) = BezoutCoefficients{y, x - (quotient * y)};` -/

/-- The code of one statement `std::tie(x, y) = BezoutCoefficients{y, x - (quotient * y)};` of `extended_gcd`'s loop
(Math.cpp:190-192), as `cxx_vcgen` leaves it in the loop body. -/
def bezoutStep (x y q : Ptr) : CxxM Unit := do
  let t3 ← alloc CppClass.std.tuple_ref_yabil__bigint__BigInt_ref_yabil__bigint__BigInt.indeterminate
  store (t3.field 0) x
  store (t3.field 1) y
  let t4 ← alloc CppClass.std.«pair<yabil::bigint::BigInt, yabil::bigint::BigInt>».indeterminate
  let t6 ← alloc CppClass.yabil.bigint.BigInt.indeterminate
  let t8 ← alloc CppClass.yabil.bigint.BigInt.indeterminate
  onThrow (Cpp.yabil.bigint.BigInt.«operator*» q y t8) (do
    free t8
    free t6
    free t4
    free t3)
  onThrow (Cpp.yabil.bigint.BigInt.«operator-(const BigInt &) const» x t8 t6) (do
    Cpp.yabil.bigint.BigInt.dtor t8
    free t8
    free t6
    free t4
    free t3)
  cxx_fn% std.«pair<yabil::bigint::BigInt, yabil::bigint::BigInt>».ctor
    "(yabil::bigint::BigInt &, yabil::bigint::BigInt &&)" t4 y t6
  let t9 : Ptr ← load (t3.field 0)
  let t10 : Ptr ← load (t3.field 1)
  let _ ← Cpp.yabil.bigint.BigInt.«operator=(BigInt &&)» t9 (t4.field 0)
  let _ ← Cpp.yabil.bigint.BigInt.«operator=(BigInt &&)» t10 (t4.field 1)
  Cpp.std.«pair<yabil::bigint::BigInt, yabil::bigint::BigInt>».dtor t4
  free t4
  Cpp.yabil.bigint.BigInt.dtor t6
  free t6
  Cpp.yabil.bigint.BigInt.dtor t8
  free t8
  free t3

/-- Folds the inlined statement followed by `rest` into `bezoutStep` (`simp only [bezoutStep_seq]`). -/
theorem bezoutStep_seq {β : Type} (x y q : Ptr) (rest : CxxM β) :
    (do
      let t3 ← alloc CppClass.std.tuple_ref_yabil__bigint__BigInt_ref_yabil__bigint__BigInt.indeterminate
      store (t3.field 0) x
      store (t3.field 1) y
      let t4 ← alloc CppClass.std.«pair<yabil::bigint::BigInt, yabil::bigint::BigInt>».indeterminate
      let t6 ← alloc CppClass.yabil.bigint.BigInt.indeterminate
      let t8 ← alloc CppClass.yabil.bigint.BigInt.indeterminate
      onThrow (Cpp.yabil.bigint.BigInt.«operator*» q y t8) (do
        free t8
        free t6
        free t4
        free t3)
      onThrow (Cpp.yabil.bigint.BigInt.«operator-(const BigInt &) const» x t8 t6) (do
        Cpp.yabil.bigint.BigInt.dtor t8
        free t8
        free t6
        free t4
        free t3)
      cxx_fn% std.«pair<yabil::bigint::BigInt, yabil::bigint::BigInt>».ctor
        "(yabil::bigint::BigInt &, yabil::bigint::BigInt &&)" t4 y t6
      let t9 : Ptr ← load (t3.field 0)
      let t10 : Ptr ← load (t3.field 1)
      let _ ← Cpp.yabil.bigint.BigInt.«operator=(BigInt &&)» t9 (t4.field 0)
      let _ ← Cpp.yabil.bigint.BigInt.«operator=(BigInt &&)» t10 (t4.field 1)
      Cpp.std.«pair<yabil::bigint::BigInt, yabil::bigint::BigInt>».dtor t4
      free t4
      Cpp.yabil.bigint.BigInt.dtor t6
      free t6
      Cpp.yabil.bigint.BigInt.dtor t8
      free t8
      free t3
      rest : CxxM β) = (do bezoutStep x y q; rest) := by
  simp only [bezoutStep, bind_assoc]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
/-- **One Bezout statement** `std::tie(x, y) = BezoutCoefficients{y, x - (quotient * y)};` on objects `x` (`xb`), `y`
(`yb`) and `quotient` (`qb`, one of `rest`): `x` takes `y`'s value, `y` the value `x - quotient * y`, both in fresh
storage; the other objects and the blocks below `lo` stay. -/
theorem bezout_step_correct (lo xb yb qb : Nat) (xs ys qs : List (BitVec W))
    (sx sy sq : BitVec 8) (rest : List Obj) (M : Mem) (hwf : M.wf)
    (hO : Objs M lo ((xb, xs, sx) :: (yb, ys, sy) :: rest)) (hq : (qb, qs, sq) ∈ rest) (hyx : yb ≠ xb)
    (hrx : ∀ o ∈ rest, o.1 ≠ xb ∧ o.1 ≠ yb)
    (hxl : xs.length < 2 ^ 59) (hyl : ys.length < 2 ^ 56) (hql : qs.length < 2 ^ 56)
    (hpl : qs.length + ys.length < 2 ^ 59) (E : Exn → Mem → Prop) :
    wp (bezoutStep (.loc xb []) (.loc yb []) (.loc qb [])) (fun _ M' => ∃ zs sz,
      Objs M' lo ((xb, ys, sy) :: (yb, zs, sz) :: rest) ∧ toInt zs sz = toInt xs sx - toInt qs sq * toInt ys sy ∧
      M'.wf ∧ M.next ≤ M'.next ∧ ∀ b, b < lo → M'.val b = M.val b) E M := by
  unfold bezoutStep
  cxx_vcgen
  simp only [Ptr.field_loc, List.nil_append]
  -- The three objects.
  have hxm : (xb, xs, sx) ∈ (xb, xs, sx) :: (yb, ys, sy) :: rest := List.mem_cons_self
  have hym : (yb, ys, sy) ∈ (xb, xs, sx) :: (yb, ys, sy) :: rest := List.mem_cons_of_mem _ List.mem_cons_self
  have hqm : (qb, qs, sq) ∈ (xb, xs, sx) :: (yb, ys, sy) :: rest := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hq)
  have hX := hO.live _ hxm
  have hY := hO.live _ hym
  have hQ := hO.live _ hqm
  have hwX := hO.wf _ hxm
  have hwY := hO.wf _ hym
  have hwQ := hO.wf _ hqm
  have hqx : qb ≠ xb := (hrx _ hq).1
  have hqy : qb ≠ yb := (hrx _ hq).2
  have hxb : xb < M.next := Mem.blk_lt_of_read hwf hX.2
  have hyb : yb < M.next := Mem.blk_lt_of_read hwf hY.2
  have hqb : qb < M.next := Mem.blk_lt_of_read hwf hQ.2
  obtain ⟨dx, hdx⟩ := vectorAt_data hX.1
  obtain ⟨dy, hdy⟩ := vectorAt_data hY.1
  obtain ⟨dq, hdq⟩ := vectorAt_data hQ.1
  have hdxl := vectorData_blk_lt hX.1 hdx hwf
  have hdyl := vectorData_blk_lt hY.1 hdy hwf
  have hdql := vectorData_blk_lt hQ.1 hdq hwf
  -- The tuple of references `std::tie(x, y)` at `T = M.next`.
  have hT0 : (M.allocate CppClass.std.tuple_ref_yabil__bigint__BigInt_ref_yabil__bigint__BigInt.indeterminate).read
      (.loc M.next [0]) = some Val.indeterminate := by
    simp [Mem.read_loc, Mem.val_allocate,
      CppClass.std.tuple_ref_yabil__bigint__BigInt_ref_yabil__bigint__BigInt.indeterminate]
  obtain ⟨m1, hw1⟩ := Mem.write_exists _ M.next [0] (Storable.toVal (Ptr.loc xb [])) _ hT0
  have hT1 : m1.read (.loc M.next [1]) = some Val.indeterminate := by
    rw [Mem.read_write_other _ _ _ _ _ _ _ hw1 (Or.inr (PathDisjoint.of_ne_head [] [] (by decide)))]
    simp [Mem.read_loc, Mem.val_allocate,
      CppClass.std.tuple_ref_yabil__bigint__BigInt_ref_yabil__bigint__BigInt.indeterminate]
  obtain ⟨m2, hw2⟩ := Mem.write_exists _ M.next [1] (Storable.toVal (Ptr.loc yb [])) _ hT1
  refine ⟨m1, hw1, m2, hw2, ?_⟩
  have hm2v : ∀ b, b < M.next → m2.val b = M.val b := fun b hb => by
    rw [Mem.val_write_other _ _ _ _ _ _ hw2 (by cxx_omega), Mem.val_write_other _ _ _ _ _ _ hw1 (by cxx_omega)]
    simp [Mem.val_allocate, show b ≠ M.next by cxx_omega]
  have hm2n : m2.next = M.next + 1 := by rw [Mem.write_next _ _ _ _ hw2, Mem.write_next _ _ _ _ hw1]; simp
  have hm2wf : m2.wf := Mem.wf_write (Mem.wf_write (Mem.wf_allocate hwf _) hw1) hw2
  have hm2T0 : m2.read (.loc M.next [0]) = some (Storable.toVal (Ptr.loc xb [])) := by
    rw [Mem.read_write_other _ _ _ _ _ _ _ hw2 (Or.inr (PathDisjoint.of_ne_head [] [] (by decide)))]
    exact Mem.read_write_same _ _ _ _ _ hw1
  have hm2T1 : m2.read (.loc M.next [1]) = some (Storable.toVal (Ptr.loc yb [])) :=
    Mem.read_write_same _ _ _ _ _ hw2
  -- The pair at `P = M.next + 1`, the difference at `D = M.next + 2`, the product at `R = M.next + 3`.
  have hn3 : ((m2.allocate CppClass.std.«pair<yabil::bigint::BigInt, yabil::bigint::BigInt>».indeterminate).allocate
      CppClass.yabil.bigint.BigInt.indeterminate).next = M.next + 3 := by simp; cxx_omega
  have hn2 : (m2.allocate CppClass.std.«pair<yabil::bigint::BigInt, yabil::bigint::BigInt>».indeterminate).next =
      M.next + 2 := by simp; cxx_omega
  rw [hn3, hn2, hm2n]
  generalize hM3 :
    ((m2.allocate CppClass.std.«pair<yabil::bigint::BigInt, yabil::bigint::BigInt>».indeterminate).allocate
      CppClass.yabil.bigint.BigInt.indeterminate).allocate CppClass.yabil.bigint.BigInt.indeterminate = M3
  have hM3n : M3.next = M.next + 4 := by rw [← hM3]; simp; cxx_omega
  have hM3v : ∀ b, b < M.next → M3.val b = M.val b := fun b hb => by
    rw [← hM3]
    simp [Mem.val_allocate, show b ≠ m2.next by cxx_omega, show b ≠ m2.next + 1 by cxx_omega,
      show b ≠ m2.next + 1 + 1 by cxx_omega, hm2v b hb]
  have hM3wf : M3.wf := by rw [← hM3]; exact Mem.wf_allocate (Mem.wf_allocate (Mem.wf_allocate hm2wf _) _) _
  have hM3T : M3.val M.next = m2.val M.next := by
    rw [← hM3]; simp only [Mem.val_allocate, Mem.allocate_next]; rw [if_neg (by cxx_omega), if_neg (by cxx_omega),
      if_neg (by cxx_omega)]
  obtain ⟨u0, u1, hR3⟩ : ∃ v0 v1, M3.read (.loc (M.next + 3) []) = some (.struct [v0, v1]) := ⟨_, _, by
    rw [← hM3, show M.next + 3 = ((m2.allocate
      CppClass.std.«pair<yabil::bigint::BigInt, yabil::bigint::BigInt>».indeterminate).allocate
        CppClass.yabil.bigint.BigInt.indeterminate).next by simp; cxx_omega]
    simp [Mem.read_loc, CppClass.yabil.bigint.BigInt.indeterminate]; exact ⟨rfl, rfl⟩⟩
  obtain ⟨v0, v1, hD3⟩ : ∃ v0 v1, M3.read (.loc (M.next + 2) []) = some (.struct [v0, v1]) := ⟨_, _, by
    rw [← hM3, Mem.read_loc, Mem.val_allocate, if_neg (by simp; cxx_omega), Mem.val_allocate, if_pos (by simp; cxx_omega)]
    simp [CppClass.yabil.bigint.BigInt.indeterminate]; exact ⟨rfl, rfl⟩⟩
  obtain ⟨a0, a1, c0, c1, hP3⟩ : ∃ a0 a1 c0 c1, M3.read (.loc (M.next + 1) []) =
      some (.struct [.struct [a0, a1], .struct [c0, c1]]) := ⟨_, _, _, _, by
    rw [← hM3, Mem.read_loc, Mem.val_allocate, if_neg (by simp; cxx_omega), Mem.val_allocate, if_neg (by simp; cxx_omega),
      Mem.val_allocate, if_pos (by cxx_omega)]
    simp [CppClass.std.«pair<yabil::bigint::BigInt, yabil::bigint::BigInt>».indeterminate,
      CppClass.yabil.bigint.BigInt.indeterminate]; exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩⟩
  have hX3 := bigIntAt_frame hX hwf hM3v
  have hY3 := bigIntAt_frame hY hwf hM3v
  have hQ3 := bigIntAt_frame hQ hwf hM3v
  have hdx3 : vectorData M3 (.loc xb ([] ++ [0])) dx := vectorData_frame' hdx hxb hM3v
  have hdy3 : vectorData M3 (.loc yb ([] ++ [0])) dy := vectorData_frame' hdy hyb hM3v
  have hdq3 : vectorData M3 (.loc qb ([] ++ [0])) dq := vectorData_frame' hdq hqb hM3v
  -- `quotient * y` into `R`.
  refine wp_consequence (fun _ M4 h => ?_) (fun _ _ h => h.elim)
    (operator_mul_correct qb [] yb [] (M.next + 3) [] qs ys sq sy M3 hM3wf hQ3 hY3 hwQ.2.2 hwY.2.2 hql hyl
      u0 u1 hR3 (by cxx_omega) (by cxx_omega) (fun d hd e => by rw [vectorData_unique hd hdq3] at e; have := hdql _ e; cxx_omega)
      (fun d hd e => by rw [vectorData_unique hd hdy3] at e; have := hdyl _ e; cxx_omega))
  obtain ⟨ps, sp, hP4, hwP4, hvP4, -, hY4, hwf4, hn4, hfr4, hfresh4, -⟩ := h
  have hvp : value ps = value qs * value ys := by
    rw [← natAbs_toInt ps sp, hvP4, Int.natAbs_mul, natAbs_toInt, natAbs_toInt]
  have hpsl : ps.length < 2 ^ 59 := by
    have := length_le_of_le_mul ps qs ys hwP4.1 (Nat.le_of_eq hvp); cxx_omega
  obtain ⟨dp, hdp⟩ := vectorAt_data hP4.1
  have hdpf := hfresh4 dp hdp
  have hdpl := vectorData_blk_lt hP4.1 hdp hwf4
  have hdx4 : vectorData M4 (.loc xb ([] ++ [0])) dx :=
    vectorData_frame hdx3 (fun b hb => by simp [Ptr.block] at hb; subst hb; exact hfr4 _ (by cxx_omega) (by cxx_omega))
  have hdy4 : vectorData M4 (.loc yb ([] ++ [0])) dy :=
    vectorData_frame hdy3 (fun b hb => by simp [Ptr.block] at hb; subst hb; exact hfr4 _ (by cxx_omega) (by cxx_omega))
  have hX4 : bigIntAt M4 xb [] xs sx := bigIntAt_congr hX3 (hfr4 xb (by cxx_omega) (by cxx_omega)) (fun d hd b hb => by
    rw [vectorData_unique hd hdx3] at hb; have := hdxl b hb; exact hfr4 b (by cxx_omega) (by cxx_omega))
  have hD4 : M4.read (.loc (M.next + 2) []) = some (.struct [v0, v1]) := by
    rw [Mem.read_of_val_eq (hfr4 _ (by cxx_omega) (by cxx_omega))]; exact hD3
  -- `x - quotient * y` into `D`.
  refine wp_consequence (fun _ M5 h => ?_) (fun _ _ h => h.elim)
    (operator_minus_correct xb [] (M.next + 3) [] (M.next + 2) [] xs ps sx sp M4 hwf4 hX4 hP4 hwX.1 hwP4.1 hwX.2.2
      hwP4.2.2 hxl hpsl v0 v1 hD4 (by cxx_omega) (by cxx_omega) (Or.inl (by cxx_omega))
      (fun d hd e => by rw [vectorData_unique hd hdx4] at e; have := hdxl _ e; cxx_omega)
      (fun d hd e => by rw [vectorData_unique hd hdp] at e; have := hdpf _ e; cxx_omega))
  obtain ⟨zs, sz, hZ5, hwZ5, hvZ5, -, hP5, hk5, hfresh5, -⟩ := h
  have hwf5 := hk5.wf
  have hn5 := hk5.next_le
  have hfr5 := hk5.val
  obtain ⟨dz, hdz⟩ := vectorAt_data hZ5.1
  have hdzf := hfresh5 dz hdz
  have hdzl := vectorData_blk_lt hZ5.1 hdz hwf5
  have hdx5 : vectorData M5 (.loc xb ([] ++ [0])) dx :=
    vectorData_frame hdx4 (fun b hb => by simp [Ptr.block] at hb; subst hb; exact hfr5 _ (by cxx_omega) (by cxx_omega))
  have hdy5 : vectorData M5 (.loc yb ([] ++ [0])) dy :=
    vectorData_frame hdy4 (fun b hb => by simp [Ptr.block] at hb; subst hb; exact hfr5 _ (by cxx_omega) (by cxx_omega))
  have hdp5 : vectorData M5 (.loc (M.next + 3) ([] ++ [0])) dp :=
    vectorData_frame hdp (fun b hb => by simp [Ptr.block] at hb; subst hb; exact hfr5 _ (by cxx_omega) (by cxx_omega))
  have hY5 : bigIntAt M5 yb [] ys sy := bigIntAt_congr hY4 (hfr5 yb (by cxx_omega) (by cxx_omega)) (fun d hd b hb => by
    rw [vectorData_unique hd hdy4] at hb; have := hdyl b hb; exact hfr5 b (by cxx_omega) (by cxx_omega))
  have hX5 : bigIntAt M5 xb [] xs sx := bigIntAt_congr hX4 (hfr5 xb (by cxx_omega) (by cxx_omega)) (fun d hd b hb => by
    rw [vectorData_unique hd hdx4] at hb; have := hdxl b hb; exact hfr5 b (by cxx_omega) (by cxx_omega))
  have hP5r : M5.read (.loc (M.next + 1) []) = some (.struct [.struct [a0, a1], .struct [c0, c1]]) := by
    rw [Mem.read_of_val_eq (hfr5 _ (by cxx_omega) (by cxx_omega)), Mem.read_of_val_eq (hfr4 _ (by cxx_omega) (by cxx_omega))]
    exact hP3
  -- `BezoutCoefficients{y, x - quotient * y}` into `P`: a copy of `y`, the difference moved.
  rw [pair_ctor_ref_eq]
  refine wp_consequence (fun _ M6 h => ?_) (fun _ _ h => h.elim)
    (pair_ctor_copy_move_bigint_correct (M.next + 1) [] yb [] (M.next + 2) ys zs sy sz M5 hwf5 a0 a1 c0 c1 hP5r hY5 hZ5
      (by cxx_omega) (by cxx_omega) (fun d hd e => by rw [vectorData_unique hd hdy5] at e; have := hdyl _ e; cxx_omega)
      (fun d hd e => by rw [vectorData_unique hd hdz] at e; have := hdzf _ e; cxx_omega))
  obtain ⟨hP0, hP1, hDe, hDs, hP0f, hP1d, hfr6, hwf6, hn6, -⟩ := h
  have hT6 : M6.val M.next = m2.val M.next := by
    rw [hfr6 _ (by cxx_omega) (by cxx_omega) (by cxx_omega), hfr5 _ (by cxx_omega) (by cxx_omega), hfr4 _ (by cxx_omega) (by cxx_omega), hM3T]
  refine ⟨_, by rw [Mem.read_of_val_eq hT6]; exact hm2T0, _, Storable.ofVal_toVal _,
    _, by rw [Mem.read_of_val_eq hT6]; exact hm2T1, _, Storable.ofVal_toVal _, ?_⟩
  -- `x = std::move(pair.first)`.
  have hdx6 : vectorData M6 (.loc xb ([] ++ [0])) dx := vectorData_frame hdx5 (fun b hb => by
    simp [Ptr.block] at hb; subst hb; exact hfr6 _ (by cxx_omega) (by cxx_omega) (by cxx_omega))
  have hX6 : bigIntAt M6 xb [] xs sx := bigIntAt_congr hX5 (hfr6 xb (by cxx_omega) (by cxx_omega) (by cxx_omega))
    (fun d hd b hb => by
      rw [vectorData_unique hd hdx5] at hb; have := hdxl b hb; exact hfr6 b (by cxx_omega) (by cxx_omega) (by cxx_omega))
  obtain ⟨dP, hdP⟩ := vectorAt_data hP0.1
  have hdPf := hP0f dP hdP
  refine wp_consequence (fun _ M7 h => ?_) (fun _ _ h => h.elim)
    (move_assign_correct xb [] (M.next + 1) [0] xs ys sx sy M6 hwf6 hX6 hP0 (by cxx_omega)
      (fun d hd e => by have := hP0f d hd xb e; cxx_omega)
      (fun d₀ hd₀ b e => by
        rw [vectorData_unique hd₀ hdx6] at e
        have := hdxl b e
        exact ⟨by cxx_omega, fun d hd e' => by have := hP0f d hd b e'; cxx_omega⟩))
  obtain ⟨-, hX7, hP0e, -, hvd7, hfr7, hwf7, hn7, -, hpO7⟩ := h
  -- `y = std::move(pair.second)`.
  have hnotX : ∀ b, dx.block ≠ some b → ∀ d₀, vectorData M6 (.loc xb ([] ++ [0])) d₀ → d₀.block ≠ some b :=
    fun b h d₀ hd₀ => by rw [vectorData_unique hd₀ hdx6]; exact h
  have hdxy : dx.block ≠ some yb := fun e => hO.store_obj _ hxm _ hym yb ⟨dx, hdx, e⟩ rfl
  have hdyx : dy.block ≠ some xb := fun e => hO.store_obj _ hym _ hxm xb ⟨dy, hdy, e⟩ rfl
  have hapxy : ∀ b, dx.block = some b → dy.block ≠ some b := fun b e e' =>
    hO.apart _ hxm _ hym (Ne.symm hyx) b ⟨dx, hdx, e⟩ ⟨dy, hdy, e'⟩
  have hdy6 : vectorData M6 (.loc yb ([] ++ [0])) dy := vectorData_frame hdy5 (fun b hb => by
    simp [Ptr.block] at hb; subst hb; exact hfr6 _ (by cxx_omega) (by cxx_omega) (by cxx_omega))
  have hY6 : bigIntAt M6 yb [] ys sy := bigIntAt_congr hY5 (hfr6 yb (by cxx_omega) (by cxx_omega) (by cxx_omega))
    (fun d hd b hb => by
      rw [vectorData_unique hd hdy5] at hb; have := hdyl b hb; exact hfr6 b (by cxx_omega) (by cxx_omega) (by cxx_omega))
  have hyb7 : M7.val yb = M6.val yb := hfr7 yb hyx (by cxx_omega) (hnotX yb hdxy)
  have hY7 : bigIntAt M7 yb [] ys sy := bigIntAt_congr hY6 hyb7 (fun d hd b hb => by
    rw [vectorData_unique hd hdy6] at hb
    have := hdyl b hb
    exact hfr7 b (fun e => hdyx (e ▸ hb)) (by cxx_omega) (hnotX b (fun e => hapxy b e hb)))
  have hdy7 : vectorData M7 (.loc yb ([] ++ [0])) dy :=
    vectorData_frame hdy6 (fun b hb => by simp [Ptr.block] at hb; subst hb; exact hyb7)
  have hdz6 : vectorData M6 (.loc (M.next + 1) ([] ++ [1] ++ [0])) dz := hP1d dz (vectorData_frame hdz (fun b hb => by
    simp [Ptr.block] at hb; subst hb; rfl))
  have h01 : PathDisjoint [0] [1] := PathDisjoint.of_ne_head [] [] (by decide)
  have hP1_7 : bigIntAt M7 (M.next + 1) [1] zs sz := ⟨vectorAt_of_read hP1.1 hdz6 (hpO7 _ (PathDisjoint.append_left h01.symm 0).symm) (fun b hb => by
      have := hdzf b hb
      exact hfr7 b (by cxx_omega) (by cxx_omega) (hnotX b (fun e => by have := hdxl b e; cxx_omega))),
    by rw [hpO7 _ (PathDisjoint.append_left h01.symm 1).symm]; exact hP1.2⟩
  have hdz7 : vectorData M7 (.loc (M.next + 1) ([1] ++ [0])) dz := by
    have h := hdz6; unfold vectorData at h ⊢; simp only [Ptr.field_loc] at h ⊢
    rw [hpO7 _ (PathDisjoint.append_left (PathDisjoint.append_left h01.symm 0) 0).symm]; exact h
  refine wp_consequence (fun _ M8 h => ?_) (fun _ _ h => h.elim)
    (move_assign_correct yb [] (M.next + 1) [1] ys zs sy sz M7 hwf7 hY7 hP1_7 (by cxx_omega)
      (fun d hd e => by rw [vectorData_unique hd hdz7] at e; have := hdzf yb e; cxx_omega)
      (fun d₀ hd₀ b e => by
        rw [vectorData_unique hd₀ hdy7] at e
        have := hdyl b e
        exact ⟨by cxx_omega, fun d hd e' => by rw [vectorData_unique hd hdz7] at e'; have := hdzf b e'; cxx_omega⟩))
  obtain ⟨-, hY8, hP1e, -, hvd8, hfr8, hwf8, hn8, -, hpO8⟩ := h
  have hnotY : ∀ b, dy.block ≠ some b → ∀ d₀, vectorData M7 (.loc yb ([] ++ [0])) d₀ → d₀.block ≠ some b :=
    fun b h d₀ hd₀ => by rw [vectorData_unique hd₀ hdy7]; exact h
  -- `~pair()` (both members were moved from), the difference's destructor, the product's, the frees.
  have hP0n8 : M8.read (.loc (M.next + 1) ([0] ++ [0])) = some (.struct [.ptr .null, .bv 64 0, .bv 64 0]) := by
    rw [hpO8 _ (PathDisjoint.append_left h01 0).symm]; exact hP0e
  refine wp_consequence (fun _ m9 h => ⟨h.1, ?_⟩) (fun _ _ h => h)
    (bigint_pair_dtor_free hwf8 (vectorAt_empty_of_read hP0n8) (vectorAt_empty_of_read hP1e)
      (fun d0 _ h0 _ b hb => by rw [vectorData_null_block hP0n8 h0] at hb; simp at hb)
      (fun M' => M'.wf ∧ M'.next = M8.next ∧ ∀ b, b ≠ M.next + 1 → M'.val b = M8.val b) _
      (fun M' a b c => ⟨a, b, fun b' hb' => c b' hb' (fun d hd e => by
        rw [vectorData_null_block hP0n8 hd] at e; simp at e) (fun d hd e => by
        rw [vectorData_null_block hP1e hd] at e; simp at e)⟩))
  obtain ⟨hwf9, hn9, hfr9⟩ := h.2
  generalize hM9 : m9.deallocate (M.next + 1) = M9 at hwf9 hn9 hfr9
  have hD9 : M9.val (M.next + 2) = M6.val (M.next + 2) := by
    rw [hfr9 _ (by cxx_omega), hfr8 _ (by cxx_omega) (by cxx_omega) (hnotY _ (fun e => by have := hdyl _ e; cxx_omega)),
      hfr7 _ (by cxx_omega) (by cxx_omega) (hnotX _ (fun e => by have := hdxl _ e; cxx_omega))]
  refine wp_consequence (fun _ m10 h => ⟨h.1, ?_⟩) (fun _ _ h => h)
    (empty_dtor_free hwf9 (by rw [Mem.read_of_val_eq hD9]; exact hDe) (by rw [Mem.read_of_val_eq hD9]; exact hDs)
      (fun M' => M'.wf ∧ M'.next = M9.next ∧ ∀ b, b ≠ M.next + 2 → M'.val b = M9.val b) _
      (fun M' a b c => ⟨a, b, c⟩))
  obtain ⟨hwf10, hn10, hfr10⟩ := h.2
  generalize hM10 : m10.deallocate (M.next + 2) = M10 at hwf10 hn10 hfr10
  -- The product survives up to `M10`.
  have hpR : ∀ b, dp.block = some b → M10.val b = M5.val b := fun b hb => by
    have := hdpf b hb
    have := hdpl b hb
    rw [hfr10 b (by cxx_omega), hfr9 b (by cxx_omega), hfr8 b (by cxx_omega) (by cxx_omega)
      (hnotY b (fun e => by have := hdyl b e; cxx_omega)), hfr7 b (by cxx_omega) (by cxx_omega)
      (hnotX b (fun e => by have := hdxl b e; cxx_omega)), hfr6 b (by cxx_omega) (by cxx_omega) (by cxx_omega)]
  have hR10 : M10.val (M.next + 3) = M5.val (M.next + 3) := by
    rw [hfr10 _ (by cxx_omega), hfr9 _ (by cxx_omega), hfr8 _ (by cxx_omega) (by cxx_omega)
      (hnotY _ (fun e => by have := hdyl _ e; cxx_omega)), hfr7 _ (by cxx_omega) (by cxx_omega)
      (hnotX _ (fun e => by have := hdxl _ e; cxx_omega)), hfr6 _ (by cxx_omega) (by cxx_omega) (by cxx_omega)]
  have hP10 : bigIntAt M10 (M.next + 3) [] ps sp := bigIntAt_congr hP5 hR10 (fun d hd b hb => by
    rw [vectorData_unique hd hdp5] at hb; exact hpR b hb)
  have hdp10 : vectorData M10 (.loc (M.next + 3) ([] ++ [0])) dp :=
    vectorData_frame hdp5 (fun b hb => by simp [Ptr.block] at hb; subst hb; exact hR10)
  refine wp_consequence (fun _ m11 h => ⟨h.1, ?_⟩) (fun _ _ h => h)
    (dtor_free_temp hwf10 hP10 (fun d hd e => by rw [vectorData_unique hd hdp10] at e; have := hdpf _ e; cxx_omega)
      (fun M' => M'.wf ∧ M'.next = M10.next ∧ ∀ b, b ≠ M.next + 3 → dp.block ≠ some b → M'.val b = M10.val b) _
      (fun M' a b c => ⟨a, b, fun b' h1 h2 => c b' h1 (fun d hd => by rw [vectorData_unique hd hdp10]; exact h2)⟩))
  obtain ⟨hwf11, hn11, hfr11⟩ := h.2
  generalize hM11 : m11.deallocate (M.next + 3) = M11 at hwf11 hn11 hfr11
  -- What survives up to `F = M11.deallocate T`.
  have h8F : ∀ b, b ≠ M.next → b ≠ M.next + 1 → b ≠ M.next + 2 → b ≠ M.next + 3 → dp.block ≠ some b →
      (M11.deallocate M.next).val b = M8.val b := fun b h0 h1 h2 h3 h4 => by
    rw [Mem.val_deallocate_ne h0, hfr11 b h3 h4, hfr10 b h2, hfr9 b h1]
  have h7F : ∀ b, b ≠ M.next → b ≠ M.next + 1 → b ≠ M.next + 2 → b ≠ M.next + 3 → dp.block ≠ some b → b ≠ yb →
      dy.block ≠ some b → (M11.deallocate M.next).val b = M7.val b := fun b h0 h1 h2 h3 h4 h5 h6 => by
    rw [h8F b h0 h1 h2 h3 h4, hfr8 b h5 h1 (hnotY b h6)]
  have h0F : ∀ b, b < M.next → b ≠ xb → b ≠ yb → dx.block ≠ some b → dy.block ≠ some b →
      (M11.deallocate M.next).val b = M.val b := fun b hb h1 h2 h3 h4 => by
    rw [h7F b (by cxx_omega) (by cxx_omega) (by cxx_omega) (by cxx_omega) (fun e => by have := hdpf b e; cxx_omega) h2 h4,
      hfr7 b h1 (by cxx_omega) (hnotX b h3), hfr6 b (by cxx_omega) (by cxx_omega) (by cxx_omega), hfr5 b (by cxx_omega) (by cxx_omega),
      hfr4 b (by cxx_omega) (by cxx_omega), hM3v b hb]
  have hT11 : (M11.val M.next).isSome = true := by
    rw [hfr11 _ (by cxx_omega) (fun e => by have := hdpf _ e; cxx_omega), hfr10 _ (by cxx_omega), hfr9 _ (by cxx_omega),
      hfr8 _ (by cxx_omega) (by cxx_omega) (hnotY _ (fun e => by have := hdyl _ e; cxx_omega)),
      hfr7 _ (by cxx_omega) (by cxx_omega) (hnotX _ (fun e => by have := hdxl _ e; cxx_omega)), hT6]
    exact Mem.val_isSome_of_read hm2T0
  -- The new `x` and `y`.
  have hdP7 := hvd7 dP hdP
  have hdz8 := hvd8 dz hdz7
  have hdzl5 := vectorData_blk_lt hZ5.1 hdz hwf5
  have hxF : (M11.deallocate M.next).val xb = M7.val xb :=
    h7F xb (by cxx_omega) (by cxx_omega) (by cxx_omega) (by cxx_omega) (fun e => by have := hdpf _ e; cxx_omega) (Ne.symm hyx) hdyx
  have hXF : bigIntAt (M11.deallocate M.next) xb [] ys sy := bigIntAt_congr hX7 hxF (fun d hd b hb => by
    rw [vectorData_unique hd hdP7] at hb
    have := hdPf b hb
    exact h7F b (by cxx_omega) (by cxx_omega) (by cxx_omega) (by cxx_omega) (fun e => by have := hdpl b e; cxx_omega) (by cxx_omega)
      (fun e => by have := hdyl b e; cxx_omega))
  have hdPF : vectorData (M11.deallocate M.next) (.loc xb ([] ++ [0])) dP :=
    vectorData_frame hdP7 (fun b hb => by simp [Ptr.block] at hb; subst hb; exact hxF)
  have hyF : (M11.deallocate M.next).val yb = M8.val yb :=
    h8F yb (by cxx_omega) (by cxx_omega) (by cxx_omega) (by cxx_omega) (fun e => by have := hdpf _ e; cxx_omega)
  have hYF : bigIntAt (M11.deallocate M.next) yb [] zs sz := bigIntAt_congr hY8 hyF (fun d hd b hb => by
    rw [vectorData_unique hd hdz8] at hb
    have := hdzf b hb
    exact h8F b (by cxx_omega) (by cxx_omega) (by cxx_omega) (by cxx_omega) (fun e => by have := hdpl b e; cxx_omega))
  have hdzF : vectorData (M11.deallocate M.next) (.loc yb ([] ++ [0])) dz :=
    vectorData_frame hdz8 (fun b hb => by simp [Ptr.block] at hb; subst hb; exact hyF)
  -- The other objects.
  have hmem : ∀ o ∈ rest, o ∈ (xb, xs, sx) :: (yb, ys, sy) :: rest := fun o ho =>
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ho)
  have hrestF : ∀ o ∈ rest, (M11.deallocate M.next).val o.1 = M.val o.1 ∧
      ∀ b, StoreIn M o.1 b → (M11.deallocate M.next).val b = M.val b := fun o ho => by
    have ho' := hmem o ho
    have hox := (hrx o ho).1
    have hoy := (hrx o ho).2
    refine ⟨h0F o.1 (Mem.blk_lt_of_read hwf (hO.live o ho').2) hox hoy
      (fun e => hO.store_obj _ hxm o ho' o.1 ⟨dx, hdx, e⟩ rfl) (fun e => hO.store_obj _ hym o ho' o.1 ⟨dy, hdy, e⟩ rfl),
      fun b hb => ?_⟩
    obtain ⟨d, hd, e⟩ := hb
    exact h0F b (vectorData_blk_lt (hO.live o ho').1 hd hwf b e) (hO.store_obj o ho' _ hxm b ⟨d, hd, e⟩)
      (hO.store_obj o ho' _ hym b ⟨d, hd, e⟩)
      (fun e' => hO.apart _ hxm o ho' (Ne.symm hox) b ⟨dx, hdx, e'⟩ ⟨d, hd, e⟩)
      (fun e' => hO.apart _ hym o ho' (Ne.symm hoy) b ⟨dy, hdy, e'⟩ ⟨d, hd, e⟩)
  have hrest := (hO.tail.tail).keep hrestF
  have hrestS : ∀ o ∈ rest, o.1 < M.next ∧ ∀ b, StoreIn (M11.deallocate M.next) o.1 b → b < M.next :=
    fun o ho => ⟨Mem.blk_lt_of_read hwf (hO.live o (hmem o ho)).2, fun b hb => by
      obtain ⟨d, hd, e⟩ := (StoreIn_congr (hrestF o ho).1 b).mp hb
      exact vectorData_blk_lt (hO.live o (hmem o ho)).1 hd hwf b e⟩
  have hlo : lo < M.next := by have := hO.blk _ hxm; cxx_omega
  have hY' := hrest.cons hYF hwZ5 (hO.blk _ hym) (fun o ho => (hrx o ho).2)
    (fun b hb => by have := hdzf b ((StoreIn_of hdzF).mp hb); cxx_omega)
    (fun b hb => by
      have := hdzf b ((StoreIn_of hdzF).mp hb)
      refine ⟨by cxx_omega, fun o ho => ⟨fun e => ?_, fun hs => ?_⟩⟩
      · have := (hrestS o ho).1; cxx_omega
      · have := (hrestS o ho).2 b hs; cxx_omega)
    (fun o ho b hs => hO.store_obj o (hmem o ho) _ hym b ((StoreIn_congr (hrestF o ho).1 b).mp hs))
  refine ⟨hT11, zs, sz, hY'.cons hXF hwY (hO.blk _ hxm)
    (List.forall_mem_cons.mpr ⟨hyx, fun o ho => (hrx o ho).1⟩)
    (fun b hb => by have := hdPf b ((StoreIn_of hdPF).mp hb); cxx_omega)
    (fun b hb => by
      have := hdPf b ((StoreIn_of hdPF).mp hb)
      refine ⟨by cxx_omega, List.forall_mem_cons.mpr ⟨⟨by cxx_omega, fun hs => ?_⟩, fun o ho => ⟨fun e => ?_, fun hs => ?_⟩⟩⟩
      · have := hdzl5 b ((StoreIn_of hdzF).mp hs); cxx_omega
      · have := (hrestS o ho).1; cxx_omega
      · have := (hrestS o ho).2 b hs; cxx_omega)
    (List.forall_mem_cons.mpr ⟨fun b hs => by have := hdzf b ((StoreIn_of hdzF).mp hs); cxx_omega,
      fun o ho b hs => hO.store_obj o (hmem o ho) _ hxm b ((StoreIn_congr (hrestF o ho).1 b).mp hs)⟩),
    by rw [hvZ5, hvP4], Mem.wf_deallocate hwf11 (by cxx_omega), by simp; cxx_omega, fun b hb => ?_⟩
  have := hO.blk _ hxm
  have := hO.blk _ hym
  exact h0F b (by cxx_omega) (by cxx_omega) (by cxx_omega) (fun e => by have := hO.store_lo _ hxm b ⟨dx, hdx, e⟩; cxx_omega)
    (fun e => by have := hO.store_lo _ hym b ⟨dy, hdy, e⟩; cxx_omega)

/-! ### The loop -/

/-- `∀ o ∈ l, o ∈ l'` for two literal lists with the same elements. -/
macro "mem_perm" : tactic =>
  `(tactic| (simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; simp))

/-- `∀ o ∈ l, o.1 ≠ x ∧ o.1 ≠ y` for a literal list, by `cxx_omega` on the blocks. -/
macro "blk_ne" : tactic =>
  `(tactic| (simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; cxx_omega))

/-- The invariant of `extended_gcd`'s loop on the values `oR, r, oS, s, oT, t` of `old_r, r, old_s, s, old_t, t` for
the arguments `A`, `B`: the Bezout identities, the gcd, and bounds: `So, Sn, To, Tn` bound `|old_s|, |s|, |old_t|, |t|`
with `Sn * |old_r| + So * |r| = |B|` and `Tn * |old_r| + To * |r| = |A|` (the extended Euclidean algorithm on the
absolute values). -/
def BezInv (A B oR r oS s oT t : Int) : Prop :=
  oR = A * oS + B * oT ∧ r = A * s + B * t ∧ Int.gcd oR r = Int.gcd A B ∧
  oR.natAbs ≤ max A.natAbs B.natAbs ∧ r.natAbs ≤ max A.natAbs B.natAbs ∧
  ∃ So Sn To Tn : Nat, oS.natAbs ≤ So ∧ s.natAbs ≤ Sn ∧ oT.natAbs ≤ To ∧ t.natAbs ≤ Tn ∧
    So ≤ B.natAbs + 1 ∧ Sn ≤ B.natAbs + 1 ∧ To ≤ A.natAbs + 1 ∧ Tn ≤ A.natAbs + 1 ∧
    Sn * oR.natAbs + So * r.natAbs = B.natAbs ∧ Tn * oR.natAbs + To * r.natAbs = A.natAbs ∧
    (Sn = 0 ∨ r.natAbs < oR.natAbs) ∧ (A.natAbs < B.natAbs → So * oR.natAbs < B.natAbs) ∧
    (0 ≤ A → 0 ≤ B → 0 ≤ oR ∧ 0 ≤ r)

theorem bezInv_init (A B : Int) : BezInv A B A B 1 0 0 1 := by
  refine ⟨by simp, by simp, rfl, by cxx_omega, by cxx_omega, 1, 0, 0, 1, by simp, by simp, by simp, by simp, by cxx_omega, by cxx_omega,
    by cxx_omega, by cxx_omega, by simp, by simp, Or.inl rfl, by simp, fun hA hB => ⟨hA, hB⟩⟩

/-- One iteration (`r ≠ 0`, `q = old_r / r` truncated): the invariant holds for the new values. -/
theorem bezInv_step (A B oR r oS s oT t : Int) (hr : r ≠ 0) (h : BezInv A B oR r oS s oT t) :
    BezInv A B r (oR - oR.tdiv r * r) s (oS - oR.tdiv r * s) t (oT - oR.tdiv r * t) := by
  obtain ⟨e1, e2, e3, hoR, hrr, So, Sn, To, Tn, h1, h2, h3, h4, b1, b2, b3, b4, i1, i2, hd, hlt, hnn⟩ := h
  have hra : 0 < r.natAbs := Int.natAbs_pos.mpr hr
  have hm : oR - oR.tdiv r * r = oR.tmod r := by rw [Int.tmod_def, Int.mul_comm]
  have hmA : (oR - oR.tdiv r * r).natAbs = oR.natAbs % r.natAbs := by rw [hm, Int.natAbs_tmod]
  have hqA : (oR.tdiv r).natAbs = oR.natAbs / r.natAbs := Int.natAbs_tdiv oR r
  have hdm := Nat.div_add_mod oR.natAbs r.natAbs
  have hml := Nat.mod_lt oR.natAbs hra
  generalize oR.tdiv r = q at *
  generalize hQ : oR.natAbs / r.natAbs = Q at *
  generalize hR : oR.natAbs % r.natAbs = R at *
  have hs' : (oS - q * s).natAbs ≤ So + Q * Sn := by
    have := Int.natAbs_sub_le oS (q * s)
    rw [Int.natAbs_mul, hqA] at this
    have := Nat.mul_le_mul_left Q h2
    cxx_omega
  have ht' : (oT - q * t).natAbs ≤ To + Q * Tn := by
    have := Int.natAbs_sub_le oT (q * t)
    rw [Int.natAbs_mul, hqA] at this
    have := Nat.mul_le_mul_left Q h4
    cxx_omega
  have hiS : (So + Q * Sn) * r.natAbs + Sn * R = B.natAbs := by
    rw [← i1, ← hdm]; grind
  have hiT : (To + Q * Tn) * r.natAbs + Tn * R = A.natAbs := by
    rw [← i2, ← hdm]; grind
  have hle : ∀ x y : Nat, 0 < y → x ≤ x * y := fun x y hy => Nat.le_mul_of_pos_right x hy
  refine ⟨e2, ?_, ?_, hrr, by rw [hmA]; cxx_omega, Sn, So + Q * Sn, Tn, To + Q * Tn, h2, hs', h4, ht', b2,
    by have := hle (So + Q * Sn) _ hra; cxx_omega, b4, by have := hle (To + Q * Tn) _ hra; cxx_omega,
    by rw [hmA]; exact hiS, by rw [hmA]; exact hiT, Or.inr (by rw [hmA]; exact hml), fun hab => ?_,
    fun hA hB => ⟨(hnn hA hB).2, by rw [hm]; exact Int.tmod_nonneg _ (hnn hA hB).1⟩⟩
  · rw [e1, e2]; grind
  · rw [Int.gcd_sub_mul_right_right, Int.gcd_comm]; exact e3
  · rcases Nat.eq_zero_or_pos Sn with h0 | h0
    · subst h0; simp; cxx_omega
    · rcases hd with hd | hd
      · cxx_omega
      · have := Nat.mul_lt_mul_of_pos_left hd h0; cxx_omega

/-- A value bounded by the arguments' plus one has at most one limb more than `L`. -/
theorem bez_len {A B : Int} {L : Nat} (hA : A.natAbs < 2 ^ (W * L)) (hB : B.natAbs < 2 ^ (W * L))
    (zs : List (BitVec W)) (sz : BitVec 8) (hw : WellFormed zs sz) (V : Nat) (hv : (toInt zs sz).natAbs ≤ V)
    (hV : V ≤ max A.natAbs B.natAbs + 1) : zs.length ≤ L + 1 := by
  have hW1 : 1 ≤ W := by simp [W, CppType.yabil.bigint.bigint_base_t.width]
  have h2 : 2 * 2 ^ (W * L) ≤ 2 ^ (W * (L + 1)) := by
    rw [Nat.mul_add, Nat.pow_add, Nat.mul_comm 2]
    exact Nat.mul_le_mul_left _ (by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ (W * 1) := Nat.pow_le_pow_right (by decide) (by cxx_omega))
  refine length_le_of_value_lt_pow zs hw.1 _ ?_
  rw [← natAbs_toInt zs sz]
  cxx_omega

/-- The value of the object in block `b` (for the loop's measure). -/
noncomputable def objAbs (b : Nat) (M : Mem) : Nat :=
  open Classical in
  if h : ∃ X : List (BitVec W) × BitVec 8, bigIntAt M b [] X.1 X.2 then value (Classical.choose h).1 else 0

theorem objAbs_eq {b : Nat} {M : Mem} {zs : List (BitVec W)} {s : BitVec 8} (h : bigIntAt M b [] zs s) :
    objAbs b M = value zs := by
  have he : ∃ X : List (BitVec W) × BitVec 8, bigIntAt M b [] X.1 X.2 := ⟨(zs, s), h⟩
  unfold objAbs
  rw [dif_pos he, vectorAt_unique_of (Classical.choose_spec he).1 h.1]

/-- `extended_gcd`'s six objects `old_r, r, old_s, s, old_t, t` in blocks `b0 … b5` with the Bezout invariant for the
arguments `A`, `B`, `P` of the value of `r`; the blocks below `lo` as in `M0`. -/
def ExtInv (lo b0 b1 b2 b3 b4 b5 : Nat) (A B : Int) (P : Int → Prop) (M0 M : Mem) : Prop :=
  ∃ X0 X1 X2 X3 X4 X5 : List (BitVec W) × BitVec 8,
    Objs M lo [(b0, X0), (b1, X1), (b2, X2), (b3, X3), (b4, X4), (b5, X5)] ∧
    BezInv A B (toInt X0.1 X0.2) (toInt X1.1 X1.2) (toInt X2.1 X2.2) (toInt X3.1 X3.2) (toInt X4.1 X4.2)
      (toInt X5.1 X5.2) ∧ P (toInt X1.1 X1.2) ∧
    M.wf ∧ M0.next ≤ M.next ∧ ∀ b, b < lo → M.val b = M0.val b

set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
/-- **The loop of `extended_gcd`** (`while (!r.is_zero()) { quotient = old_r / r; three Bezout statements }`): it ends
with `r = 0` and the invariant. -/
theorem ext_loop_correct (lo b0 b1 b2 b3 b4 b5 L : Nat) (A B : Int)
    (hL : L < 2 ^ 52) (hA : A.natAbs < 2 ^ (W * L)) (hB : B.natAbs < 2 ^ (W * L)) (M0 : Mem)
    (hbs : b0 < b1 ∧ b1 < b2 ∧ b2 < b3 ∧ b3 < b4 ∧ b4 < b5)
    (hinv : ExtInv lo b0 b1 b2 b3 b4 b5 A B (fun _ => True) M0 M0) (Q : PUnit → Mem → Prop) (E : Exn → Mem → Prop)
    (hq : ∀ M, ExtInv lo b0 b1 b2 b3 b4 b5 A B (· = 0) M0 M → Q PUnit.unit M) :
    wp (forIn forever PUnit.unit fun _ _ => do
      let t2 ← Cpp.yabil.bigint.BigInt.is_zero (Ptr.loc b1 [])
      if (!t2) = false then pure (ForInStep.done PUnit.unit)
        else do
          let quotient ← alloc CppClass.yabil.bigint.BigInt.indeterminate
          onThrow (Cpp.yabil.bigint.BigInt.«operator/» (Ptr.loc b0 []) (Ptr.loc b1 []) quotient) (free quotient)
          tryFinally
              (do
                bezoutStep (Ptr.loc b0 []) (Ptr.loc b1 []) quotient
                bezoutStep (Ptr.loc b2 []) (Ptr.loc b3 []) quotient
                bezoutStep (Ptr.loc b4 []) (Ptr.loc b5 []) quotient
                pure ())
              (do
                Cpp.yabil.bigint.BigInt.dtor quotient
                free quotient)
          pure (ForInStep.yield PUnit.unit)) Q E M0 := by
  apply wp_forever _ _ (fun _ M => ExtInv lo b0 b1 b2 b3 b4 b5 A B (fun _ => True) M0 M) (fun _ M => objAbs b1 M)
  · exact hinv
  rintro _ M ⟨⟨x0, s0⟩, ⟨x1, s1⟩, ⟨x2, s2⟩, ⟨x3, s3⟩, ⟨x4, s4⟩, ⟨x5, s5⟩, hO, hI, -, hwf, hn, hfr⟩
  cxx_vcgen
  have hm1 : (b1, x1, s1) ∈ [(b0, x0, s0), (b1, x1, s1), (b2, x2, s2), (b3, x3, s3), (b4, x4, s4), (b5, x5, s5)] := by
    simp
  refine is_zero_iff_correct b1 [] x1 s1 M (hO.live _ hm1) (hO.wf _ hm1) _ _ ⟨fun hz => ?_, fun hz => ?_⟩
  · -- `r` is zero: the loop ends.
    exact hq M ⟨(x0, s0), (x1, s1), (x2, s2), (x3, s3), (x4, s4), (x5, s5), hO, hI, by simpa using hz, hwf, hn, hfr⟩
  have hr0 : toInt x1 s1 ≠ 0 := by simpa using hz
  dsimp only at hI
  have hI0 := hI
  obtain ⟨-, -, -, hbR, hbr, So, Sn, To, Tn, h1, h2, h3, h4, c1, c2, c3, c4, -, -, -, -, -⟩ := hI0
  have hmem : ∀ o ∈ [(b0, x0, s0), (b1, x1, s1), (b2, x2, s2), (b3, x3, s3), (b4, x4, s4), (b5, x5, s5)],
      bigIntAt M o.1 [] o.2.1 o.2.2 ∧ WellFormed o.2.1 o.2.2 := fun o ho => ⟨hO.live o ho, hO.wf o ho⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hmem
  obtain ⟨⟨hX0, hw0⟩, ⟨hX1, hw1⟩, ⟨hX2, hw2⟩, ⟨hX3, hw3⟩, ⟨hX4, hw4⟩, ⟨hX5, hw5⟩⟩ := hmem
  have hl0 := bez_len hA hB x0 s0 hw0 _ (Nat.le_refl _) (by cxx_omega)
  have hl1 := bez_len hA hB x1 s1 hw1 _ (Nat.le_refl _) (by cxx_omega)
  have hl2 := bez_len hA hB x2 s2 hw2 So h1 (by cxx_omega)
  have hl3 := bez_len hA hB x3 s3 hw3 Sn h2 (by cxx_omega)
  have hl4 := bez_len hA hB x4 s4 hw4 To h3 (by cxx_omega)
  have hl5 := bez_len hA hB x5 s5 hw5 Tn h4 (by cxx_omega)
  have hx1 : x1 ≠ [] := fun e => hr0 (by subst e; simp [toInt, value])
  have hbel := hO.below hwf
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hbel
  have hb5 := hbel.2.2.2.2.2.1
  have hlo0 : lo ≤ b0 := hO.blk (b0, x0, s0) (by simp)
  -- `quotient = old_r / r` at `M.next`.
  have hMA : ∀ b, b < M.next → (M.allocate CppClass.yabil.bigint.BigInt.indeterminate).val b = M.val b :=
    fun b hb => by simp [Mem.val_allocate, show b ≠ M.next by cxx_omega]
  have hwfA := Mem.wf_allocate hwf CppClass.yabil.bigint.BigInt.indeterminate
  obtain ⟨v0, v1, hretA⟩ : ∃ v0 v1, (M.allocate CppClass.yabil.bigint.BigInt.indeterminate).read
      (.loc M.next []) = some (.struct [v0, v1]) := ⟨_, _, by
    simp [Mem.read_loc, CppClass.yabil.bigint.BigInt.indeterminate]; exact ⟨rfl, rfl⟩⟩
  refine wp_consequence (fun _ M1 h => ?_) (fun _ _ h => h.elim)
    (div_correct b0 [] b1 [] M.next [] x0 x1 s0 s1 _ hwfA (bigIntAt_frame hX0 hwf hMA) (bigIntAt_frame hX1 hwf hMA)
      hw0 hw1 (by cxx_omega) (by cxx_omega) hx1 v0 v1 hretA)
  obtain ⟨qs, sq, hQ1, hwQ, hvQ, hwf1, hn1, hfr1, hfresh1, -⟩ := h
  have hM1 : ∀ b, b < M.next → M1.val b = M.val b := fun b hb => by
    rw [hfr1 b (by simp; cxx_omega) (by cxx_omega), hMA b hb]
  have hn1' : M.next + 1 ≤ M1.next := by simp at hn1; cxx_omega
  have hO1 := hO.cons_fresh hwf hM1 hQ1 hwQ (by cxx_omega) (Nat.le_refl _) (fun b ⟨d, hd, e⟩ => by
    have := hfresh1 d hd b e; simp at this; cxx_omega)
  have hlq := bez_len hA hB qs sq hwQ _ (Nat.le_refl _) (by
    rw [hvQ, Int.natAbs_tdiv]; exact Nat.le_trans (Nat.div_le_self _ _) (by cxx_omega))
  -- `std::tie(old_r, r) = {r, old_r - quotient * r}`.
  refine wp_consequence (fun _ M2 h => ?_) (fun _ _ h => h)
    (bezout_step_correct lo b0 b1 M.next x0 x1 qs s0 s1 sq
      [(b2, x2, s2), (b3, x3, s3), (b4, x4, s4), (b5, x5, s5), (M.next, qs, sq)] M1 hwf1
      (hO1.mono (by mem_perm)) (by simp) (by cxx_omega) (by blk_ne)
      (by cxx_omega) (by cxx_omega) (by cxx_omega) (by cxx_omega) _)
  obtain ⟨z1, t1, hO2, hv1, hwf2, hn2, hfr2⟩ := h
  -- `std::tie(old_s, s) = {s, old_s - quotient * s}`.
  refine wp_consequence (fun _ M3 h => ?_) (fun _ _ h => h)
    (bezout_step_correct lo b2 b3 M.next x2 x3 qs s2 s3 sq
      [(b0, x1, s1), (b1, z1, t1), (b4, x4, s4), (b5, x5, s5), (M.next, qs, sq)] M2 hwf2
      (hO2.mono (by mem_perm)) (by simp) (by cxx_omega) (by blk_ne)
      (by cxx_omega) (by cxx_omega) (by cxx_omega) (by cxx_omega) _)
  obtain ⟨z2, t2, hO3, hv2, hwf3, hn3, hfr3⟩ := h
  -- `std::tie(old_t, t) = {t, old_t - quotient * t}`.
  refine wp_consequence (fun _ M4 h => ?_) (fun _ _ h => h)
    (bezout_step_correct lo b4 b5 M.next x4 x5 qs s4 s5 sq
      [(b2, x3, s3), (b3, z2, t2), (b0, x1, s1), (b1, z1, t1), (M.next, qs, sq)] M3 hwf3
      (hO3.mono (by mem_perm)) (by simp) (by cxx_omega) (by blk_ne)
      (by cxx_omega) (by cxx_omega) (by cxx_omega) (by cxx_omega) _)
  obtain ⟨z3, t3, hO4, hv3, hwf4, hn4, hfr4⟩ := h
  -- `~BigInt()` of `quotient` and its free.
  have hqm : (M.next, qs, sq) ∈ (b4, x5, s5) :: (b5, z3, t3) ::
      [(b2, x3, s3), (b3, z2, t2), (b0, x1, s1), (b1, z1, t1), (M.next, qs, sq)] := by simp
  refine wp_consequence (fun _ m5 h => ⟨h.1, ?_⟩) (fun _ _ h => h)
    (dtor_free_temp hwf4 (hO4.live _ hqm) (fun d hd e => hO4.store_obj _ hqm _ hqm _ ⟨d, hd, e⟩ rfl)
      (fun M' => M'.wf ∧ M'.next = M4.next ∧ ∀ b, b ≠ M.next →
        (∀ d, vectorData M4 (.loc M.next ([] ++ [0])) d → d.block ≠ some b) → M'.val b = M4.val b) E
      (fun M' a b c => ⟨a, b, c⟩))
  obtain ⟨hwf5, hn5, hfr5⟩ := h.2
  generalize hM5 : m5.deallocate M.next = M5 at hwf5 hn5 hfr5 ⊢
  have hsix : ∀ o ∈ [(b0, x1, s1), (b1, z1, t1), (b2, x3, s3), (b3, z2, t2), (b4, x5, s5), (b5, z3, t3)],
      o ∈ (b4, x5, s5) :: (b5, z3, t3) ::
        [(b2, x3, s3), (b3, z2, t2), (b0, x1, s1), (b1, z1, t1), (M.next, qs, sq)] := by mem_perm
  have hsixb : ∀ o ∈ [(b0, x1, s1), (b1, z1, t1), (b2, x3, s3), (b3, z2, t2), (b4, x5, s5), (b5, z3, t3)],
      o.1 < M.next := by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; cxx_omega
  have hO5 := (hO4.mono hsix).keep (M' := M5) (fun o ho => ⟨hfr5 o.1 (by have := hsixb o ho; cxx_omega)
      (fun d hd e => hO4.store_obj _ hqm o (hsix o ho) o.1 ⟨d, hd, e⟩ rfl),
    fun b hb => hfr5 b (hO4.store_obj o (hsix o ho) _ hqm b hb)
      (fun d hd e => hO4.apart _ hqm o (hsix o ho) (by have := hsixb o ho; simp; cxx_omega) b ⟨d, hd, e⟩ hb)⟩)
  have hmod : (toInt z1 t1).natAbs = (toInt x0 s0).natAbs % (toInt x1 s1).natAbs := by
    rw [hv1, hvQ, Int.mul_comm, ← Int.tmod_def, Int.natAbs_tmod]
  refine ⟨⟨(x1, s1), (z1, t1), (x3, s3), (z2, t2), (x5, s5), (z3, t3), hO5, ?_, trivial, hwf5, by cxx_omega,
    fun b hb => ?_⟩, ?_⟩
  · rw [hv1, hv2, hv3, hvQ]
    exact bezInv_step _ _ _ _ _ _ _ _ hr0 hI
  · rw [hfr5 b (by cxx_omega) (fun d hd e => by have := hO4.store_lo _ hqm b ⟨d, hd, e⟩; cxx_omega), hfr4 b hb, hfr3 b hb,
      hfr2 b hb, hM1 b (by cxx_omega), hfr b hb]
  · rw [objAbs_eq (hO5.live (b1, z1, t1) (by simp)), objAbs_eq hX1, ← natAbs_toInt z1 t1, hmod,
      natAbs_toInt, natAbs_toInt]
    exact Nat.mod_lt _ (Nat.pos_of_ne_zero fun e => hx1 ((eq_nil_iff_val_eq_zero x1 hw1.1).mpr e))

/-! ### One statement `x = -x;` -/

set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
/-- **One statement `x = -x;`** on the object `x` (`xb`, the first of the objects): `-x` into a temporary at `M.next`,
the move assignment, the temporary's destructor and free. Afterwards `x` holds `-x` in fresh storage; the other
objects and the blocks below `lo` stay. -/
theorem neg_step_correct (lo xb : Nat) (xs : List (BitVec W)) (sx : BitVec 8) (rest : List Obj) (M : Mem)
    (hwf : M.wf) (hO : Objs M lo ((xb, xs, sx) :: rest)) (hrx : ∀ o ∈ rest, o.1 ≠ xb) (K : Mem → Prop)
    (E : Exn → Mem → Prop)
    (hK : ∀ m3 (zs : List (BitVec W)) (sz : BitVec 8), Objs (m3.deallocate M.next) lo ((xb, zs, sz) :: rest) →
      toInt zs sz = -(toInt xs sx) → (m3.deallocate M.next).wf → M.next ≤ (m3.deallocate M.next).next →
      (∀ b, b < lo → (m3.deallocate M.next).val b = M.val b) → K m3) :
    wp (Cpp.yabil.bigint.BigInt.«operator-() const» (.loc xb []) (.loc M.next []))
      (fun _ m1 => wp (Cpp.yabil.bigint.BigInt.«operator=(BigInt &&)» (.loc xb []) (.loc M.next []))
        (fun _ m2 => wp (Cpp.yabil.bigint.BigInt.dtor (.loc M.next []))
          (fun _ m3 => (m3.val M.next).isSome = true ∧ K m3) E m2) E m1)
      E (M.allocate CppClass.yabil.bigint.BigInt.indeterminate) := by
  have hxm : (xb, xs, sx) ∈ (xb, xs, sx) :: rest := List.mem_cons_self
  have hx := hO.live _ hxm
  have hwx := hO.wf _ hxm
  have hnb : xb < M.next := Mem.blk_lt_of_read hwf hx.2
  have hlo : lo ≤ xb := hO.blk _ hxm
  obtain ⟨dx, hdx⟩ := vectorAt_data hx.1
  have hdxl := vectorData_blk_lt hx.1 hdx hwf
  have hA : ∀ b, b < M.next → (M.allocate CppClass.yabil.bigint.BigInt.indeterminate).val b = M.val b :=
    fun b hb => by simp [Mem.val_allocate, show b ≠ M.next by cxx_omega]
  have hwf0 := Mem.wf_allocate hwf CppClass.yabil.bigint.BigInt.indeterminate
  have hx0 := bigIntAt_frame hx hwf hA
  have hdx0 : vectorData (M.allocate CppClass.yabil.bigint.BigInt.indeterminate) (.loc xb ([] ++ [0])) dx :=
    vectorData_frame hdx (fun b hb => by simp [Ptr.block] at hb; subst hb; exact hA _ hnb)
  obtain ⟨v0, v1, hret⟩ : ∃ v0 v1, (M.allocate CppClass.yabil.bigint.BigInt.indeterminate).read (.loc M.next []) =
      some (.struct [v0, v1]) :=
    ⟨_, _, by simp [Mem.read_loc, CppClass.yabil.bigint.BigInt.indeterminate]; exact ⟨rfl, rfl⟩⟩
  -- `-x` into the temporary.
  refine wp_consequence (fun _ m1 h => ?_) (fun _ _ h => h.elim)
    (AbsNegProofs.neg_correct xb [] xs sx _ hwf0 hx0 hwx M.next [] v0 v1 hret (by cxx_omega) (fun d hd e => by
      rw [vectorData_unique hd hdx0] at e; have := hdxl _ e; cxx_omega))
  obtain ⟨zs, sz, hz, hwz, hval, hwf1, hn1, hfr1, hfresh1, -⟩ := h
  simp only [Mem.allocate_next] at hn1 hfr1 hfresh1
  have hx1 : bigIntAt m1 xb [] xs sx := bigIntAt_congr hx0 (hfr1 xb (by cxx_omega) (by cxx_omega))
    (fun d hd b hb => by
      rw [vectorData_unique hd hdx0] at hb; have := hdxl _ hb; rw [hfr1 b (by cxx_omega) (by cxx_omega), hA b this])
  have hdx1 : vectorData m1 (.loc xb ([] ++ [0])) dx :=
    vectorData_frame hdx0 (fun b hb => by simp [Ptr.block] at hb; subst hb; exact hfr1 _ (by cxx_omega) (by cxx_omega))
  obtain ⟨dz, hdz⟩ := vectorAt_data hz.1
  have hdzf := hfresh1 dz hdz
  -- `x = std::move(temporary)`.
  refine wp_consequence (fun _ m2 h => ?_) (fun _ _ h => h.elim)
    (CtorProofs.move_assign_correct xb [] M.next [] xs zs sx sz m1 hwf1 hx1 hz (by cxx_omega)
      (fun d hd e => by rw [vectorData_unique hd hdz] at e; have := hdzf _ e; cxx_omega)
      (fun d₀ hd₀ b e => by
        rw [vectorData_unique hd₀ hdx1] at e
        have := hdxl _ e
        exact ⟨by cxx_omega, fun d hd e' => by rw [vectorData_unique hd hdz] at e'; have := hdzf _ e'; cxx_omega⟩))
  obtain ⟨-, hz2, he2, ⟨⟨-, hs2⟩, -⟩, hvd2, hfr2, hwf2, hn2, -, -⟩ := h
  -- `~BigInt()` of the moved-from temporary and its free.
  refine wp_consequence (fun _ m3 h => ⟨h.1, ?_⟩) (fun _ _ h => h) (empty_dtor_free hwf2 he2 hs2
    (fun M' => M'.wf ∧ M'.next = m2.next ∧ ∀ b, b ≠ M.next → M'.val b = m2.val b) _ (fun M' a b c => ⟨a, b, c⟩))
  obtain ⟨hwfM, hnM, hfrM⟩ := h.2
  simp only [Mem.deallocate_next] at hnM
  have hdz2 := hvd2 dz hdz
  have hdzM : vectorData (m3.deallocate M.next) (.loc xb ([] ++ [0])) dz :=
    vectorData_frame hdz2 (fun b hb => by simp [Ptr.block] at hb; subst hb; exact hfrM _ (by cxx_omega))
  have hzM : bigIntAt (m3.deallocate M.next) xb [] zs sz := bigIntAt_congr hz2 (hfrM xb (by cxx_omega))
    (fun d hd b hb => by rw [vectorData_unique hd hdz2] at hb; have := hdzf _ hb; exact hfrM b (by cxx_omega))
  have hfr0 : ∀ b, b < M.next → b ≠ xb → ¬ StoreIn M xb b → (m3.deallocate M.next).val b = M.val b :=
    fun b hb hbn hbs => by
      rw [hfrM b (by cxx_omega), hfr2 b hbn (by cxx_omega) (fun d₀ hd₀ e => by
          rw [vectorData_unique hd₀ hdx1] at e
          exact hbs ⟨dx, hdx, e⟩),
        hfr1 b (by cxx_omega) (by cxx_omega), hA b hb]
  refine hK m3 zs sz (hO.renew hwf hrx hfr0 hzM hwz (fun b ⟨d, hd, e⟩ => by
      rw [vectorData_unique hd hdzM] at e; have := hdzf _ e; cxx_omega)) hval hwfM
    (by simp only [Mem.deallocate_next]; cxx_omega) (fun b hb => ?_)
  exact hfr0 b (by cxx_omega) (by cxx_omega) (fun hs => by have := hO.store_lo _ hxm b hs; cxx_omega)

/-! ### Constructing and destroying `extended_gcd`'s objects -/

/-- What `~BigInt()` of one of the objects and the free of its block leave: the other objects `os` with their blocks
and storages below `hi`, and the blocks below `lo` or from `hi` on as in `M`. -/
def DtorPost (M : Mem) (lo hi : Nat) (os : List Obj) (M' : Mem) : Prop :=
  M'.wf ∧ M'.next = M.next ∧ Objs M' lo os ∧ (∀ o ∈ os, o.1 < hi ∧ ∀ b, StoreIn M' o.1 b → b < hi) ∧
    ∀ b, (b < lo ∨ hi ≤ b) → M'.val b = M.val b

/-- `~BigInt()` of the first of the objects and the free of its block: the others stay. -/
theorem dtor_objs {M : Mem} {lo hi t : Nat} {zs : List (BitVec W)} {sz : BitVec 8} {os : List Obj} (hwf : M.wf)
    (h : Objs M lo ((t, zs, sz) :: os)) (hne : ∀ o ∈ os, o.1 ≠ t)
    (hhi : ∀ o ∈ (t, zs, sz) :: os, o.1 < hi ∧ ∀ b, StoreIn M o.1 b → b < hi) (E : Exn → Mem → Prop) :
    wp (Cpp.yabil.bigint.BigInt.dtor (.loc t []))
      (fun _ m' => (m'.val t).isSome = true ∧ DtorPost M lo hi os (m'.deallocate t)) E M := by
  have ht : (t, zs, sz) ∈ (t, zs, sz) :: os := List.mem_cons_self
  refine dtor_free_temp hwf (h.live _ ht) (fun d hd e => h.store_obj _ ht _ ht t ⟨d, hd, e⟩ rfl) _ E
    (fun M' hwf' hn' hfr' => ?_)
  have hfr : ∀ b, b ≠ t → ¬ StoreIn M t b → M'.val b = M.val b := fun b h1 h2 =>
    hfr' b h1 (fun d hd e => h2 ⟨d, hd, e⟩)
  have hval : ∀ o ∈ os, M'.val o.1 = M.val o.1 := fun o ho => hfr _ (hne o ho)
    (fun hs => h.store_obj _ ht o (List.mem_cons_of_mem _ ho) o.1 hs rfl)
  have htl := h.blk _ ht
  have hth := hhi _ ht
  refine ⟨hwf', hn', h.tail.keep (fun o ho => ⟨hval o ho,
    fun b hb => hfr b (h.store_obj o (List.mem_cons_of_mem _ ho) _ ht b hb)
      (fun hs => h.apart _ ht o (List.mem_cons_of_mem _ ho) (Ne.symm (hne o ho)) b hs hb)⟩),
    fun o ho => ⟨(hhi o (List.mem_cons_of_mem _ ho)).1,
      fun b hb => (hhi o (List.mem_cons_of_mem _ ho)).2 b ((StoreIn_congr (hval o ho) b).1 hb)⟩,
    fun b hb => hfr b (by dsimp only at htl hth; cxx_omega) (fun hs => ?_)⟩
  have := h.store_lo _ ht b hs
  have := hth.2 b hs
  cxx_omega

open Cpp.std.«pair<yabil::bigint::BigInt, yabil::bigint::BigInt>» in
/-- `pair<BigInt, BigInt>(BigInt &, BigInt &)` into the live pair at (`tb`, `tp`): copies of both, in fresh storages
apart from each other; below `m.next` only `tb` changes, and in `tb` only the pair. -/
theorem pair_ctor_copies_correct (tb : Nat) (tp : List Nat) (ub : Nat) (up : List Nat) (wb : Nat) (wq : List Nat)
    (xs ys : List (BitVec W)) (sx sy : BitVec 8) (m : Mem) (hwf : m.wf) (a0 a1 c0 c1 : Val)
    (hret : m.read (.loc tb tp) = some (.struct [.struct [a0, a1], .struct [c0, c1]]))
    (hx : bigIntAt m ub up xs sx) (hy : bigIntAt m wb wq ys sy) (hut : ub ≠ tb) (hwt : wb ≠ tb)
    (hdx : ∀ d, vectorData m (.loc ub (up ++ [0])) d → d.block ≠ some tb)
    (hdy : ∀ d, vectorData m (.loc wb (wq ++ [0])) d → d.block ≠ some tb) :
    wpOk ((cxx_fn% std.«pair<yabil::bigint::BigInt, yabil::bigint::BigInt>».ctor
        "(yabil::bigint::BigInt &, yabil::bigint::BigInt &)")
      (.loc tb tp) (.loc ub up) (.loc wb wq))
      (fun _ m' => bigIntAt m' tb (tp ++ [0]) xs sx ∧ bigIntAt m' tb (tp ++ [1]) ys sy ∧
        (∀ d, vectorData m' (.loc tb (tp ++ [0] ++ [0])) d → ∀ b, d.block = some b → m.next ≤ b) ∧
        (∀ d, vectorData m' (.loc tb (tp ++ [1] ++ [0])) d → ∀ b, d.block = some b → m.next ≤ b) ∧
        StorageApart m' (.loc tb (tp ++ [0] ++ [0])) (.loc tb (tp ++ [1] ++ [0])) ∧
        (∀ b, b < m.next → b ≠ tb → m'.val b = m.val b) ∧ m'.wf ∧ m.next ≤ m'.next ∧
        (∀ q, PathDisjoint tp q → m'.read (.loc tb q) = m.read (.loc tb q))) m := by
  cxx_unfold
  rw [wpOk]
  simp only [wp_bind, Ptr.field_loc, wp_pure]
  have hdis : PathDisjoint (tp ++ [0]) (tp ++ [1]) := PathDisjoint.append_singleton (by decide)
  have hr0 : m.read (.loc tb (tp ++ [0])) = some (.struct [a0, a1]) := by
    have := Mem.read_field _ _ _ 0 hret; simpa [Ptr.field_loc] using this
  have hr1 : m.read (.loc tb (tp ++ [1])) = some (.struct [c0, c1]) := by
    have := Mem.read_field _ _ _ 1 hret; simpa [Ptr.field_loc] using this
  have hwb : wb < m.next := Mem.blk_lt_of_read hwf hy.2
  obtain ⟨dy, hdyv⟩ := vectorAt_data hy.1
  have hdyl := vectorData_blk_lt hy.1 hdyv hwf
  refine wp_consequence (fun _ m1 h => ?_) (fun _ _ h => h)
    (ctor_copy_paths tb (tp ++ [0]) ub up xs sx m hwf hx a0 a1 hr0 (Ne.symm hut) hdx)
  obtain ⟨hx1, hwf1, hn1, hf1, hfr1, hp1⟩ := h
  have hwb1 : m1.val wb = m.val wb := hf1 wb hwb hwt
  have hy1 : bigIntAt m1 wb wq ys sy := bigIntAt_congr hy hwb1 (fun d hd b hb => by
    rw [vectorData_unique hd hdyv] at hb; exact hf1 b (hdyl b hb) (fun e => hdy dy hdyv (e ▸ hb)))
  have hdyv1 : vectorData m1 (.loc wb (wq ++ [0])) dy :=
    vectorData_frame hdyv (fun b hb => by simp [Ptr.block] at hb; subst hb; exact hwb1)
  refine wp_consequence (fun _ m2 h => ?_) (fun _ _ h => h)
    (ctor_copy_paths tb (tp ++ [1]) wb wq ys sy m1 hwf1 hy1 c0 c1 (by rw [hp1 _ hdis]; exact hr1) (Ne.symm hwt)
      (fun d hd => by rw [vectorData_unique hd hdyv1]; exact hdy dy hdyv))
  obtain ⟨hy2, hwf2, hn2, hf2, hfr2, hp2⟩ := h
  obtain ⟨dx, hdxv⟩ := vectorAt_data hx1.1
  have hdxb : ∀ b, dx.block = some b → m.next ≤ b ∧ b < m1.next := fun b hb =>
    ⟨hfr1 dx hdxv b hb, vectorData_blk_lt hx1.1 hdxv hwf1 b hb⟩
  have hdxv2 : vectorData m2 (.loc tb (tp ++ [0] ++ [0])) dx := by
    have h := hdxv; unfold vectorData at h ⊢; simp only [Ptr.field_loc] at h ⊢
    rw [hp2 _ (PathDisjoint.append_left (PathDisjoint.append_left hdis 0) 0).symm]; exact h
  have htb : tb < m.next := Mem.blk_lt_of_read hwf hret
  refine ⟨⟨vectorAt_of_read hx1.1 hdxv (hp2 _ (PathDisjoint.append_left hdis 0).symm)
      (fun b hb => by have := hdxb b hb; exact hf2 b (by cxx_omega) (by cxx_omega)),
      by rw [hp2 _ (PathDisjoint.append_left hdis 1).symm]; exact hx1.2⟩, hy2,
    fun d hd b hb => by rw [vectorData_unique hd hdxv2] at hb; exact (hdxb b hb).1,
    fun d hd b hb => by have := hfr2 d hd b hb; cxx_omega,
    fun d0 d1 h0 h1 b hb e => by
      rw [vectorData_unique h0 hdxv2] at hb; have := (hdxb b hb).2; have := hfr2 d1 h1 b e; cxx_omega,
    fun b hb hne => by rw [hf2 b (by cxx_omega) hne, hf1 b hb hne], hwf2, by cxx_omega,
    fun q hq => by rw [hp2 _ (PathDisjoint.append_left hq 1), hp1 _ (PathDisjoint.append_left hq 0)]⟩

theorem alloc_pair_read (M : Mem) : ∃ v0 v1 c0 c1,
    (M.allocate CppClass.std.«pair<yabil::bigint::BigInt, yabil::bigint::BigInt>».indeterminate).read
      (.loc M.next []) = some (.struct [.struct [v0, v1], .struct [c0, c1]]) :=
  ⟨_, _, _, _, by
    simp [Mem.read_loc, CppClass.std.«pair<yabil::bigint::BigInt, yabil::bigint::BigInt>».indeterminate,
      CppClass.yabil.bigint.BigInt.indeterminate]; exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩⟩

/-- The storages of the vectors at `p` are at or above `lo`. -/
def FreshStore (lo : Nat) (M : Mem) (p : Ptr) : Prop := ∀ d, vectorData M p d → ∀ b, d.block = some b → lo ≤ b

/-- A `pair<BigInt, pair<BigInt, BigInt>>` at (`tb`, `tp`) holding `xs`, `ys`, `zs` in storages at or above `lo` and
apart from each other. -/
def TripleAt (lo : Nat) (M : Mem) (tb : Nat) (tp : List Nat) (xs : List (BitVec W)) (sx : BitVec 8)
    (ys : List (BitVec W)) (sy : BitVec 8) (zs : List (BitVec W)) (sz : BitVec 8) : Prop :=
  bigIntAt M tb (tp ++ [0]) xs sx ∧ bigIntAt M tb (tp ++ [1] ++ [0]) ys sy ∧ bigIntAt M tb (tp ++ [1] ++ [1]) zs sz ∧
    FreshStore lo M (.loc tb (tp ++ [0] ++ [0])) ∧ FreshStore lo M (.loc tb (tp ++ [1] ++ [0] ++ [0])) ∧
    FreshStore lo M (.loc tb (tp ++ [1] ++ [1] ++ [0])) ∧
    StorageApart M (.loc tb (tp ++ [0] ++ [0])) (.loc tb (tp ++ [1] ++ [0] ++ [0])) ∧
    StorageApart M (.loc tb (tp ++ [0] ++ [0])) (.loc tb (tp ++ [1] ++ [1] ++ [0])) ∧
    StorageApart M (.loc tb (tp ++ [1] ++ [0] ++ [0])) (.loc tb (tp ++ [1] ++ [1] ++ [0]))

theorem TripleAt.keep {lo : Nat} {M M' : Mem} {tb : Nat} {tp : List Nat} {xs ys zs : List (BitVec W)}
    {sx sy sz : BitVec 8} (hwf : M.wf) (h : TripleAt lo M tb tp xs sx ys sy zs sz) (hk : M'.val tb = M.val tb)
    (hs : ∀ b, lo ≤ b → b < M.next → M'.val b = M.val b) : TripleAt lo M' tb tp xs sx ys sy zs sz := by
  obtain ⟨h0, h1, h2, f0, f1, f2, a01, a02, a12⟩ := h
  have hv := vectorData_iff hk
  exact ⟨bigIntAt_congr h0 hk (fun d hd b hb => hs b (f0 d hd b hb) (vectorData_blk_lt h0.1 hd hwf b hb)),
    bigIntAt_congr h1 hk (fun d hd b hb => hs b (f1 d hd b hb) (vectorData_blk_lt h1.1 hd hwf b hb)),
    bigIntAt_congr h2 hk (fun d hd b hb => hs b (f2 d hd b hb) (vectorData_blk_lt h2.1 hd hwf b hb)),
    fun d hd => f0 d ((hv _ d).1 hd), fun d hd => f1 d ((hv _ d).1 hd), fun d hd => f2 d ((hv _ d).1 hd),
    a01.frame hk, a02.frame hk, a12.frame hk⟩

theorem TripleAt.lo_le {lo lo' : Nat} {M : Mem} {tb : Nat} {tp : List Nat} {xs ys zs : List (BitVec W)}
    {sx sy sz : BitVec 8} (h : TripleAt lo M tb tp xs sx ys sy zs sz) (hl : lo' ≤ lo) :
    TripleAt lo' M tb tp xs sx ys sy zs sz := by
  obtain ⟨h0, h1, h2, f0, f1, f2, a01, a02, a12⟩ := h
  exact ⟨h0, h1, h2, fun d hd b hb => Nat.le_trans hl (f0 d hd b hb), fun d hd b hb => Nat.le_trans hl (f1 d hd b hb),
    fun d hd b hb => Nat.le_trans hl (f2 d hd b hb), a01, a02, a12⟩

open Cpp.std.«pair<yabil::bigint::BigInt, yabil::bigint::BigInt>» in
theorem pair_ctor_eq (t a : Ptr) :
    ctor t a = (cxx_fn% std.«pair<yabil::bigint::BigInt, yabil::bigint::BigInt>».ctor
      "(yabil::bigint::BigInt &, yabil::bigint::BigInt &)") t (a.field 0) (a.field 1) := rfl

theorem triple_ctor_eq (t a b : Ptr) :
    cxx_fn% std.«pair<yabil::bigint::BigInt, std::pair<yabil::bigint::BigInt, yabil::bigint::BigInt>>».ctor
      "const yabil::bigint::BigInt &, const" t a b = (do
        Cpp.yabil.bigint.BigInt.«ctor(const BigInt &)» (t.field 0) a
        Cpp.std.«pair<yabil::bigint::BigInt, yabil::bigint::BigInt>».ctor (t.field 1) b
        pure ()) := rfl

/-- `pair<BigInt, pair<BigInt, BigInt>>(const BigInt &, const pair<BigInt, BigInt> &)` into the live object at
(`tb`, `tp`): copies of the `BigInt` in `ub` and of the pair in `pb`; below `m.next` only `tb` changes, and in `tb`
only the triple (the paths disjoint from `tp` read the same). -/
theorem triple_ctor_correct (tb : Nat) (tp : List Nat) (ub pb : Nat) (xs ys zs : List (BitVec W))
    (sx sy sz : BitVec 8) (m : Mem) (hwf : m.wf) (a0 a1 c0 c1 c2 c3 : Val)
    (hret : m.read (.loc tb tp) = some (.struct [.struct [a0, a1], .struct [.struct [c0, c1], .struct [c2, c3]]]))
    (hx : bigIntAt m ub [] xs sx) (hy : bigIntAt m pb ([] ++ [0]) ys sy) (hz : bigIntAt m pb ([] ++ [1]) zs sz)
    (hut : ub ≠ tb) (hpt : pb ≠ tb) (hdx : ∀ d, vectorData m (.loc ub ([] ++ [0])) d → d.block ≠ some tb)
    (hdy : ∀ d, vectorData m (.loc pb ([] ++ [0] ++ [0])) d → d.block ≠ some tb)
    (hdz : ∀ d, vectorData m (.loc pb ([] ++ [1] ++ [0])) d → d.block ≠ some tb) :
    wpOk (cxx_fn% std.«pair<yabil::bigint::BigInt, std::pair<yabil::bigint::BigInt, yabil::bigint::BigInt>>».ctor
        "const yabil::bigint::BigInt &, const" (.loc tb tp) (.loc ub []) (.loc pb []))
      (fun _ m' => TripleAt m.next m' tb tp xs sx ys sy zs sz ∧ (∀ b, b < m.next → b ≠ tb → m'.val b = m.val b) ∧
        m'.wf ∧ m.next ≤ m'.next ∧ (∀ q, PathDisjoint tp q → m'.read (.loc tb q) = m.read (.loc tb q))) m := by
  rw [wpOk, triple_ctor_eq, pair_ctor_eq]
  simp only [wp_bind, Ptr.field_loc, wp_pure]
  have hdis : PathDisjoint (tp ++ [0]) (tp ++ [1]) := PathDisjoint.append_singleton (by decide)
  have hr0 : m.read (.loc tb (tp ++ [0])) = some (.struct [a0, a1]) := by
    have := Mem.read_field _ _ _ 0 hret; simpa [Ptr.field_loc] using this
  have hr1 : m.read (.loc tb (tp ++ [1])) = some (.struct [.struct [c0, c1], .struct [c2, c3]]) := by
    have := Mem.read_field _ _ _ 1 hret; simpa [Ptr.field_loc] using this
  have htb : tb < m.next := Mem.blk_lt_of_read hwf hret
  have hpb : pb < m.next := Mem.blk_lt_of_read hwf hy.2
  refine wp_consequence (fun _ m1 h => ?_) (fun _ _ h => h)
    (ctor_copy_paths tb (tp ++ [0]) ub [] xs sx m hwf hx a0 a1 hr0 (Ne.symm hut) hdx)
  obtain ⟨hx1, hwf1, hn1, hf1, hfr1, hp1⟩ := h
  have hpv : m1.val pb = m.val pb := hf1 pb hpb hpt
  have hy1 : bigIntAt m1 pb ([] ++ [0]) ys sy := bigIntAt_congr hy hpv (fun d hd b hb =>
    hf1 b (vectorData_blk_lt hy.1 hd hwf b hb) (fun e => hdy d hd (e ▸ hb)))
  have hz1 : bigIntAt m1 pb ([] ++ [1]) zs sz := bigIntAt_congr hz hpv (fun d hd b hb =>
    hf1 b (vectorData_blk_lt hz.1 hd hwf b hb) (fun e => hdz d hd (e ▸ hb)))
  refine wp_consequence (fun _ m2 h => ?_) (fun _ _ h => h)
    (pair_ctor_copies_correct tb (tp ++ [1]) pb ([] ++ [0]) pb ([] ++ [1]) ys zs sy sz m1 hwf1 c0 c1 c2 c3
      (by rw [hp1 _ hdis]; exact hr1) hy1 hz1 hpt hpt
      (fun d hd => hdy d ((vectorData_iff hpv _ d).1 hd)) (fun d hd => hdz d ((vectorData_iff hpv _ d).1 hd)))
  obtain ⟨hy2, hz2, fy2, fz2, ap2, hf2, hwf2, hn2, hp2⟩ := h
  obtain ⟨dx, hdxv⟩ := vectorAt_data hx1.1
  have hdxb : ∀ b, dx.block = some b → m.next ≤ b ∧ b < m1.next := fun b hb =>
    ⟨hfr1 dx hdxv b hb, vectorData_blk_lt hx1.1 hdxv hwf1 b hb⟩
  have hdxv2 : vectorData m2 (.loc tb (tp ++ [0] ++ [0])) dx := by
    have h := hdxv; unfold vectorData at h ⊢; simp only [Ptr.field_loc] at h ⊢
    rw [hp2 _ (PathDisjoint.append_left (PathDisjoint.append_left hdis 0) 0).symm]; exact h
  have hx2 : bigIntAt m2 tb (tp ++ [0]) xs sx :=
    ⟨vectorAt_of_read hx1.1 hdxv (hp2 _ (PathDisjoint.append_left hdis 0).symm)
      (fun b hb => by have := hdxb b hb; exact hf2 b (by cxx_omega) (by cxx_omega)),
      by rw [hp2 _ (PathDisjoint.append_left hdis 1).symm]; exact hx1.2⟩
  have fx2 : FreshStore m.next m2 (.loc tb (tp ++ [0] ++ [0])) := fun d hd b hb => by
    rw [vectorData_unique hd hdxv2] at hb; exact (hdxb b hb).1
  have hapx : ∀ q, FreshStore m1.next m2 q → StorageApart m2 (.loc tb (tp ++ [0] ++ [0])) q :=
    fun q hq d0 d1 h0 h1 b hb e => by
      rw [vectorData_unique h0 hdxv2] at hb; have := (hdxb b hb).2; have := hq d1 h1 b e; cxx_omega
  exact ⟨⟨hx2, hy2, hz2, fx2, fun d hd b hb => by have := fy2 d hd b hb; cxx_omega,
      fun d hd b hb => by have := fz2 d hd b hb; cxx_omega, hapx _ fy2, hapx _ fz2, ap2⟩,
    fun b hb hne => by rw [hf2 b (by cxx_omega) hne, hf1 b hb hne], hwf2, by cxx_omega,
    fun q hq => by rw [hp2 _ (PathDisjoint.append_left hq 1), hp1 _ (PathDisjoint.append_left hq 0)]⟩

theorem StorageApart.symm' {M : Mem} {p q : Ptr} (h : StorageApart M p q) : StorageApart M q p :=
  fun d0 d1 h0 h1 b e1 e0 => h d1 d0 h1 h0 b e0 e1

theorem PathDisjoint.app2 {a b : List Nat} (h : PathDisjoint a b) (i j : Nat) : PathDisjoint (a ++ [i]) (b ++ [j]) :=
  (PathDisjoint.append_left h.symm j).symm.append_left i

/-- A vector in block `t` at `q`, apart from the vector at `p` that a `~vector()` destroys, stays. -/
theorem vdtor_keep {M M' : Mem} {t : Nat} {p q : List Nat} {l l' : List Val} (h : vectorAt 64 M (.loc t p) l)
    (h' : vectorAt 64 M (.loc t q) l') (hpq : PathDisjoint p q) (hap : StorageApart M (.loc t p) (.loc t q))
    (hf : ∀ b, (∀ d, vectorData M (.loc t p) d → d.block ≠ some b) → M'.val b = M.val b)
    (hp : ∀ q', PathDisjoint p q' → M'.read (.loc t q') = M.read (.loc t q')) :
    vectorAt 64 M' (.loc t q) l' ∧ ∀ d, vectorData M' (.loc t q) d ↔ vectorData M (.loc t q) d := by
  have hv : ∀ d, vectorData M' (.loc t q) d ↔ vectorData M (.loc t q) d := fun d => by
    unfold vectorData; simp only [Ptr.field_loc]; rw [hp _ (hpq.symm.append_left 0).symm]
  exact ⟨vectorAt_of_read_eq h' (hp q hpq) (fun d hd b hb => hf b (fun d0 hd0 e => hap d0 d hd0 hd b e hb)), hv⟩

/-- `~pair<BigInt, pair<BigInt, BigInt>>()` of the object in block `t` and the free of `t`: only `t` and the three
storages change. -/
theorem triple_dtor_free {lo : Nat} {M : Mem} {t : Nat} {xs ys zs : List (BitVec W)} {sx sy sz : BitVec 8}
    (hwf : M.wf) (h : TripleAt lo M t [] xs sx ys sy zs sz) (Q : Mem → Prop) (E : Exn → Mem → Prop)
    (hK : ∀ M', M'.wf → M'.next = M.next → (∀ b, b ≠ t →
      (∀ d, vectorData M (.loc t ([] ++ [0] ++ [0])) d → d.block ≠ some b) →
      (∀ d, vectorData M (.loc t ([] ++ [1] ++ [0] ++ [0])) d → d.block ≠ some b) →
      (∀ d, vectorData M (.loc t ([] ++ [1] ++ [1] ++ [0])) d → d.block ≠ some b) → M'.val b = M.val b) → Q M') :
    wp (Cpp.std.«pair<yabil::bigint::BigInt, std::pair<yabil::bigint::BigInt, yabil::bigint::BigInt>>».dtor
      (.loc t [])) (fun _ m' => (m'.val t).isSome = true ∧ Q (m'.deallocate t)) E M := by
  obtain ⟨h0, h1, h2, -, -, -, a01, a02, a12⟩ := h
  have ht : t < M.next := Mem.blk_lt_of_read hwf h0.2
  cxx_vcgen [Cpp.std.«pair<yabil::bigint::BigInt, std::pair<yabil::bigint::BigInt, yabil::bigint::BigInt>>».dtor,
    Cpp.std.«pair<yabil::bigint::BigInt, yabil::bigint::BigInt>».dtor, Cpp.yabil.bigint.BigInt.dtor]
  simp only [Ptr.field_loc]
  have d10 : PathDisjoint ([] ++ [1]) ([] ++ [0]) := PathDisjoint.append_singleton (by decide)
  have d11 : PathDisjoint ([] ++ [1] ++ [1]) ([] ++ [1] ++ [0]) := PathDisjoint.append_singleton (by decide)
  have dzy : PathDisjoint ([] ++ [1] ++ [1] ++ [0]) ([] ++ [1] ++ [0] ++ [0]) := PathDisjoint.app2 d11 0 0
  have dzx : PathDisjoint ([] ++ [1] ++ [1] ++ [0]) ([] ++ [0] ++ [0]) := PathDisjoint.app2 (d10.append_left 1) 0 0
  have dyx : PathDisjoint ([] ++ [1] ++ [0] ++ [0]) ([] ++ [0] ++ [0]) := PathDisjoint.app2 (d10.append_left 0) 0 0
  apply wp_vector_dtor hwf h2.1
  intro M1 hkM1 hn1 hp1
  have hf1 := hkM1.val_of_next_eq hwf hn1
  have hwf1 := hkM1.wf
  obtain ⟨hy1, hdy1⟩ := vdtor_keep h2.1 h1.1 dzy (StorageApart.symm' a12) hf1 (hp1 t _ rfl)
  obtain ⟨hx1, hdx1⟩ := vdtor_keep h2.1 h0.1 dzx (StorageApart.symm' a02) hf1 (hp1 t _ rfl)
  apply wp_vector_dtor hwf1 hy1
  intro M2 hkM2 hn2 hp2
  have hf2 := hkM2.val_of_next_eq hwf1 hn2
  have hwf2 := hkM2.wf
  obtain ⟨hx2, hdx2⟩ := vdtor_keep hy1 hx1 dyx
    (fun d0 d1 h0' h1' => StorageApart.symm' a01 d0 d1 ((hdy1 d0).1 h0') ((hdx1 d1).1 h1')) hf2 (hp2 t _ rfl)
  apply wp_vector_dtor hwf2 hx2
  intro M3 hkM3 hn3 _
  have hf3 := hkM3.val_of_next_eq hwf2 hn3
  have hwf3 := hkM3.wf
  have hf : ∀ b, (∀ d, vectorData M (.loc t ([] ++ [0] ++ [0])) d → d.block ≠ some b) →
      (∀ d, vectorData M (.loc t ([] ++ [1] ++ [0] ++ [0])) d → d.block ≠ some b) →
      (∀ d, vectorData M (.loc t ([] ++ [1] ++ [1] ++ [0])) d → d.block ≠ some b) → M3.val b = M.val b :=
    fun b hx hy hz => by
      rw [hf3 b (fun d hd => hx d ((hdx1 d).1 ((hdx2 d).1 hd))), hf2 b (fun d hd => hy d ((hdy1 d).1 hd)), hf1 b hz]
  have hnt : ∀ (p : List Nat) (l : List Val), vectorAt 64 M (.loc t p) l →
      ∀ d, vectorData M (.loc t p) d → d.block ≠ some t := fun p l hv d hd => vectorData_block_ne_self hv hd
  refine ⟨by rw [hf t (hnt _ _ h0.1) (hnt _ _ h1.1) (hnt _ _ h2.1)]; exact Mem.val_isSome_of_read h0.2,
    hK _ (Mem.wf_deallocate hwf3 (by cxx_omega)) (by simp [hn3, hn2, hn1]) (fun b hbt hx hy hz => ?_)⟩
  rw [Mem.val_deallocate_ne hbt, hf b hx hy hz]

theorem Objs.nil (M : Mem) (lo : Nat) : Objs M lo [] where
  live _ h := absurd h List.not_mem_nil
  wf _ h := absurd h List.not_mem_nil
  inj _ h := absurd h List.not_mem_nil
  blk _ h := absurd h List.not_mem_nil
  store_lo _ h := absurd h List.not_mem_nil
  store_obj _ h := absurd h List.not_mem_nil
  apart _ h := absurd h List.not_mem_nil

set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
/-- **`math::extended_gcd(a, b)`** for canonical `a`, `b` of fewer than `2^51` limbs: the
result `{g, {x, y}}` in the live `ret` has `g = a x + b y` and `g = gcd(a, b)` (not negative), and `|x| |g| < |b|`
when `|a| < |b|`; the three are canonical in fresh storages apart from each other. Below `m.next`, only `ret`'s block
changes, and the rest of that block (the paths disjoint from `rp`) reads the same. -/
theorem extended_gcd_correct (ab : Nat) (ap : List Nat) (bb : Nat)
    (bp : List Nat) (rb : Nat) (rp : List Nat) (xs ys : List (BitVec W)) (sx sy : BitVec 8) (m : Mem) (hwf : m.wf)
    (hx : bigIntAt m ab ap xs sx) (hy : bigIntAt m bb bp ys sy) (hwx : WellFormed xs sx) (hwy : WellFormed ys sy)
    (hxl : xs.length < 2 ^ 51) (hyl : ys.length < 2 ^ 51) (a0 a1 c0 c1 c2 c3 : Val)
    (hret : m.read (.loc rb rp) = some (.struct [.struct [a0, a1], .struct [.struct [c0, c1], .struct [c2, c3]]])) :
    wpOk (Cpp.yabil.math.extended_gcd (.loc ab ap) (.loc bb bp) (.loc rb rp)) (fun _ m' =>
      ∃ g sg cs ss ct st, TripleAt m.next m' rb rp g sg cs ss ct st ∧ WellFormed g sg ∧ WellFormed cs ss ∧
        WellFormed ct st ∧
        toInt g sg = toInt xs sx * toInt cs ss + toInt ys sy * toInt ct st ∧
        toInt g sg = Int.gcd (toInt xs sx) (toInt ys sy) ∧
        ((toInt xs sx).natAbs < (toInt ys sy).natAbs → (toInt cs ss).natAbs * (toInt g sg).natAbs <
          (toInt ys sy).natAbs) ∧
        m'.wf ∧ m.next ≤ m'.next ∧ (∀ b, b < m.next → b ≠ rb → m'.val b = m.val b) ∧
        (∀ q, PathDisjoint rp q → m'.read (.loc rb q) = m.read (.loc rb q))) m := by
  cxx_vcgen [Cpp.yabil.math.extended_gcd]
  simp only [bezoutStep_seq]
  -- `old_r{a}`, `r{b}`, `old_s{1}`, `s{0}`, `old_t{0}`, `t{1}` in six new blocks.
  refine wp_consequence (fun _ M1 h1 => ?_) (fun _ _ h => h.elim) (new_copy_correct m hwf ab ap xs sx hx)
  obtain ⟨hx1, hwf1, hn1, hf1, hs1⟩ := h1
  have hO1 := (Objs.nil m m.next).cons_fresh hwf hf1 hx1 hwx (Nat.le_refl _) (Nat.le_refl _)
    (fun b hb => have := hs1 b hb; ⟨by cxx_omega, by cxx_omega⟩)
  refine wp_consequence (fun _ M2 h2 => ?_) (fun _ _ h => h.elim)
    (new_copy_correct M1 hwf1 bb bp ys sy (bigIntAt_frame hy hwf hf1))
  obtain ⟨hy2, hwf2, hn2, hf2, hs2⟩ := h2
  have hO2 := hO1.cons_fresh hwf1 hf2 hy2 hwy (by cxx_omega) (Nat.le_refl _)
    (fun b hb => have := hs2 b hb; ⟨by cxx_omega, by cxx_omega⟩)
  refine wp_consequence (fun _ M3 h3 => ?_) (fun _ _ h => h.elim) (new_int_correct M2 hwf2 1#32)
  obtain ⟨z2, t2, ⟨hz2, hwf3, hn3, hf3, hs3⟩, hw2, hv2⟩ := h3
  have hO3 := hO2.cons_fresh hwf2 hf3 hz2 hw2 (by cxx_omega) (Nat.le_refl _)
    (fun b hb => have := hs3 b hb; ⟨by cxx_omega, by cxx_omega⟩)
  refine wp_consequence (fun _ M4 h4 => ?_) (fun _ _ h => h.elim) (new_int_correct M3 hwf3 0#32)
  obtain ⟨z3, t3, ⟨hz3, hwf4, hn4, hf4, hs4⟩, hw3, hv3⟩ := h4
  have hO4 := hO3.cons_fresh hwf3 hf4 hz3 hw3 (by cxx_omega) (Nat.le_refl _)
    (fun b hb => have := hs4 b hb; ⟨by cxx_omega, by cxx_omega⟩)
  refine wp_consequence (fun _ M5 h5 => ?_) (fun _ _ h => h.elim) (new_int_correct M4 hwf4 0#32)
  obtain ⟨z4, t4, ⟨hz4, hwf5, hn5, hf5, hs5⟩, hw4, hv4⟩ := h5
  have hO5 := hO4.cons_fresh hwf4 hf5 hz4 hw4 (by cxx_omega) (Nat.le_refl _)
    (fun b hb => have := hs5 b hb; ⟨by cxx_omega, by cxx_omega⟩)
  refine wp_consequence (fun _ M6 h6 => ?_) (fun _ _ h => h.elim) (new_int_correct M5 hwf5 1#32)
  obtain ⟨z5, t5, ⟨hz5, hwf6, hn6, hf6, hs6⟩, hw5, hv5⟩ := h6
  have hO6 := hO5.cons_fresh hwf5 hf6 hz5 hw5 (by cxx_omega) (Nat.le_refl _)
    (fun b hb => have := hs6 b hb; ⟨by cxx_omega, by cxx_omega⟩)
  have hfr6 : ∀ b, b < m.next → M6.val b = m.val b := fun b hb => by
    rw [hf6 b (by cxx_omega), hf5 b (by cxx_omega), hf4 b (by cxx_omega), hf3 b (by cxx_omega), hf2 b (by cxx_omega), hf1 b hb]
  have hAL : ∀ (zs : List (BitVec W)) (sz : BitVec 8), zs.length ≤ xs.length + ys.length →
      (toInt zs sz).natAbs < 2 ^ (W * (xs.length + ys.length)) := fun zs sz hl => by
    rw [natAbs_toInt]
    exact Nat.lt_of_lt_of_le (Limbs.value_lt zs) (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hl))
  have hinv : ExtInv m.next m.next M1.next M2.next M3.next M4.next M5.next (toInt xs sx) (toInt ys sy) (fun _ => True)
      M6 M6 := by
    refine ⟨(xs, sx), (ys, sy), (z2, t2), (z3, t3), (z4, t4), (z5, t5), hO6.mono (by mem_perm), ?_, trivial, hwf6,
      Nat.le_refl _, fun _ _ => rfl⟩
    dsimp only
    rw [hv2, hv3, hv4, hv5]
    exact bezInv_init _ _
  -- The loop.
  refine ext_loop_correct m.next m.next M1.next M2.next M3.next M4.next M5.next (xs.length + ys.length) _ _
    (by cxx_omega) (hAL xs sx (by cxx_omega)) (hAL ys sy (by cxx_omega)) M6
    ⟨by cxx_omega, by cxx_omega, by cxx_omega, by cxx_omega, by cxx_omega⟩ hinv _ _ (fun M7 h7 => ?_)
  obtain ⟨⟨x0, s0⟩, ⟨x1, s1⟩, ⟨x2, s2⟩, ⟨x3, s3⟩, ⟨x4, s4⟩, ⟨x5, s5⟩, hO7, hI7, hr7, hwf7, hn7, hfr7⟩ := h7
  dsimp only at hI7 hr7
  rw [hr7] at hI7
  obtain ⟨e1, -, hg, -, -, So, Sn, To, Tn, hSo, -, -, -, -, -, -, -, -, -, -, hlt, -⟩ := hI7
  rw [Int.gcd_zero_right] at hg
  have hcb : (toInt xs sx).natAbs < (toInt ys sy).natAbs →
      (toInt x2 s2).natAbs * (toInt x0 s0).natAbs < (toInt ys sy).natAbs :=
    fun h => Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hSo) (hlt h)
  -- `if (old_r.is_negative())`
  refine is_negative_correct m.next [] x0 s0 M7 (hO7.live (m.next, x0, s0) (by simp)) (hO7.wf (m.next, x0, s0) (by simp))
    _ _ ⟨fun hneg => ?_, fun hnn => ?_⟩
  case' refine_1 =>
    -- `old_r = -old_r; old_s = -old_s; old_t = -old_t;`: the new values take the names of the old ones.
    have hneg' : toInt x0 s0 < 0 := by simpa using hneg
    refine neg_step_correct m.next m.next x0 s0 [(M1.next, x1, s1), (M2.next, x2, s2), (M3.next, x3, s3),
      (M4.next, x4, s4), (M5.next, x5, s5)] M7 hwf7 (hO7.mono (by mem_perm)) (by blk_ne) _ _
      (fun ma x0 s0 hOa hva hwfa hna hfra => ?_)
    generalize ma.deallocate M7.next = Ma at hOa hwfa hna hfra ⊢
    refine neg_step_correct m.next M2.next x2 s2 [(m.next, x0, s0), (M1.next, x1, s1), (M3.next, x3, s3),
      (M4.next, x4, s4), (M5.next, x5, s5)] Ma hwfa (hOa.mono (by mem_perm)) (by blk_ne) _ _
      (fun mb x2 s2 hOb hvb hwfb hnb hfrb => ?_)
    generalize mb.deallocate Ma.next = Mb at hOb hwfb hnb hfrb ⊢
    refine neg_step_correct m.next M4.next x4 s4 [(M2.next, x2, s2), (m.next, x0, s0), (M1.next, x1, s1),
      (M3.next, x3, s3), (M5.next, x5, s5)] Mb hwfb (hOb.mono (by mem_perm)) (by blk_ne) _ _
      (fun mc x4 s4 hOc hvc hwfc hnc hfrc => ?_)
    generalize mc.deallocate Mb.next = M7 at hOc hwfc hnc hfrc ⊢
    -- The facts of the other case, for the new values.
    replace hO7 : Objs M7 m.next [(m.next, x0, s0), (M1.next, x1, s1), (M2.next, x2, s2), (M3.next, x3, s3),
      (M4.next, x4, s4), (M5.next, x5, s5)] := hOc.mono (by mem_perm)
    replace hwf7 := hwfc
    replace hn7 : M6.next ≤ M7.next := by cxx_omega
    replace hfr7 : ∀ b, b < m.next → M7.val b = M6.val b := fun b hb => by
      rw [hfrc b hb, hfrb b hb, hfra b hb, hfr7 b hb]
    replace e1 : toInt x0 s0 = toInt xs sx * toInt x2 s2 + toInt ys sy * toInt x4 s4 := by
      rw [hva, hvb, hvc, e1]; grind
    have hgv : toInt x0 s0 = Int.gcd (toInt xs sx) (toInt ys sy) := by rw [hva]; cxx_omega
    replace hcb : (toInt xs sx).natAbs < (toInt ys sy).natAbs →
        (toInt x2 s2).natAbs * (toInt x0 s0).natAbs < (toInt ys sy).natAbs := by
      rw [hva, hvb, Int.natAbs_neg, Int.natAbs_neg]; exact hcb
  case' refine_2 =>
    have hnn' : ¬toInt x0 s0 < 0 := by simpa using hnn
    have hgv : toInt x0 s0 = Int.gcd (toInt xs sx) (toInt ys sy) := by cxx_omega
  -- The `return` and the destructors, from either case.
  all_goals
    have hb7 := hO7.below hwf7
    -- `BezoutCoefficients{old_s, old_t}` in a new block `P = M7.next`.
    obtain ⟨p0, p1, p2, p3, hpr⟩ := alloc_pair_read M7
    have hfa := alloc_val M7 CppClass.std.«pair<yabil::bigint::BigInt, yabil::bigint::BigInt>».indeterminate
    have hpn : (M7.allocate CppClass.std.«pair<yabil::bigint::BigInt, yabil::bigint::BigInt>».indeterminate).next =
        M7.next + 1 := Mem.allocate_next _ _
    have hl2 := hb7 (M2.next, x2, s2) (by simp)
    have hl4 := hb7 (M4.next, x4, s4) (by simp)
    dsimp only at hl2 hl4
    refine wp_consequence (fun _ M8 h8 => ?_) (fun _ _ h => h.elim)
      (pair_ctor_copies_correct M7.next [] M2.next [] M4.next [] x2 x4 s2 s4 _ (Mem.wf_allocate hwf7 _) p0 p1 p2 p3
        hpr (bigIntAt_frame (hO7.live (M2.next, x2, s2) (by simp)) hwf7 hfa)
        (bigIntAt_frame (hO7.live (M4.next, x4, s4) (by simp)) hwf7 hfa) (by cxx_omega) (by cxx_omega)
        (fun d hd e => by have := hl2.2 _ ⟨d, (vectorData_iff (hfa _ hl2.1) _ d).1 hd, e⟩; cxx_omega)
        (fun d hd e => by have := hl4.2 _ ⟨d, (vectorData_iff (hfa _ hl4.1) _ d).1 hd, e⟩; cxx_omega))
    obtain ⟨hy8, hz8, fy8, fz8, ap8, hf8, hwf8, hn8, -⟩ := h8
    rw [hpn] at fy8 fz8 hf8 hn8
    have hfr8 : ∀ b, b < M7.next → M8.val b = M7.val b := fun b hb => by
      rw [hf8 b (by cxx_omega) (by cxx_omega), hfa b hb]
    have hO8 := hO7.keep (M' := M8) (fun o ho => ⟨hfr8 _ (hb7 o ho).1, fun b hb => hfr8 b ((hb7 o ho).2 b hb)⟩)
    have hlt8 : ∀ o ∈ [(m.next, x0, s0), (M1.next, x1, s1), (M2.next, x2, s2),
        (M3.next, x3, s3), (M4.next, x4, s4), (M5.next, x5, s5)],
        o.1 < M7.next ∧ ∀ b, StoreIn M8 o.1 b → b < M7.next := fun o ho =>
      ⟨(hb7 o ho).1, fun b hb => (hb7 o ho).2 b ((StoreIn_congr (hfr8 _ (hb7 o ho).1) b).1 hb)⟩
    -- `return {old_r, BezoutCoefficients{old_s, old_t}};`
    have hrb : rb < m.next := Mem.blk_lt_of_read hwf hret
    have hrv8 : M8.val rb = m.val rb := by rw [hfr8 rb (by cxx_omega), hfr7 rb hrb, hfr6 rb hrb]
    refine wp_consequence (fun _ M9 h9 => ?_) (fun _ _ h => h.elim)
      (triple_ctor_correct rb rp m.next M7.next x0 x2 x4 s0 s2 s4 M8 hwf8 a0 a1 c0 c1 c2 c3
        (by rw [Mem.read_of_val_eq hrv8]; exact hret) (hO8.live (m.next, x0, s0) (by simp)) hy8 hz8 (by cxx_omega)
        (by cxx_omega) (fun d hd e => by have := hO8.store_lo (m.next, x0, s0) (by simp) rb ⟨d, hd, e⟩; cxx_omega)
        (fun d hd e => by have := fy8 d hd rb e; cxx_omega) (fun d hd e => by have := fz8 d hd rb e; cxx_omega))
    obtain ⟨hT9, hf9, hwf9, hn9, hp9⟩ := h9
    -- `~pair()` of `P` and its free.
    have hP9 : M9.val M7.next = M8.val M7.next := hf9 _ (by cxx_omega) (by cxx_omega)
    have hy9 := bigIntAt_congr hy8 hP9 (fun d hd b hb =>
      hf9 b (vectorData_blk_lt hy8.1 hd hwf8 b hb) (by have := fy8 d hd b hb; cxx_omega))
    have hz9 := bigIntAt_congr hz8 hP9 (fun d hd b hb =>
      hf9 b (vectorData_blk_lt hz8.1 hd hwf8 b hb) (by have := fz8 d hd b hb; cxx_omega))
    refine wp_consequence (fun _ m10 h => ⟨h.1, ?_⟩) (fun _ _ h => h)
      (bigint_pair_dtor_free hwf9 hy9.1 hz9.1 (ap8.frame hP9)
        (fun M' => M'.wf ∧ M'.next = M9.next ∧ ∀ b, b ≠ M7.next →
          (∀ d, vectorData M9 (.loc M7.next ([] ++ [0] ++ [0])) d → d.block ≠ some b) →
          (∀ d, vectorData M9 (.loc M7.next ([] ++ [1] ++ [0])) d → d.block ≠ some b) → M'.val b = M9.val b) _
        (fun M' a b c => ⟨a, b, c⟩))
    obtain ⟨hwf10, hn10, hf10⟩ := h.2
    generalize m10.deallocate M7.next = M10 at hwf10 hn10 hf10 ⊢
    have hf10' : ∀ b, b ≠ M7.next → (b ≤ M7.next ∨ M8.next ≤ b) → M10.val b = M9.val b := fun b h1 h2 =>
      hf10 b h1 (fun d hd e => by
        have := fy8 d ((vectorData_iff hP9 _ d).1 hd) b e
        have := vectorData_blk_lt hy8.1 ((vectorData_iff hP9 _ d).1 hd) hwf8 b e; cxx_omega)
        (fun d hd e => by
        have := fz8 d ((vectorData_iff hP9 _ d).1 hd) b e
        have := vectorData_blk_lt hz8.1 ((vectorData_iff hP9 _ d).1 hd) hwf8 b e; cxx_omega)
    have hk : ∀ b, m.next ≤ b → b < M7.next → M10.val b = M8.val b := fun b h1 h2 => by
      rw [hf10' b (by cxx_omega) (by cxx_omega), hf9 b (by cxx_omega) (by cxx_omega)]
    have hO10 := hO8.keep (M' := M10) (fun o ho => ⟨hk _ (hO8.blk o ho) (hlt8 o ho).1,
      fun b hb => hk b (hO8.store_lo o ho b hb) ((hlt8 o ho).2 b hb)⟩)
    have hlt10 : ∀ o ∈ [(m.next, x0, s0), (M1.next, x1, s1), (M2.next, x2, s2),
        (M3.next, x3, s3), (M4.next, x4, s4), (M5.next, x5, s5)],
        o.1 < M7.next ∧ ∀ b, StoreIn M10 o.1 b → b < M7.next := fun o ho =>
      ⟨(hlt8 o ho).1, fun b hb => (hlt8 o ho).2 b ((StoreIn_congr (hk _ (hO8.blk o ho) (hlt8 o ho).1) b).1 hb)⟩
    have hsub : ∀ o ∈ [(M5.next, x5, s5), (M4.next, x4, s4), (M3.next, x3, s3),
        (M2.next, x2, s2), (M1.next, x1, s1), (m.next, x0, s0)],
        o ∈ [(m.next, x0, s0), (M1.next, x1, s1), (M2.next, x2, s2),
          (M3.next, x3, s3), (M4.next, x4, s4), (M5.next, x5, s5)] := by mem_perm
    -- `~BigInt()` of `t`, `old_t`, `s`, `old_s`, `r`, `old_r` and their frees.
    refine wp_consequence (fun _ m11 h => ⟨h.1, ?_⟩) (fun _ _ h => h)
      (dtor_objs hwf10 (hO10.mono hsub) (by blk_ne) (fun o ho => hlt10 o (hsub o ho)) _)
    obtain ⟨hwf11, hn11, hO11, hlt11, hf11⟩ := h.2
    generalize m11.deallocate M5.next = M11 at hwf11 hn11 hO11 hlt11 hf11 ⊢
    refine wp_consequence (fun _ m12 h => ⟨h.1, ?_⟩) (fun _ _ h => h) (dtor_objs hwf11 hO11 (by blk_ne) hlt11 _)
    obtain ⟨hwf12, hn12, hO12, hlt12, hf12⟩ := h.2
    generalize m12.deallocate M4.next = M12 at hwf12 hn12 hO12 hlt12 hf12 ⊢
    refine wp_consequence (fun _ m13 h => ⟨h.1, ?_⟩) (fun _ _ h => h) (dtor_objs hwf12 hO12 (by blk_ne) hlt12 _)
    obtain ⟨hwf13, hn13, hO13, hlt13, hf13⟩ := h.2
    generalize m13.deallocate M3.next = M13 at hwf13 hn13 hO13 hlt13 hf13 ⊢
    refine wp_consequence (fun _ m14 h => ⟨h.1, ?_⟩) (fun _ _ h => h) (dtor_objs hwf13 hO13 (by blk_ne) hlt13 _)
    obtain ⟨hwf14, hn14, hO14, hlt14, hf14⟩ := h.2
    generalize m14.deallocate M2.next = M14 at hwf14 hn14 hO14 hlt14 hf14 ⊢
    refine wp_consequence (fun _ m15 h => ⟨h.1, ?_⟩) (fun _ _ h => h) (dtor_objs hwf14 hO14 (by blk_ne) hlt14 _)
    obtain ⟨hwf15, hn15, hO15, hlt15, hf15⟩ := h.2
    generalize m15.deallocate M1.next = M15 at hwf15 hn15 hO15 hlt15 hf15 ⊢
    refine wp_consequence (fun _ m16 h => ⟨h.1, ?_⟩) (fun _ _ h => h) (dtor_objs hwf15 hO15 (by simp) hlt15 _)
    obtain ⟨hwf16, hn16, -, -, hf16⟩ := h.2
    generalize m16.deallocate m.next = M16 at hwf16 hn16 hf16 ⊢
    -- The result.
    have htr : ∀ b, (b < m.next ∨ M8.next ≤ b) → M16.val b = M10.val b := fun b hb => by
      rw [hf16 b (by cxx_omega), hf15 b (by cxx_omega), hf14 b (by cxx_omega), hf13 b (by cxx_omega), hf12 b (by cxx_omega),
        hf11 b (by cxx_omega)]
    have hT10 := hT9.keep hwf9 (hf10' rb (by cxx_omega) (by cxx_omega)) (fun b hb _ => hf10' b (by cxx_omega) (by cxx_omega))
    have hT16 := (hT10.keep hwf10 (htr rb (by cxx_omega)) (fun b hb _ => htr b (by cxx_omega))).lo_le (lo' := m.next)
      (by cxx_omega)
    refine ⟨x0, s0, x2, s2, x4, s4, hT16, hO7.wf (m.next, x0, s0) (by simp), hO7.wf (M2.next, x2, s2) (by simp),
      hO7.wf (M4.next, x4, s4) (by simp), e1, hgv, hcb, hwf16, by cxx_omega, fun b hb hne => ?_, fun q hq => by
        rw [Mem.read_of_val_eq (htr rb (by cxx_omega)), Mem.read_of_val_eq (hf10' rb (by cxx_omega) (by cxx_omega)),
          hp9 q hq, Mem.read_of_val_eq hrv8]⟩
    rw [htr b (by cxx_omega), hf10' b (by cxx_omega) (by cxx_omega), hf9 b (by cxx_omega) hne, hfr8 b (by cxx_omega), hfr7 b hb, hfr6 b hb]

/-! ### `mod_inverse` -/

abbrev TripleInd : Val :=
  CppClass.std.«pair<yabil::bigint::BigInt, std::pair<yabil::bigint::BigInt, yabil::bigint::BigInt>>».indeterminate

/-- `mod_inverse`'s four blocks: `result` and the temporaries `__t1`, `__t2`, `__t3`. -/
def alloc4 (m : Mem) : Mem :=
  (((m.allocate TripleInd).allocate CppClass.yabil.bigint.BigInt.indeterminate).allocate
    CppClass.yabil.bigint.BigInt.indeterminate).allocate CppClass.yabil.bigint.BigInt.indeterminate

theorem alloc4_facts (m : Mem) (hwf : m.wf) : (alloc4 m).wf ∧ (alloc4 m).next = m.next + 4 ∧
    (∀ b, b < m.next → (alloc4 m).val b = m.val b) ∧
    (∃ a0 a1 c0 c1 c2 c3, (alloc4 m).read (.loc m.next []) =
      some (.struct [.struct [a0, a1], .struct [.struct [c0, c1], .struct [c2, c3]]])) ∧
    (∃ v0 v1, (alloc4 m).read (.loc (m.next + 1) []) = some (.struct [v0, v1])) ∧
    (∃ v0 v1, (alloc4 m).read (.loc (m.next + 2) []) = some (.struct [v0, v1])) ∧
    (∃ v0 v1, (alloc4 m).read (.loc (m.next + 3) []) = some (.struct [v0, v1])) := by
  obtain ⟨v, s, hB⟩ := bigint_ind_eq
  unfold alloc4
  refine ⟨Mem.wf_allocate (Mem.wf_allocate (Mem.wf_allocate (Mem.wf_allocate hwf _) _) _) _, by simp,
    fun b hb => by
      rw [alloc_val _ _ b (by simp; cxx_omega), alloc_val _ _ b (by simp; cxx_omega), alloc_val _ _ b (by simp; cxx_omega),
        alloc_val _ _ b hb],
    ⟨v, s, v, s, v, s, ?_⟩, ⟨v, s, ?_⟩, ⟨v, s, ?_⟩, ⟨v, s, ?_⟩⟩
  · rw [alloc_read_old _ _ _ (by simp only [Mem.allocate_next]; cxx_omega),
      alloc_read_old _ _ _ (by simp only [Mem.allocate_next]; cxx_omega),
      alloc_read_old _ _ _ (by simp only [Mem.allocate_next]; cxx_omega)]
    rw [show TripleInd = .struct [CppClass.yabil.bigint.BigInt.indeterminate,
      CppClass.std.«pair<yabil::bigint::BigInt, yabil::bigint::BigInt>».indeterminate] from rfl]
    simp [Mem.read_loc, CppClass.std.«pair<yabil::bigint::BigInt, yabil::bigint::BigInt>».indeterminate, hB]
  · rw [alloc_read_old _ _ _ (by simp only [Mem.allocate_next]; cxx_omega),
      alloc_read_old _ _ _ (by simp only [Mem.allocate_next]; cxx_omega)]
    simp [Mem.read_loc, hB]
  · rw [alloc_read_old _ _ _ (by simp only [Mem.allocate_next]; cxx_omega)]
    simp [Mem.read_loc, hB]
  · simp [Mem.read_loc, hB]

end ExtGcdProofs
