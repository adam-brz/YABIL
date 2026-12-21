/-
Proofs about the recursive division (libs/bigint/src/arithmetic/Div.cpp, `div_unsigned_recursive`) and the helpers it
calls, for 64- and 32-bit limbs.
-/
import Gen.Bigint
import CxxTactic
import DivHelpersProofs

open Cxx CxxStd
namespace DivRecursiveProofs
open AbsNegProofs AddAssignProofs BigIntBasics BigIntMembers CtorProofs DivBasecaseProofs DivHelpersProofs
  KaratsubaProofs Limbs OperatorPlusProofs

open Lean Meta Elab Tactic in
/-- `as_lemma tac` proves the main goal with `tac` in a lemma of its own (`<theorem>._proof_<n>`) over only the
hypotheses that proof uses. The kernel checks that lemma by itself, and the rest of the proof refers to it by name.
Written alone on a line, with the tactics after it at its own column, it makes the rest of the proof such a lemma: one
per phase of `div_unsigned_recursive_correct`.

Outside the editor (`lake build`, `cxxproof check`) the goals of a phase are dropped once its lemma is made: the
metavariables are reset to before it, and no info tree (what the editor shows for each tactic) is kept for it. A long
proof then never holds all its phases in memory at once: `DivRecursiveProofs` peaks at 11.7 GB instead of 16.5 GB. -/
elab "as_lemma " tac:tacticSeq : tactic => do
  let g ← getMainGoal
  g.withContext do
    let type ← instantiateMVars (← g.getType)
    -- `throw` and not `throwError`, whose instance for `TacticM` the axiom audit takes for one written in place.
    if type.hasExprMVar then throw <| .error (← getRef) m!"as_lemma: the goal has metavariables{indentExpr type}"
    let inEditor := Elab.inServer.get (← getOptions)
    let mctx ← getMCtx
    let m ← mkFreshExprSyntheticOpaqueMVar type
    let rest ← withEnableInfoTree inEditor <|
      Tactic.run m.mvarId! (evalTactic tac *> Term.synthesizeSyntheticMVarsNoPostponing)
    unless rest.isEmpty do throw <| .error (← getRef) m!"as_lemma: {rest.length} goals are left"
    let value ← instantiateMVars m
    if value.hasExprMVar then throw <| .error (← getRef) m!"as_lemma: the proof has metavariables"
    let proof ← mkAuxTheorem type value
    unless inEditor do setMCtx mctx
    g.assign proof
  replaceMainGoal []

/-- `utils::safe_advance(begin, k, v)` on a vector `v` with data pointer `d` (`v.begin()`): `begin + min(k, size)`
(`begin` itself for an empty vector). Its four temporary cells are freed again. -/
theorem safe_advance_vector_correct (p d : Ptr) (xs : List (BitVec W)) (m : Mem) (hwf : m.wf)
    (hv : vectorAt 64 m p (xs.map Storable.toVal)) (hd : vectorData m p d) (hxl63 : xs.length < 2 ^ 63)
    (hpb : ∀ b, p.block = some b → b < m.next) (hdb : ∀ b, d.block = some b → b < m.next)
    (k : BitVec 64) (hk : k.toNat < 2 ^ 63)
    (Q : Ptr → Mem → Prop) (E : Exn → Mem → Prop)
    (hq : ∀ m', m'.wf → m'.next = m.next + 4 → (∀ b, b < m.next → m'.val b = m.val b) →
      Q (d.offset (min k.toNat xs.length : Nat)) m') :
    wp (cxx_fn% yabil.utils.safe_advance "vector" d k p) Q E m := by
  cxx_unfold
  cxx_vcgen
  have hA : ∀ (v : Val) (M : Mem) b, b < M.next → (M.allocate v).val b = M.val b := by
    intro v M b hb; simp [Mem.val_allocate, show b ≠ M.next by cxx_omega]
  have hrd : ∀ (v : Val) (M : Mem), (M.allocate v).read (.loc M.next []) = some v := by
    intro v M; simp [Mem.read_loc, Mem.val_allocate]
  have hro : ∀ (v : Val) (M : Mem) b, b < M.next → (M.allocate v).read (.loc b []) = M.read (.loc b []) := by
    intro v M b hb; exact Mem.read_of_val_eq (hA v M b hb)
  have hAx : 0 < xs.length → arrayAt m d xs := fun hn => vectorAt_arrayAt hv hd hn
  -- Frames of the vector below `m.next`.
  have hvF : ∀ M : Mem, (∀ b, b < m.next → M.val b = m.val b) →
      vectorAt 64 M p (xs.map Storable.toVal) ∧ vectorData M p d := fun M hf =>
    ⟨vectorAt_frame hv hwf hf, vectorData_frame hd (fun b hb => hf b (hpb b hb))⟩
  generalize hM2 : (m.allocate (Storable.toVal d)).allocate (Storable.toVal k) = M2
  have hM2n : M2.next = m.next + 2 := by rw [← hM2]; simp
  have hM2f : ∀ b, b < m.next → M2.val b = m.val b := fun b hb => by
    rw [← hM2, hA _ _ _ (by simp; cxx_omega), hA _ _ _ hb]
  have hM2wf : M2.wf := by rw [← hM2]; exact Mem.wf_allocate (Mem.wf_allocate hwf _) _
  have hM2b0 : M2.read (.loc m.next []) = some (Storable.toVal d) := by
    rw [← hM2, hro _ _ _ (by simp), hrd]
  have hM2b1 : M2.read (.loc (m.next + 1) []) = some (Storable.toVal k) := by
    rw [← hM2]; exact hrd _ _
  refine ⟨_, hM2b0, d, Storable.ofVal_toVal _, ?_⟩
  obtain ⟨hv2, hd2⟩ := hvF M2 hM2f
  refine wp_vector_begin hv2 _ _ (fun d' hd' => ?_)
  rw [vectorData_unique hd' hd2]
  refine ⟨_, hM2b0, d, Storable.ofVal_toVal _, ?_⟩
  rw [wp_ptrDiff_self]
  refine ⟨by decide, _, by rw [hro _ _ _ (by cxx_omega), hM2b0], d, Storable.ofVal_toVal _, ?_⟩
  generalize hM3 : M2.allocate (Storable.toVal (-BitVec.ofInt 64 0)) = M3
  have hM3n : M3.next = m.next + 3 := by rw [← hM3]; simp [hM2n]
  have hM3f : ∀ b, b < m.next → M3.val b = m.val b := fun b hb => by
    rw [← hM3, hA _ _ _ (by cxx_omega), hM2f b hb]
  have hM3b1 : M3.read (.loc (m.next + 1) []) = some (Storable.toVal k) := by
    rw [← hM3, hro _ _ _ (by cxx_omega), hM2b1]
  have hM3b2 : M3.read (.loc M2.next []) = some (Storable.toVal (-BitVec.ofInt 64 0)) := by
    rw [← hM3]; exact hrd _ _
  obtain ⟨hv3, hd3⟩ := hvF M3 hM3f
  refine wp_vector_end hv3 _ _ (fun d' hd' => ?_)
  rw [vectorData_unique hd' hd3]
  simp only [List.length_map]
  rw [wp_ptrDiff_offset_base (fun hn => arrayAt_congr (hAx hn) (fun b hb => hM3f b (hdb b hb))) xs.length
    (Nat.le_refl _)]
  generalize hM4 : M3.allocate (Storable.toVal (BitVec.ofInt 64 (xs.length : Int))) = M4
  have hM4n : M4.next = m.next + 4 := by rw [← hM4]; simp [hM3n]
  have hM4f : ∀ b, b < m.next → M4.val b = m.val b := fun b hb => by
    rw [← hM4, hA _ _ _ (by cxx_omega), hM3f b hb]
  have hM4wf : M4.wf := by
    rw [← hM4, ← hM3]; exact Mem.wf_allocate (Mem.wf_allocate hM2wf _) _
  have r1 : M4.read (.loc (m.allocate (Storable.toVal d)).next []) = some (.bv 64 k) := by
    rw [← hM4, hro _ _ _ (by simp; cxx_omega)]; simp only [Mem.allocate_next]; rw [hM3b1]; rfl
  have r2 : M4.read (.loc M2.next []) = some (.bv 64 (-BitVec.ofInt 64 0)) := by
    rw [← hM4, hro _ _ _ (by cxx_omega), hM3b2]; rfl
  have r3 : M4.read (.loc M3.next []) = some (.bv 64 (BitVec.ofInt 64 (xs.length : Int))) := by
    rw [← hM4]; exact hrd _ _
  rw [wp_clamp_lessS r1 r2 r3]
  have hkI : k.toInt = (k.toNat : Int) := BitVec.toInt_eq_toNat_of_lt (by cxx_omega)
  have hnI : (BitVec.ofInt 64 (xs.length : Int)).toInt = (xs.length : Int) := by
    rw [BitVec.ofInt_natCast, BitVec.toInt_eq_toNat_of_lt (by rw [toNat_ofNat_lt (by cxx_omega)]; cxx_omega),
      toNat_ofNat_lt (by cxx_omega)]
  have h0I : (-BitVec.ofInt 64 0).toInt = 0 := by decide
  refine ⟨by rw [h0I, hnI]; cxx_omega, ?_⟩
  rw [hkI, h0I, hnI]
  simp only [show ¬((k.toNat : Int) < 0) by cxx_omega, ite_false]
  have hsel : ∃ c v, M4.read c = some (.bv 64 v) ∧ v.toNat = min k.toNat xs.length ∧
      (if (xs.length : Int) < k.toNat then Ptr.loc M3.next []
        else Ptr.loc (m.allocate (Storable.toVal d)).next []) = c := by
    by_cases hlt : (xs.length : Int) < k.toNat
    · refine ⟨_, _, r3, ?_, by simp [hlt]⟩
      rw [BitVec.ofInt_natCast, toNat_ofNat_lt (by cxx_omega)]; cxx_omega
    · exact ⟨_, _, r1, by cxx_omega, by simp [hlt]⟩
  obtain ⟨c, v, hc, hvv, hce⟩ := hsel
  rw [hce]
  refine ⟨_, hc, v, by simp, ?_⟩
  have hvI : v.toInt = ((min k.toNat xs.length : Nat) : Int) := by
    rw [BitVec.toInt_eq_toNat_of_lt (by cxx_omega), hvv]
  rw [hvI]
  have hptr : ∀ (Q' : Ptr → Mem → Prop) (E' : Exn → Mem → Prop),
      wp (ptrAdd d ((min k.toNat xs.length : Nat) : Int)) Q' E' M4 ↔
      Q' (d.offset ((min k.toNat xs.length : Nat) : Int)) M4 := by
    intro Q' E'
    by_cases hn : 0 < xs.length
    · exact wp_ptrAdd_nat_arrayAt (arrayAt_congr (hAx hn) (fun b hb => hM4f b (hdb b hb))) _ (by cxx_omega) Q' E'
    · have h0 : min k.toNat xs.length = 0 := by cxx_omega
      rw [h0, wp_ptrAdd]
      simp
  rw [hptr]
  -- The four cells are freed.
  have hsome : ∀ b, m.next ≤ b → b < m.next + 4 → (M4.val b).isSome = true := by
    intro b h1 h2
    rw [← hM4, ← hM3, ← hM2]
    simp only [Mem.val_allocate, Mem.allocate_next]
    repeat' split
    all_goals first | rfl | cxx_omega
  simp only [Mem.val_deallocate, hM3n, hM2n, Mem.allocate_next]
  refine ⟨hsome _ (by cxx_omega) (by cxx_omega), ?_, ?_, ?_, ?_⟩
  · simp only [show ¬(m.next + 2 = m.next + 3) by cxx_omega, ite_false]; exact hsome _ (by cxx_omega) (by cxx_omega)
  · simp only [show ¬(m.next + 1 = m.next + 2) by cxx_omega, show ¬(m.next + 1 = m.next + 3) by cxx_omega, ite_false]
    exact hsome _ (by cxx_omega) (by cxx_omega)
  · simp only [show ¬(m.next = m.next + 1) by cxx_omega, show ¬(m.next = m.next + 2) by cxx_omega,
      show ¬(m.next = m.next + 3) by cxx_omega, ite_false]
    exact hsome _ (by cxx_omega) (by cxx_omega)
  · refine hq _ ?_ (by simp [hM4n]) (fun b hb => ?_)
    · exact Mem.wf_deallocate (Mem.wf_deallocate (Mem.wf_deallocate (Mem.wf_deallocate hM4wf (by cxx_omega))
        (by simp; cxx_omega)) (by simp; cxx_omega)) (by simp; cxx_omega)
    · simp only [Mem.val_deallocate, show ¬(b = m.next) by cxx_omega, show ¬(b = m.next + 1) by cxx_omega,
        show ¬(b = m.next + 2) by cxx_omega, show ¬(b = m.next + 3) by cxx_omega, ite_false]
      exact hM4f b hb

/-- `x / 2` (`sdiv`) of a nonnegative `ptrdiff_t`. -/
theorem sdiv2_toInt (x : BitVec 64) (hx : 0 ≤ x.toInt) : (x.sdiv 2#64).toInt = x.toInt / 2 := by
  rw [BitVec.toInt_sdiv, show (2#64).toInt = 2 by decide, Int.tdiv_eq_ediv_of_nonneg hx]
  have := BitVec.toInt_lt (x := x)
  unfold Int.bmod
  simp only []
  split <;> cxx_omega

/-- `utils::make_span(da, da + j)` (`make_span_correct` from the first element). -/
theorem make_span_begin_correct {f : Ptr → Ptr → Ptr → CxxM Unit}
    (da : Ptr) (xs : List (BitVec W)) (m : Mem) (hwf : m.wf) (hA : arrayAt m da xs)
    (j : Nat) (hj : j ≤ xs.length) (hxl : xs.length < 2 ^ 63) (rb : Nat) (rp : List Nat)
    (old : Val) (hold : m.read (.loc rb rp) = some old) (hsep : da.block ≠ some rb)
    (Q : Unit → Mem → Prop) (E : Exn → Mem → Prop)
    (hq : ∀ m', spanAt 64 m' (.loc rb rp) (if j = 0 then .null else da) (xs.take j) →
      m'.wf → m'.next = m.next + 2 → (∀ b, b < m.next → b ≠ rb → m'.val b = m.val b) → Q () m')
    (hf : f = (cxx_fn% yabil.utils.make_span in Cpp.yabil.bigint.arithmetic.mul_unsigned_karatsuba) := by rfl) :
    wp (f da (da.offset (j : Int)) (.loc rb rp)) Q E m := by
  subst hf
  have h := make_span_correct da xs m hwf hA 0 j (Nat.zero_le _) hj hxl rb rp old hold hsep Q E
    (fun m' hs hn hk => hq m' (by simpa [eq_comm] using hs) hk.wf hn hk.val)
  simpa using h

/-! ## `div_unsigned_recursive` -/

open OperatorPlusProofs CtorProofs AbsNegProofs AddAssignProofs BigIntMembers

/-- `utils::make_span(p, p)`: the empty span (null data pointer). Its two cells are freed again. -/
theorem make_span_self_correct {f : Ptr → Ptr → Ptr → CxxM Unit}
    (p : Ptr) (m : Mem) (hwf : m.wf) (rb : Nat) (rp : List Nat)
    (old : Val) (hold : m.read (.loc rb rp) = some old)
    (Q : Unit → Mem → Prop) (E : Exn → Mem → Prop)
    (hq : ∀ m', spanAt 64 m' (.loc rb rp) .null ([] : List (BitVec W)) →
      m'.wf → m'.next = m.next + 2 → (∀ b, b < m.next → b ≠ rb → m'.val b = m.val b) → Q () m')
    (hf : f = (cxx_fn% yabil.utils.make_span in Cpp.yabil.bigint.arithmetic.mul_unsigned_karatsuba) := by rfl) :
    wp (f p p (.loc rb rp)) Q E m := by
  subst hf
  cxx_unfold
  cxx_vcgen
  have hA0 : ∀ (v : Val) (M : Mem) b, b < M.next → (M.allocate v).val b = M.val b := by
    intro v M b hb; simp [Mem.val_allocate, show b ≠ M.next by cxx_omega]
  have hrb : rb < m.next := Mem.blk_lt_of_read hwf hold
  generalize hM2 : (m.allocate (Storable.toVal p)).allocate (Storable.toVal p) = M2
  have hM2n : M2.next = m.next + 2 := by rw [← hM2]; simp
  have hM2f : ∀ b, b < m.next → M2.val b = m.val b := fun b hb => by
    rw [← hM2, hA0 _ _ _ (by simp; cxx_omega), hA0 _ _ _ hb]
  have hM2wf : M2.wf := by rw [← hM2]; exact Mem.wf_allocate (Mem.wf_allocate hwf _) _
  have r0 : M2.read (.loc m.next []) = some (Storable.toVal p) := by
    rw [← hM2, Mem.read_of_val_eq (hA0 _ _ _ (by simp))]; simp [Mem.read_loc, Mem.val_allocate]
  have r1 : M2.read (.loc (m.allocate (Storable.toVal p)).next []) = some (Storable.toVal p) := by
    rw [← hM2]; simp [Mem.read_loc, Mem.val_allocate]
  refine ⟨_, r0, _, Storable.ofVal_toVal _, _, r1, _, Storable.ofVal_toVal _, ?_⟩
  rw [wp_ptrDiff_self]
  have hold2 : M2.read (.loc rb rp) = some old := by rw [Mem.read_of_val_eq (hM2f rb hrb)]; exact hold
  refine ⟨fun _ => ?_, fun h0 => absurd (by decide) h0⟩
  refine wp_span_ctor (α := BitVec W) rb rp M2 old hold2 _ _ (fun m' hs hc => ?_)
  have hf := hc.val_ne
  have hwf' := hc.wf hM2wf
  have hn' := hc.next_eq
  simp only [Mem.allocate_next, Mem.val_deallocate, show ¬(m.next = m.next + 1) by cxx_omega, ite_false]
  refine ⟨by rw [hf _ (by cxx_omega), ← hM2]; simp [Mem.val_allocate],
    by rw [hf _ (by cxx_omega), ← hM2]; simp [Mem.val_allocate],
    hq _ ?_ (Mem.wf_deallocate (Mem.wf_deallocate hwf' (by simp [hn', hM2n])) (by simp [hn', hM2n]))
      (by simp [hn', hM2n])
    (fun b hb hbr => ?_)⟩
  · refine spanAt_congr hs (fun b hb => ?_) (fun hp => by simp at hp)
    simp only [Ptr.block, Option.some.injEq] at hb; subst hb
    simp only [Mem.val_deallocate, show ¬(rb = m.next) by cxx_omega, show ¬(rb = m.next + 1) by cxx_omega, ite_false]
  · simp only [Mem.val_deallocate, show ¬(b = m.next) by cxx_omega, show ¬(b = m.next + 1) by cxx_omega, ite_false]
    rw [hf b hbr, hM2f b hb]

/-- `2 * k` of a small nonnegative `ptrdiff_t`: no overflow, the product's value. -/
theorem smul2 (K : BitVec 64) (kk : Nat) (hK : K.toInt = kk) (hk : kk < 2 ^ 60) :
    (2#64).smulOverflow K = false ∧ (2#64 * K).toInt = ((2 * kk : Nat) : Int) := by
  have h2 : (2#64).toInt = 2 := by decide
  constructor
  · simp only [BitVec.smulOverflow, h2, hK]
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
    constructor <;> cxx_omega
  · rw [BitVec.toInt_mul, h2, hK]
    rw [Int.bmod_eq_of_le (by cxx_omega) (by cxx_omega)]
    cxx_omega

/-- A span object in the block `c` survives a memory that keeps `c` and the blocks of its elements. -/
theorem span_keep {M M' : Mem} {c : Nat} {d : Ptr} {l : List (BitVec W)} (h : spanAt 64 M (.loc c []) d l)
    (hc : M'.val c = M.val c) (hd : 0 < l.length → ∀ b, d.block = some b → M'.val b = M.val b) :
    spanAt 64 M' (.loc c []) d l :=
  spanAt_congr h (fun b hb => by simp [Ptr.block] at hb; subst hb; exact hc) hd

theorem block_offset (p : Ptr) (k : Int) : (p.offset k).block = p.block := by
  cases p with
  | null => rfl
  | loc b path =>
    simp only [Ptr.offset]
    cases path.getLast? <;> rfl

/-- Normalize the block numbers `(M.allocate v).next`, `(M.deallocate b).next` (and the given equations). -/
syntax "nrm" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| nrm) => `(tactic| simp only [Mem.allocate_next, Mem.deallocate_next, Nat.add_assoc, Nat.reduceAdd])
  | `(tactic| nrm [$ids,*]) =>
    `(tactic| simp only [Mem.allocate_next, Mem.deallocate_next, Nat.add_assoc, Nat.reduceAdd, $ids,*])

/-- A vector object survives a memory with the same read of the object and the same blocks of its storage. -/
theorem vectorAt_of_read_eq {w : Nat} {M M' : Mem} {p : Ptr} {l : List Val} (h : vectorAt w M p l)
    (hr : M'.read p = M.read p) (hd : ∀ d, vectorData M p d → ∀ b, d.block = some b → M'.val b = M.val b) :
    vectorAt w M' p l := by
  obtain ⟨d, c, hrd, hle, hc, hs⟩ := h
  have hvd : vectorData M p d := by unfold vectorData; rw [Mem.read_field M p _ 0 hrd]; rfl
  refine ⟨d, c, by rw [hr]; exact hrd, hle, hc, ?_⟩
  rcases hs with h0 | ⟨b, rfl, hpb, hbv⟩
  · exact Or.inl h0
  · exact Or.inr ⟨b, rfl, hpb, by rw [hd _ hvd b rfl]; exact hbv⟩

/-- `~vector()` of an empty vector without storage and the free of its block. -/
theorem vdtor_empty {M : Mem} {t : Nat} (hwf : M.wf)
    (h : M.read (.loc t []) = some (.struct [.ptr .null, .bv 64 0, .bv 64 0]))
    (Q : Mem → Prop) (E : Exn → Mem → Prop)
    (hK : ∀ M', M'.wf → M'.next = M.next → (∀ b, b ≠ t → M'.val b = M.val b) → Q M') :
    wp (vector.dtor 64 (.loc t [])) (fun _ m' => (m'.val t).isSome = true ∧ Q (m'.deallocate t)) E M :=
  vdtor_free_temp hwf (vectorAt_empty_of_read h) Q E (fun M' h1 h2 h3 => hK M' h1 h2 (fun b hb => h3 b hb
      (fun d hd => by
    unfold vectorData at hd; rw [Mem.read_field _ _ _ 0 h] at hd; simp at hd; subst hd; simp [Ptr.block])))

/-- One half of the algorithm: `A' = (R·(U·T) + A0) − (Q·B0)·U` is `a − Q·(U·b)` for `a = A0 + U·T·A1`,
`b = B0 + T·B1` and `A1 = Q·B1 + R`; with `R < B1` and `A0 < U·T` it is below `U·b`. -/
theorem half_step (a A0 A1 b B0 B1 Q R T U : Nat) (ha : a = A0 + U * T * A1) (hb : b = B0 + T * B1)
    (hA1 : A1 = Q * B1 + R) (hR : R < B1) (hA0 : A0 < U * T) :
    ((R * (U * T) + A0 : Nat) : Int) - ((Q * B0 * U : Nat) : Int) = (a : Int) - ((Q * (U * b) : Nat) : Int) ∧
      ((R * (U * T) + A0 : Nat) : Int) - ((Q * B0 * U : Nat) : Int) < ((U * b : Nat) : Int) := by
  subst ha hb hA1
  constructor
  · push_cast; grind
  · have h1 : R * (U * T) + A0 < B1 * (U * T) := by
      have : (R + 1) * (U * T) ≤ B1 * (U * T) := Nat.mul_le_mul_right _ hR
      rw [Nat.succ_mul] at this; cxx_omega
    have h2 : B1 * (U * T) ≤ U * (B0 + T * B1) := by
      rw [Nat.mul_add]; have : B1 * (U * T) = U * (T * B1) := by grind
      cxx_omega
    have : (0 : Int) ≤ ((Q * B0 * U : Nat) : Int) := Int.natCast_nonneg _
    cxx_omega

/-- The correction loops: `A = a − q·D < D` stays so while `A < 0` gives `q − 1`, `A + D` (and `q > 0`). -/
theorem corr_step (a D q : Nat) (A : Int) (hA : A = (a : Int) - ((q * D : Nat) : Int)) (_hlt : A < D) (hneg : A < 0) :
    0 < q ∧ A + D = (a : Int) - (((q - 1) * D : Nat) : Int) ∧ A + D < D := by
  have hq : 0 < q := by
    rcases Nat.eq_zero_or_pos q with h | h
    · subst h; simp at hA; cxx_omega
    · exact h
  refine ⟨hq, ?_, by cxx_omega⟩
  rw [hA, Nat.sub_mul, Nat.one_mul, Int.natCast_sub (Nat.le_mul_of_pos_left _ hq)]
  cxx_omega

/-- The two halves together: `a = Q1·(P·b) + A'`, `A' = Q0·b + A''`, `A' < P·b`. -/
theorem combine (a b P Q1 Q0 A1 A2 : Nat) (h1 : a = Q1 * (P * b) + A1) (h2 : A1 = Q0 * b + A2) (hA1 : A1 < P * b) :
    Q0 < P ∧ a = (P * Q1 + Q0) * b + A2 := by
  have hQ0 : Q0 < P := by
    refine Classical.byContradiction fun h => ?_
    have : P * b ≤ Q0 * b := Nat.mul_le_mul_right _ (by cxx_omega)
    cxx_omega
  refine ⟨hQ0, ?_⟩
  subst h1 h2
  grind

theorem value_rep_append (n : Nat) (l : List (BitVec W)) : value (List.replicate n (0#W) ++ l) = 2 ^ (W * n) * value l := by
  rw [value_append, List.length_replicate,
    value_eq_zero_of_all_zero (List.replicate n (0#W)) (fun x hx => by rw [(List.mem_replicate.mp hx).2]; rfl)]
  simp

/-- The value of the vector at `p` (0 if there is none): the measure of the correction loops. -/
noncomputable def vecVal (M : Mem) (p : Ptr) : Nat := by
  classical
  exact if h : ∃ qs : List (BitVec W), vectorAt 64 M p (qs.map Storable.toVal) then value h.choose else 0

theorem vecVal_eq {M : Mem} {p : Ptr} {qs : List (BitVec W)} (h : vectorAt 64 M p (qs.map Storable.toVal)) :
    vecVal M p = value qs := by
  classical
  have hex : ∃ qs : List (BitVec W), vectorAt 64 M p (qs.map Storable.toVal) := ⟨qs, h⟩
  unfold vecVal
  rw [dif_pos hex]
  have e := congrArg (fun l => l.map (fun v => (Storable.ofVal v : Option (BitVec W))))
    (vectorAt_unique hex.choose_spec h)
  simp only [List.map_map, Function.comp_def, Storable.ofVal_toVal] at e
  have e2 := congrArg (fun l => l.map (fun o => o.getD (0#W))) e
  simp only [List.map_map, Function.comp_def, Option.getD_some, List.map_id'] at e2
  rw [e2]

theorem prod_lt (q d : List (BitVec W)) (k : Nat) :
    value q * (2 ^ (W * k) * value d) < 2 ^ (W * (q.length + k + d.length)) := by
  have h1 := value_lt q
  have h2 := value_lt d
  have h3 : 2 ^ (W * k) * value d < 2 ^ (W * k) * 2 ^ (W * d.length) := Nat.mul_lt_mul_of_pos_left h2 (Nat.two_pow_pos _)
  calc value q * (2 ^ (W * k) * value d) ≤ value q * (2 ^ (W * k) * 2 ^ (W * d.length)) :=
        Nat.mul_le_mul_left _ (Nat.le_of_lt h3)
    _ < 2 ^ (W * q.length) * (2 ^ (W * k) * 2 ^ (W * d.length)) :=
        Nat.mul_lt_mul_of_pos_right h1 (Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _))
    _ = 2 ^ (W * (q.length + k + d.length)) := by
        rw [← Nat.pow_add, ← Nat.pow_add, Nat.mul_add, Nat.mul_add, Nat.add_assoc]

/-- `utils::make_span(v.begin(), v.begin() + j)` for a vector `v` (possibly empty, without storage). -/
theorem vec_lo_span_correct {f : Ptr → Ptr → Ptr → CxxM Unit}
    (p d : Ptr) (zs : List (BitVec W)) (m : Mem) (hwf : m.wf)
    (hv : vectorAt 64 m p (zs.map Storable.toVal)) (hd : vectorData m p d) (j : Nat) (hj : j ≤ zs.length)
    (hzl : zs.length < 2 ^ 63) (rb : Nat) (rp : List Nat) (old : Val) (hold : m.read (.loc rb rp) = some old)
    (hsep : d.block ≠ some rb) (Q : Unit → Mem → Prop) (E : Exn → Mem → Prop)
    (hq : ∀ m', spanAt 64 m' (.loc rb rp) (if j = 0 then .null else d) (zs.take j) →
      m'.wf → m'.next = m.next + 2 → (∀ b, b < m.next → b ≠ rb → m'.val b = m.val b) → Q () m')
    (hf : f = (cxx_fn% yabil.utils.make_span in Cpp.yabil.bigint.arithmetic.mul_unsigned_karatsuba) := by rfl) :
    wp (f d (d.offset (j : Int)) (.loc rb rp)) Q E m := by
  subst hf
  by_cases hn : 0 < zs.length
  · exact make_span_begin_correct d zs m hwf (vectorAt_arrayAt hv hd hn) j hj hzl rb rp old hold hsep Q E hq
  · have hj0 : j = 0 := by cxx_omega
    subst hj0
    rw [show ((0 : Nat) : Int) = 0 from rfl, Ptr.offset_zero]
    exact make_span_self_correct d m hwf rb rp old hold Q E (fun m' hs hw hn' hf => hq m' (by simpa using hs) hw hn' hf)

/-- `utils::make_span(v.begin() + j, v.end())` for a vector `v` (possibly empty, without storage). -/
theorem vec_hi_span_correct {f : Ptr → Ptr → Ptr → CxxM Unit}
    (p d : Ptr) (zs : List (BitVec W)) (m : Mem) (hwf : m.wf)
    (hv : vectorAt 64 m p (zs.map Storable.toVal)) (hd : vectorData m p d) (j : Nat) (hj : j ≤ zs.length)
    (hzl : zs.length < 2 ^ 63) (rb : Nat) (rp : List Nat) (old : Val) (hold : m.read (.loc rb rp) = some old)
    (hsep : d.block ≠ some rb) (Q : Unit → Mem → Prop) (E : Exn → Mem → Prop)
    (hq : ∀ m', spanAt 64 m' (.loc rb rp) (if j = zs.length then .null else d.offset (j : Int)) (zs.drop j) →
      m'.wf → m'.next = m.next + 2 → (∀ b, b < m.next → b ≠ rb → m'.val b = m.val b) → Q () m')
    (hf : f = (cxx_fn% yabil.utils.make_span in Cpp.yabil.bigint.arithmetic.mul_unsigned_karatsuba) := by rfl) :
    wp (f (d.offset (j : Int)) (d.offset (zs.length : Int)) (.loc rb rp)) Q E m := by
  subst hf
  by_cases hn : 0 < zs.length
  · exact make_span_correct d zs m hwf (vectorAt_arrayAt hv hd hn) j zs.length hj (Nat.le_refl _) hzl rb rp old hold
      hsep Q E (fun m' hs hn' hk => hq m' (by rwa [List.take_of_length_le (by simp)] at hs) hk.wf hn' hk.val)
  · have hj0 : j = 0 := by cxx_omega
    have hz0 : zs.length = 0 := by cxx_omega
    subst hj0
    rw [hz0]
    exact make_span_self_correct _ m hwf rb rp old hold Q E (fun m' hs hw hn' hf => hq m' (by
      rw [List.length_eq_zero_iff.mp hz0]; simpa using hs) hw hn' hf)

/-- `~pair()` of a pair of two vectors at `(t, [])` (storages in different blocks), then the free of `t`. -/
theorem pair_dtor_free {M : Mem} {t : Nat} {l0 l1 : List Val} (hwf : M.wf)
    (h0 : vectorAt 64 M (.loc t ([] ++ [0])) l0) (h1 : vectorAt 64 M (.loc t ([] ++ [1])) l1)
    (hap : StorageApart M (.loc t ([] ++ [0])) (.loc t ([] ++ [1])))
    (Q : Mem → Prop) (E : Exn → Mem → Prop)
    (hK : ∀ M', M'.wf → M'.next = M.next →
      (∀ b, b ≠ t → (∀ d, vectorData M (.loc t ([] ++ [0])) d → d.block ≠ some b) →
        (∀ d, vectorData M (.loc t ([] ++ [1])) d → d.block ≠ some b) → M'.val b = M.val b) → Q M') :
    wp ((cxx_fn% std.pair.dtor "vector") (.loc t []))
      (fun _ m' => (m'.val t).isSome = true ∧ Q (m'.deallocate t)) E M := by
  obtain ⟨d0, hd0⟩ := vectorAt_data h0
  obtain ⟨d1, hd1⟩ := vectorAt_data h1
  have ht : t < M.next := by
    obtain ⟨_, _, hr, _⟩ := h0; obtain ⟨v, hv⟩ := read_of_read_append hr; exact Mem.blk_lt_of_read hwf hv
  cxx_unfold
  cxx_vcgen
  simp only [Ptr.field_loc]
  apply wp_vector_dtor hwf h1
  intro M1 hkM1 hn1 hp1
  have hf1 := hkM1.val_of_next_eq hwf hn1
  have hwf1 := hkM1.wf
  have hf1' : ∀ b, d1.block ≠ some b → M1.val b = M.val b := fun b hb =>
    hf1 b (fun d hd e => by rw [vectorData_unique hd hd1] at e; exact hb e)
  have hr0 : M1.read (.loc t ([] ++ [0])) = M.read (.loc t ([] ++ [0])) :=
    hp1 t ([] ++ [1]) rfl _ (by simp [PathDisjoint])
  have h0' : vectorAt 64 M1 (.loc t ([] ++ [0])) l0 := vectorAt_of_read_eq h0 hr0 (fun d hd b hb => by
    rw [vectorData_unique hd hd0] at hb; exact hf1' b (hap d0 d1 hd0 hd1 b hb))
  have hd0' : vectorData M1 (.loc t ([] ++ [0])) d0 := by
    unfold vectorData at hd0 ⊢
    simp only [Ptr.field_loc] at hd0 ⊢
    rw [hp1 t _ rfl _ (by simp [PathDisjoint])]; exact hd0
  apply wp_vector_dtor hwf1 h0'
  intro M2 hkM2 hn2 _
  have hf2 := hkM2.val_of_next_eq hwf1 hn2
  have hwf2 := hkM2.wf
  have hf2' : ∀ b, d0.block ≠ some b → M2.val b = M1.val b := fun b hb =>
    hf2 b (fun d hd e => by rw [vectorData_unique hd hd0'] at e; exact hb e)
  obtain ⟨_, _, hr, _⟩ := h0
  obtain ⟨v, hv⟩ := read_of_read_append hr
  refine ⟨by
      rw [hf2' t (vectorData_block_ne_self h0' hd0'), hf1' t (vectorData_block_ne_self h1 hd1)]
      exact Mem.val_isSome_of_read hv,
    hK _ (Mem.wf_deallocate hwf2 (by cxx_omega)) (by simp [hn2, hn1]) (fun b hbt h0b h1b => ?_)⟩
  rw [Mem.val_deallocate_ne hbt, hf2' b (h0b d0 hd0), hf1' b (h1b d1 hd1)]

/-- The values of the objects the function allocates, as `cxx_unfold_classes` writes them. -/
abbrev VEC : Val := .struct [.indeterminate, .indeterminate, .indeterminate]
abbrev SPN : Val := .struct [.indeterminate, .indeterminate]
abbrev PAIR : Val := .struct [VEC, VEC]
abbrev BIG : Val := .struct [VEC, .indeterminate]

/-- The post of the three division functions (as `div_unsigned_basecase_correct`'s). -/
abbrev DivPost (xs ys : List (BitVec W)) (rb : Nat) (rp : List Nat) (m : Mem) (m' : Mem) : Prop :=
  ∃ qs rs : List (BitVec W), vectorAt 64 m' (.loc rb (rp ++ [0])) (qs.map Storable.toVal) ∧
    vectorAt 64 m' (.loc rb (rp ++ [1])) (rs.map Storable.toVal) ∧
    value xs = value qs * value ys + value rs ∧ value rs < value ys ∧ Normalized qs ∧ m'.wf ∧ m.next ≤ m'.next ∧
    (∀ b, b < m.next → b ≠ rb → m'.val b = m.val b) ∧ rs.length ≤ ys.length ∧
    (∀ d, vectorData m' (.loc rb (rp ++ [0])) d → ∀ b, d.block = some b → m.next ≤ b) ∧
    (∀ d, vectorData m' (.loc rb (rp ++ [1])) d → ∀ b, d.block = some b → m.next ≤ b) ∧
    StorageApart m' (.loc rb (rp ++ [0])) (.loc rb (rp ++ [1]))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
/-- **`div_unsigned_recursive(a, b)`** (Algorithm 1.8 of Brent and Zimmermann, *Modern Computer Arithmetic*), for
`|a| ≤ 2 |b|`, a divisor `b` whose top limb has its top bit set, by strong induction on `|a|`: the `m < 2`
dispatch to `div_unsigned_basecase`, the split of `B` and `A`, the first recursive call on the top
`2k` limbs, `A' = R1 β^{2k} + A0 - Q1 B0 β^k`, the correction loop `while (A' < 0)`, the second recursive call on the
top limbs of `A'`, `A'' = R0 β^k + A'0 - Q0 B0`, its correction loop, `Q = Q1 β^k + Q0`, `remove_trailing_zeros`,
    the pair
and the destructors of the temporaries. The pair in `ret` holds `q` (normalized) and `r` with `a = q b + r`, `r < b`;
among the existing blocks only `ret`'s changes. -/
theorem div_unsigned_recursive_correct (N : Nat) :
    ∀ (sa da sb db : Ptr) (xs ys : List (BitVec W)) (rb : Nat) (rp : List Nat) (m : Mem), m.wf →
      spanAt 64 m sa da xs → spanAt 64 m sb db ys → xs.length ≤ N → xs.length < 2 ^ 55 → ys.length < 2 ^ 55 →
      ∀ (hbne : ys ≠ []), 2 ^ (W - 1) ≤ (ys.getLast hbne).toNat → xs.length ≤ 2 * ys.length →
      ∀ v0 v1 : Val, m.read (.loc rb rp) = some (.struct [v0, v1]) →
      wpOk (Cpp.yabil.bigint.arithmetic.div_unsigned_recursive sa sb (.loc rb rp))
          (fun _ m' => DivPost xs ys rb rp m m') m := by
  induction N using Nat.strongRecOn with
  | _ N ih =>
  intro sa da sb db xs ys rb rp m hwf ha hb hN hxl hyl hbne htop h2 v0 v1 hret
  have hpos : 0 < ys.length := List.length_pos_iff.mpr hbne
  have hlast : ys.getLast hbne = ys[ys.length - 1] := List.getLast_eq_getElem hbne
  rw [Cpp.yabil.bigint.arithmetic.div_unsigned_recursive]
  cxx_vcgen [span.empty, span.back]
  cxx_unfold_classes
  cxx_unfold_classes
  simp only [Mem.allocate_next, Mem.deallocate_next]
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
  rw [wp_span_size ha, wp_span_size hb]
  have hule : (BitVec.ofNat 64 xs.length).ule (2#64 * BitVec.ofNat 64 ys.length) = true := by
    simp only [BitVec.ule, decide_eq_true_eq, BitVec.toNat_mul, toNat_ofNat_lt (show xs.length < 2 ^ 64 by cxx_omega),
      toNat_ofNat_lt (show ys.length < 2 ^ 64 by cxx_omega)]
    have : (2#64).toNat = 2 := rfl
    rw [this, Nat.mod_eq_of_lt (by cxx_omega)]; cxx_omega
  simp only [hule]
  refine ⟨fun _ => ?_, fun h => by simp at h⟩
  rw [wp_span_size hb, wp_span_size ha]
  have hxi : (BitVec.ofNat 64 xs.length).toInt = xs.length := toInt_ofNat_small (by cxx_omega)
  have hyi : (BitVec.ofNat 64 ys.length).toInt = ys.length := toInt_ofNat_small (by cxx_omega)
  obtain ⟨hov, hmi⟩ := ssub_small (a := BitVec.ofNat 64 xs.length) (b := BitVec.ofNat 64 ys.length)
    (by cxx_omega) (by cxx_omega)
  refine ⟨hov, fun hlt => ?_, fun hge => ?_⟩
  · -- `m < 2`: `div_unsigned_basecase(a, b)`.
    exact div_unsigned_basecase_correct sa da sb db xs ys rb rp m hwf ha hb hxl hyl hbne htop v0 v1 hret
  have hm2 : 2 ≤ xs.length - ys.length ∧ ys.length + 2 ≤ xs.length := by
    have h := hge; simp only [BitVec.slt, decide_eq_true_eq, hmi, hxi, hyi] at h
    have : (2#64).toInt = 2 := by decide
    cxx_omega
  refine ⟨by decide, fun h => absurd h.2 (by decide), ?_⟩
  have hmI : (BitVec.ofNat 64 xs.length - BitVec.ofNat 64 ys.length).toInt = ((xs.length - ys.length : Nat) : Int) := by
    rw [hmi, hxi, hyi]; cxx_omega
  have hkI := sdiv2_toInt _ (by rw [hmI]; cxx_omega)
  generalize (BitVec.ofNat 64 xs.length - BitVec.ofNat 64 ys.length).sdiv 2#64 = K at hkI ⊢
  rw [hmI] at hkI
  obtain ⟨kk, hkk⟩ : ∃ kk : Nat, kk = (xs.length - ys.length) / 2 := ⟨_, rfl⟩
  have hKI : K.toInt = (kk : Int) := by rw [hkI, hkk]; cxx_omega
  have hA1 : ∀ (v : Val) (M : Mem) b, b < M.next → (M.allocate v).val b = M.val b := by
    intro v M b hb; simp [Mem.val_allocate, show b ≠ M.next by cxx_omega]
  -- `B0 = make_span(b.begin(), b.begin() + k)` in the span object at `m.next`.
  have hb1 : ∀ v, spanAt 64 (m.allocate v) sb db ys := fun v => spanAt_frame hb hwf (hA1 v m)
  rw [wp_span_begin (hb1 _), wp_span_begin (hb1 _)]
  refine ⟨_, by simp [Mem.read_loc, Mem.val_allocate], db, Storable.ofVal_toVal _, ?_⟩
  have hdbl : ∀ b, db.block = some b → b < m.next := arrayAt_blk_lt (hb.2.2 hpos) hwf
  have hdbA : ∀ M : Mem, (∀ b, b < m.next → M.val b = m.val b) → arrayAt M db ys := fun M hf =>
    arrayAt_congr (hb.2.2 hpos) (fun b hbb => hf b (hdbl b hbb))
  have hM2 : ∀ (v1 v2 : Val), ∀ b, b < m.next → ((m.allocate v1).allocate v2).val b = m.val b := fun v1 v2 b hb' => by
    rw [hA1 _ _ _ (by simp; cxx_omega), hA1 _ _ _ hb']
  rw [hKI, wp_ptrAdd_nat_arrayAt (hdbA _ (hM2 _ _)) kk (by cxx_omega)]
  refine make_span_begin_correct db ys _ (Mem.wf_allocate (Mem.wf_allocate hwf _) _) (hdbA _ (hM2 _ _)) kk (by cxx_omega)
    (by cxx_omega) m.next [] _
        (by rw [Mem.read_of_val_eq (hA1 _ _ _ (by simp))]; simp [Mem.read_loc, Mem.val_allocate]; try rfl)
    (fun e => by have := hdbl _ e; cxx_omega) _ _ (fun mB0 hB0 hwfB0 hnB0 hfB0 => ?_)
  -- Facts that hold in every memory keeping the caller's blocks (below `m.next`).
  have hsbK : ∀ M : Mem, (∀ b, b < m.next → M.val b = m.val b) → spanAt 64 M sb db ys :=
      fun M hM => spanAt_frame hb hwf hM
  have hsaK : ∀ M : Mem, (∀ b, b < m.next → M.val b = m.val b) → spanAt 64 M sa da xs :=
      fun M hM => spanAt_frame ha hwf hM
  have hdaK : ∀ M : Mem, (∀ b, b < m.next → M.val b = m.val b) → arrayAt M da xs := fun M hM =>
    arrayAt_congr (ha.2.2 (by cxx_omega)) (fun b hbb => hM b (arrayAt_blk_lt (ha.2.2 (by cxx_omega)) hwf b hbb))
  have hdal : ∀ b, da.block = some b → b < m.next := arrayAt_blk_lt (ha.2.2 (by cxx_omega)) hwf
  have hkk1 : 1 ≤ kk := by cxx_omega
  have hkkn : 2 * kk ≤ xs.length - ys.length := by cxx_omega
  have hnB0' : mB0.next = m.next + 4 := by simp only [Mem.allocate_next] at hnB0; cxx_omega
  have hfB0' : ∀ b, b < m.next + 2 → b ≠ m.next →
      mB0.val b = ((m.allocate (.struct [.indeterminate, .indeterminate])).allocate (Storable.toVal db)).val b :=
    fun b h1 h2 => hfB0 b (by simp; cxx_omega) h2
  have hOld0 : ∀ b, b < m.next → mB0.val b = m.val b := fun b hb => by rw [hfB0' b (by cxx_omega) (by cxx_omega), hM2 _ _ _ hb]
  refine ⟨by nrm; rw [hfB0' _ (by cxx_omega) (by cxx_omega)]; simp [Mem.val_allocate], ?_⟩
  nrm [hnB0']
  -- `B1 = make_span(b.begin() + k, b.end())` in the span object at `c1 = m.next + 4`.
  have hO1 : ∀ b, b < m.next → ((mB0.deallocate (m.next + 1)).allocate (.struct [.indeterminate,
      .indeterminate])).val b =
      m.val b := fun b hb => by rw [Mem.val_allocate_ne (by simp; cxx_omega), Mem.val_deallocate_ne (by cxx_omega), hOld0 b hb]
  rw [wp_span_begin (hsbK _ hO1)]
  refine ⟨_, by simp [Mem.read_loc, Mem.val_allocate], db, Storable.ofVal_toVal _, ?_⟩
  have hO1' : ∀ b, b < m.next → (((mB0.deallocate (m.next + 1)).allocate (.struct [.indeterminate,
      .indeterminate])).allocate
      (Storable.toVal db)).val b = m.val b := fun b hb => by rw [Mem.val_allocate_ne (by simp; cxx_omega), hO1 b hb]
  rw [wp_ptrAdd_nat_arrayAt (hdbA _ hO1') kk (by cxx_omega), wp_span_end (hsbK _ hO1')]
  refine make_span_correct db ys _ (Mem.wf_allocate (Mem.wf_allocate (Mem.wf_deallocate hwfB0 (by cxx_omega)) _) _)
    (hdbA _ hO1') kk ys.length (by cxx_omega) (Nat.le_refl _) (by cxx_omega) (m.next + 4) [] (.struct [.indeterminate,
        .indeterminate])
    (by simp [Mem.read_loc, Mem.val_allocate, hnB0']) (fun e => by have := hdbl _ e; cxx_omega) _ _
    (fun mB1 hB1 hnB1 hkB1 => ?_)
  have hwfB1 := hkB1.wf
  have hfB1 := hkB1.val
  -- `free __t22`; `A0 = make_span(a.begin(), a.begin() + 2 * k)` in the span object at `c2 = m.next + 8`.
  have hnB1' : mB1.next = m.next + 8 := by simp only [Mem.allocate_next, Mem.deallocate_next] at hnB1; cxx_omega
  have hfB1' : ∀ b, b < m.next + 6 → b ≠ m.next + 4 → mB1.val b = (((mB0.deallocate (m.next + 1)).allocate
      (.struct [.indeterminate, .indeterminate])).allocate (Storable.toVal db)).val b :=
    fun b h1 h2 => hfB1 b (by simp; cxx_omega) h2
  rw [if_neg (by cxx_omega), List.take_of_length_le (by simp)] at hB1
  have hOld1 : ∀ b, b < m.next → mB1.val b = m.val b := fun b hb => by
    rw [hfB1' b (by cxx_omega) (by cxx_omega), Mem.val_allocate_ne (by simp; cxx_omega), hO1 b hb]
  refine ⟨by nrm [hnB0']; rw [hfB1' _ (by cxx_omega) (by cxx_omega)]; simp [Mem.val_allocate, hnB0'], ?_⟩
  nrm [hnB0', hnB1']
  have hO2 : ∀ b, b < m.next → ((mB1.deallocate (m.next + 5)).allocate (.struct [.indeterminate,
      .indeterminate])).val b =
      m.val b := fun b hb => by rw [Mem.val_allocate_ne (by simp; cxx_omega), Mem.val_deallocate_ne (by cxx_omega), hOld1 b hb]
  rw [wp_span_begin (hsaK _ hO2), wp_span_begin (hsaK _ hO2)]
  refine ⟨_, by simp [Mem.read_loc, Mem.val_allocate], da, Storable.ofVal_toVal _, ?_⟩
  obtain ⟨hso, hsv⟩ := smul2 K kk hKI (by cxx_omega)
  have hO2' : ∀ b, b < m.next → (((mB1.deallocate (m.next + 5)).allocate (.struct [.indeterminate,
      .indeterminate])).allocate
      (Storable.toVal da)).val b = m.val b := fun b hb => by rw [Mem.val_allocate_ne (by simp; cxx_omega), hO2 b hb]
  refine ⟨hso, ?_⟩
  rw [hsv, wp_ptrAdd_nat_arrayAt (hdaK _ hO2') (2 * kk) (by cxx_omega)]
  refine make_span_begin_correct da xs _ (Mem.wf_allocate (Mem.wf_allocate (Mem.wf_deallocate hwfB1 (by cxx_omega)) _) _)
    (hdaK _ hO2') (2 * kk) (by cxx_omega) (by cxx_omega) (m.next + 8) [] (.struct [.indeterminate, .indeterminate])
    (by simp [Mem.read_loc, Mem.val_allocate, hnB1']) (fun e => by have := hdal _ e; cxx_omega) _ _
    (fun mA0 hA0 hwfA0 hnA0 hfA0 => ?_)
  -- `free __t28`; `A1 = make_span(a.begin() + 2 * k, a.end())` in the span object at `c3 = m.next + 12`.
  have hnA0' : mA0.next = m.next + 12 := by simp only [Mem.allocate_next, Mem.deallocate_next] at hnA0; cxx_omega
  have hfA0' : ∀ b, b < m.next + 10 → b ≠ m.next + 8 → mA0.val b = (((mB1.deallocate (m.next + 5)).allocate
      (.struct [.indeterminate, .indeterminate])).allocate (Storable.toVal da)).val b :=
    fun b h1 h2 => hfA0 b (by simp; cxx_omega) h2
  rw [if_neg (by cxx_omega)] at hA0
  have hOldA0 : ∀ b, b < m.next → mA0.val b = m.val b := fun b hb => by
    rw [hfA0' b (by cxx_omega) (by cxx_omega), Mem.val_allocate_ne (by simp; cxx_omega), hO2 b hb]
  refine ⟨by nrm [hnB1']; rw [hfA0' _ (by cxx_omega) (by cxx_omega)]; simp [Mem.val_allocate, hnB1'], ?_⟩
  nrm [hnB1', hnA0']
  have hO3 : ∀ b, b < m.next → ((mA0.deallocate (m.next + 9)).allocate (.struct [.indeterminate,
      .indeterminate])).val b =
      m.val b := fun b hb => by rw [Mem.val_allocate_ne (by simp; cxx_omega), Mem.val_deallocate_ne (by cxx_omega), hOldA0 b hb]
  rw [wp_span_begin (hsaK _ hO3)]
  refine ⟨_, by simp [Mem.read_loc, Mem.val_allocate], da, Storable.ofVal_toVal _, ?_⟩
  have hO3' : ∀ b, b < m.next → (((mA0.deallocate (m.next + 9)).allocate (.struct [.indeterminate,
      .indeterminate])).allocate
      (Storable.toVal da)).val b = m.val b := fun b hb => by rw [Mem.val_allocate_ne (by simp; cxx_omega), hO3 b hb]
  refine ⟨hso, ?_⟩
  rw [wp_ptrAdd_nat_arrayAt (hdaK _ hO3') (2 * kk) (by cxx_omega), wp_span_end (hsaK _ hO3')]
  refine make_span_correct da xs _ (Mem.wf_allocate (Mem.wf_allocate (Mem.wf_deallocate hwfA0 (by cxx_omega)) _) _)
    (hdaK _ hO3') (2 * kk) xs.length (by cxx_omega) (Nat.le_refl _) (by cxx_omega) (m.next + 12) []
    (.struct [.indeterminate, .indeterminate]) (by simp [Mem.read_loc, Mem.val_allocate, hnA0'])
    (fun e => by have := hdal _ e; cxx_omega) _ _ (fun mA1 hA1 hnA1 hkA1 => ?_)
  have hwfA1 := hkA1.wf
  have hfA1 := hkA1.val
  have hnA1' : mA1.next = m.next + 16 := by simp only [Mem.allocate_next, Mem.deallocate_next] at hnA1; cxx_omega
  have hfA1' : ∀ b, b < m.next + 14 → b ≠ m.next + 12 → mA1.val b = (((mA0.deallocate (m.next + 9)).allocate
      (.struct [.indeterminate, .indeterminate])).allocate (Storable.toVal da)).val b :=
    fun b h1 h2 => hfA1 b (by simp; cxx_omega) h2
  rw [if_neg (by cxx_omega), List.take_of_length_le (by simp)] at hA1
  have hOldA1 : ∀ b, b < m.next → mA1.val b = m.val b := fun b hb => by
    rw [hfA1' b (by cxx_omega) (by cxx_omega), Mem.val_allocate_ne (by simp; cxx_omega), hO3 b hb]
  refine ⟨by nrm [hnA0']; rw [hfA1' _ (by cxx_omega) (by cxx_omega)]; simp [Mem.val_allocate, hnA0'], ?_⟩
  nrm [hnB1', hnA0', hnA1']
  as_lemma
  -- The first recursive call: `div_unsigned_recursive(A1, B1)` into the pair `arg` at `m.next + 16`.
  have hO4 : ∀ b, b < m.next → ((mA1.deallocate (m.next + 13)).allocate PAIR).val b = m.val b := fun b hb => by
    rw [Mem.val_allocate_ne (by simp; cxx_omega), Mem.val_deallocate_ne (by cxx_omega), hOldA1 b hb]
  have hA1s : spanAt 64 ((mA1.deallocate (m.next + 13)).allocate PAIR) (.loc (m.next + 12) []) (da.offset ↑(2 * kk))
      (xs.drop (2 * kk)) := span_keep hA1 (by rw [Mem.val_allocate_ne (by simp; cxx_omega), Mem.val_deallocate_ne (by cxx_omega)])
    (fun _ b hbk => by
      rw [block_offset] at hbk; have := hdal b hbk
      rw [Mem.val_allocate_ne (by simp; cxx_omega), Mem.val_deallocate_ne (by cxx_omega)])
  have hB1s : spanAt 64 ((mA1.deallocate (m.next + 13)).allocate PAIR) (.loc (m.next + 4) []) (db.offset ↑kk)
      (ys.drop kk) := span_keep hB1 (by cxx_frame [hfA1', hfA0', hnA1', hnA0', hnB1'])
    (fun _ b hbk => by rw [block_offset] at hbk; rw [hO4 b (hdbl b hbk), hOld1 b (hdbl b hbk)])
  have hbne1 : ys.drop kk ≠ [] := by simp [List.drop_eq_nil_iff]; cxx_omega
  have htop1 : 2 ^ (W - 1) ≤ ((ys.drop kk).getLast hbne1).toNat := by rw [List.getLast_drop]; exact htop
  refine wp_consequence (fun _ M4 h4 => ?_) (fun _ _ h => h.elim)
    (ih (xs.drop (2 * kk)).length (by simp; cxx_omega) _ _ _ _ (xs.drop (2 * kk)) (ys.drop kk) (m.next + 16) [] _
      (Mem.wf_allocate (Mem.wf_deallocate hwfA1 (by cxx_omega)) _) hA1s hB1s (Nat.le_refl _)
      (by simp; cxx_omega) (by simp; cxx_omega) hbne1 htop1 (by simp; cxx_omega) VEC VEC
      (by simp [Mem.read_loc, Mem.val_allocate, hnA1']))
  obtain ⟨qs1, rs1, hq1, hr1, hval1, hrlt1, hnq1, hwf4, hn4, hf4, hrl1, hdq1, hdr1, hap1⟩ := h4
  simp only [Mem.allocate_next, Mem.deallocate_next, hnA1'] at hn4 hf4 hdq1 hdr1
  -- `R1 = shift_digits_left(R1, 2 * k)`: into the temporary vector `t39` at `M4.next` (span `t40` at `M4.next + 1`),
  -- moved into `arg.second`.
  have h2K : (2#64 * K).toNat = 2 * kk := by have := toNat_of_toInt_nonneg (2#64 * K) (by rw [hsv]; cxx_omega); cxx_omega
  have hK : K.toNat = kk := by have := toNat_of_toInt_nonneg K (by rw [hKI]; cxx_omega); cxx_omega
  obtain ⟨dr1, hdr1v⟩ := vectorAt_data hr1
  have hdr1b : ∀ b, dr1.block = some b → m.next + 17 ≤ b ∧ b < M4.next := fun b hb =>
    ⟨by have := hdr1 dr1 hdr1v b hb; cxx_omega, vectorData_blk_lt hr1 hdr1v hwf4 b hb⟩
  obtain ⟨dq1, hdq1v⟩ := vectorAt_data hq1
  have hdq1b : ∀ b, dq1.block = some b → m.next + 17 ≤ b ∧ b < M4.next := fun b hb =>
    ⟨by have := hdq1 dq1 hdq1v b hb; cxx_omega, vectorData_blk_lt hq1 hdq1v hwf4 b hb⟩
  have hM5 : ∀ b, b < M4.next → ((M4.allocate VEC).allocate SPN).val b = M4.val b := fun b hb => by
    rw [Mem.val_allocate_ne (by simp; cxx_omega), Mem.val_allocate_ne (Nat.ne_of_lt hb)]
  have hargM4 : m.next + 16 < M4.next := by cxx_omega
  have hr1_5 := vectorAt_frame hr1 hwf4 hM5
  have hdr1_5 : vectorData ((M4.allocate VEC).allocate SPN) (.loc (m.next + 16) ([] ++ [1])) dr1 :=
    vectorData_frame hdr1v (fun b hb => by simp [Ptr.block] at hb; subst hb; exact hM5 _ hargM4)
  refine wp_span_ctor_vector (M4.next + 1) [] _ rs1 _ hr1_5 SPN
    (by simp [Mem.read_loc, Mem.val_allocate]) (fun d hd e => by
      rw [vectorData_unique hd hdr1_5] at e; have := hdr1b _ e; cxx_omega) _ _ (fun m6 d6 hs6 hd6 hcm6 => ?_)
  have hf6 := hcm6.val_ne
  have hwf6 := hcm6.wf (Mem.wf_allocate (Mem.wf_allocate hwf4 _) _)
  have hn6 := hcm6.next_eq
  rw [vectorData_unique hd6 hdr1_5] at hs6
  simp only [Mem.allocate_next] at hn6
  refine ⟨hso, ?_⟩
  refine wp_consequence (fun _ m7 h7 => ?_) (fun _ _ h => h.elim)
    (shift_digits_left_correct (.loc (M4.next + 1) []) dr1 rs1 (2#64 * K) M4.next [] m6 hwf6 hs6 (by cxx_omega)
      (by rw [h2K]; simp at hrl1; cxx_omega) VEC
      (by rw [Mem.read_of_val_eq (hf6 _ (by cxx_omega))]; simp [Mem.read_loc, Mem.val_allocate])
      (by simp [Ptr.block]) (fun _ e => by have := hdr1b _ e; cxx_omega))
  obtain ⟨hv7, hwf7, hn7, hf7, hd7⟩ := h7
  rw [h2K] at hv7
  have hm7 : ∀ b, b < M4.next + 2 → b ≠ M4.next → b ≠ M4.next + 1 → m7.val b = M4.val b := fun b h1 h2 h3 => by
    rw [hf7 b (by cxx_omega) h2, hf6 b h3, hM5 b (by cxx_omega)]
  have hr1_7 : vectorAt 64 m7 (.loc (m.next + 16) ([] ++ [1])) (rs1.map Storable.toVal) :=
    vectorAt_congr hr1 hdr1v
        (fun b hb => by simp [Ptr.block] at hb; subst hb; exact hm7 _ (by cxx_omega) (by cxx_omega) (by cxx_omega))
      (fun b hb => by have := hdr1b b hb; exact hm7 _ (by cxx_omega) (by cxx_omega) (by cxx_omega))
  have hdr1_7 : vectorData m7 (.loc (m.next + 16) ([] ++ [1])) dr1 :=
    vectorData_frame hdr1v
        (fun b hb => by simp [Ptr.block] at hb; subst hb; exact hm7 _ (by cxx_omega) (by cxx_omega) (by cxx_omega))
  refine wp_vector_assign_move CxxTarget.stdImpl (m.next + 16) ([] ++ [1]) M4.next [] _ _ m7 hwf7 hr1_7 hv7 (by cxx_omega)
    (fun d hd e => by have := hd7 d hd _ e; cxx_omega)
    (fun d0 hd0 b hb => by
      rw [vectorData_unique hd0 hdr1_7] at hb; have := hdr1b b hb
      exact ⟨by cxx_omega, fun d hd e => by have := hd7 d hd _ e; cxx_omega⟩) _ _
    (fun m8 hv8 he8 hd8 hk8 hn8 hp8 _ => ?_)
  have hf8 := fun b h1 h2 h3 => hk8.val_of_next_eq hwf7 hn8 b ⟨h1, h2, h3⟩
  have hwf8 := hk8.wf
  replace hp8 := hp8.loc
  -- `~vector()` of the moved-from `t39`, frees of `t39`, `t40`: the memory `R10`.
  refine wp_consequence (fun _ m9 h9 => ?_) (fun _ _ h => h)
    (vdtor_empty hwf8 he8 (fun M' => M'.wf ∧ M'.next = m8.next ∧ ∀ b, b ≠ M4.next → M'.val b = m8.val b) _
      (fun M' a b c => ⟨a, b, c⟩))
  obtain ⟨his9, hwf9, hn9, hf9⟩ := h9
  have hm9n : m9.next = m7.next := by rw [← hn8]; simpa using hn9
  refine ⟨his9, ?_⟩
  generalize m9.deallocate M4.next = R9 at hwf9 hn9 hf9 ⊢
  have hR9t40 : R9.val (M4.next + 1) = m6.val (M4.next + 1) := by
    rw [hf9 _ (by cxx_omega), hf8 _ (by cxx_omega) (by cxx_omega) (fun d hd e => by
      rw [vectorData_unique hd hdr1_7] at e; have := hdr1b _ e; cxx_omega), hf7 _ (by cxx_omega) (by cxx_omega)]
  refine ⟨by rw [hR9t40]; exact Mem.val_isSome_of_read hs6.1, ?_⟩
  have hwf10 : (R9.deallocate (M4.next + 1)).wf := Mem.wf_deallocate hwf9 (by cxx_omega)
  generalize hR10 : R9.deallocate (M4.next + 1) = R10 at hwf10 ⊢
  have hn10 : R10.next = m7.next := by rw [← hR10]; simp [hn9, hn8]
  nrm [hm9n]
  have hR10f : ∀ b, b ≠ M4.next → b ≠ M4.next + 1 → R10.val b = m8.val b := fun b h1 h2 => by
    rw [← hR10, Mem.val_deallocate_ne h2, hf9 b h1]
  -- What the rest of the function keeps: the spans and the caller's blocks below `m.next + 16` (as in `M3`), `arg`.
  have hm8_7 : ∀ b, b ≠ m.next + 16 → b ≠ M4.next → dr1.block ≠ some b → m8.val b = m7.val b := fun b h1 h2 h3 =>
    hf8 b h1 h2 (fun d hd e => by rw [vectorData_unique hd hdr1_7] at e; exact h3 e)
  have hLow10 : ∀ b, b < m.next + 16 → R10.val b = ((mA1.deallocate (m.next + 13)).allocate PAIR).val b :=
      fun b hb => by
    rw [hR10f b (by cxx_omega) (by cxx_omega), hm8_7 b (by cxx_omega) (by cxx_omega) (fun e => by have := hdr1b _ e; cxx_omega),
      hm7 b (by cxx_omega) (by cxx_omega) (by cxx_omega), hf4 b (by cxx_omega) (by cxx_omega)]
  have hB0s3 : spanAt 64 ((mA1.deallocate (m.next + 13)).allocate PAIR) (.loc m.next []) db (ys.take kk) := by
    have h := hB0; rw [if_neg (by cxx_omega)] at h
    exact span_keep h (by cxx_frame [hfA1', hfA0', hfB1', hnA1', hnA0', hnB1', hnB0'])
      (fun _ b hbk => by rw [hO4 b (hdbl b hbk), hOld0 b (hdbl b hbk)])
  have hA0s3 : spanAt 64 ((mA1.deallocate (m.next + 13)).allocate PAIR) (.loc (m.next + 8) []) da (xs.take (2 * kk)) :=
    span_keep hA0 (by cxx_frame [hfA1', hnA1', hnA0'])
      (fun _ b hbk => by rw [hO4 b (hdal b hbk), hOldA0 b (hdal b hbk)])
  have hKeep : ∀ M : Mem, (∀ b, b < m.next + 16 → M.val b = ((mA1.deallocate (m.next + 13)).allocate PAIR).val b) →
      (∀ b, b < m.next → M.val b = m.val b) ∧ spanAt 64 M (.loc m.next []) db (ys.take kk) ∧
      spanAt 64 M (.loc (m.next + 4) []) (db.offset ↑kk) (ys.drop kk) ∧
      spanAt 64 M (.loc (m.next + 8) []) da (xs.take (2 * kk)) := fun M hM =>
    ⟨fun b hb => by rw [hM b (by cxx_omega), hO4 b hb],
     span_keep hB0s3 (hM _ (by cxx_omega)) (fun _ b hbk => hM b (by have := hdbl b hbk; cxx_omega)),
     span_keep hB1s (hM _ (by cxx_omega))
         (fun _ b hbk => by rw [block_offset] at hbk; exact hM b (by have := hdbl b hbk; cxx_omega)),
     span_keep hA0s3 (hM _ (by cxx_omega)) (fun _ b hbk => hM b (by have := hdal b hbk; cxx_omega))⟩
  -- `arg` in `R10`: `first` holds `Q1`, `second` holds `R1` shifted by `2k` limbs (storage `dsh`).
  obtain ⟨dsh, hdsh7⟩ := vectorAt_data hv7
  have hdshb : ∀ b, dsh.block = some b → M4.next + 2 ≤ b ∧ b < m7.next := fun b hb =>
    ⟨by have := hd7 dsh hdsh7 b hb; cxx_omega, vectorData_blk_lt hv7 hdsh7 hwf7 b hb⟩
  have hdsh8 := hd8 dsh hdsh7
  have hargR10 : R10.val (m.next + 16) = m8.val (m.next + 16) := hR10f _ (by cxx_omega) (by cxx_omega)
  have hsh10 : vectorAt 64 R10 (.loc (m.next + 16) ([] ++ [1]))
      ((List.replicate (2 * kk) (0#W) ++ rs1).map Storable.toVal) :=
    vectorAt_congr hv8 hdsh8 (fun b hb => by simp [Ptr.block] at hb; subst hb; exact hargR10)
      (fun b hb => by have := hdshb b hb; exact hR10f b (by cxx_omega) (by cxx_omega))
  have hdsh10 : vectorData R10 (.loc (m.next + 16) ([] ++ [1])) dsh :=
    vectorData_frame hdsh8 (fun b hb => by simp [Ptr.block] at hb; subst hb; exact hargR10)
  have hq1_10 : vectorAt 64 R10 (.loc (m.next + 16) ([] ++ [0])) (qs1.map Storable.toVal) := by
    refine vectorAt_of_read_eq hq1 ?_ (fun d hd b hb => ?_)
    · rw [Mem.read_of_val_eq hargR10, hp8 _ (by simp [PathDisjoint]),
        Mem.read_of_val_eq (hm7 _ (by cxx_omega) (by cxx_omega) (by cxx_omega))]
    · rw [vectorData_unique hd hdq1v] at hb
      have := hdq1b b hb
      rw [hR10f b (by cxx_omega) (by cxx_omega), hm8_7 b (by cxx_omega) (by cxx_omega) (hap1 dq1 dr1 hdq1v hdr1v b hb),
        hm7 b (by cxx_omega) (by cxx_omega) (by cxx_omega)]
  have hdq1_10 : vectorData R10 (.loc (m.next + 16) ([] ++ [0])) dq1 := by
    unfold vectorData at hdq1v ⊢
    simp only [Ptr.field_loc] at hdq1v ⊢
    rw [Mem.read_of_val_eq hargR10, hp8 _ (by simp [PathDisjoint]),
      Mem.read_of_val_eq (hm7 _ (by cxx_omega) (by cxx_omega) (by cxx_omega))]
    exact hdq1v
  as_lemma
  -- `A_prim` at `P = m7.next`; `BigInt{add_unsigned(R1, A0)}`: `t44` at `P + 1`, `t45` at `P + 2`, span `t46` at `P +
  -- 3`.
  have hR10n : R10.next = m7.next := hn10
  have hM6a : ∀ b, b < m7.next → ((((R10.allocate BIG).allocate BIG).allocate VEC).allocate SPN).val b = R10.val b :=
    fun b hb => by
      rw [Mem.val_allocate_ne (by simp; cxx_omega), Mem.val_allocate_ne (by simp; cxx_omega), Mem.val_allocate_ne (by simp; cxx_omega),
        Mem.val_allocate_ne (by cxx_omega)]
  have hwf6a : ((((R10.allocate BIG).allocate BIG).allocate VEC).allocate SPN).wf :=
    Mem.wf_allocate (Mem.wf_allocate (Mem.wf_allocate (Mem.wf_allocate hwf10 _) _) _) _
  have hargb : m.next + 16 < m7.next := by cxx_omega
  refine wp_span_ctor_vector (m7.next + 3) [] _ _ _
    (vectorAt_frame hsh10 hwf10 (fun b hb => hM6a b (by cxx_omega))) SPN
    (by simp [Mem.read_loc, Mem.val_allocate, hR10n]) (fun d hd e => by
      have hd' : vectorData R10 (.loc (m.next + 16) ([] ++ [1])) d :=
        vectorData_frame hd (fun b hb => by simp [Ptr.block] at hb; subst hb; exact (hM6a _ hargb).symm)
      rw [vectorData_unique hd' hdsh10] at e; have := hdshb _ e; cxx_omega) _ _
    (fun m61 d61 hs61 hd61 hcm61 => ?_)
  have hf61 := hcm61.val_ne
  have hwf61 := hcm61.wf hwf6a
  have hn61 := hcm61.next_eq
  have hd61' : vectorData R10 (.loc (m.next + 16) ([] ++ [1])) d61 :=
    vectorData_frame hd61 (fun b hb => by simp [Ptr.block] at hb; subst hb; exact (hM6a _ hargb).symm)
  rw [vectorData_unique hd61' hdsh10] at hs61
  simp only [Mem.allocate_next, hR10n] at hn61
  have hm61 : ∀ b, b < m7.next → m61.val b = R10.val b := fun b hb => by rw [hf61 b (by cxx_omega), hM6a b hb]
  have hK61 := hKeep m61 (fun b hb => by rw [hm61 b (by cxx_omega), hLow10 b hb])
  refine wp_consequence (fun _ m62 h62 => ?_) (fun _ _ h => h.elim)
    (add_unsigned_correct (.loc (m7.next + 3) []) (.loc (m.next + 8) []) dsh da _ _ (m7.next + 2) [] m61 hwf61 hs61
      hK61.2.2.2 VEC (by rw [Mem.read_of_val_eq (hf61 _ (by cxx_omega))]; simp [Mem.read_loc, Mem.val_allocate, hR10n])
      (by simp at hrl1 ⊢; cxx_omega) (by simp; cxx_omega) (by simp [Ptr.block]) (by simp [Ptr.block]; cxx_omega)
      (fun _ e => by have := hdshb _ e; cxx_omega) (fun _ e => by have := hdal _ e; cxx_omega))
  obtain ⟨zA, hzA62, hzAl, hzAv, hk62, hfr62⟩ := h62
  have hwf62 := hk62.wf
  have hn62 := hk62.next_le
  have hf62 := hk62.val
  simp only [hn61] at hn62 hf62 hfr62
  obtain ⟨dzA, hdzA⟩ := vectorAt_data hzA62
  have hdzAb : ∀ b, dzA.block = some b → m7.next + 4 ≤ b ∧ b < m62.next := fun b hb =>
    ⟨hfr62 dzA hdzA b hb, vectorData_blk_lt hzA62 hdzA hwf62 b hb⟩
  refine wp_consequence (fun _ m63 h63 => ?_) (fun _ _ h => h.elim)
    (ctor_vector_sign_correct (m7.next + 1) [] (m7.next + 2) [] zA 0#8 m62 hwf62 VEC .indeterminate
      (by rw [Mem.read_of_val_eq (hf62 _ (by cxx_omega) (by cxx_omega)), Mem.read_of_val_eq (hf61 _ (by cxx_omega))]
          simp [Mem.read_loc, Mem.val_allocate, hR10n])
      hzA62 (by cxx_omega) (fun d hd e => by rw [vectorData_unique hd hdzA] at e; have := hdzAb _ e; cxx_omega))
  obtain ⟨y44, hy44v, hy44s, hy44val, hy44n, he63, hk63, hd63⟩ := h63
  have hwf63 := hk63.wf
  have hn63 := hk63.next_le
  have hf63 := movedBlocks_val hk63
  have hy44s' : m63.read (.loc (m7.next + 1) ([] ++ [1])) = some (.bv 8 0) := by rw [hy44s]; split <;> rfl
  have hy44 : bigIntAt m63 (m7.next + 1) [] y44 0 := ⟨hy44v, hy44s'⟩
  -- `BigInt{shift_digits_left(mul_unsigned_karatsuba(Q1, B0), k)}`: `t50` at `Q3 = m63.next`, `t51` at `Q3 + 1`,
  -- span `t52` at `Q3 + 2`, `t53` at `Q3 + 3`, span `t54` at `Q3 + 4`; then `A_prim = t44 - t50`.
  have hdy44 : ∀ d, vectorData m63 (.loc (m7.next + 1) ([] ++ [0])) d → ∀ b, d.block = some b → m7.next + 4 ≤ b ∧
      b < m63.next :=
    fun d hd b hb => ⟨by
      obtain ⟨d', hd'⟩ := vectorAt_data hzA62
      have := hd63 d' hd'
      rw [vectorData_unique hd this] at hb; exact (hdzAb b (by rw [vectorData_unique hd' hdzA] at hb; exact hb)).1,
      vectorData_blk_lt hy44v hd hwf63 b hb⟩
  have hP63 : ∀ b, b < m7.next → m63.val b = R10.val b := fun b hb => by
    rw [hf63 b (by cxx_omega) (by cxx_omega) (by cxx_omega)
        (fun d hd e => by rw [vectorData_unique hd hdzA] at e; have := hdzAb _ e; cxx_omega),
      hf62 b (by cxx_omega) (by cxx_omega), hm61 b hb]
  have hM7a : ∀ b, b < m63.next →
      (((((m63.allocate BIG).allocate VEC).allocate SPN).allocate VEC).allocate SPN).val b = m63.val b := fun b hb => by
    rw [Mem.val_allocate_ne (by simp; cxx_omega), Mem.val_allocate_ne (by simp; cxx_omega), Mem.val_allocate_ne (by simp; cxx_omega),
      Mem.val_allocate_ne (by simp; cxx_omega), Mem.val_allocate_ne (by cxx_omega)]
  have hwf7a : (((((m63.allocate BIG).allocate VEC).allocate SPN).allocate VEC).allocate SPN).wf :=
    Mem.wf_allocate (Mem.wf_allocate (Mem.wf_allocate (Mem.wf_allocate (Mem.wf_allocate hwf63 _) _) _) _) _
  have hn63' : m7.next + 4 ≤ m63.next := by cxx_omega
  have hq1_7a := vectorAt_frame hq1_10 hwf10 (fun b hb => by rw [hM7a b (by cxx_omega), hP63 b (by cxx_omega)])
  refine wp_span_ctor_vector (m63.next + 4) [] _ qs1 _ hq1_7a SPN (by simp [Mem.read_loc, Mem.val_allocate])
    (fun d hd e => by
      have hd' : vectorData R10 (.loc (m.next + 16) ([] ++ [0])) d := vectorData_frame hd (fun b hb => by
        simp [Ptr.block] at hb; subst hb; rw [hM7a _ (by cxx_omega), hP63 _ (by cxx_omega)])
      rw [vectorData_unique hd' hdq1_10] at e; have := hdq1b _ e; cxx_omega) _ _
    (fun m71 d71 hs71 hd71 hcm71 => ?_)
  have hf71 := hcm71.val_ne
  have hwf71 := hcm71.wf hwf7a
  have hn71 := hcm71.next_eq
  have hd71' : vectorData R10 (.loc (m.next + 16) ([] ++ [0])) d71 := vectorData_frame hd71 (fun b hb => by
    simp [Ptr.block] at hb; subst hb; rw [hM7a _ (by cxx_omega), hP63 _ (by cxx_omega)])
  rw [vectorData_unique hd71' hdq1_10] at hs71
  simp only [Mem.allocate_next] at hn71
  have hm71 : ∀ b, b < m63.next → m71.val b = m63.val b := fun b hb => by rw [hf71 b (by cxx_omega), hM7a b hb]
  have hK71 := hKeep m71 (fun b hb => by rw [hm71 b (by cxx_omega), hP63 b (by cxx_omega), hLow10 b hb])
  have hBpos : 0 < value (ys.drop kk) := by
    have := pow_le_val (ys.drop kk) (by
      unfold Normalized; rw [List.getLast?_eq_some_getLast hbne1]; intro h; simp only [Option.some.injEq] at h
      rw [h] at htop1; have := Nat.two_pow_pos (W - 1); simp at htop1 <;> cxx_omega) hbne1
    have := Nat.two_pow_pos (W * ((ys.drop kk).length - 1)); cxx_omega
  have hq1l : qs1.length ≤ (xs.drop (2 * kk)).length := by
    refine length_le_of_value_lt_pow qs1 hnq1 _ (Nat.lt_of_le_of_lt ?_ (value_lt (xs.drop (2 * kk))))
    rw [hval1]; exact Nat.le_trans (Nat.le_mul_of_pos_right _ hBpos) (Nat.le_add_right _ _)
  refine wp_consequence (fun _ m72 h72 => ?_) (fun _ _ h => h.elim)
    (mul_unsigned_karatsuba_correct (max qs1.length kk) (by simp at hq1l; cxx_omega) _ _ dq1 db qs1 (ys.take kk)
      (m63.next + 3) [] m71 hwf71 hs71 hK71.2.1 (by simp; cxx_omega) VEC
      (by rw [Mem.read_of_val_eq (hf71 _ (by cxx_omega))]; simp [Mem.read_loc, Mem.val_allocate])
      (by simp [Ptr.block]) (by simp [Ptr.block]; cxx_omega)
      (fun _ e => by have := hdq1b _ e; cxx_omega) (fun _ e => by have := hdbl _ e; cxx_omega))
  obtain ⟨zP, hzP72, hzPl, hzPv, hk72, hfr72⟩ := h72
  have hwf72 := hk72.wf
  have hn72 := hk72.next_le
  have hf72 := hk72.val
  simp only [hn71] at hn72 hf72 hfr72
  obtain ⟨dzP, hdzP⟩ := vectorAt_data hzP72
  have hdzPb : ∀ b, dzP.block = some b → m63.next + 5 ≤ b ∧ b < m72.next := fun b hb =>
    ⟨hfr72 dzP hdzP b hb, vectorData_blk_lt hzP72 hdzP hwf72 b hb⟩
  refine wp_span_ctor_vector (m63.next + 2) [] _ zP m72 hzP72 SPN
    (by rw [Mem.read_of_val_eq (hf72 _ (by cxx_omega) (by cxx_omega)), Mem.read_of_val_eq (hf71 _ (by cxx_omega))]
        simp [Mem.read_loc, Mem.val_allocate])
    (fun d hd e => by rw [vectorData_unique hd hdzP] at e; have := hdzPb _ e; cxx_omega) _ _
    (fun m73 d73 hs73 hd73 hcm73 => ?_)
  have hf73 := hcm73.val_ne
  have hwf73 := hcm73.wf hwf72
  have hn73 := hcm73.next_eq
  rw [vectorData_unique hd73 hdzP] at hs73
  refine wp_consequence (fun _ m74 h74 => ?_) (fun _ _ h => h.elim)
    (shift_digits_left_correct (.loc (m63.next + 2) []) dzP zP K (m63.next + 1) [] m73 hwf73 hs73 (by cxx_omega)
      (by rw [hK]; simp at hzPl hq1l; cxx_omega) VEC
      (by rw [Mem.read_of_val_eq (hf73 _ (by cxx_omega)), Mem.read_of_val_eq (hf72 _ (by cxx_omega) (by cxx_omega)),
            Mem.read_of_val_eq (hf71 _ (by cxx_omega))]
          simp [Mem.read_loc, Mem.val_allocate])
      (by simp [Ptr.block]) (fun _ e => by have := hdzPb _ e; cxx_omega))
  obtain ⟨hv74, hwf74, hn74, hf74, hd74⟩ := h74
  rw [hK] at hv74
  obtain ⟨d74, hd74v⟩ := vectorAt_data hv74
  have hd74b : ∀ b, d74.block = some b → m73.next ≤ b ∧ b < m74.next := fun b hb =>
    ⟨hd74 d74 hd74v b hb, vectorData_blk_lt hv74 hd74v hwf74 b hb⟩
  refine wp_consequence (fun _ m75 h75 => ?_) (fun _ _ h => h.elim)
    (ctor_vector_sign_correct (m63.next) [] (m63.next + 1) [] _ 0#8 m74 hwf74 VEC .indeterminate
      (by rw [Mem.read_of_val_eq (hf74 _ (by cxx_omega) (by cxx_omega)), Mem.read_of_val_eq (hf73 _ (by cxx_omega)),
            Mem.read_of_val_eq (hf72 _ (by cxx_omega) (by cxx_omega)), Mem.read_of_val_eq (hf71 _ (by cxx_omega))]
          simp [Mem.read_loc, Mem.val_allocate])
      hv74 (by cxx_omega) (fun d hd e => by rw [vectorData_unique hd hd74v] at e; have := hd74b _ e; cxx_omega))
  obtain ⟨y50, hy50v, hy50s, hy50val, hy50n, he75, hk75, hd75⟩ := h75
  have hwf75 := hk75.wf
  have hn75 := hk75.next_le
  have hf75 := movedBlocks_val hk75
  have hy50s' : m75.read (.loc m63.next ([] ++ [1])) = some (.bv 8 0) := by rw [hy50s]; split <;> rfl
  have hlow75 : ∀ b, b < m63.next → m75.val b = m63.val b := fun b hb => by
    rw [hf75 b (by cxx_omega) (by cxx_omega) (by cxx_omega)
        (fun d hd e => by rw [vectorData_unique hd hd74v] at e; have := hd74b _ e; cxx_omega),
      hf74 b (by cxx_omega) (by cxx_omega), hf73 b (by cxx_omega), hf72 b (by cxx_omega) (by cxx_omega), hm71 b hb]
  have hx75 : bigIntAt m75 (m7.next + 1) [] y44 0 :=
    bigIntAt_congr hy44 (hlow75 _ (by cxx_omega)) (fun d hd b hb => hlow75 b (hdy44 d hd b hb).2)
  have hy75 : bigIntAt m75 m63.next [] y50 0 := ⟨hy50v, hy50s'⟩
  have hd50 := hd75 d74 hd74v
  have hzAlt : zA.length < 2 ^ 58 := by rw [hzAl]; simp at hrl1 ⊢; cxx_omega
  have hy44l : y44.length < 2 ^ 59 := by
    have := length_le_of_value_lt_pow y44 hy44n zA.length (by rw [hy44val]; exact value_lt zA); cxx_omega
  have hy50l : y50.length < 2 ^ 59 := by
    have := length_le_of_value_lt_pow y50 hy50n _ (by rw [hy50val]; exact value_lt _)
    simp at this hzPl hq1l; cxx_omega
  refine wp_consequence (fun _ m76 h76 => ?_) (fun _ _ h => h.elim)
    (operator_minus_correct (m7.next + 1) [] m63.next [] m7.next [] y44 y50 0 0 m75 hwf75 hx75 hy75 hy44n hy50n
      (Or.inl rfl) (Or.inl rfl) hy44l hy50l VEC .indeterminate
      (by rw [Mem.read_of_val_eq (hlow75 _ (by cxx_omega)), Mem.read_of_val_eq (hf63 _ (by cxx_omega) (by cxx_omega) (by cxx_omega)
            (fun d hd e => by rw [vectorData_unique hd hdzA] at e; have := hdzAb _ e; cxx_omega)),
            Mem.read_of_val_eq (hf62 _ (by cxx_omega) (by cxx_omega)), Mem.read_of_val_eq (hf61 _ (by cxx_omega))]
          simp [Mem.read_loc, Mem.val_allocate, hR10n])
      (by cxx_omega) (by cxx_omega) (Or.inl (by cxx_omega))
      (fun d hd e => by
        have hd' : vectorData m63 (.loc (m7.next + 1) ([] ++ [0])) d := vectorData_frame hd (fun b hb => by
          simp [Ptr.block] at hb; subst hb; exact (hlow75 _ (by cxx_omega)).symm)
        have := hdy44 d hd' _ e; cxx_omega)
      (fun d hd e => by rw [vectorData_unique hd hd50] at e; have := hd74b _ e; cxx_omega))
  obtain ⟨zAp, sAp, hAp76, hApw, hApv, hx76, hy76, hk76, hfr76⟩ := h76
  have hwf76 := hk76.wf
  have hn76 := hk76.next_le
  have hf76 := hk76.val
  -- The destructors of the temporaries: `t50`, `t51`, `t52`, `t53`, `t54`, `t44`, `t45`, `t46`.
  refine wp_consequence (fun _ m' h => ?_) (fun _ _ h => h) (dtor_free_temp hwf76 hy76
    (fun d hd e => by
      have hd' : vectorData m75 (.loc m63.next ([] ++ [0])) d := vectorData_frame hd (fun b hb => by
        simp [Ptr.block] at hb; subst hb; exact (hf76 _ (by cxx_omega) (by cxx_omega)).symm)
      rw [vectorData_unique hd' hd50] at e; have := hd74b _ e; cxx_omega)
    (fun M' => M'.wf ∧ M'.next = m76.next ∧ ∀ b, b ≠ m63.next →
      (∀ d, vectorData m76 (.loc m63.next ([] ++ [0])) d → d.block ≠ some b) → M'.val b = m76.val b) _
    (fun M' h1 h2 h3 => ⟨h1, h2, h3⟩))
  obtain ⟨his81, hwf81, hn81, hf81⟩ := h
  refine ⟨his81, ?_⟩
  generalize m'.deallocate m63.next = R81 at hwf81 hn81 hf81 ⊢
  have hd50_76 : vectorData m76 (.loc m63.next ([] ++ [0])) d74 := vectorData_frame hd50 (fun b hb => by
    simp [Ptr.block] at hb; subst hb; exact hf76 _ (by cxx_omega) (by cxx_omega))
  have hf81' : ∀ b, b ≠ m63.next → d74.block ≠ some b → R81.val b = m76.val b := fun b h1 h2 =>
    hf81 b h1 (fun d hd e => by rw [vectorData_unique hd hd50_76] at e; exact h2 e)
  -- `t51` was moved from: empty, no storage.
  have he81 : R81.read (.loc (m63.next + 1) []) = some (.struct [.ptr .null, .bv 64 0, .bv 64 0]) := by
    rw [Mem.read_of_val_eq (hf81' _ (by cxx_omega) (fun e => by have := hd74b _ e; cxx_omega)),
      Mem.read_of_val_eq (hf76 _ (by cxx_omega) (by cxx_omega))]; exact he75
  refine wp_consequence (fun _ m' h => ?_) (fun _ _ h => h)
    (vdtor_empty hwf81 he81 (fun M' => M'.wf ∧ M'.next = R81.next ∧ ∀ b, b ≠ m63.next + 1 → M'.val b = R81.val b) _
      (fun M' a b c => ⟨a, b, c⟩))
  obtain ⟨his82, hwf82, hn82, hf82⟩ := h
  refine ⟨his82, ?_⟩
  generalize m'.deallocate (m63.next + 1) = R82 at hwf82 hn82 hf82 ⊢
  -- `free t52`: the span holds `zP`'s view, written in `m73`.
  have hR82v : ∀ b, b ≠ m63.next → b ≠ m63.next + 1 → d74.block ≠ some b → R82.val b = m76.val b := fun b h1 h2 h3 => by
    rw [hf82 b h2, hf81' b h1 h3]
  refine ⟨by
      rw [hR82v _ (by cxx_omega) (by cxx_omega) (fun e => by have := hd74b _ e; cxx_omega), hf76 _ (by cxx_omega) (by cxx_omega),
        hf75 _ (by cxx_omega) (by cxx_omega) (by cxx_omega)
            (fun d hd e => by rw [vectorData_unique hd hd74v] at e; have := hd74b _ e; cxx_omega),
        hf74 _ (by cxx_omega) (by cxx_omega)]
      exact Mem.val_isSome_of_read hs73.1, ?_⟩
  have hwf83 : (R82.deallocate (m63.next + 2)).wf := Mem.wf_deallocate hwf82 (by cxx_omega)
  generalize hR83 : R82.deallocate (m63.next + 2) = R83 at hwf83 ⊢
  have hR83v : ∀ b, b ≠ m63.next → b ≠ m63.next + 1 → b ≠ m63.next + 2 → d74.block ≠ some b → R83.val b = m76.val b :=
    fun b h1 h2 h3 h4 => by rw [← hR83, Mem.val_deallocate_ne h3, hR82v b h1 h2 h4]
  have hn83 : R83.next = m76.next := by rw [← hR83]; simp [hn82, hn81]
  -- `~vector()` of `t53` (the product `zP`), `free t54`.
  have hlow76 : ∀ b, b < m75.next → b ≠ m7.next → m76.val b = m75.val b := fun b h1 h2 => hf76 b h1 h2
  have hzP83 : vectorAt 64 R83 (.loc (m63.next + 3) []) (zP.map Storable.toVal) :=
    vectorAt_congr hzP72 hdzP
      (fun b hb => by
        simp [Ptr.block] at hb; subst hb
        rw [hR83v _ (by cxx_omega) (by cxx_omega) (by cxx_omega) (fun e => by have := hd74b _ e; cxx_omega), hlow76 _ (by cxx_omega)
            (by cxx_omega),
          hf75 _ (by cxx_omega) (by cxx_omega) (by cxx_omega)
              (fun d hd e => by rw [vectorData_unique hd hd74v] at e; have := hd74b _ e; cxx_omega),
          hf74 _ (by cxx_omega) (by cxx_omega), hf73 _ (by cxx_omega)])
      (fun b hb => by
        have := hdzPb b hb
        rw [hR83v _ (by cxx_omega) (by cxx_omega) (by cxx_omega) (fun e => by have := hd74b _ e; cxx_omega), hlow76 _ (by cxx_omega)
            (by cxx_omega),
          hf75 _ (by cxx_omega) (by cxx_omega) (by cxx_omega)
              (fun d hd e => by rw [vectorData_unique hd hd74v] at e; have := hd74b _ e; cxx_omega),
          hf74 _ (by cxx_omega) (by cxx_omega), hf73 _ (by cxx_omega)])
  have hdzP83 : vectorData R83 (.loc (m63.next + 3) []) dzP := vectorData_frame hdzP (fun b hb => by
    simp [Ptr.block] at hb; subst hb
    rw [hR83v _ (by cxx_omega) (by cxx_omega) (by cxx_omega) (fun e => by have := hd74b _ e; cxx_omega), hlow76 _ (by cxx_omega) (by cxx_omega),
      hf75 _ (by cxx_omega) (by cxx_omega) (by cxx_omega)
          (fun d hd e => by rw [vectorData_unique hd hd74v] at e; have := hd74b _ e; cxx_omega),
      hf74 _ (by cxx_omega) (by cxx_omega), hf73 _ (by cxx_omega)])
  refine wp_consequence (fun _ m' h => ?_) (fun _ _ h => h)
    (vdtor_free_temp hwf83 hzP83 (fun M' => M'.wf ∧ M'.next = R83.next ∧ ∀ b, b ≠ m63.next + 3 →
      (∀ d, vectorData R83 (.loc (m63.next + 3) []) d → d.block ≠ some b) → M'.val b = R83.val b) _
      (fun M' a b c => ⟨a, b, c⟩))
  obtain ⟨his84, hwf84, hn84, hf84⟩ := h
  refine ⟨his84, ?_⟩
  generalize m'.deallocate (m63.next + 3) = R84 at hwf84 hn84 hf84 ⊢
  have hR84v : ∀ b, b ≠ m63.next → b ≠ m63.next + 1 → b ≠ m63.next + 2 → b ≠ m63.next + 3 → d74.block ≠ some b →
      dzP.block ≠ some b → R84.val b = m76.val b := fun b h1 h2 h3 h4 h5 h6 => by
    rw [hf84 b h4 (fun d hd e => by rw [vectorData_unique hd hdzP83] at e; exact h6 e), hR83v b h1 h2 h3 h5]
  refine ⟨by
      rw [hR84v _ (by cxx_omega) (by cxx_omega) (by cxx_omega) (by cxx_omega) (fun e => by have := hd74b _ e; cxx_omega)
          (fun e => by have := hdzPb _ e; cxx_omega), hlow76 _ (by cxx_omega) (by cxx_omega),
        hf75 _ (by cxx_omega) (by cxx_omega) (by cxx_omega)
            (fun d hd e => by rw [vectorData_unique hd hd74v] at e; have := hd74b _ e; cxx_omega),
        hf74 _ (by cxx_omega) (by cxx_omega), hf73 _ (by cxx_omega), hf72 _ (by cxx_omega) (by cxx_omega)]
      exact Mem.val_isSome_of_read hs71.1, ?_⟩
  have hwf85 : (R84.deallocate (m63.next + 4)).wf := Mem.wf_deallocate hwf84 (by cxx_omega)
  generalize hR85 : R84.deallocate (m63.next + 4) = R85 at hwf85 ⊢
  have hn85 : R85.next = m76.next := by rw [← hR85]; simp [hn84, hn83]
  -- The memory below `m63.next` (`t44`, `t45`, `t46`, `A_prim`, `arg`, ...) is `m76`'s from here on, but for the
  -- temporaries' frees.
  have hR85all : ∀ b, b ≠ m63.next → b ≠ m63.next + 1 → b ≠ m63.next + 2 → b ≠ m63.next + 3 → b ≠ m63.next + 4 →
      d74.block ≠ some b → dzP.block ≠ some b → R85.val b = m76.val b := fun b h1 h2 h3 h4 h5 h6 h7 => by
    rw [← hR85, Mem.val_deallocate_ne h5, hR84v b h1 h2 h3 h4 h6 h7]
  have hR85v : ∀ b, b < m63.next → R85.val b = m76.val b := fun b hb =>
    hR85all b (by cxx_omega) (by cxx_omega) (by cxx_omega) (by cxx_omega) (by cxx_omega) (fun e => by have := hd74b _ e; cxx_omega)
      (fun e => by have := hdzPb _ e; cxx_omega)
  -- `~BigInt()` of `t44`, `~vector()` of the moved-from `t45`, `free t46`: the memory `L0` of the first loop.
  have hlow63_76 : ∀ b, b < m63.next → b ≠ m7.next → m76.val b = m63.val b := fun b h1 h2 => by
    rw [hf76 b (by cxx_omega) h2, hlow75 b h1]
  have hx85 : bigIntAt R85 (m7.next + 1) [] y44 0 := bigIntAt_congr hx76 (hR85v _ (by cxx_omega))
    (fun d hd b hb => hR85v b (by
      have hd' : vectorData m63 (.loc (m7.next + 1) ([] ++ [0])) d := vectorData_frame hd (fun b' hb' => by
        simp [Ptr.block] at hb'; subst hb'; exact (hlow63_76 _ (by cxx_omega) (by cxx_omega)).symm)
      exact (hdy44 d hd' b hb).2))
  obtain ⟨d44, hd44⟩ := vectorAt_data hx85.1
  have hd44_63 : vectorData m63 (.loc (m7.next + 1) ([] ++ [0])) d44 := vectorData_frame hd44 (fun b' hb' => by
    simp [Ptr.block] at hb'; subst hb'; rw [hR85v _ (by cxx_omega), hlow63_76 _ (by cxx_omega) (by cxx_omega)])
  have hd44b : ∀ b, d44.block = some b → m7.next + 4 ≤ b ∧ b < m63.next := hdy44 d44 hd44_63
  refine wp_consequence (fun _ m' h => ?_) (fun _ _ h => h) (dtor_free_temp hwf85 hx85
    (fun d hd e => by rw [vectorData_unique hd hd44] at e; have := hd44b _ e; cxx_omega)
    (fun M' => M'.wf ∧ M'.next = R85.next ∧ ∀ b, b ≠ m7.next + 1 →
      (∀ d, vectorData R85 (.loc (m7.next + 1) ([] ++ [0])) d → d.block ≠ some b) → M'.val b = R85.val b) _
    (fun M' h1 h2 h3 => ⟨h1, h2, h3⟩))
  obtain ⟨his86, hwf86, hn86, hf86⟩ := h
  refine ⟨his86, ?_⟩
  generalize m'.deallocate (m7.next + 1) = R86 at hwf86 hn86 hf86 ⊢
  have hR86v : ∀ b, b < m63.next → b ≠ m7.next + 1 → d44.block ≠ some b → R86.val b = m76.val b := fun b h1 h2 h3 => by
    rw [hf86 b h2 (fun d hd e => by rw [vectorData_unique hd hd44] at e; exact h3 e), hR85v b h1]
  have he86 : R86.read (.loc (m7.next + 2) []) = some (.struct [.ptr .null, .bv 64 0, .bv 64 0]) := by
    rw [Mem.read_of_val_eq (hR86v _ (by cxx_omega) (by cxx_omega) (fun e => by have := hd44b _ e; cxx_omega)),
      Mem.read_of_val_eq (hlow63_76 _ (by cxx_omega) (by cxx_omega))]; exact he63
  refine wp_consequence (fun _ m' h => ?_) (fun _ _ h => h)
    (vdtor_empty hwf86 he86 (fun M' => M'.wf ∧ M'.next = R86.next ∧ ∀ b, b ≠ m7.next + 2 → M'.val b = R86.val b) _
      (fun M' a b c => ⟨a, b, c⟩))
  obtain ⟨his87, hwf87, hn87, hf87⟩ := h
  refine ⟨his87, ?_⟩
  generalize m'.deallocate (m7.next + 2) = R87 at hwf87 hn87 hf87 ⊢
  refine ⟨by
      rw [hf87 _ (by cxx_omega), hR86v _ (by cxx_omega) (by cxx_omega) (fun e => by have := hd44b _ e; cxx_omega),
        hlow63_76 _ (by cxx_omega) (by cxx_omega), hf63 _ (by cxx_omega) (by cxx_omega) (by cxx_omega)
          (fun d hd e => by rw [vectorData_unique hd hdzA] at e; have := hdzAb _ e; cxx_omega),
        hf62 _ (by cxx_omega) (by cxx_omega)]
      exact Mem.val_isSome_of_read hs61.1, ?_⟩
  have hwfL0 : (R87.deallocate (m7.next + 3)).wf := Mem.wf_deallocate hwf87 (by cxx_omega)
  generalize hL0 : R87.deallocate (m7.next + 3) = L0 at hwfL0 ⊢
  have hnL0 : L0.next = m76.next := by rw [← hL0]; simp [hn87, hn86, hn85]
  have hL0v : ∀ b, b < m63.next → b ≠ m7.next + 1 → b ≠ m7.next + 2 → b ≠ m7.next + 3 → d44.block ≠ some b →
      L0.val b = m76.val b := fun b h1 h2 h3 h4 h5 => by
    rw [← hL0, Mem.val_deallocate_ne h4, hf87 b h3, hR86v b h1 h2 h5]
  have hL0low : ∀ b, b < m7.next → L0.val b = R10.val b := fun b hb => by
    rw [hL0v b (by cxx_omega) (by cxx_omega) (by cxx_omega) (by cxx_omega) (fun e => by have := hd44b _ e; cxx_omega),
      hlow63_76 b (by cxx_omega) (by cxx_omega), hP63 b hb]
  -- `A_prim` (block `P = m7.next`, storage `dAp` after `m75.next`) in `L0`.
  have hL0all : ∀ b, b ≠ m7.next + 1 → b ≠ m7.next + 2 → b ≠ m7.next + 3 → d44.block ≠ some b →
      b ≠ m63.next → b ≠ m63.next + 1 → b ≠ m63.next + 2 → b ≠ m63.next + 3 → b ≠ m63.next + 4 →
      d74.block ≠ some b → dzP.block ≠ some b → L0.val b = m76.val b := fun b h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 => by
    rw [← hL0, Mem.val_deallocate_ne h3, hf87 b h2, hf86 b h1
        (fun d hd e => by rw [vectorData_unique hd hd44] at e; exact h4 e),
      hR85all b h5 h6 h7 h8 h9 h10 h11]
  obtain ⟨dAp, hdAp⟩ := vectorAt_data hAp76.1
  have hdApb : ∀ b, dAp.block = some b → m75.next ≤ b ∧ b < m76.next := fun b hb =>
    ⟨hfr76 dAp hdAp b hb, vectorData_blk_lt hAp76.1 hdAp hwf76 b hb⟩
  have hfreshb : ∀ b, m75.next ≤ b → L0.val b = m76.val b := fun b hb =>
    hL0all b (by cxx_omega) (by cxx_omega) (by cxx_omega) (fun e => by have := hd44b _ e; cxx_omega) (by cxx_omega) (by cxx_omega) (by cxx_omega)
      (by cxx_omega) (by cxx_omega) (fun e => by have := hd74b _ e; cxx_omega) (fun e => by have := hdzPb _ e; cxx_omega)
  have hAp0 : bigIntAt L0 m7.next [] zAp sAp := bigIntAt_congr hAp76
    (hL0all _ (by cxx_omega) (by cxx_omega) (by cxx_omega) (fun e => by have := hd44b _ e; cxx_omega) (by cxx_omega) (by cxx_omega) (by cxx_omega)
      (by cxx_omega) (by cxx_omega) (fun e => by have := hd74b _ e; cxx_omega) (fun e => by have := hdzPb _ e; cxx_omega))
    (fun d hd b hb => by rw [vectorData_unique hd hdAp] at hb; exact hfreshb b (hdApb b hb).1)
  have hdAp0 : vectorData L0 (.loc m7.next ([] ++ [0])) dAp := vectorData_frame hdAp (fun b hb => by
    simp [Ptr.block] at hb; subst hb
    exact hL0all _ (by cxx_omega) (by cxx_omega) (by cxx_omega) (fun e => by have := hd44b _ e; cxx_omega) (by cxx_omega) (by cxx_omega)
      (by cxx_omega) (by cxx_omega) (by cxx_omega) (fun e => by have := hd74b _ e; cxx_omega) (fun e => by have := hdzPb _ e; cxx_omega))
  as_lemma
  -- The first correction loop (`while (A_prim.is_negative())`): `A_prim = a − q·β^k·b < β^k·b`, `q` in `arg.first`
  -- (storage `dq1`, length of `Q1`, at most `Q1`), decreasing.
  have hysN : Normalized ys := by
    unfold Normalized; rw [List.getLast?_eq_some_getLast hbne]
    intro h; simp only [Option.some.injEq] at h; rw [h] at htop
    have := Nat.two_pow_pos (W - 1); simp at htop <;> cxx_omega
  have hbpos : 0 < value ys := by
    have := pow_le_val ys hysN hbne; have := Nat.two_pow_pos (W * (ys.length - 1)); cxx_omega
  have hPP : 2 ^ (W * (2 * kk)) = 2 ^ (W * kk) * 2 ^ (W * kk) := by rw [← Nat.pow_add, ← Nat.mul_add, Nat.two_mul]
  obtain ⟨hid1, hlt1⟩ := half_step (value xs) (value (xs.take (2 * kk))) (value (xs.drop (2 * kk))) (value ys)
    (value (ys.take kk)) (value (ys.drop kk)) (value qs1) (value rs1) (2 ^ (W * kk)) (2 ^ (W * kk))
    (by rw [← hPP]; exact value_take_drop xs (2 * kk)) (value_take_drop ys kk) hval1 hrlt1
    (by rw [← hPP]; exact Nat.lt_of_lt_of_le (value_lt _) (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_left _ (by simp; cxx_omega))))
  have hAv0 : toInt zAp sAp = (value xs : Int) - ((value qs1 * (2 ^ (W * kk) * value ys) : Nat) : Int) := by
    rw [hApv, toInt_zero, toInt_zero, hy44val, hzAv, value_rep_append, hy50val, value_rep_append, hzPv, ← hid1, hPP]
    push_cast; grind
  have hAlt0 : toInt zAp sAp < ((2 ^ (W * kk) * value ys : Nat) : Int) := by
    rw [hAv0, ← hid1]; exact hlt1
  refine wp_forever _ _ (fun _ M => ∃ (qs zs : List (BitVec W)) (s : BitVec 8),
      vectorAt 64 M (.loc (m.next + 16) ([] ++ [0])) (qs.map Storable.toVal) ∧
      vectorData M (.loc (m.next + 16) ([] ++ [0])) dq1 ∧ qs.length = qs1.length ∧ value qs ≤ value qs1 ∧
      bigIntAt M m7.next [] zs s ∧ WellFormed zs s ∧
      (∀ d, vectorData M (.loc m7.next ([] ++ [0])) d → ∀ b, d.block = some b → m7.next + 4 ≤ b) ∧
      toInt zs s = (value xs : Int) - ((value qs * (2 ^ (W * kk) * value ys) : Nat) : Int) ∧
      toInt zs s < ((2 ^ (W * kk) * value ys : Nat) : Int) ∧
      M.wf ∧ L0.next ≤ M.next ∧ (∀ b, b < m7.next → dq1.block ≠ some b → M.val b = L0.val b))
    (fun _ M => vecVal M (.loc (m.next + 16) ([] ++ [0]))) _ _ L0
    ⟨qs1, zAp, sAp, vectorAt_frame hq1_10 hwf10 (fun b hb => hL0low b (by cxx_omega)),
      vectorData_frame hdq1_10 (fun b hb => by simp [Ptr.block] at hb; subst hb; exact hL0low _ (by cxx_omega)),
      rfl, Nat.le_refl _, hAp0, hApw,
      fun d hd b hb => by rw [vectorData_unique hd hdAp0] at hb; have := hdApb b hb; cxx_omega,
      hAv0, hAlt0, hwfL0, Nat.le_refl _, fun b _ _ => rfl⟩ (fun u M hI => ?_)
  obtain ⟨qs, zs, s, hqv, hqd, hql, hqle, hz, hzw, hzd, hzv, hzlt, hwfM, hnM, hfM⟩ := hI
  cxx_vcgen
  have hOldM : ∀ b, b < m.next → M.val b = m.val b := fun b hb => by
    rw [hfM b (by cxx_omega) (fun e => by have := hdq1b _ e; cxx_omega), hL0low b (by cxx_omega), hLow10 b (by cxx_omega), hO4 b hb]
  obtain ⟨dz, hdz⟩ := vectorAt_data hz.1
  have hdzb : ∀ b, dz.block = some b → m7.next + 4 ≤ b ∧ b < M.next := fun b hb =>
    ⟨hzd dz hdz b hb, vectorData_blk_lt hz.1 hdz hwfM b hb⟩
  have hPM : m7.next < M.next := Mem.blk_lt_of_read hwfM hz.2
  have hLtot : xs.length + qs1.length + kk + ys.length < 2 ^ 59 := by simp at hq1l; cxx_omega
  have hzl : zs.length < 2 ^ 59 := by
    have := len_le_of_diff zs hzw.1 (toInt zs s) (natAbs_toInt zs s) (value xs) (value qs * (2 ^ (W * kk) * value ys))
      (2 ^ (W * (xs.length + qs1.length + kk + ys.length))) (xs.length + qs1.length + kk + ys.length)
      (Nat.lt_of_lt_of_le (value_lt xs) (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by cxx_omega))))
      (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hqle) (Nat.lt_of_lt_of_le (prod_lt qs1 ys kk)
        (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by cxx_omega))))) hzv (Nat.le_refl _)
    cxx_omega
  refine is_negative_correct m7.next [] zs s M hz hzw _ _ ⟨fun hdone => ?_, fun hneg => ?_⟩
  rotate_left
  · -- One turn: `decrement_unsigned(Q1)`, `B = shift_digits_left(b, k)` at `M1.next`, `BigInt(std::move(B))` at
    -- `M2.next`, `A_prim += …`, the destructors.
    have hneg' : toInt zs s < 0 := by simpa using hneg
    obtain ⟨hq0, hst1, hst2⟩ := corr_step (value xs) (2 ^ (W * kk) * value ys) (value qs) (toInt zs s) hzv hzlt hneg'
    refine wp_consequence (fun r M1 h1 => ?_) (fun _ _ h => h.elim) (decrement_unsigned_correct _ qs M hwfM hqv hq0)
    obtain ⟨-, ns, hns, hnsl, hnsv, hwf1, hn1, hf1, hd1⟩ := h1
    have hf1' : ∀ b, b < M.next → dq1.block ≠ some b → M1.val b = M.val b := fun b h1 h2 =>
      hf1 b h1 (fun d hd e => by rw [vectorData_unique hd hqd] at e; exact h2 e)
    have hO1 : ∀ b, b < m.next → (M1.allocate VEC).val b = m.val b := fun b hb => by
      rw [Mem.val_allocate_ne (by cxx_omega), hf1' b (by cxx_omega) (fun e => by have := hdq1b _ e; cxx_omega), hOldM b hb]
    refine wp_consequence (fun _ M2 h2 => ?_) (fun _ _ h => h.elim)
      (shift_digits_left_correct sb db ys K M1.next [] (M1.allocate VEC) (Mem.wf_allocate hwf1 _) (hsbK _ hO1)
        (by cxx_omega) (by rw [hK]; cxx_omega) VEC (by simp [Mem.read_loc, Mem.val_allocate])
        (fun e => by have := spanAt_blk_lt hb hwf _ e; cxx_omega) (fun _ e => by have := hdbl _ e; cxx_omega))
    obtain ⟨hB2, hwf2, hn2, hf2, hd2⟩ := h2
    rw [hK] at hB2
    simp only [Mem.allocate_next] at hn2 hf2 hd2
    obtain ⟨dB, hdB⟩ := vectorAt_data hB2
    have hdBb : ∀ b, dB.block = some b → M1.next + 1 ≤ b ∧ b < M2.next := fun b hb =>
      ⟨hd2 dB hdB b hb, vectorData_blk_lt hB2 hdB hwf2 b hb⟩
    have hM2a : ∀ b, b < M2.next → (M2.allocate BIG).val b = M2.val b := fun b hb => Mem.val_allocate_ne (Nat.ne_of_lt hb)
    refine wp_consequence (fun _ M3 h3 => ?_) (fun _ _ h => h.elim)
      (ctor_vector_sign_correct M2.next [] M1.next [] _ 0#8 (M2.allocate BIG)
          (Mem.wf_allocate hwf2 _) VEC .indeterminate
        (by simp [Mem.read_loc, Mem.val_allocate])
        (vectorAt_frame hB2 hwf2 hM2a) (by cxx_omega)
        (fun d hd e => by
          have hd' : vectorData M2 (.loc M1.next []) d := vectorData_frame hd (fun b hb => by
            simp [Ptr.block] at hb; subst hb; exact (hM2a _ (by cxx_omega)).symm)
          rw [vectorData_unique hd' hdB] at e; have := hdBb _ e; cxx_omega))
    obtain ⟨yB, hyBv, hyBs, hyBval, hyBn, he3, hk3, hd3⟩ := h3
    have hwf3 := hk3.wf
    have hn3 := hk3.next_le
    have hf3 := movedBlocks_val hk3
    simp only [Mem.allocate_next] at hn3 hf3
    have hyBs' : M3.read (.loc M2.next ([] ++ [1])) = some (.bv 8 0) := by rw [hyBs]; split <;> rfl
    have hdB3 := hd3 dB (vectorData_frame hdB
        (fun b hb => by simp [Ptr.block] at hb; subst hb; exact hM2a _ (by cxx_omega)))
    -- The frame from `M` to `M3`, outside `dq1`, `B`, its storage and `t61`.
    have hM3M : ∀ b, b < M.next → dq1.block ≠ some b → M3.val b = M.val b := fun b h1 h2 => by
      rw [hf3 b (by cxx_omega) (by cxx_omega) (by cxx_omega) (fun d hd e => by
          have hd' : vectorData M2 (.loc M1.next []) d := vectorData_frame hd (fun b hb => by
            simp [Ptr.block] at hb; subst hb; exact (hM2a _ (by cxx_omega)).symm)
          rw [vectorData_unique hd' hdB] at e; have := hdBb _ e; cxx_omega),
        hM2a b (by cxx_omega), hf2 b (by cxx_omega) (by cxx_omega), Mem.val_allocate_ne (by cxx_omega), hf1' b h1 h2]
    have hz3 : bigIntAt M3 m7.next [] zs s := bigIntAt_congr hz (hM3M _ hPM (fun e => by have := hdq1b _ e; cxx_omega))
      (fun d hd b hb => by
        rw [vectorData_unique hd hdz] at hb; have := hdzb b hb; exact hM3M b this.2
            (fun e => by have := hdq1b _ e; cxx_omega))
    have hdz3 : vectorData M3 (.loc m7.next ([] ++ [0])) dz := vectorData_frame hdz (fun b hb => by
      simp [Ptr.block] at hb; subst hb; exact hM3M _ hPM (fun e => by have := hdq1b _ e; cxx_omega))
    have hyBl : yB.length < 2 ^ 59 := by
      have := length_le_of_value_lt_pow yB hyBn _ (by rw [hyBval]; exact value_lt _); simp at this; cxx_omega
    refine wp_consequence (fun r M4' h4 => ?_) (fun _ _ h => h.elim)
      (add_assign_correct m7.next [] M2.next [] zs yB s 0 M3 hwf3 hz3 ⟨hyBv, hyBs'⟩ hzw
        ⟨hyBn, fun _ => rfl, Or.inl rfl⟩ hzl hyBl (by cxx_omega)
        (fun d hd e => by rw [vectorData_unique hd hdz3] at e; have := hdzb _ e; cxx_omega)
        (fun d hd e => by rw [vectorData_unique hd hdz3] at e; have := hdzb _ e; cxx_omega)
        (fun d hd e => by rw [vectorData_unique hd hdB3] at e; have := hdBb _ e; cxx_omega)
        (fun dx dy hdx hdy b ex ey => by
          rw [vectorData_unique hdx hdz3] at ex; rw [vectorData_unique hdy hdB3] at ey
          have := hdzb _ ex; have := hdBb _ ey; cxx_omega))
    obtain ⟨-, zs', s', hz4, hzw4, hzv4, hwf4, hn4, hf4, hd4⟩ := h4
    -- The storage of `A_prim` in `M4'` is `dz` or new (after `M3.next`).
    have hdz4 : ∀ d, vectorData M4' (.loc m7.next ([] ++ [0])) d → ∀ b, d.block = some b →
        (m7.next + 4 ≤ b ∧ b < M.next) ∨ M3.next ≤ b := fun d hd b hb => by
      by_cases hlt : b < M3.next
      · have := hd4 d b hd hb hlt; rw [vectorData_unique this hdz3] at hb; exact Or.inl (hdzb b hb)
      · exact Or.inr (by cxx_omega)
    have hM4M3 : ∀ b, b < M3.next → b ≠ m7.next → dz.block ≠ some b → M4'.val b = M3.val b := fun b h1 h2 h3 =>
      hf4 b h1 h2 (fun d hd e => by rw [vectorData_unique hd hdz3] at e; exact h3 e)
    -- `~BigInt()` of `t61` (at `M2.next`, the storage `dB` it took from `B`), `free t61`.
    have hyB4 : bigIntAt M4' M2.next [] yB 0 := bigIntAt_congr ⟨hyBv, hyBs'⟩
      (hM4M3 _ (by cxx_omega) (by cxx_omega) (fun e => by have := hdzb _ e; cxx_omega))
      (fun d hd b hb => by
        rw [vectorData_unique hd hdB3] at hb; have := hdBb b hb
        exact hM4M3 b (by cxx_omega) (by cxx_omega) (fun e => by have := hdzb _ e; cxx_omega))
    have hdB4 : vectorData M4' (.loc M2.next ([] ++ [0])) dB := vectorData_frame hdB3 (fun b hb => by
      simp [Ptr.block] at hb; subst hb; exact hM4M3 _ (by cxx_omega) (by cxx_omega) (fun e => by have := hdzb _ e; cxx_omega))
    refine wp_consequence (fun _ m' h => ?_) (fun _ _ h => h) (dtor_free_temp hwf4 hyB4
      (fun d hd e => by rw [vectorData_unique hd hdB4] at e; have := hdBb _ e; cxx_omega)
      (fun M' => M'.wf ∧ M'.next = M4'.next ∧ ∀ b, b ≠ M2.next →
        (∀ d, vectorData M4' (.loc M2.next ([] ++ [0])) d → d.block ≠ some b) → M'.val b = M4'.val b) _
      (fun M' h1 h2 h3 => ⟨h1, h2, h3⟩))
    obtain ⟨his5, hwf5, hn5, hf5⟩ := h
    refine ⟨his5, ?_⟩
    generalize m'.deallocate M2.next = R5 at hwf5 hn5 hf5 ⊢
    have hR5 : ∀ b, b ≠ M2.next → dB.block ≠ some b → R5.val b = M4'.val b := fun b h1 h2 =>
      hf5 b h1 (fun d hd e => by rw [vectorData_unique hd hdB4] at e; exact h2 e)
    -- `~vector()` of the moved-from `B`, `free B`.
    have he5 : R5.read (.loc M1.next []) = some (.struct [.ptr .null, .bv 64 0, .bv 64 0]) := by
      rw [Mem.read_of_val_eq (hR5 _ (by cxx_omega) (fun e => by have := hdBb _ e; cxx_omega)),
        Mem.read_of_val_eq (hM4M3 _ (by cxx_omega) (by cxx_omega) (fun e => by have := hdzb _ e; cxx_omega))]; exact he3
    refine wp_consequence (fun _ m' h => ?_) (fun _ _ h => h)
      (vdtor_empty hwf5 he5 (fun M' => M'.wf ∧ M'.next = R5.next ∧ ∀ b, b ≠ M1.next → M'.val b = R5.val b) _
        (fun M' a b c => ⟨a, b, c⟩))
    obtain ⟨his6, hwf6, hn6, hf6⟩ := h
    refine ⟨his6, ?_⟩
    generalize m'.deallocate M1.next = R6 at hwf6 hn6 hf6 ⊢
    -- `R6` against `M4'` and `M3`.
    have hR6 : ∀ b, b ≠ M1.next → b ≠ M2.next → dB.block ≠ some b → R6.val b = M4'.val b := fun b h1 h2 h3 => by
      rw [hf6 b h1, hR5 b h2 h3]
    have hR6M : ∀ b, b < M.next → b ≠ m7.next → dq1.block ≠ some b → dz.block ≠ some b → R6.val b = M.val b :=
      fun b h1 h2 h3 h4 => by
        rw [hR6 b (by cxx_omega) (by cxx_omega) (fun e => by have := hdBb _ e; cxx_omega), hM4M3 b (by cxx_omega) h2 h4, hM3M b h1 h3]
    have hns6 : vectorAt 64 R6 (.loc (m.next + 16) ([] ++ [0])) (ns.map Storable.toVal) := by
      have hd1' := hd1 dq1 hqd
      refine vectorAt_congr hns hd1' (fun b hb => ?_) (fun b hb => ?_)
      · simp [Ptr.block] at hb; subst hb
        rw [hR6 _ (by cxx_omega) (by cxx_omega) (fun e => by have := hdBb _ e; cxx_omega),
          hM4M3 _ (by cxx_omega) (by cxx_omega) (fun e => by have := hdzb _ e; cxx_omega),
          hf3 _ (by cxx_omega) (by cxx_omega) (by cxx_omega) (fun d hd e => by
            have hd' : vectorData M2 (.loc M1.next []) d := vectorData_frame hd (fun b hb => by
              simp [Ptr.block] at hb; subst hb; exact (hM2a _ (by cxx_omega)).symm)
            rw [vectorData_unique hd' hdB] at e; have := hdBb _ e; cxx_omega),
          hM2a _ (by cxx_omega), hf2 _ (by cxx_omega) (by cxx_omega), Mem.val_allocate_ne (by cxx_omega)]
      · have := hdq1b b hb
        rw [hR6 _ (by cxx_omega) (by cxx_omega) (fun e => by have := hdBb _ e; cxx_omega),
          hM4M3 _ (by cxx_omega) (by cxx_omega) (fun e => by have := hdzb _ e; cxx_omega),
          hf3 _ (by cxx_omega) (by cxx_omega) (by cxx_omega) (fun d hd e => by
            have hd' : vectorData M2 (.loc M1.next []) d := vectorData_frame hd (fun b hb => by
              simp [Ptr.block] at hb; subst hb; exact (hM2a _ (by cxx_omega)).symm)
            rw [vectorData_unique hd' hdB] at e; have := hdBb _ e; cxx_omega),
          hM2a _ (by cxx_omega), hf2 _ (by cxx_omega) (by cxx_omega), Mem.val_allocate_ne (by cxx_omega)]
    have hd1' := hd1 dq1 hqd
    have hdq6 : vectorData R6 (.loc (m.next + 16) ([] ++ [0])) dq1 := vectorData_frame hd1' (fun b hb => by
      simp [Ptr.block] at hb; subst hb
      rw [hR6 _ (by cxx_omega) (by cxx_omega) (fun e => by have := hdBb _ e; cxx_omega),
        hM4M3 _ (by cxx_omega) (by cxx_omega) (fun e => by have := hdzb _ e; cxx_omega),
        hf3 _ (by cxx_omega) (by cxx_omega) (by cxx_omega) (fun d hd e => by
          have hd' : vectorData M2 (.loc M1.next []) d := vectorData_frame hd (fun b hb => by
            simp [Ptr.block] at hb; subst hb; exact (hM2a _ (by cxx_omega)).symm)
          rw [vectorData_unique hd' hdB] at e; have := hdBb _ e; cxx_omega),
        hM2a _ (by cxx_omega), hf2 _ (by cxx_omega) (by cxx_omega), Mem.val_allocate_ne (by cxx_omega)])
    obtain ⟨dz4, hdz4v⟩ := vectorAt_data hz4.1
    have hdz4b := hdz4 dz4 hdz4v
    have hz6 : bigIntAt R6 m7.next [] zs' s' := bigIntAt_congr hz4
      (hR6 _ (by cxx_omega) (by cxx_omega) (fun e => by have := hdBb _ e; cxx_omega))
      (fun d hd b hb => by
        rw [vectorData_unique hd hdz4v] at hb
        have := vectorData_blk_lt hz4.1 hdz4v hwf4 b hb
        rcases hdz4b b hb with h | h
        · exact hR6 b (by cxx_omega) (by cxx_omega) (fun e => by have := hdBb _ e; cxx_omega)
        · exact hR6 b (by cxx_omega) (by cxx_omega) (fun e => by have := hdBb _ e; cxx_omega))
    have hdz6 : vectorData R6 (.loc m7.next ([] ++ [0])) dz4 := vectorData_frame hdz4v (fun b hb => by
      simp [Ptr.block] at hb; subst hb; exact hR6 _ (by cxx_omega) (by cxx_omega) (fun e => by have := hdBb _ e; cxx_omega))
    refine ⟨⟨ns, zs', s', hns6, hdq6, by cxx_omega, by cxx_omega, hz6, hzw4, fun d hd b hb => ?_, ?_, ?_, hwf6,
      by cxx_omega, fun b hb hq => ?_⟩, ?_⟩
    · rw [vectorData_unique hd hdz6] at hb
      rcases hdz4b b hb with h | h <;> cxx_omega
    · rw [hzv4, toInt_zero, hyBval, value_rep_append, hnsv]; exact hst1
    · rw [hzv4, toInt_zero, hyBval, value_rep_append]; exact hst2
    · rw [hR6M b (by cxx_omega) (by cxx_omega) hq (fun e => by have := hdzb _ e; cxx_omega), hfM b hb hq]
    · rw [vecVal_eq hns6, vecVal_eq hqv, hnsv]; cxx_omega
  -- The loop is done: `A_prim = a mod β^k·b ≥ 0` with `q = ⌊a / β^k·b⌋` in `arg.first`.
  have hnn : 0 ≤ toInt zs s := by simp at hdone; cxx_omega
  have hs0 : s = 0 := sign_zero_of_nonneg zs s hzw hnn
  subst hs0
  rw [toInt_zero] at hzv hzlt hnn
  have hzlen : zs.length ≤ kk + ys.length := by
    refine length_le_of_value_lt_pow zs hzw.1 _ ?_
    have h1 : value zs < 2 ^ (W * kk) * value ys := by exact_mod_cast hzlt
    have h2 := value_lt ys
    rw [Nat.mul_add, Nat.pow_add]
    exact Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul_left _ (Nat.le_of_lt h2))
  have hLowM : ∀ b, b < m.next + 16 → M.val b = ((mA1.deallocate (m.next + 13)).allocate PAIR).val b := fun b hb => by
    rw [hfM b (by cxx_omega) (fun e => by have := hdq1b _ e; cxx_omega), hL0low b (by cxx_omega), hLow10 b hb]
  simp only [Cpp.yabil.bigint.BigInt.raw_data, wp_pure]
  refine wp_vector_begin hz.1 _ _ (fun d hd => ?_)
  rw [vectorData_unique hd hdz]
  refine safe_advance_vector_correct _ dz zs M hwfM hz.1 hdz (by cxx_omega) (fun b hb => by simp [Ptr.block] at hb; cxx_omega)
    (fun b hb => (hdzb b hb).2) K (by rw [hK]; cxx_omega) _ _ (fun M5 hwf5 hn5 hf5 => ?_)
  rw [hK]
  as_lemma
  -- `A_prim_split` at `S = M5.next`, `A_prim0` at `S + 1`.
  have hM5a : ∀ b, b < M5.next → ((M5.allocate (Storable.toVal (dz.offset ↑(min kk zs.length)))).allocate SPN).val b =
      M5.val b := fun b hb => by rw [Mem.val_allocate_ne (by simp; cxx_omega), Mem.val_allocate_ne (Nat.ne_of_lt hb)]
  have hz5 : bigIntAt ((M5.allocate (Storable.toVal (dz.offset ↑(min kk zs.length)))).allocate SPN) m7.next [] zs 0 :=
    bigIntAt_congr hz (by rw [hM5a _ (by cxx_omega), hf5 _ hPM]) (fun d hd b hb => by
      rw [vectorData_unique hd hdz] at hb; have := hdzb b hb; rw [hM5a _ (by cxx_omega), hf5 _ this.2])
  have hdz5 : vectorData ((M5.allocate (Storable.toVal (dz.offset ↑(min kk zs.length)))).allocate SPN)
      (.loc m7.next ([] ++ [0])) dz := vectorData_frame hdz (fun b hb => by
    simp [Ptr.block] at hb; subst hb; rw [hM5a _ (by cxx_omega), hf5 _ hPM])
  refine wp_vector_begin hz5.1 _ _ (fun d hd => ?_)
  rw [vectorData_unique hd hdz5]
  refine ⟨Storable.toVal (dz.offset ↑(min kk zs.length)), by simp [Mem.read_loc, Mem.val_allocate],
    dz.offset ↑(min kk zs.length), Storable.ofVal_toVal _, ?_⟩
  refine vec_lo_span_correct _ dz zs _ (Mem.wf_allocate (Mem.wf_allocate hwf5 _) _) hz5.1 hdz5 (min kk zs.length)
    (by cxx_omega) (by cxx_omega) (M5.next + 1) [] SPN (by simp [Mem.read_loc, Mem.val_allocate])
    (fun e => by have := hdzb _ e; cxx_omega) _ _ (fun m60 hA0' hwf60 hn60 hf60 => ?_)
  simp only [Mem.allocate_next] at hn60 hf60
  -- `A_prim1 = make_span(A_prim_split, A_prim.raw_data().cend())` at `m60.next = M5.next + 4`.
  have hm60 : ∀ b, b < M5.next → m60.val b = M5.val b := fun b hb => by rw [hf60 b (by cxx_omega) (by cxx_omega), hM5a b hb]
  have hsplit60 : m60.val M5.next = some (Storable.toVal (dz.offset ↑(min kk zs.length))) := by
    rw [hf60 _ (by cxx_omega) (by cxx_omega)]; simp [Mem.val_allocate]
  refine ⟨Storable.toVal (dz.offset ↑(min kk zs.length)),
    by rw [Mem.read_of_val_eq (Mem.val_allocate_ne (by cxx_omega)), Mem.read_loc, hsplit60]; rfl,
    dz.offset ↑(min kk zs.length), Storable.ofVal_toVal _, ?_⟩
  have hM6 : ∀ b, b < M5.next → (m60.allocate SPN).val b = M5.val b := fun b hb => by
    rw [Mem.val_allocate_ne (by cxx_omega), hm60 b hb]
  have hz6 : bigIntAt (m60.allocate SPN) m7.next [] zs 0 :=
    bigIntAt_congr hz (by rw [hM6 _ (by cxx_omega), hf5 _ hPM]) (fun d hd b hb => by
      rw [vectorData_unique hd hdz] at hb; have := hdzb b hb; rw [hM6 _ (by cxx_omega), hf5 _ this.2])
  have hdz6 : vectorData (m60.allocate SPN) (.loc m7.next ([] ++ [0])) dz := vectorData_frame hdz (fun b hb => by
    simp [Ptr.block] at hb; subst hb; rw [hM6 _ (by cxx_omega), hf5 _ hPM])
  refine wp_vector_end hz6.1 _ _ (fun d hd => ?_)
  rw [vectorData_unique hd hdz6]
  simp only [List.length_map]
  refine vec_hi_span_correct _ dz zs _ (Mem.wf_allocate hwf60 _) hz6.1 hdz6 (min kk zs.length) (by cxx_omega) (by cxx_omega)
    m60.next [] SPN (by simp [Mem.read_loc, Mem.val_allocate]) (fun e => by have := hdzb _ e; cxx_omega) _ _
    (fun m61 hA1' hwf61 hn61 hf61 => ?_)
  simp only [Mem.allocate_next] at hn61 hf61
  as_lemma
  -- The second recursive call: `div_unsigned_recursive(A_prim1, B1)` into `arg_1` at `m61.next`.
  have hj : min kk zs.length = kk ∨ (min kk zs.length = zs.length ∧ zs.length ≤ kk) := by cxx_omega
  have hdropl : (zs.drop (min kk zs.length)).length ≤ ys.length := by simp; cxx_omega
  have hLow61 : ∀ b, b < m.next + 16 → (m61.allocate PAIR).val b = ((mA1.deallocate
      (m.next + 13)).allocate PAIR).val b :=
    fun b hb => by
      rw [Mem.val_allocate_ne (by cxx_omega), hf61 b (by cxx_omega) (by cxx_omega), Mem.val_allocate_ne (by cxx_omega), hm60 b (by cxx_omega),
        hf5 b (by cxx_omega), hLowM b hb]
  have hK61 := hKeep _ hLow61
  have hA1s2 : spanAt 64 (m61.allocate PAIR) (.loc m60.next [])
      (if min kk zs.length = zs.length then .null else dz.offset ↑(min kk zs.length)) (zs.drop (min kk zs.length)) :=
    span_keep hA1' (Mem.val_allocate_ne (by cxx_omega)) (fun hp b hbk => by
      have hne : min kk zs.length ≠ zs.length := by intro e; simp [e] at hp
      rw [if_neg hne, block_offset] at hbk
      exact Mem.val_allocate_ne (by have := hdzb b hbk; cxx_omega))
  refine wp_consequence (fun _ M8 h8 => ?_) (fun _ _ h => h.elim)
    (ih (zs.drop (min kk zs.length)).length (by cxx_omega) _ _ _ _ (zs.drop (min kk zs.length)) (ys.drop kk) m61.next [] _
      (Mem.wf_allocate hwf61 _) hA1s2 hK61.2.2.1 (Nat.le_refl _)
      (by cxx_omega) (by simp; cxx_omega) hbne1 htop1 (by simp; cxx_omega) VEC VEC
      (by simp [Mem.read_loc, Mem.val_allocate]))
  obtain ⟨qs0, rs0, hq0, hr0, hval0, hrlt0, hnq0, hwf8, hn8', hf8', hrl0, hdq0, hdr0, hap0⟩ := h8
  simp only [Mem.allocate_next] at hn8' hf8' hdq0 hdr0
  -- `R0 = shift_digits_left(R0, k)`: into `t73` at `M8.next` (span `t74` at `M8.next + 1`), moved into `arg_1.second`.
  obtain ⟨dr0, hdr0v⟩ := vectorAt_data hr0
  have hdr0b : ∀ b, dr0.block = some b → m61.next + 1 ≤ b ∧ b < M8.next := fun b hb =>
    ⟨hdr0 dr0 hdr0v b hb, vectorData_blk_lt hr0 hdr0v hwf8 b hb⟩
  obtain ⟨dq0, hdq0v⟩ := vectorAt_data hq0
  have hdq0b : ∀ b, dq0.block = some b → m61.next + 1 ≤ b ∧ b < M8.next := fun b hb =>
    ⟨hdq0 dq0 hdq0v b hb, vectorData_blk_lt hq0 hdq0v hwf8 b hb⟩
  have hM9 : ∀ b, b < M8.next → ((M8.allocate VEC).allocate SPN).val b = M8.val b := fun b hb => by
    rw [Mem.val_allocate_ne (by simp; cxx_omega), Mem.val_allocate_ne (Nat.ne_of_lt hb)]
  have hG8 : m61.next < M8.next := by cxx_omega
  have hr0_9 := vectorAt_frame hr0 hwf8 hM9
  have hdr0_9 : vectorData ((M8.allocate VEC).allocate SPN) (.loc m61.next ([] ++ [1])) dr0 :=
    vectorData_frame hdr0v (fun b hb => by simp [Ptr.block] at hb; subst hb; exact hM9 _ hG8)
  refine wp_span_ctor_vector (M8.next + 1) [] _ rs0 _ hr0_9 SPN
    (by simp [Mem.read_loc, Mem.val_allocate]) (fun d hd e => by
      rw [vectorData_unique hd hdr0_9] at e; have := hdr0b _ e; cxx_omega) _ _
    (fun m91 d91 hs91 hd91 hcm91 => ?_)
  have hf91 := hcm91.val_ne
  have hwf91 := hcm91.wf (Mem.wf_allocate (Mem.wf_allocate hwf8 _) _)
  have hn91 := hcm91.next_eq
  rw [vectorData_unique hd91 hdr0_9] at hs91
  simp only [Mem.allocate_next] at hn91
  refine wp_consequence (fun _ m92 h92 => ?_) (fun _ _ h => h.elim)
    (shift_digits_left_correct (.loc (M8.next + 1) []) dr0 rs0 K M8.next [] m91 hwf91 hs91 (by cxx_omega)
      (by rw [hK]; simp at hrl0; cxx_omega) VEC
      (by rw [Mem.read_of_val_eq (hf91 _ (by cxx_omega))]; simp [Mem.read_loc, Mem.val_allocate])
      (by simp [Ptr.block]) (fun _ e => by have := hdr0b _ e; cxx_omega))
  obtain ⟨hv92, hwf92, hn92, hf92, hd92⟩ := h92
  rw [hK] at hv92
  have hm92 : ∀ b, b < M8.next + 2 → b ≠ M8.next → b ≠ M8.next + 1 → m92.val b = M8.val b := fun b h1 h2 h3 => by
    rw [hf92 b (by cxx_omega) h2, hf91 b h3, hM9 b (by cxx_omega)]
  have hr0_92 : vectorAt 64 m92 (.loc m61.next ([] ++ [1])) (rs0.map Storable.toVal) :=
    vectorAt_congr hr0 hdr0v
        (fun b hb => by simp [Ptr.block] at hb; subst hb; exact hm92 _ (by cxx_omega) (by cxx_omega) (by cxx_omega))
      (fun b hb => by have := hdr0b b hb; exact hm92 _ (by cxx_omega) (by cxx_omega) (by cxx_omega))
  have hdr0_92 : vectorData m92 (.loc m61.next ([] ++ [1])) dr0 :=
    vectorData_frame hdr0v
        (fun b hb => by simp [Ptr.block] at hb; subst hb; exact hm92 _ (by cxx_omega) (by cxx_omega) (by cxx_omega))
  refine wp_vector_assign_move CxxTarget.stdImpl m61.next ([] ++ [1]) M8.next [] _ _ m92 hwf92 hr0_92 hv92 (by cxx_omega)
    (fun d hd e => by have := hd92 d hd _ e; cxx_omega)
    (fun d0 hd0 b hb => by
      rw [vectorData_unique hd0 hdr0_92] at hb; have := hdr0b b hb
      exact ⟨by cxx_omega, fun d hd e => by have := hd92 d hd _ e; cxx_omega⟩) _ _
    (fun m93 hv93 he93 hd93 hk93 hn93 hp93 _ => ?_)
  have hf93 := fun b h1 h2 h3 => hk93.val_of_next_eq hwf92 hn93 b ⟨h1, h2, h3⟩
  have hwf93 := hk93.wf
  replace hp93 := hp93.loc
  refine wp_consequence (fun _ m94 h94 => ?_) (fun _ _ h => h)
    (vdtor_empty hwf93 he93 (fun M' => M'.wf ∧ M'.next = m93.next ∧ ∀ b, b ≠ M8.next → M'.val b = m93.val b) _
      (fun M' a b c => ⟨a, b, c⟩))
  obtain ⟨his94, hwf94, hn94, hf94⟩ := h94
  have hm94n : m94.next = m92.next := by rw [← hn93]; simpa using hn94
  refine ⟨his94, ?_⟩
  generalize m94.deallocate M8.next = R94 at hwf94 hn94 hf94 ⊢
  have hm93_92 : ∀ b, b ≠ m61.next → b ≠ M8.next → dr0.block ≠ some b → m93.val b = m92.val b := fun b h1 h2 h3 =>
    hf93 b h1 h2 (fun d hd e => by rw [vectorData_unique hd hdr0_92] at e; exact h3 e)
  have hR94t : R94.val (M8.next + 1) = m91.val (M8.next + 1) := by
    rw [hf94 _ (by cxx_omega), hm93_92 _ (by cxx_omega) (by cxx_omega) (fun e => by have := hdr0b _ e; cxx_omega),
      hf92 _ (by cxx_omega) (by cxx_omega)]
  refine ⟨by rw [hR94t]; exact Mem.val_isSome_of_read hs91.1, ?_⟩
  have hwf95 : (R94.deallocate (M8.next + 1)).wf := Mem.wf_deallocate hwf94 (by cxx_omega)
  generalize hR95 : R94.deallocate (M8.next + 1) = R95 at hwf95 ⊢
  have hn95 : R95.next = m92.next := by rw [← hR95]; simp [hn94, hn93]
  nrm [hm94n]
  have hR95f : ∀ b, b ≠ M8.next → b ≠ M8.next + 1 → R95.val b = m93.val b := fun b h1 h2 => by
    rw [← hR95, Mem.val_deallocate_ne h2, hf94 b h1]
  -- What the rest keeps: everything below `arg_1` (`G = m61.next`), as in `m61.allocate PAIR`.
  have hLowG95 : ∀ b, b < m61.next → R95.val b = (m61.allocate PAIR).val b := fun b hb => by
    rw [hR95f b (by cxx_omega) (by cxx_omega), hm93_92 b (by cxx_omega) (by cxx_omega) (fun e => by have := hdr0b _ e; cxx_omega),
      hm92 b (by cxx_omega) (by cxx_omega) (by cxx_omega), hf8' b (by cxx_omega) (by cxx_omega)]
  -- `arg_1` in `R95`: `first` holds `Q0`, `second` holds `R0` shifted by `k` limbs (storage `dsh0`).
  obtain ⟨dsh0, hdsh0⟩ := vectorAt_data hv92
  have hdsh0b : ∀ b, dsh0.block = some b → M8.next + 2 ≤ b ∧ b < m92.next := fun b hb =>
    ⟨by have := hd92 dsh0 hdsh0 b hb; cxx_omega, vectorData_blk_lt hv92 hdsh0 hwf92 b hb⟩
  have hdsh0_93 := hd93 dsh0 hdsh0
  have hargR95 : R95.val m61.next = m93.val m61.next := hR95f _ (by cxx_omega) (by cxx_omega)
  have hsh95 : vectorAt 64 R95 (.loc m61.next ([] ++ [1])) ((List.replicate kk (0#W) ++ rs0).map Storable.toVal) :=
    vectorAt_congr hv93 hdsh0_93 (fun b hb => by simp [Ptr.block] at hb; subst hb; exact hargR95)
      (fun b hb => by have := hdsh0b b hb; exact hR95f b (by cxx_omega) (by cxx_omega))
  have hdsh95 : vectorData R95 (.loc m61.next ([] ++ [1])) dsh0 :=
    vectorData_frame hdsh0_93 (fun b hb => by simp [Ptr.block] at hb; subst hb; exact hargR95)
  have hq0_95 : vectorAt 64 R95 (.loc m61.next ([] ++ [0])) (qs0.map Storable.toVal) := by
    refine vectorAt_of_read_eq hq0 ?_ (fun d hd b hb => ?_)
    · rw [Mem.read_of_val_eq hargR95, hp93 _ (by simp [PathDisjoint]),
        Mem.read_of_val_eq (hm92 _ (by cxx_omega) (by cxx_omega) (by cxx_omega))]
    · rw [vectorData_unique hd hdq0v] at hb
      have := hdq0b b hb
      rw [hR95f b (by cxx_omega) (by cxx_omega), hm93_92 b (by cxx_omega) (by cxx_omega) (hap0 dq0 dr0 hdq0v hdr0v b hb),
        hm92 b (by cxx_omega) (by cxx_omega) (by cxx_omega)]
  have hdq0_95 : vectorData R95 (.loc m61.next ([] ++ [0])) dq0 := by
    unfold vectorData at hdq0v ⊢
    simp only [Ptr.field_loc] at hdq0v ⊢
    rw [Mem.read_of_val_eq hargR95, hp93 _ (by simp [PathDisjoint]),
      Mem.read_of_val_eq (hm92 _ (by cxx_omega) (by cxx_omega) (by cxx_omega))]
    exact hdq0v
  -- The span `A_prim0` (block `M5.next + 1`) in every memory keeping the blocks below `G`.
  have hlow60 : ∀ b, b < m60.next → (m61.allocate PAIR).val b = m60.val b := fun b hb => by
    rw [Mem.val_allocate_ne (by cxx_omega), hf61 b (by cxx_omega) (by cxx_omega), Mem.val_allocate_ne (Nat.ne_of_lt hb)]
  have hA0K : ∀ Mx : Mem, (∀ b, b < m61.next → Mx.val b = (m61.allocate PAIR).val b) →
      spanAt 64 Mx (.loc (M5.next + 1) []) (if min kk zs.length = 0 then .null else dz) (zs.take (min kk zs.length)) :=
    fun Mx hMx => span_keep hA0' (by rw [hMx _ (by cxx_omega), hlow60 _ (by cxx_omega)]) (fun hp b hbk => by
      have hne : min kk zs.length ≠ 0 := by intro e; simp [e] at hp
      rw [if_neg hne] at hbk
      have := hdzb b hbk
      rw [hMx b (by cxx_omega), hlow60 b (by cxx_omega)])
  as_lemma
  -- `A_bis` at `P2 = m92.next`; `BigInt{add_unsigned(R0, A_prim0)}`: `t77` at `P2 + 1`, `t78` at `P2 + 2`, span `t79`
  -- at `P2 + 3`.
  have hMb : ∀ b, b < m92.next → ((((R95.allocate BIG).allocate BIG).allocate VEC).allocate SPN).val b = R95.val b :=
    fun b hb => by
      rw [Mem.val_allocate_ne (by simp; cxx_omega), Mem.val_allocate_ne (by simp; cxx_omega), Mem.val_allocate_ne (by simp; cxx_omega),
        Mem.val_allocate_ne (by cxx_omega)]
  have hwfb : ((((R95.allocate BIG).allocate BIG).allocate VEC).allocate SPN).wf :=
    Mem.wf_allocate (Mem.wf_allocate (Mem.wf_allocate (Mem.wf_allocate hwf95 _) _) _) _
  have hGP2 : m61.next < m92.next := by cxx_omega
  refine wp_span_ctor_vector (m92.next + 3) [] _ _ _
    (vectorAt_frame hsh95 hwf95 (fun b hb => hMb b (by cxx_omega))) SPN
    (by simp [Mem.read_loc, Mem.val_allocate, hn95]) (fun d hd e => by
      have hd' : vectorData R95 (.loc m61.next ([] ++ [1])) d :=
        vectorData_frame hd (fun b hb => by simp [Ptr.block] at hb; subst hb; exact (hMb _ hGP2).symm)
      rw [vectorData_unique hd' hdsh95] at e; have := hdsh0b _ e; cxx_omega) _ _
    (fun m101 d101 hs101 hd101 hcm101 => ?_)
  have hf101 := hcm101.val_ne
  have hwf101 := hcm101.wf hwfb
  have hn101 := hcm101.next_eq
  have hd101' : vectorData R95 (.loc m61.next ([] ++ [1])) d101 :=
    vectorData_frame hd101 (fun b hb => by simp [Ptr.block] at hb; subst hb; exact (hMb _ hGP2).symm)
  rw [vectorData_unique hd101' hdsh95] at hs101
  simp only [Mem.allocate_next, hn95] at hn101
  have hm101 : ∀ b, b < m92.next → m101.val b = R95.val b := fun b hb => by rw [hf101 b (by cxx_omega), hMb b hb]
  have hA0_101 := hA0K m101 (fun b hb => by rw [hm101 b (by cxx_omega), hLowG95 b hb])
  refine wp_consequence (fun _ m102 h102 => ?_) (fun _ _ h => h.elim)
    (add_unsigned_correct (.loc (m92.next + 3) []) (.loc (M5.next + 1) []) dsh0 _ _ _ (m92.next + 2) [] m101 hwf101
      hs101 hA0_101 VEC (by rw [Mem.read_of_val_eq (hf101 _ (by cxx_omega))]; simp [Mem.read_loc, Mem.val_allocate, hn95])
      (by simp at hrl0 ⊢; cxx_omega) (by simp; cxx_omega) (by simp [Ptr.block]) (by simp [Ptr.block]; cxx_omega)
      (fun _ e => by have := hdsh0b _ e; cxx_omega)
      (fun hp e => by
        have hne : min kk zs.length ≠ 0 := by intro h0; simp [h0] at hp
        rw [if_neg hne] at e; have := hdzb _ e; cxx_omega))
  obtain ⟨zA2, hzA2, hzA2l, hzA2v, hk102, hfr102⟩ := h102
  have hwf102 := hk102.wf
  have hn102 := hk102.next_le
  have hf102 := hk102.val
  simp only [hn101] at hn102 hf102 hfr102
  obtain ⟨dzA2, hdzA2⟩ := vectorAt_data hzA2
  have hdzA2b : ∀ b, dzA2.block = some b → m92.next + 4 ≤ b ∧ b < m102.next := fun b hb =>
    ⟨hfr102 dzA2 hdzA2 b hb, vectorData_blk_lt hzA2 hdzA2 hwf102 b hb⟩
  refine wp_consequence (fun _ m103 h103 => ?_) (fun _ _ h => h.elim)
    (ctor_vector_sign_correct (m92.next + 1) [] (m92.next + 2) [] zA2 0#8 m102 hwf102 VEC .indeterminate
      (by rw [Mem.read_of_val_eq (hf102 _ (by cxx_omega) (by cxx_omega)), Mem.read_of_val_eq (hf101 _ (by cxx_omega))]
          simp [Mem.read_loc, Mem.val_allocate, hn95])
      hzA2 (by cxx_omega) (fun d hd e => by rw [vectorData_unique hd hdzA2] at e; have := hdzA2b _ e; cxx_omega))
  obtain ⟨y77, hy77v, hy77s, hy77val, hy77n, he103, hk103, hd103⟩ := h103
  have hwf103 := hk103.wf
  have hn103 := hk103.next_le
  have hf103 := movedBlocks_val hk103
  have hy77s' : m103.read (.loc (m92.next + 1) ([] ++ [1])) = some (.bv 8 0) := by rw [hy77s]; split <;> rfl
  have hdy77 : ∀ d, vectorData m103 (.loc (m92.next + 1) ([] ++ [0])) d → ∀ b, d.block = some b →
      m92.next + 4 ≤ b ∧ b < m103.next := fun d hd b hb => ⟨by
      have := hd103 dzA2 hdzA2
      rw [vectorData_unique hd this] at hb; exact (hdzA2b b hb).1, vectorData_blk_lt hy77v hd hwf103 b hb⟩
  have hP103 : ∀ b, b < m92.next → m103.val b = R95.val b := fun b hb => by
    rw [hf103 b (by cxx_omega) (by cxx_omega) (by cxx_omega) (fun d hd e => by
        rw [vectorData_unique hd hdzA2] at e; have := hdzA2b _ e; cxx_omega),
      hf102 b (by cxx_omega) (by cxx_omega), hm101 b hb]
  -- `BigInt{mul_unsigned_karatsuba(Q0, B0)}`: `t83` at `Q4 = m103.next`, `t84` at `Q4 + 1`, span `t85` at `Q4 + 2`;
  -- then `A_bis = t77 - t83`.
  have hM16 : ∀ b, b < m103.next → (((m103.allocate BIG).allocate VEC).allocate SPN).val b = m103.val b :=
    fun b hb => by rw [Mem.val_allocate_ne (by simp; cxx_omega), Mem.val_allocate_ne (by simp; cxx_omega), Mem.val_allocate_ne (by cxx_omega)]
  have hwf16 : (((m103.allocate BIG).allocate VEC).allocate SPN).wf :=
    Mem.wf_allocate (Mem.wf_allocate (Mem.wf_allocate hwf103 _) _) _
  have hq0_16 := vectorAt_frame hq0_95 hwf95 (fun b hb => by rw [hM16 b (by cxx_omega), hP103 b (by cxx_omega)])
  refine wp_span_ctor_vector (m103.next + 2) [] _ qs0 _ hq0_16 SPN (by simp [Mem.read_loc, Mem.val_allocate])
    (fun d hd e => by
      have hd' : vectorData R95 (.loc m61.next ([] ++ [0])) d := vectorData_frame hd (fun b hb => by
        simp [Ptr.block] at hb; subst hb; rw [hM16 _ (by cxx_omega), hP103 _ (by cxx_omega)])
      rw [vectorData_unique hd' hdq0_95] at e; have := hdq0b _ e; cxx_omega) _ _
    (fun m111 d111 hs111 hd111 hcm111 => ?_)
  have hf111 := hcm111.val_ne
  have hwf111 := hcm111.wf hwf16
  have hn111 := hcm111.next_eq
  have hd111' : vectorData R95 (.loc m61.next ([] ++ [0])) d111 := vectorData_frame hd111 (fun b hb => by
    simp [Ptr.block] at hb; subst hb; rw [hM16 _ (by cxx_omega), hP103 _ (by cxx_omega)])
  rw [vectorData_unique hd111' hdq0_95] at hs111
  simp only [Mem.allocate_next] at hn111
  have hm111 : ∀ b, b < m103.next → m111.val b = m103.val b := fun b hb => by rw [hf111 b (by cxx_omega), hM16 b hb]
  have hK111 := hKeep m111 (fun b hb => by
    rw [hm111 b (by cxx_omega), hP103 b (by cxx_omega), hLowG95 b (by cxx_omega), hLow61 b hb])
  have hq0l : qs0.length ≤ (zs.drop (min kk zs.length)).length := by
    refine length_le_of_value_lt_pow qs0 hnq0 _ (Nat.lt_of_le_of_lt ?_ (value_lt _))
    rw [hval0]; exact Nat.le_trans (Nat.le_mul_of_pos_right _ hBpos) (Nat.le_add_right _ _)
  refine wp_consequence (fun _ m112 h112 => ?_) (fun _ _ h => h.elim)
    (mul_unsigned_karatsuba_correct (max qs0.length kk) (by simp at hq0l; cxx_omega) _ _ dq0 db qs0 (ys.take kk)
      (m103.next + 1) [] m111 hwf111 hs111 hK111.2.1 (by simp; cxx_omega) VEC
      (by rw [Mem.read_of_val_eq (hf111 _ (by cxx_omega))]; simp [Mem.read_loc, Mem.val_allocate])
      (by simp [Ptr.block]) (by simp [Ptr.block]; cxx_omega)
      (fun _ e => by have := hdq0b _ e; cxx_omega) (fun _ e => by have := hdbl _ e; cxx_omega))
  obtain ⟨zP2, hzP2, hzP2l, hzP2v, hk112, hfr112⟩ := h112
  have hwf112 := hk112.wf
  have hn112 := hk112.next_le
  have hf112 := hk112.val
  simp only [hn111] at hn112 hf112 hfr112
  obtain ⟨dzP2, hdzP2⟩ := vectorAt_data hzP2
  have hdzP2b : ∀ b, dzP2.block = some b → m103.next + 3 ≤ b ∧ b < m112.next := fun b hb =>
    ⟨hfr112 dzP2 hdzP2 b hb, vectorData_blk_lt hzP2 hdzP2 hwf112 b hb⟩
  refine wp_consequence (fun _ m113 h113 => ?_) (fun _ _ h => h.elim)
    (ctor_vector_sign_correct (m103.next) [] (m103.next + 1) [] _ 0#8 m112 hwf112 VEC .indeterminate
      (by rw [Mem.read_of_val_eq (hf112 _ (by cxx_omega) (by cxx_omega)), Mem.read_of_val_eq (hf111 _ (by cxx_omega))]
          simp [Mem.read_loc, Mem.val_allocate])
      hzP2 (by cxx_omega) (fun d hd e => by rw [vectorData_unique hd hdzP2] at e; have := hdzP2b _ e; cxx_omega))
  obtain ⟨y83, hy83v, hy83s, hy83val, hy83n, he113, hk113, hd113⟩ := h113
  have hwf113 := hk113.wf
  have hn113 := hk113.next_le
  have hf113 := movedBlocks_val hk113
  have hy83s' : m113.read (.loc m103.next ([] ++ [1])) = some (.bv 8 0) := by rw [hy83s]; split <;> rfl
  have hd83 := hd113 dzP2 hdzP2
  have hlow113 : ∀ b, b < m103.next → m113.val b = m103.val b := fun b hb => by
    rw [hf113 b (by cxx_omega) (by cxx_omega) (by cxx_omega) (fun d hd e => by
        rw [vectorData_unique hd hdzP2] at e; have := hdzP2b _ e; cxx_omega),
      hf112 b (by cxx_omega) (by cxx_omega), hm111 b hb]
  have hx113 : bigIntAt m113 (m92.next + 1) [] y77 0 :=
    bigIntAt_congr ⟨hy77v, hy77s'⟩ (hlow113 _ (by cxx_omega)) (fun d hd b hb => hlow113 b (hdy77 d hd b hb).2)
  have hzA2lt : zA2.length < 2 ^ 58 := by rw [hzA2l]; simp at hrl0 ⊢; cxx_omega
  have hy77l : y77.length < 2 ^ 59 := by
    have := length_le_of_value_lt_pow y77 hy77n zA2.length (by rw [hy77val]; exact value_lt zA2); cxx_omega
  have hy83l : y83.length < 2 ^ 59 := by
    have := length_le_of_value_lt_pow y83 hy83n _ (by rw [hy83val]; exact value_lt _)
    simp at this hzP2l hq0l; cxx_omega
  refine wp_consequence (fun _ m114 h114 => ?_) (fun _ _ h => h.elim)
    (operator_minus_correct (m92.next + 1) [] m103.next [] m92.next [] y77 y83 0 0 m113 hwf113 hx113 ⟨hy83v, hy83s'⟩
      hy77n hy83n (Or.inl rfl) (Or.inl rfl) hy77l hy83l VEC .indeterminate
      (by rw [Mem.read_of_val_eq (hlow113 _ (by cxx_omega)), Mem.read_of_val_eq (hf103 _ (by cxx_omega) (by cxx_omega) (by cxx_omega)
            (fun d hd e => by rw [vectorData_unique hd hdzA2] at e; have := hdzA2b _ e; cxx_omega)),
            Mem.read_of_val_eq (hf102 _ (by cxx_omega) (by cxx_omega)), Mem.read_of_val_eq (hf101 _ (by cxx_omega))]
          simp [Mem.read_loc, Mem.val_allocate, hn95])
      (by cxx_omega) (by cxx_omega) (Or.inl (by cxx_omega))
      (fun d hd e => by
        have hd' : vectorData m103 (.loc (m92.next + 1) ([] ++ [0])) d := vectorData_frame hd (fun b hb => by
          simp [Ptr.block] at hb; subst hb; exact (hlow113 _ (by cxx_omega)).symm)
        have := hdy77 d hd' _ e; cxx_omega)
      (fun d hd e => by rw [vectorData_unique hd hd83] at e; have := hdzP2b _ e; cxx_omega))
  obtain ⟨zAb, sAb, hAb114, hAbw, hAbv, hx114, hy114, hk114, hfr114⟩ := h114
  have hwf114 := hk114.wf
  have hn114 := hk114.next_le
  have hf114 := hk114.val
  -- The destructors of the temporaries: `t83`, `t84`, `t85`, `t77`, `t78`, `t79`.
  have hd83_114 : vectorData m114 (.loc m103.next ([] ++ [0])) dzP2 := vectorData_frame hd83 (fun b hb => by
    simp [Ptr.block] at hb; subst hb; exact hf114 _ (by cxx_omega) (by cxx_omega))
  refine wp_consequence (fun _ m' h => ?_) (fun _ _ h => h) (dtor_free_temp hwf114 hy114
    (fun d hd e => by rw [vectorData_unique hd hd83_114] at e; have := hdzP2b _ e; cxx_omega)
    (fun M' => M'.wf ∧ M'.next = m114.next ∧ ∀ b, b ≠ m103.next →
      (∀ d, vectorData m114 (.loc m103.next ([] ++ [0])) d → d.block ≠ some b) → M'.val b = m114.val b) _
    (fun M' h1 h2 h3 => ⟨h1, h2, h3⟩))
  obtain ⟨his121, hwf121, hn121, hf121⟩ := h
  refine ⟨his121, ?_⟩
  generalize m'.deallocate m103.next = R121 at hwf121 hn121 hf121 ⊢
  have hf121' : ∀ b, b ≠ m103.next → dzP2.block ≠ some b → R121.val b = m114.val b := fun b h1 h2 =>
    hf121 b h1 (fun d hd e => by rw [vectorData_unique hd hd83_114] at e; exact h2 e)
  have he121 : R121.read (.loc (m103.next + 1) []) = some (.struct [.ptr .null, .bv 64 0, .bv 64 0]) := by
    rw [Mem.read_of_val_eq (hf121' _ (by cxx_omega) (fun e => by have := hdzP2b _ e; cxx_omega)),
      Mem.read_of_val_eq (hf114 _ (by cxx_omega) (by cxx_omega))]; exact he113
  refine wp_consequence (fun _ m' h => ?_) (fun _ _ h => h)
    (vdtor_empty hwf121 he121 (fun M' => M'.wf ∧ M'.next = R121.next ∧ ∀ b, b ≠ m103.next + 1 → M'.val b = R121.val b) _
      (fun M' a b c => ⟨a, b, c⟩))
  obtain ⟨his122, hwf122, hn122, hf122⟩ := h
  refine ⟨his122, ?_⟩
  generalize m'.deallocate (m103.next + 1) = R122 at hwf122 hn122 hf122 ⊢
  have hR122v : ∀ b, b ≠ m103.next → b ≠ m103.next + 1 → dzP2.block ≠ some b → R122.val b = m114.val b :=
    fun b h1 h2 h3 => by rw [hf122 b h2, hf121' b h1 h3]
  refine ⟨by
      rw [hR122v _ (by cxx_omega) (by cxx_omega) (fun e => by have := hdzP2b _ e; cxx_omega), hf114 _ (by cxx_omega) (by cxx_omega),
        hf113 _ (by cxx_omega) (by cxx_omega) (by cxx_omega)
          (fun d hd e => by rw [vectorData_unique hd hdzP2] at e; have := hdzP2b _ e; cxx_omega),
        hf112 _ (by cxx_omega) (by cxx_omega)]
      exact Mem.val_isSome_of_read hs111.1, ?_⟩
  have hwf123 : (R122.deallocate (m103.next + 2)).wf := Mem.wf_deallocate hwf122 (by cxx_omega)
  generalize hR123 : R122.deallocate (m103.next + 2) = R123 at hwf123 ⊢
  have hR123all : ∀ b, b ≠ m103.next → b ≠ m103.next + 1 → b ≠ m103.next + 2 → dzP2.block ≠ some b →
      R123.val b = m114.val b := fun b h1 h2 h3 h4 => by rw [← hR123, Mem.val_deallocate_ne h3, hR122v b h1 h2 h4]
  have hn123 : R123.next = m114.next := by rw [← hR123]; simp [hn122, hn121]
  -- `~BigInt()` of `t77`, `~vector()` of the moved-from `t78`, `free t79`: the memory `L1` of the second loop.
  have hlow103_114 : ∀ b, b < m103.next → b ≠ m92.next → m114.val b = m103.val b := fun b h1 h2 => by
    rw [hf114 b (by cxx_omega) h2, hlow113 b h1]
  have hR123v : ∀ b, b < m103.next → R123.val b = m114.val b := fun b hb =>
    hR123all b (by cxx_omega) (by cxx_omega) (by cxx_omega) (fun e => by have := hdzP2b _ e; cxx_omega)
  have hx123 : bigIntAt R123 (m92.next + 1) [] y77 0 := bigIntAt_congr hx114 (hR123v _ (by cxx_omega))
    (fun d hd b hb => hR123v b (by
      have hd' : vectorData m103 (.loc (m92.next + 1) ([] ++ [0])) d := vectorData_frame hd (fun b' hb' => by
        simp [Ptr.block] at hb'; subst hb'; exact (hlow103_114 _ (by cxx_omega) (by cxx_omega)).symm)
      exact (hdy77 d hd' b hb).2))
  obtain ⟨d77, hd77⟩ := vectorAt_data hx123.1
  have hd77_103 : vectorData m103 (.loc (m92.next + 1) ([] ++ [0])) d77 := vectorData_frame hd77 (fun b' hb' => by
    simp [Ptr.block] at hb'; subst hb'; rw [hR123v _ (by cxx_omega), hlow103_114 _ (by cxx_omega) (by cxx_omega)])
  have hd77b : ∀ b, d77.block = some b → m92.next + 4 ≤ b ∧ b < m103.next := hdy77 d77 hd77_103
  refine wp_consequence (fun _ m' h => ?_) (fun _ _ h => h) (dtor_free_temp hwf123 hx123
    (fun d hd e => by rw [vectorData_unique hd hd77] at e; have := hd77b _ e; cxx_omega)
    (fun M' => M'.wf ∧ M'.next = R123.next ∧ ∀ b, b ≠ m92.next + 1 →
      (∀ d, vectorData R123 (.loc (m92.next + 1) ([] ++ [0])) d → d.block ≠ some b) → M'.val b = R123.val b) _
    (fun M' h1 h2 h3 => ⟨h1, h2, h3⟩))
  obtain ⟨his124, hwf124, hn124, hf124⟩ := h
  refine ⟨his124, ?_⟩
  generalize m'.deallocate (m92.next + 1) = R124 at hwf124 hn124 hf124 ⊢
  have hf124' : ∀ b, b ≠ m92.next + 1 → d77.block ≠ some b → R124.val b = R123.val b := fun b h1 h2 =>
    hf124 b h1 (fun d hd e => by rw [vectorData_unique hd hd77] at e; exact h2 e)
  have he124 : R124.read (.loc (m92.next + 2) []) = some (.struct [.ptr .null, .bv 64 0, .bv 64 0]) := by
    rw [Mem.read_of_val_eq (hf124' _ (by cxx_omega) (fun e => by have := hd77b _ e; cxx_omega)),
      Mem.read_of_val_eq (hR123v _ (by cxx_omega)), Mem.read_of_val_eq (hlow103_114 _ (by cxx_omega) (by cxx_omega))]; exact he103
  refine wp_consequence (fun _ m' h => ?_) (fun _ _ h => h)
    (vdtor_empty hwf124 he124 (fun M' => M'.wf ∧ M'.next = R124.next ∧ ∀ b, b ≠ m92.next + 2 → M'.val b = R124.val b) _
      (fun M' a b c => ⟨a, b, c⟩))
  obtain ⟨his125, hwf125, hn125, hf125⟩ := h
  refine ⟨his125, ?_⟩
  generalize m'.deallocate (m92.next + 2) = R125 at hwf125 hn125 hf125 ⊢
  refine ⟨by
      rw [hf125 _ (by cxx_omega), hf124' _ (by cxx_omega) (fun e => by have := hd77b _ e; cxx_omega), hR123v _ (by cxx_omega),
        hlow103_114 _ (by cxx_omega) (by cxx_omega), hf103 _ (by cxx_omega) (by cxx_omega) (by cxx_omega)
          (fun d hd e => by rw [vectorData_unique hd hdzA2] at e; have := hdzA2b _ e; cxx_omega),
        hf102 _ (by cxx_omega) (by cxx_omega)]
      exact Mem.val_isSome_of_read hs101.1, ?_⟩
  have hwfL1 : (R125.deallocate (m92.next + 3)).wf := Mem.wf_deallocate hwf125 (by cxx_omega)
  generalize hL1 : R125.deallocate (m92.next + 3) = L1 at hwfL1 ⊢
  have hnL1 : L1.next = m114.next := by rw [← hL1]; simp [hn125, hn124, hn123]
  have hL1all : ∀ b, b ≠ m92.next + 1 → b ≠ m92.next + 2 → b ≠ m92.next + 3 → d77.block ≠ some b →
      b ≠ m103.next → b ≠ m103.next + 1 → b ≠ m103.next + 2 → dzP2.block ≠ some b → L1.val b = m114.val b :=
    fun b h1 h2 h3 h4 h5 h6 h7 h8 => by
      rw [← hL1, Mem.val_deallocate_ne h3, hf125 b h2, hf124' b h1 h4, hR123all b h5 h6 h7 h8]
  have hL1low : ∀ b, b < m92.next → L1.val b = R95.val b := fun b hb => by
    rw [hL1all b (by cxx_omega) (by cxx_omega) (by cxx_omega) (fun e => by have := hd77b _ e; cxx_omega) (by cxx_omega) (by cxx_omega)
      (by cxx_omega) (fun e => by have := hdzP2b _ e; cxx_omega), hlow103_114 b (by cxx_omega) (by cxx_omega), hP103 b hb]
  obtain ⟨dAb, hdAb⟩ := vectorAt_data hAb114.1
  have hdAbb : ∀ b, dAb.block = some b → m113.next ≤ b ∧ b < m114.next := fun b hb =>
    ⟨hfr114 dAb hdAb b hb, vectorData_blk_lt hAb114.1 hdAb hwf114 b hb⟩
  have hfresh1 : ∀ b, m113.next ≤ b → L1.val b = m114.val b := fun b hb =>
    hL1all b (by cxx_omega) (by cxx_omega) (by cxx_omega) (fun e => by have := hd77b _ e; cxx_omega) (by cxx_omega) (by cxx_omega)
      (by cxx_omega) (fun e => by have := hdzP2b _ e; cxx_omega)
  have hAb1 : bigIntAt L1 m92.next [] zAb sAb := bigIntAt_congr hAb114
    (hL1all _ (by cxx_omega) (by cxx_omega) (by cxx_omega) (fun e => by have := hd77b _ e; cxx_omega) (by cxx_omega) (by cxx_omega) (by cxx_omega)
      (fun e => by have := hdzP2b _ e; cxx_omega))
    (fun d hd b hb => by rw [vectorData_unique hd hdAb] at hb; exact hfresh1 b (hdAbb b hb).1)
  have hdAb1 : vectorData L1 (.loc m92.next ([] ++ [0])) dAb := vectorData_frame hdAb (fun b hb => by
    simp [Ptr.block] at hb; subst hb
    exact hL1all _ (by cxx_omega) (by cxx_omega) (by cxx_omega) (fun e => by have := hd77b _ e; cxx_omega) (by cxx_omega) (by cxx_omega)
      (by cxx_omega) (fun e => by have := hdzP2b _ e; cxx_omega))
  as_lemma
  -- The second correction loop (`while (A_bis.is_negative())`): `A_bis = A' − q·b < b`, `q` in `arg_1.first`
  -- (storage `dq0`, length of `Q0`, at most `Q0`), decreasing.
  have hsplitv : value zs = value (zs.take (min kk zs.length)) + 1 * 2 ^ (W * kk) * value (zs.drop (min kk zs.length)) := by
    rcases hj with h | ⟨h, hle⟩
    · rw [h, Nat.one_mul]; exact value_take_drop zs kk
    · rw [h, List.take_of_length_le (Nat.le_refl _), List.drop_of_length_le (Nat.le_refl _)]; simp [value]
  obtain ⟨hid2, hlt2⟩ := half_step (value zs) (value (zs.take (min kk zs.length))) (value (zs.drop (min kk zs.length)))
    (value ys) (value (ys.take kk)) (value (ys.drop kk)) (value qs0) (value rs0) (2 ^ (W * kk)) 1
    hsplitv (value_take_drop ys kk) hval0 hrlt0
    (by rw [Nat.one_mul]; exact Nat.lt_of_lt_of_le (value_lt _) (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_left _ (by simp only [List.length_take]; cxx_omega))))
  have hAv1 : toInt zAb sAb = (value zs : Int) - ((value qs0 * value ys : Nat) : Int) := by
    rw [hAbv, toInt_zero, toInt_zero, hy77val, hzA2v, value_rep_append, hy83val, hzP2v]
    have := hid2; push_cast at this ⊢; grind
  have hAlt1 : toInt zAb sAb < ((value ys : Nat) : Int) := by
    rw [hAbv, toInt_zero, toInt_zero, hy77val, hzA2v, value_rep_append, hy83val, hzP2v]
    have := hlt2; push_cast at this ⊢; grind
  have hq0_L1 : vectorAt 64 L1 (.loc m61.next ([] ++ [0])) (qs0.map Storable.toVal) :=
    vectorAt_frame hq0_95 hwf95 (fun b hb => hL1low b (by cxx_omega))
  refine wp_forever _ _ (fun _ M' => ∃ (qs' zs' : List (BitVec W)) (s' : BitVec 8),
      vectorAt 64 M' (.loc m61.next ([] ++ [0])) (qs'.map Storable.toVal) ∧
      vectorData M' (.loc m61.next ([] ++ [0])) dq0 ∧ qs'.length = qs0.length ∧ value qs' ≤ value qs0 ∧
      bigIntAt M' m92.next [] zs' s' ∧ WellFormed zs' s' ∧
      (∀ d, vectorData M' (.loc m92.next ([] ++ [0])) d → ∀ b, d.block = some b → m92.next + 4 ≤ b) ∧
      toInt zs' s' = (value zs : Int) - ((value qs' * value ys : Nat) : Int) ∧ toInt zs' s' < ((value ys : Nat) : Int) ∧
      M'.wf ∧ L1.next ≤ M'.next ∧ (∀ b, b < m92.next → dq0.block ≠ some b → M'.val b = L1.val b))
    (fun _ M' => vecVal M' (.loc m61.next ([] ++ [0]))) _ _ L1
    ⟨qs0, zAb, sAb, hq0_L1,
      vectorData_frame hdq0_95 (fun b hb => by simp [Ptr.block] at hb; subst hb; exact hL1low _ (by cxx_omega)),
      rfl, Nat.le_refl _, hAb1, hAbw,
      fun d hd b hb => by rw [vectorData_unique hd hdAb1] at hb; have := hdAbb b hb; cxx_omega,
      hAv1, hAlt1, hwfL1, Nat.le_refl _, fun b _ _ => rfl⟩ (fun u M' hI => ?_)
  obtain ⟨qs', zs', s', hqv', hqd', hql', hqle', hz', hzw', hzd', hzv', hzlt', hwfM', hnM', hfM'⟩ := hI
  cxx_vcgen
  have hOldM' : ∀ b, b < m.next → M'.val b = m.val b := fun b hb => by
    rw [hfM' b (by cxx_omega) (fun e => by have := hdq0b _ e; cxx_omega), hL1low b (by cxx_omega), hLowG95 b (by cxx_omega),
      hLow61 b (by cxx_omega), hO4 b hb]
  obtain ⟨dz', hdz'⟩ := vectorAt_data hz'.1
  have hdzb' : ∀ b, dz'.block = some b → m92.next + 4 ≤ b ∧ b < M'.next := fun b hb =>
    ⟨hzd' dz' hdz' b hb, vectorData_blk_lt hz'.1 hdz' hwfM' b hb⟩
  have hPM' : m92.next < M'.next := Mem.blk_lt_of_read hwfM' hz'.2
  have hLtot' : kk + ys.length + qs0.length + ys.length < 2 ^ 59 := by simp at hq0l; cxx_omega
  have hvzs : value zs < 2 ^ (W * (kk + ys.length + qs0.length + ys.length)) :=
    Nat.lt_of_lt_of_le (value_lt zs) (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by cxx_omega)))
  have hvqy : value qs' * value ys < 2 ^ (W * (kk + ys.length + qs0.length + ys.length)) := by
    have h1 : value qs' * value ys ≤ value qs0 * value ys := Nat.mul_le_mul_right _ hqle'
    have h2 : value qs0 * value ys < 2 ^ (W * qs0.length) * 2 ^ (W * ys.length) :=
      Nat.mul_lt_mul_of_lt_of_le (value_lt qs0) (Nat.le_of_lt (value_lt ys)) (Nat.two_pow_pos _)
    rw [← Nat.pow_add, ← Nat.mul_add] at h2
    exact Nat.lt_of_le_of_lt h1 (Nat.lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_left _ (by cxx_omega))))
  have hzl' : zs'.length < 2 ^ 59 := by
    have := len_le_of_diff zs' hzw'.1 (toInt zs' s') (natAbs_toInt zs' s') (value zs) (value qs' * value ys)
      (2 ^ (W * (kk + ys.length + qs0.length + ys.length))) (kk + ys.length + qs0.length + ys.length) hvzs hvqy hzv'
      (Nat.le_refl _)
    cxx_omega
  refine is_negative_correct m92.next [] zs' s' M' hz' hzw' _ _ ⟨fun hdone => ?_, fun hneg => ?_⟩
  rotate_left
  · -- One turn: `decrement_unsigned(Q0)`, `BigInt{b}` at `M1.next`, `A_bis += …`, its destructor.
    have hneg' : toInt zs' s' < 0 := by simpa using hneg
    obtain ⟨hq0', hst1', hst2'⟩ := corr_step (value zs) (value ys) (value qs') (toInt zs' s') hzv' hzlt' hneg'
    refine wp_consequence (fun r M1 h1 => ?_) (fun _ _ h => h.elim)
        (decrement_unsigned_correct _ qs' M' hwfM' hqv' hq0')
    obtain ⟨-, ns, hns, hnsl, hnsv, hwf1, hn1, hf1, hd1⟩ := h1
    have hf1' : ∀ b, b < M'.next → dq0.block ≠ some b → M1.val b = M'.val b := fun b h1 h2 =>
      hf1 b h1 (fun d hd e => by rw [vectorData_unique hd hqd'] at e; exact h2 e)
    have hO1 : ∀ b, b < m.next → (M1.allocate BIG).val b = m.val b := fun b hb => by
      rw [Mem.val_allocate_ne (by cxx_omega), hf1' b (by cxx_omega) (fun e => by have := hdq0b _ e; cxx_omega), hOldM' b hb]
    refine wp_consequence (fun _ M3 h3 => ?_) (fun _ _ h => h.elim)
      (ctor_span_correct M1.next [] sb db ys 0#8 (Or.inl rfl) (M1.allocate BIG) (Mem.wf_allocate hwf1 _) (hsbK _ hO1)
        (by cxx_omega) (fun e => by have := spanAt_blk_lt hb hwf _ e; cxx_omega) (fun _ e => by have := hdbl _ e; cxx_omega)
        VEC .indeterminate (by simp [Mem.read_loc, Mem.val_allocate]))
    obtain ⟨yB, syB, hyB, hyBw, hyBv, hwf3, hn3, hf3, hfr3⟩ := h3
    simp only [Mem.allocate_next] at hn3 hf3 hfr3
    have hyBv' : toInt yB syB = (value ys : Int) := by rw [hyBv]; simp [signed]
    have hsyB : syB = 0 := sign_zero_of_nonneg yB syB hyBw (by rw [hyBv']; cxx_omega)
    subst hsyB
    rw [toInt_zero] at hyBv'
    have hyBval : value yB = value ys := by exact_mod_cast hyBv'
    obtain ⟨dyB, hdyB⟩ := vectorAt_data hyB.1
    have hdyBb : ∀ b, dyB.block = some b → M1.next + 1 ≤ b ∧ b < M3.next := fun b hb =>
      ⟨hfr3 dyB hdyB b hb, vectorData_blk_lt hyB.1 hdyB hwf3 b hb⟩
    have hM3M : ∀ b, b < M'.next → dq0.block ≠ some b → M3.val b = M'.val b := fun b h1 h2 => by
      rw [hf3 b (by cxx_omega) (by cxx_omega), Mem.val_allocate_ne (by cxx_omega), hf1' b h1 h2]
    have hz3 : bigIntAt M3 m92.next [] zs' s' := bigIntAt_congr hz' (hM3M _ hPM' (fun e => by have := hdq0b _ e; cxx_omega))
      (fun d hd b hb => by
        rw [vectorData_unique hd hdz'] at hb; have := hdzb' b hb
        exact hM3M b this.2 (fun e => by have := hdq0b _ e; cxx_omega))
    have hdz3 : vectorData M3 (.loc m92.next ([] ++ [0])) dz' := vectorData_frame hdz' (fun b hb => by
      simp [Ptr.block] at hb; subst hb; exact hM3M _ hPM' (fun e => by have := hdq0b _ e; cxx_omega))
    have hyBl : yB.length < 2 ^ 59 := by
      have := length_le_of_value_lt_pow yB hyBw.1 ys.length (by rw [hyBval]; exact value_lt _); cxx_omega
    refine wp_consequence (fun r M4' h4 => ?_) (fun _ _ h => h.elim)
      (add_assign_correct m92.next [] M1.next [] zs' yB s' 0 M3 hwf3 hz3 hyB hzw' hyBw hzl' hyBl (by cxx_omega)
        (fun d hd e => by rw [vectorData_unique hd hdz3] at e; have := hdzb' _ e; cxx_omega)
        (fun d hd e => by rw [vectorData_unique hd hdz3] at e; have := hdzb' _ e; cxx_omega)
        (fun d hd e => by rw [vectorData_unique hd hdyB] at e; have := hdyBb _ e; cxx_omega)
        (fun dx dy hdx hdy b ex ey => by
          rw [vectorData_unique hdx hdz3] at ex; rw [vectorData_unique hdy hdyB] at ey
          have := hdzb' _ ex; have := hdyBb _ ey; cxx_omega))
    obtain ⟨-, zs'', s'', hz4, hzw4, hzv4, hwf4, hn4, hf4, hd4⟩ := h4
    have hdz4 : ∀ d, vectorData M4' (.loc m92.next ([] ++ [0])) d → ∀ b, d.block = some b →
        (m92.next + 4 ≤ b ∧ b < M'.next) ∨ M3.next ≤ b := fun d hd b hb => by
      by_cases hlt : b < M3.next
      · have := hd4 d b hd hb hlt; rw [vectorData_unique this hdz3] at hb; exact Or.inl (hdzb' b hb)
      · exact Or.inr (by cxx_omega)
    have hM4M3 : ∀ b, b < M3.next → b ≠ m92.next → dz'.block ≠ some b → M4'.val b = M3.val b := fun b h1 h2 h3 =>
      hf4 b h1 h2 (fun d hd e => by rw [vectorData_unique hd hdz3] at e; exact h3 e)
    -- `~BigInt()` of `t91`, `free t91`.
    have hyB4 : bigIntAt M4' M1.next [] yB 0 := bigIntAt_congr hyB
      (hM4M3 _ (by cxx_omega) (by cxx_omega) (fun e => by have := hdzb' _ e; cxx_omega))
      (fun d hd b hb => by
        rw [vectorData_unique hd hdyB] at hb; have := hdyBb b hb
        exact hM4M3 b (by cxx_omega) (by cxx_omega) (fun e => by have := hdzb' _ e; cxx_omega))
    have hdyB4 : vectorData M4' (.loc M1.next ([] ++ [0])) dyB := vectorData_frame hdyB (fun b hb => by
      simp [Ptr.block] at hb; subst hb; exact hM4M3 _ (by cxx_omega) (by cxx_omega) (fun e => by have := hdzb' _ e; cxx_omega))
    refine wp_consequence (fun _ m' h => ?_) (fun _ _ h => h) (dtor_free_temp hwf4 hyB4
      (fun d hd e => by rw [vectorData_unique hd hdyB4] at e; have := hdyBb _ e; cxx_omega)
      (fun M'' => M''.wf ∧ M''.next = M4'.next ∧ ∀ b, b ≠ M1.next →
        (∀ d, vectorData M4' (.loc M1.next ([] ++ [0])) d → d.block ≠ some b) → M''.val b = M4'.val b) _
      (fun M'' h1 h2 h3 => ⟨h1, h2, h3⟩))
    obtain ⟨his5, hwf5, hn5, hf5⟩ := h
    refine ⟨his5, ?_⟩
    generalize m'.deallocate M1.next = R5 at hwf5 hn5 hf5 ⊢
    have hR5 : ∀ b, b ≠ M1.next → dyB.block ≠ some b → R5.val b = M4'.val b := fun b h1 h2 =>
      hf5 b h1 (fun d hd e => by rw [vectorData_unique hd hdyB4] at e; exact h2 e)
    have hR5M : ∀ b, b < M'.next → b ≠ m92.next → dq0.block ≠ some b → dz'.block ≠ some b → R5.val b = M'.val b :=
      fun b h1 h2 h3 h4 => by
        rw [hR5 b (by cxx_omega) (fun e => by have := hdyBb _ e; cxx_omega), hM4M3 b (by cxx_omega) h2 h4, hM3M b h1 h3]
    have hd1' := hd1 dq0 hqd'
    have hargk : ∀ b, b < M1.next → b ≠ m92.next → dz'.block ≠ some b → R5.val b = M1.val b := fun b hlt h2 h3 => by
      rw [hR5 b (by cxx_omega) (fun e => by have := hdyBb _ e; cxx_omega), hM4M3 b (by cxx_omega) h2 h3, hf3 b (by cxx_omega)
          (by cxx_omega),
        Mem.val_allocate_ne (Nat.ne_of_lt hlt)]
    have hns5 : vectorAt 64 R5 (.loc m61.next ([] ++ [0])) (ns.map Storable.toVal) :=
      vectorAt_congr hns hd1' (fun b hb => by
          simp [Ptr.block] at hb; subst hb; exact hargk _ (by cxx_omega) (by cxx_omega) (fun e => by have := hdzb' _ e; cxx_omega))
        (fun b hb => by have := hdq0b b hb; exact hargk b (by cxx_omega) (by cxx_omega) (fun e => by have := hdzb' _ e; cxx_omega))
    have hdq5 : vectorData R5 (.loc m61.next ([] ++ [0])) dq0 := vectorData_frame hd1' (fun b hb => by
      simp [Ptr.block] at hb; subst hb; exact hargk _ (by cxx_omega) (by cxx_omega) (fun e => by have := hdzb' _ e; cxx_omega))
    obtain ⟨dz4, hdz4v⟩ := vectorAt_data hz4.1
    have hdz4b := hdz4 dz4 hdz4v
    have hz5 : bigIntAt R5 m92.next [] zs'' s'' := bigIntAt_congr hz4
      (hR5 _ (by cxx_omega) (fun e => by have := hdyBb _ e; cxx_omega))
      (fun d hd b hb => by
        rw [vectorData_unique hd hdz4v] at hb
        rcases hdz4b b hb with h | h
        · exact hR5 b (by cxx_omega) (fun e => by have := hdyBb _ e; cxx_omega)
        · exact hR5 b (by cxx_omega) (fun e => by have := hdyBb _ e; cxx_omega))
    have hdz5 : vectorData R5 (.loc m92.next ([] ++ [0])) dz4 := vectorData_frame hdz4v (fun b hb => by
      simp [Ptr.block] at hb; subst hb; exact hR5 _ (by cxx_omega) (fun e => by have := hdyBb _ e; cxx_omega))
    refine ⟨⟨ns, zs'', s'', hns5, hdq5, by cxx_omega, by cxx_omega, hz5, hzw4, fun d hd b hb => ?_, ?_, ?_, hwf5,
      by cxx_omega, fun b hb hq => ?_⟩, ?_⟩
    · rw [vectorData_unique hd hdz5] at hb
      rcases hdz4b b hb with h | h <;> cxx_omega
    · rw [hzv4, toInt_zero, hyBval, hnsv]; exact hst1'
    · rw [hzv4, toInt_zero, hyBval]; exact hst2'
    · rw [hR5M b (by cxx_omega) (by cxx_omega) hq (fun e => by have := hdzb' _ e; cxx_omega), hfM' b hb hq]
    · rw [vecVal_eq hns5, vecVal_eq hqv', hnsv]; cxx_omega
  -- The second loop is done: `A_bis = A' mod b`, `q0 = ⌊A' / b⌋` in `arg_1.first`.
  have hnn' : 0 ≤ toInt zs' s' := by simp at hdone; cxx_omega
  have hs0' : s' = 0 := sign_zero_of_nonneg zs' s' hzw' hnn'
  subst hs0'
  rw [toInt_zero] at hzv' hzlt' hnn'
  have hMG : ∀ b, b < m61.next → dq0.block ≠ some b → M'.val b = (m61.allocate PAIR).val b := fun b hb hq => by
    rw [hfM' b (by cxx_omega) hq, hL1low b (by cxx_omega), hLowG95 b hb]
  have h61M : ∀ b, b < M.next → (m61.allocate PAIR).val b = M.val b := fun b hb => by
    rw [hlow60 b (by cxx_omega), hm60 b (by cxx_omega), hf5 b hb]
  have hargM' : M'.val (m.next + 16) = M.val (m.next + 16) := by
    rw [hMG _ (by cxx_omega) (fun e => by have := hdq0b _ e; cxx_omega), h61M _ (by cxx_omega)]
  have hqF : vectorAt 64 M' (.loc (m.next + 16) ([] ++ [0])) (qs.map Storable.toVal) :=
    vectorAt_congr hqv hqd (fun b hb => by simp [Ptr.block] at hb; subst hb; exact hargM')
      (fun b hb => by
        have := hdq1b b hb
        rw [hMG b (by cxx_omega) (fun e => by have := hdq0b _ e; cxx_omega), h61M b (by cxx_omega)])
  have hqdF : vectorData M' (.loc (m.next + 16) ([] ++ [0])) dq1 :=
    vectorData_frame hqd (fun b hb => by simp [Ptr.block] at hb; subst hb; exact hargM')
  as_lemma
  -- `Q` at `Qc = M'.next`, span `t93` at `Qc + 1`, `t94` at `Qc + 2`, span `t95` at `Qc + 3`.
  have hQ1 : ∀ b, b < M'.next → ((((M'.allocate VEC).allocate SPN).allocate VEC).allocate SPN).val b = M'.val b :=
    fun b hb => by
      rw [Mem.val_allocate_ne (by simp; cxx_omega), Mem.val_allocate_ne (by simp; cxx_omega), Mem.val_allocate_ne (by simp; cxx_omega),
        Mem.val_allocate_ne (by cxx_omega)]
  have hwfQ1 : ((((M'.allocate VEC).allocate SPN).allocate VEC).allocate SPN).wf :=
    Mem.wf_allocate (Mem.wf_allocate (Mem.wf_allocate (Mem.wf_allocate hwfM' _) _) _) _
  have hargM'n : m.next + 16 < M'.next := by cxx_omega
  refine wp_span_ctor_vector (M'.next + 3) [] _ qs _ (vectorAt_frame hqF hwfM' hQ1) SPN
    (by simp [Mem.read_loc, Mem.val_allocate]) (fun d hd e => by
      have hd' : vectorData M' (.loc (m.next + 16) ([] ++ [0])) d :=
        vectorData_frame hd (fun b hb => by simp [Ptr.block] at hb; subst hb; exact (hQ1 _ hargM'n).symm)
      rw [vectorData_unique hd' hqdF] at e; have := hdq1b _ e; cxx_omega) _ _
    (fun m131 d131 hs131 hd131 hcm131 => ?_)
  have hf131 := hcm131.val_ne
  have hwf131 := hcm131.wf hwfQ1
  have hn131 := hcm131.next_eq
  have hd131' : vectorData M' (.loc (m.next + 16) ([] ++ [0])) d131 :=
    vectorData_frame hd131 (fun b hb => by simp [Ptr.block] at hb; subst hb; exact (hQ1 _ hargM'n).symm)
  rw [vectorData_unique hd131' hqdF] at hs131
  simp only [Mem.allocate_next] at hn131
  refine wp_consequence (fun _ m132 h132 => ?_) (fun _ _ h => h.elim)
    (shift_digits_left_correct (.loc (M'.next + 3) []) dq1 qs K (M'.next + 2) [] m131 hwf131 hs131 (by cxx_omega)
      (by rw [hK]; simp at hq1l; cxx_omega) VEC
      (by rw [Mem.read_of_val_eq (hf131 _ (by cxx_omega))]; simp [Mem.read_loc, Mem.val_allocate])
      (by simp [Ptr.block]) (fun _ e => by have := hdq1b _ e; cxx_omega))
  obtain ⟨hv132, hwf132, hn132, hf132, hd132⟩ := h132
  rw [hK] at hv132
  obtain ⟨d94, hd94⟩ := vectorAt_data hv132
  have hd94b : ∀ b, d94.block = some b → m131.next ≤ b ∧ b < m132.next := fun b hb =>
    ⟨hd132 d94 hd94 b hb, vectorData_blk_lt hv132 hd94 hwf132 b hb⟩
  refine wp_span_ctor_vector (M'.next + 1) [] _ _ m132 hv132 SPN
    (by rw [Mem.read_of_val_eq (hf132 _ (by cxx_omega) (by cxx_omega)), Mem.read_of_val_eq (hf131 _ (by cxx_omega))]
        simp [Mem.read_loc, Mem.val_allocate])
    (fun d hd e => by rw [vectorData_unique hd hd94] at e; have := hd94b _ e; cxx_omega) _ _
    (fun m133 d133 hs133 hd133 hcm133 => ?_)
  have hf133 := hcm133.val_ne
  have hwf133 := hcm133.wf hwf132
  have hn133 := hcm133.next_eq
  rw [vectorData_unique hd133 hd94] at hs133
  -- span `t98` at `m133.next` of `arg_1.first` (`Q0`).
  have hm133 : ∀ b, b < M'.next → m133.val b = M'.val b := fun b hb => by
    rw [hf133 b (by cxx_omega), hf132 b (by cxx_omega) (by cxx_omega), hf131 b (by cxx_omega), hQ1 b hb]
  have hq0F_a : vectorAt 64 (m133.allocate SPN) (.loc m61.next ([] ++ [0])) (qs'.map Storable.toVal) :=
    vectorAt_frame hqv' hwfM' (fun b hb => by rw [Mem.val_allocate_ne (by cxx_omega), hm133 b hb])
  refine wp_span_ctor_vector m133.next [] _ qs' _ hq0F_a SPN
    (by simp [Mem.read_loc, Mem.val_allocate]) (fun d hd e => by
      have hd' : vectorData M' (.loc m61.next ([] ++ [0])) d := vectorData_frame hd (fun b hb => by
        simp [Ptr.block] at hb; subst hb; rw [Mem.val_allocate_ne (by cxx_omega), hm133 _ (by cxx_omega)])
      rw [vectorData_unique hd' hqd'] at e; have := hdq0b _ e; cxx_omega) _ _
    (fun m134 d134 hs134 hd134 hcm134 => ?_)
  have hf134 := hcm134.val_ne
  have hwf134 := hcm134.wf (Mem.wf_allocate hwf133 _)
  have hn134 := hcm134.next_eq
  have hd134' : vectorData M' (.loc m61.next ([] ++ [0])) d134 := vectorData_frame hd134 (fun b hb => by
    simp [Ptr.block] at hb; subst hb; rw [Mem.val_allocate_ne (by cxx_omega), hm133 _ (by cxx_omega)])
  rw [vectorData_unique hd134' hqd'] at hs134
  simp only [Mem.allocate_next] at hn134
  -- `Q = add_unsigned(t93, t98)`.
  have hs133' : spanAt 64 m134 (.loc (M'.next + 1) []) d94 (List.replicate kk (0#W) ++ qs) :=
    span_keep hs133 (by rw [hf134 _ (by cxx_omega), Mem.val_allocate_ne (by cxx_omega)]) (fun _ b hb => by
      have := hd94b b hb; rw [hf134 _ (by cxx_omega), Mem.val_allocate_ne (by cxx_omega)])
  refine wp_consequence (fun _ m135 h135 => ?_) (fun _ _ h => h.elim)
    (add_unsigned_correct (.loc (M'.next + 1) []) (.loc m133.next []) d94 dq0 _ qs' M'.next [] m134 hwf134 hs133' hs134
      VEC (by rw [Mem.read_of_val_eq (hf134 _ (by cxx_omega)), Mem.read_of_val_eq (Mem.val_allocate_ne (by cxx_omega)),
            Mem.read_of_val_eq (hf133 _ (by cxx_omega)), Mem.read_of_val_eq (hf132 _ (by cxx_omega) (by cxx_omega)),
            Mem.read_of_val_eq (hf131 _ (by cxx_omega))]; simp [Mem.read_loc, Mem.val_allocate])
      (by simp at hq1l ⊢; cxx_omega) (by simp at hq0l; cxx_omega) (by simp [Ptr.block]) (by simp [Ptr.block]; cxx_omega)
      (fun _ e => by have := hd94b _ e; cxx_omega) (fun _ e => by have := hdq0b _ e; cxx_omega))
  obtain ⟨zQ, hzQ, hzQl, hzQv, hk135, hfr135⟩ := h135
  have hwf135 := hk135.wf
  have hn135 := hk135.next_le
  have hf135 := hk135.val
  -- `free t98`, `free t93`, `~vector()` of `t94`, `free t95`.
  have hn131' : m131.next = M'.next + 4 := by simpa using hn131
  have hdQb : ∀ d, vectorData m135 (.loc M'.next []) d → ∀ b, d.block = some b → m134.next ≤ b ∧ b < m135.next :=
    fun d hd b hb => ⟨hfr135 d hd b hb, vectorData_blk_lt hzQ hd hwf135 b hb⟩
  refine ⟨by rw [hf135 _ (by cxx_omega) (by cxx_omega)]; exact Mem.val_isSome_of_read hs134.1, by
    rw [Mem.val_deallocate_ne (by cxx_omega), hf135 _ (by cxx_omega) (by cxx_omega), hf134 _ (by cxx_omega), Mem.val_allocate_ne (by cxx_omega)]
    exact Mem.val_isSome_of_read hs133.1, ?_⟩
  have hR1 : ∀ b, b < m134.next → b ≠ M'.next → b ≠ m133.next → b ≠ M'.next + 1 →
      ((m135.deallocate m133.next).deallocate (M'.next + 1)).val b = m133.val b := fun b h1 h2 h3 h4 => by
    rw [Mem.val_deallocate_ne h4, Mem.val_deallocate_ne h3, hf135 b h1 h2, hf134 b h3, Mem.val_allocate_ne (by cxx_omega)]
  have hm133_132 : ∀ b, b < m132.next → b ≠ M'.next + 1 → m133.val b = m132.val b := fun b h1 h2 => hf133 b h2
  have hv94 : vectorAt 64 ((m135.deallocate m133.next).deallocate (M'.next + 1)) (.loc (M'.next + 2) [])
      ((List.replicate kk (0#W) ++ qs).map Storable.toVal) :=
    vectorAt_congr hv132 hd94 (fun b hb => by
        simp [Ptr.block] at hb; subst hb; rw [hR1 _ (by cxx_omega) (by cxx_omega) (by cxx_omega) (by cxx_omega), hm133_132 _
            (by cxx_omega) (by cxx_omega)])
      (fun b hb => by
        have := hd94b b hb
        rw [hR1 _ (by cxx_omega) (by cxx_omega) (by cxx_omega) (by cxx_omega), hm133_132 _ (by cxx_omega) (by cxx_omega)])
  have hd94R : vectorData ((m135.deallocate m133.next).deallocate (M'.next + 1)) (.loc (M'.next + 2) []) d94 :=
    vectorData_frame hd94 (fun b hb => by
      simp [Ptr.block] at hb; subst hb; rw [hR1 _ (by cxx_omega) (by cxx_omega) (by cxx_omega) (by cxx_omega), hm133_132 _
          (by cxx_omega) (by cxx_omega)])
  refine wp_consequence (fun _ m' h => ?_) (fun _ _ h => h)
    (vdtor_free_temp (Mem.wf_deallocate (Mem.wf_deallocate hwf135 (by cxx_omega)) (by simp; cxx_omega)) hv94
      (fun M'' => M''.wf ∧ M''.next = m135.next ∧ ∀ b, b ≠ M'.next + 2 → d94.block ≠ some b →
        M''.val b = ((m135.deallocate m133.next).deallocate (M'.next + 1)).val b) _
      (fun M'' a b c => ⟨a, by simpa using b, fun b h1 h2 => c b h1 (fun d hd e => by
        rw [vectorData_unique hd hd94R] at e; exact h2 e)⟩))
  obtain ⟨his141, hwf141, hn141, hf141⟩ := h
  refine ⟨his141, ?_⟩
  generalize m'.deallocate (M'.next + 2) = R141 at hwf141 hn141 hf141 ⊢
  refine ⟨by
      rw [hf141 _ (by cxx_omega) (fun e => by have := hd94b _ e; cxx_omega), hR1 _ (by cxx_omega) (by cxx_omega) (by cxx_omega) (by cxx_omega),
        hm133_132 _ (by cxx_omega) (by cxx_omega), hf132 _ (by cxx_omega) (by cxx_omega)]
      exact Mem.val_isSome_of_read hs131.1, ?_⟩
  have hwf142 : (R141.deallocate (M'.next + 3)).wf := Mem.wf_deallocate hwf141 (by cxx_omega)
  generalize hR142 : R141.deallocate (M'.next + 3) = R142 at hwf142 ⊢
  have hn142 : R142.next = m135.next := by rw [← hR142]; simp [hn141]
  -- `R142` against `m135`: only the freed temporaries differ.
  have hR142v : ∀ b, b ≠ m133.next → b ≠ M'.next + 1 → b ≠ M'.next + 2 → b ≠ M'.next + 3 → d94.block ≠ some b →
      R142.val b = m135.val b := fun b h1 h2 h3 h4 h5 => by
    rw [← hR142, Mem.val_deallocate_ne h4, hf141 b h3 h5, Mem.val_deallocate_ne h2, Mem.val_deallocate_ne h1]
  have hzQ142 : vectorAt 64 R142 (.loc M'.next []) (zQ.map Storable.toVal) := by
    obtain ⟨dQ, hdQ⟩ := vectorAt_data hzQ
    exact vectorAt_congr hzQ hdQ (fun b hb => by
        simp [Ptr.block] at hb; subst hb; exact hR142v _ (by cxx_omega) (by cxx_omega) (by cxx_omega) (by cxx_omega)
          (fun e => by have := hd94b _ e; cxx_omega))
      (fun b hb => by
        have := hdQb dQ hdQ b hb
        exact hR142v _ (by cxx_omega) (by cxx_omega) (by cxx_omega) (by cxx_omega) (fun e => by have := hd94b _ e; cxx_omega))
  -- `remove_trailing_zeros(Q)`.
  refine wp_consequence (fun _ m143 h143 => ?_) (fun _ _ h => h.elim)
    (remove_trailing_zeros_correct (.loc M'.next []) zQ R142 hwf142 hzQ142)
  obtain ⟨qsF, hqsF, hqsFv, hqsFn, hqsFl, hk143, hd143, -⟩ := h143
  have hwf143 := hk143.wf
  have hn143 := hk143.next_le
  have hf143 := vectorBlocks_val hk143
  -- The blocks below `Qc` in `m143` are those of `M'`.
  have hrb : rb < m.next := Mem.blk_lt_of_read hwf hret
  obtain ⟨dQ, hdQ142⟩ := vectorAt_data hzQ142
  have hdQ143 := hd143 _ hdQ142
  have hdQ_b : ∀ b, dQ.block = some b → m134.next ≤ b ∧ b < m143.next := fun b hb =>
    ⟨(hdQb dQ (vectorData_frame hdQ142 (fun b' hb' => by
        simp [Ptr.block] at hb'; subst hb'
        exact (hR142v _ (by cxx_omega) (by cxx_omega) (by cxx_omega) (by cxx_omega)
            (fun e => by have := hd94b _ e; cxx_omega)).symm)) b hb).1,
      vectorData_blk_lt hqsF hdQ143 hwf143 b hb⟩
  have hFin : ∀ b, b < M'.next → m143.val b = M'.val b := fun b hb => by
    rw [hf143 b (by cxx_omega) (fun e => by simp [Ptr.block] at e; cxx_omega)
        (fun d hd e => by rw [vectorData_unique hd hdQ142] at e; have := hdQ_b _ e; cxx_omega),
      hR142v b (by cxx_omega) (by cxx_omega) (by cxx_omega) (by cxx_omega) (fun e => by have := hd94b _ e; cxx_omega),
      hf135 b (by cxx_omega) (by cxx_omega), hf134 b (by cxx_omega), Mem.val_allocate_ne (by cxx_omega), hm133 b hb]
  have hret' : m143.read (.loc rb rp) = some (.struct [v0, v1]) := by
    have hrbv : m143.val rb = m.val rb := by rw [hFin rb (by cxx_omega), hOldM' rb hrb]
    rw [Mem.read_of_val_eq hrbv]; exact hret
  have hdz143 : vectorData m143 (.loc m92.next ([] ++ [0])) dz' :=
    vectorData_frame hdz' (fun b hb => by simp [Ptr.block] at hb; subst hb; exact hFin _ (by cxx_omega))
  have hzA143 : vectorAt 64 m143 (.loc m92.next ([] ++ [0])) (zs'.map Storable.toVal) :=
    vectorAt_congr hz'.1 hdz' (fun b hb => by simp [Ptr.block] at hb; subst hb; exact hFin _ (by cxx_omega))
      (fun b hb => hFin b (hdzb' b hb).2)
  -- `return {Q, A_bis.raw_data()}`.
  rw [Ptr.field_loc]
  refine wp_consequence (fun _ m144 h144 => ?_) (fun _ _ h => h.elim)
    (pair_ctor_refs_correct rb rp (.loc M'.next []) (.loc m92.next ([] ++ [0])) _ _ m143 hwf143 v0 v1 hret' hqsF hzA143
      (fun e => by simp [Ptr.block] at e; cxx_omega)
      (fun d hd e => by rw [vectorData_unique hd hdz143] at e; have := hdzb' _ e; cxx_omega))
  obtain ⟨hr0, hr1, hwf144, hn144, hf144, hdr0F, hdr1F, hapF⟩ := h144
  have hBase : ∀ b, b < M'.next → b ≠ rb → m144.val b = M'.val b := fun b hb hne => by
    rw [hf144 b (by cxx_omega) hne, hFin b hb]
  -- `~vector()` of `Q`.
  have hQ144 : vectorAt 64 m144 (.loc M'.next []) (qsF.map Storable.toVal) :=
    vectorAt_congr hqsF hdQ143 (fun b hb => by simp [Ptr.block] at hb; subst hb; exact hf144 _ (by cxx_omega) (by cxx_omega))
      (fun b hb => by have := hdQ_b b hb; exact hf144 b (by cxx_omega) (by cxx_omega))
  have hdQ144 : vectorData m144 (.loc M'.next []) dQ :=
    vectorData_frame hdQ143 (fun b hb => by simp [Ptr.block] at hb; subst hb; exact hf144 _ (by cxx_omega) (by cxx_omega))
  refine wp_consequence (fun _ m' h => ?_) (fun _ _ h => h)
    (vdtor_free_temp hwf144 hQ144
      (fun M'' => M''.wf ∧ M''.next = m144.next ∧ ∀ b, b ≠ M'.next → dQ.block ≠ some b → M''.val b = m144.val b) _
      (fun M'' a b c => ⟨a, b, fun b h1 h2 => c b h1 (fun d hd e => by
        rw [vectorData_unique hd hdQ144] at e; exact h2 e)⟩))
  obtain ⟨hisA, hwfS1, hnS1, hfS1⟩ := h
  refine ⟨hisA, ?_⟩
  generalize m'.deallocate M'.next = S1 at hwfS1 hnS1 hfS1 ⊢
  have hS1 : ∀ b, b < M'.next → b ≠ rb → S1.val b = M'.val b := fun b hb hne => by
    rw [hfS1 b (by cxx_omega) (fun e => by have := hdQ_b _ e; cxx_omega), hBase b hb hne]
  have hT1 : ∀ b, (b < m.next ∨ m143.next ≤ b) → S1.val b = m144.val b := fun b hb =>
    hfS1 b (by cxx_omega) (fun e => by have := hdQ_b _ e; cxx_omega)
  -- `~BigInt()` of `A_bis`.
  have hzS1 : bigIntAt S1 m92.next [] zs' 0 := bigIntAt_congr hz' (hS1 _ (by cxx_omega) (by cxx_omega))
    (fun d hd b hb => by rw [vectorData_unique hd hdz'] at hb; have := hdzb' b hb; exact hS1 b (by cxx_omega) (by cxx_omega))
  have hdzS1 : vectorData S1 (.loc m92.next ([] ++ [0])) dz' :=
    vectorData_frame hdz' (fun b hb => by simp [Ptr.block] at hb; subst hb; exact hS1 _ (by cxx_omega) (by cxx_omega))
  refine wp_consequence (fun _ m' h => ?_) (fun _ _ h => h)
    (dtor_free_temp hwfS1 hzS1 (fun d hd e => by rw [vectorData_unique hd hdzS1] at e; have := hdzb' _ e; cxx_omega)
      (fun M'' => M''.wf ∧ M''.next = S1.next ∧ ∀ b, b ≠ m92.next → dz'.block ≠ some b → M''.val b = S1.val b) _
      (fun M'' a b c => ⟨a, b, fun b h1 h2 => c b h1 (fun d hd e => by
        rw [vectorData_unique hd hdzS1] at e; exact h2 e)⟩))
  obtain ⟨hisB, hwfS2, hnS2, hfS2⟩ := h
  refine ⟨hisB, ?_⟩
  generalize m'.deallocate m92.next = S2 at hwfS2 hnS2 hfS2 ⊢
  have hS2 : ∀ b, b < m92.next → b ≠ rb → S2.val b = M'.val b := fun b hb hne => by
    rw [hfS2 b (by cxx_omega) (fun e => by have := hdzb' _ e; cxx_omega), hS1 b (by cxx_omega) hne]
  have hT2 : ∀ b, (b < m.next ∨ m143.next ≤ b) → S2.val b = m144.val b := fun b hb => by
    rw [hfS2 b (by cxx_omega) (fun e => by have := hdzb' _ e; cxx_omega)]; exact hT1 b hb
  -- `~pair()` of `arg_1`.
  have hM'95 : ∀ b, b < m92.next → dq0.block ≠ some b → M'.val b = R95.val b := fun b hb hq => by
    rw [hfM' b hb hq, hL1low b hb]
  have hq0S2 : vectorAt 64 S2 (.loc m61.next ([] ++ [0])) (qs'.map Storable.toVal) :=
    vectorAt_congr hqv' hqd' (fun b hb => by simp [Ptr.block] at hb; subst hb; exact hS2 _ (by cxx_omega) (by cxx_omega))
      (fun b hb => by have := hdq0b b hb; exact hS2 b (by cxx_omega) (by cxx_omega))
  have hdq0S2 : vectorData S2 (.loc m61.next ([] ++ [0])) dq0 :=
    vectorData_frame hqd' (fun b hb => by simp [Ptr.block] at hb; subst hb; exact hS2 _ (by cxx_omega) (by cxx_omega))
  have hsh0S2 : vectorAt 64 S2 (.loc m61.next ([] ++ [1])) ((List.replicate kk (0#W) ++ rs0).map Storable.toVal) :=
    vectorAt_congr hsh95 hdsh95 (fun b hb => by
        simp [Ptr.block] at hb; subst hb
        rw [hS2 _ (by cxx_omega) (by cxx_omega), hM'95 _ (by cxx_omega) (fun e => by have := hdq0b _ e; cxx_omega)])
      (fun b hb => by
        have := hdsh0b b hb
        rw [hS2 b (by cxx_omega) (by cxx_omega), hM'95 b (by cxx_omega) (fun e => by have := hdq0b _ e; cxx_omega)])
  have hdsh0S2 : vectorData S2 (.loc m61.next ([] ++ [1])) dsh0 :=
    vectorData_frame hdsh95 (fun b hb => by
      simp [Ptr.block] at hb; subst hb
      rw [hS2 _ (by cxx_omega) (by cxx_omega), hM'95 _ (by cxx_omega) (fun e => by have := hdq0b _ e; cxx_omega)])
  refine wp_consequence (fun _ m' h => ?_) (fun _ _ h => h)
    (pair_dtor_free hwfS2 hq0S2 hsh0S2 (fun d0 d1 h0 h1 b hb e => by
        rw [vectorData_unique h0 hdq0S2] at hb; rw [vectorData_unique h1 hdsh0S2] at e
        have := hdq0b b hb; have := hdsh0b b e; cxx_omega)
      (fun M'' => M''.wf ∧ M''.next = S2.next ∧
        ∀ b, b ≠ m61.next → dq0.block ≠ some b → dsh0.block ≠ some b → M''.val b = S2.val b) _
      (fun M'' a b c => ⟨a, b, fun b h1 h2 h3 => c b h1
        (fun d hd e => by rw [vectorData_unique hd hdq0S2] at e; exact h2 e)
        (fun d hd e => by rw [vectorData_unique hd hdsh0S2] at e; exact h3 e)⟩))
  obtain ⟨hisC, hwfS3, hnS3, hfS3⟩ := h
  refine ⟨hisC, ?_⟩
  generalize m'.deallocate m61.next = S3 at hwfS3 hnS3 hfS3 ⊢
  have hS3 : ∀ b, b < m61.next → b ≠ rb → S3.val b = M'.val b := fun b hb hne => by
    rw [hfS3 b (by cxx_omega) (fun e => by have := hdq0b _ e; cxx_omega) (fun e => by have := hdsh0b _ e; cxx_omega),
      hS2 b (by cxx_omega) hne]
  have hT3 : ∀ b, (b < m.next ∨ m143.next ≤ b) → S3.val b = m144.val b := fun b hb => by
    rw [hfS3 b (by cxx_omega) (fun e => by have := hdq0b _ e; cxx_omega) (fun e => by have := hdsh0b _ e; cxx_omega)]
    exact hT2 b hb
  -- `free A_prim1`, `free A_prim0`, `free A_prim_split`.
  have hS3G : ∀ b, b < m61.next → b ≠ rb → S3.val b = (m61.allocate PAIR).val b := fun b hb hne => by
    rw [hS3 b hb hne, hMG b hb (fun e => by have := hdq0b _ e; cxx_omega)]
  refine ⟨by rw [hS3G _ (by cxx_omega) (by cxx_omega)]; exact Mem.val_isSome_of_read hA1s2.1,
    by rw [Mem.val_deallocate_ne (by cxx_omega), hS3G _ (by cxx_omega) (by cxx_omega)]
       exact Mem.val_isSome_of_read (hA0K _ (fun _ _ => rfl)).1,
    by rw [Mem.val_deallocate_ne (by cxx_omega), Mem.val_deallocate_ne (by cxx_omega), hS3G _ (by cxx_omega) (by cxx_omega), hlow60 _ (by cxx_omega),
      hsplit60]; rfl,
    ?_⟩
  have hwfS4 : (((S3.deallocate m60.next).deallocate (M5.next + 1)).deallocate M5.next).wf :=
    Mem.wf_deallocate (Mem.wf_deallocate (Mem.wf_deallocate hwfS3 (by cxx_omega)) (by simp; cxx_omega)) (by simp; cxx_omega)
  generalize hS4e : ((S3.deallocate m60.next).deallocate (M5.next + 1)).deallocate M5.next = S4 at hwfS4 ⊢
  have hnS4 : S4.next = S3.next := by rw [← hS4e]; simp
  have hfS4 : ∀ b, b ≠ m60.next → b ≠ M5.next + 1 → b ≠ M5.next → S4.val b = S3.val b := fun b h1 h2 h3 => by
    rw [← hS4e, Mem.val_deallocate_ne h3, Mem.val_deallocate_ne h2, Mem.val_deallocate_ne h1]
  have hM'M : ∀ b, b < M.next → M'.val b = M.val b := fun b hb => by
    rw [hMG b (by cxx_omega) (fun e => by have := hdq0b _ e; cxx_omega), h61M b hb]
  have hS4 : ∀ b, b < M.next → b ≠ rb → S4.val b = M.val b := fun b hb hne => by
    rw [hfS4 b (by cxx_omega) (by cxx_omega) (by cxx_omega), hS3 b (by cxx_omega) hne, hM'M b hb]
  have hT4 : ∀ b, (b < m.next ∨ m143.next ≤ b) → S4.val b = m144.val b := fun b hb => by
    rw [hfS4 b (by cxx_omega) (by cxx_omega) (by cxx_omega)]; exact hT3 b hb
  -- `~BigInt()` of `A_prim`.
  have hzS4 : bigIntAt S4 m7.next [] zs 0 := bigIntAt_congr hz (hS4 _ (by cxx_omega) (by cxx_omega))
    (fun d hd b hb => by rw [vectorData_unique hd hdz] at hb; have := hdzb b hb; exact hS4 b (by cxx_omega) (by cxx_omega))
  have hdzS4 : vectorData S4 (.loc m7.next ([] ++ [0])) dz :=
    vectorData_frame hdz (fun b hb => by simp [Ptr.block] at hb; subst hb; exact hS4 _ (by cxx_omega) (by cxx_omega))
  refine wp_consequence (fun _ m' h => ?_) (fun _ _ h => h)
    (dtor_free_temp hwfS4 hzS4 (fun d hd e => by rw [vectorData_unique hd hdzS4] at e; have := hdzb _ e; cxx_omega)
      (fun M'' => M''.wf ∧ M''.next = S4.next ∧ ∀ b, b ≠ m7.next → dz.block ≠ some b → M''.val b = S4.val b) _
      (fun M'' a b c => ⟨a, b, fun b h1 h2 => c b h1 (fun d hd e => by
        rw [vectorData_unique hd hdzS4] at e; exact h2 e)⟩))
  obtain ⟨hisD, hwfS5, hnS5, hfS5⟩ := h
  refine ⟨hisD, ?_⟩
  generalize m'.deallocate m7.next = S5 at hwfS5 hnS5 hfS5 ⊢
  have hM10 : ∀ b, b < m7.next → dq1.block ≠ some b → M.val b = R10.val b := fun b hb hq => by
    rw [hfM b hb hq, hL0low b hb]
  have hS5 : ∀ b, b < m7.next → b ≠ rb → dq1.block ≠ some b → S5.val b = R10.val b := fun b hb hne hq => by
    rw [hfS5 b (by cxx_omega) (fun e => by have := hdzb _ e; cxx_omega), hS4 b (by cxx_omega) hne, hM10 b hb hq]
  have hS5M : ∀ b, b < m7.next → b ≠ rb → S5.val b = M.val b := fun b hb hne => by
    rw [hfS5 b (by cxx_omega) (fun e => by have := hdzb _ e; cxx_omega), hS4 b (by cxx_omega) hne]
  have hT5 : ∀ b, (b < m.next ∨ m143.next ≤ b) → S5.val b = m144.val b := fun b hb => by
    rw [hfS5 b (by cxx_omega) (fun e => by have := hdzb _ e; cxx_omega)]; exact hT4 b hb
  -- `~pair()` of `arg`.
  have hq1S5 : vectorAt 64 S5 (.loc (m.next + 16) ([] ++ [0])) (qs.map Storable.toVal) :=
    vectorAt_congr hqv hqd (fun b hb => by simp [Ptr.block] at hb; subst hb; exact hS5M _ (by cxx_omega) (by cxx_omega))
      (fun b hb => by have := hdq1b b hb; exact hS5M b (by cxx_omega) (by cxx_omega))
  have hdq1S5 : vectorData S5 (.loc (m.next + 16) ([] ++ [0])) dq1 :=
    vectorData_frame hqd (fun b hb => by simp [Ptr.block] at hb; subst hb; exact hS5M _ (by cxx_omega) (by cxx_omega))
  have hsh1S5 : vectorAt 64 S5 (.loc (m.next + 16) ([] ++ [1]))
      ((List.replicate (2 * kk) (0#W) ++ rs1).map Storable.toVal) :=
    vectorAt_congr hsh10 hdsh10 (fun b hb => by
        simp [Ptr.block] at hb; subst hb; exact hS5 _ (by cxx_omega) (by cxx_omega) (fun e => by have := hdq1b _ e; cxx_omega))
      (fun b hb => by
        have := hdshb b hb; exact hS5 b (by cxx_omega) (by cxx_omega) (fun e => by have := hdq1b _ e; cxx_omega))
  have hdsh1S5 : vectorData S5 (.loc (m.next + 16) ([] ++ [1])) dsh :=
    vectorData_frame hdsh10 (fun b hb => by
      simp [Ptr.block] at hb; subst hb; exact hS5 _ (by cxx_omega) (by cxx_omega) (fun e => by have := hdq1b _ e; cxx_omega))
  refine wp_consequence (fun _ m' h => ?_) (fun _ _ h => h)
    (pair_dtor_free hwfS5 hq1S5 hsh1S5 (fun d0 d1 h0 h1 b hb e => by
        rw [vectorData_unique h0 hdq1S5] at hb; rw [vectorData_unique h1 hdsh1S5] at e
        have := hdq1b b hb; have := hdshb b e; cxx_omega)
      (fun M'' => M''.wf ∧ M''.next = S5.next ∧
        ∀ b, b ≠ m.next + 16 → dq1.block ≠ some b → dsh.block ≠ some b → M''.val b = S5.val b) _
      (fun M'' a b c => ⟨a, b, fun b h1 h2 h3 => c b h1
        (fun d hd e => by rw [vectorData_unique hd hdq1S5] at e; exact h2 e)
        (fun d hd e => by rw [vectorData_unique hd hdsh1S5] at e; exact h3 e)⟩))
  obtain ⟨hisE, hwfS6, hnS6, hfS6⟩ := h
  refine ⟨hisE, ?_⟩
  generalize m'.deallocate (m.next + 16) = S6 at hwfS6 hnS6 hfS6 ⊢
  have hS6X : ∀ b, b < m.next + 16 → b ≠ rb → S6.val b = ((mA1.deallocate (m.next + 13)).allocate PAIR).val b :=
    fun b hb hne => by
      rw [hfS6 b (by cxx_omega) (fun e => by have := hdq1b _ e; cxx_omega) (fun e => by have := hdshb _ e; cxx_omega),
        hS5M b (by cxx_omega) hne, hLowM b hb]
  have hT6 : ∀ b, (b < m.next ∨ m143.next ≤ b) → S6.val b = m144.val b := fun b hb => by
    rw [hfS6 b (by cxx_omega) (fun e => by have := hdq1b _ e; cxx_omega) (fun e => by have := hdshb _ e; cxx_omega)]
    exact hT5 b hb
  -- `free A1`, `free A0`, `free B1`, `free B0`.
  obtain ⟨-, hB0K, hB1K, hA0K'⟩ := hKeep _ (fun _ _ => rfl)
  refine ⟨by rw [hS6X _ (by cxx_omega) (by cxx_omega)]; exact Mem.val_isSome_of_read hA1s.1,
    by rw [Mem.val_deallocate_ne (by cxx_omega), hS6X _ (by cxx_omega) (by cxx_omega)]; exact Mem.val_isSome_of_read hA0K'.1,
    by rw [Mem.val_deallocate_ne (by cxx_omega), Mem.val_deallocate_ne (by cxx_omega), hS6X _ (by cxx_omega) (by cxx_omega)]
       exact Mem.val_isSome_of_read hB1K.1,
    by rw [Mem.val_deallocate_ne (by cxx_omega), Mem.val_deallocate_ne (by cxx_omega), Mem.val_deallocate_ne (by cxx_omega),
         hS6X _ (by cxx_omega) (by cxx_omega)]
       exact Mem.val_isSome_of_read hB0K.1, ?_⟩
  have hwfF : ((((S6.deallocate (m.next + 12)).deallocate (m.next + 8)).deallocate
      (m.next + 4)).deallocate m.next).wf :=
    Mem.wf_deallocate (Mem.wf_deallocate (Mem.wf_deallocate (Mem.wf_deallocate hwfS6 (by cxx_omega)) (by simp; cxx_omega))
      (by simp; cxx_omega)) (by simp; cxx_omega)
  generalize hFe : (((S6.deallocate (m.next + 12)).deallocate (m.next + 8)).deallocate (m.next + 4)).deallocate m.next
    = F at hwfF ⊢
  have hnF : F.next = S6.next := by rw [← hFe]; simp
  have hTF : ∀ b, (b < m.next ∨ m143.next ≤ b) → F.val b = m144.val b := fun b hb => by
    rw [← hFe, Mem.val_deallocate_ne (by cxx_omega), Mem.val_deallocate_ne (by cxx_omega), Mem.val_deallocate_ne (by cxx_omega),
      Mem.val_deallocate_ne (by cxx_omega)]
    exact hT6 b hb
  -- The post: `a = (β^k Q1 + Q0) b + A''`.
  have hF_rb : F.val rb = m144.val rb := hTF rb (Or.inl hrb)
  have h1 : value xs = value qs * (2 ^ (W * kk) * value ys) + value zs := by
    have h := hzv; generalize value qs * (2 ^ (W * kk) * value ys) = P at h ⊢; cxx_omega
  have h2 : value zs = value qs' * value ys + value zs' := by
    have h := hzv'; generalize value qs' * value ys = P at h ⊢; cxx_omega
  have hA1 : value zs < 2 ^ (W * kk) * value ys := by exact_mod_cast hzlt
  have hA2 : value zs' < value ys := by exact_mod_cast hzlt'
  obtain ⟨-, hc⟩ := combine (value xs) (value ys) (2 ^ (W * kk)) (value qs) (value qs') (value zs) (value zs') h1 h2 hA1
  have hqF : value qsF = 2 ^ (W * kk) * value qs + value qs' := by rw [hqsFv, hzQv, value_rep_append]
  obtain ⟨dr0, hdr0⟩ := vectorAt_data hr0
  obtain ⟨dr1, hdr1⟩ := vectorAt_data hr1
  refine ⟨qsF, zs',
    vectorAt_congr hr0 hdr0 (fun b hb => by simp [Ptr.block] at hb; subst hb; exact hF_rb)
      (fun b hb => hTF b (Or.inr (hdr0F dr0 hdr0 b hb))),
    vectorAt_congr hr1 hdr1 (fun b hb => by simp [Ptr.block] at hb; subst hb; exact hF_rb)
      (fun b hb => hTF b (Or.inr (hdr1F dr1 hdr1 b hb))),
    by rw [hqF, hc], hA2, hqsFn, hwfF, by rw [hnF]; cxx_omega,
    fun b hb hne => by rw [hTF b (Or.inl hb), hf144 b (by cxx_omega) hne, hFin b (by cxx_omega), hOldM' b hb],
    length_le_of_value_lt_pow zs' hzw'.1 ys.length (Nat.lt_of_lt_of_le hA2 (Nat.le_of_lt (value_lt ys))),
    fun d hd b hb => by
      have := hdr0F d (vectorData_frame hd (fun b' hb' => by simp [Ptr.block] at hb'; subst hb'; exact hF_rb.symm)) b hb
      cxx_omega,
    fun d hd b hb => by
      have := hdr1F d (vectorData_frame hd (fun b' hb' => by simp [Ptr.block] at hb'; subst hb'; exact hF_rb.symm)) b hb
      cxx_omega,
    hapF.frame hF_rb⟩

end DivRecursiveProofs
