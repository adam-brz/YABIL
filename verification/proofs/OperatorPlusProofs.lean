/-
Proofs about `BigInt::operator+` and `operator-` (libs/bigint/src/BigIntArithmeticOperators.cpp)
and the code under them, for 64- and 32-bit limbs.
-/
import Gen.Bigint
import CxxTactic
import ArrayAddSubProofs
import BigIntBasics

open Cxx CxxStd

namespace OperatorPlusProofs

open ArrayAddSubProofs BigIntBasics Limbs

/-! ## `sub_unsigned` -/

/-- **`sub_unsigned(a, b)`** for spans `a ≥ b` with `b.size() ≤ a.size()`, returning its vector in the
live object `ret`: a vector of `a.size()` limbs holding `a - b`, with fresh storage. The memory is kept but for
the block of `ret` (`KeepsExcept`). -/
theorem sub_unsigned_correct (a b da db : Ptr) (xs ys : List (BitVec W)) (rb : Nat) (rp : List Nat)
    (m : Mem) (hwf : m.wf) (ha : spanAt 64 m a da xs) (hb : spanAt 64 m b db ys) (old : Val)
    (hret : m.read (.loc rb rp) = some old) (hlen : ys.length ≤ xs.length) (hle : value ys ≤ value xs)
    (hx59 : xs.length < 2 ^ 59) (hsa : a.block ≠ some rb) (hsb : b.block ≠ some rb) (hsda : 0 < xs.length → da.block ≠ some rb)
    (hsdb : 0 < ys.length → db.block ≠ some rb) :
    wpOk (Cpp.yabil.bigint.arithmetic.sub_unsigned a b (.loc rb rp)) (fun _ m' =>
      ∃ zs : List (BitVec W), vectorAt 64 m' (.loc rb rp) (zs.map Storable.toVal) ∧
        zs.length = xs.length ∧ value zs = value xs - value ys ∧ KeepsExcept (· = rb) m m' ∧
        (∀ d, vectorData m' (.loc rb rp) d → ∀ b', d.block = some b' → m.next ≤ b')) m := by
  cxx_vcgen [Cpp.yabil.bigint.arithmetic.sub_unsigned]
  rw [wp_span_size ha]
  have hxl := ha.2.1
  have hyl := hb.2.1
  have hxn : (BitVec.ofNat 64 xs.length).toNat = xs.length := toNat_ofNat_lt hxl
  have hyn : (BitVec.ofNat 64 ys.length).toNat = ys.length := toNat_ofNat_lt hyl
  cxx_step
  · exact max_size_ok (by rw [hxn]; cxx_omega)
  apply wp_vector_ctor_n 64 _ rb rp _ m hwf old hret
  rintro m1 hv1 ⟨hwf1, hn1, hf1, _⟩ hfresh1 _
  have ha1 := spanAt_keep ha hwf rb hf1 hsa hsda
  have hb1 := spanAt_keep hb hwf rb hf1 hsb hsdb
  rw [wp_span_data ha1, wp_span_size ha1, wp_span_data hb1, wp_span_size hb1]
  rw [hxn] at hv1
  replace hv1 : vectorAt 64 m1 (.loc rb rp) ((List.replicate xs.length (0#W)).map Storable.toVal) := by
    rw [List.map_replicate]; exact hv1
  apply wp_vector_data hv1
  intro d hd
  have hdfresh := hfresh1 d hd
  have hda_lt : 0 < xs.length → ∀ b', da.block = some b' → b' < m.next :=
    fun hpos b' hb' => arrayAt_blk_lt (ha.2.2 hpos) hwf b' hb'
  have hdb_lt : 0 < ys.length → ∀ b', db.block = some b' → b' < m.next :=
    fun hpos b' hb' => arrayAt_blk_lt (hb.2.2 hpos) hwf b' hb'
  obtain ⟨dk, hdk, hdkf⟩ := exists_block_ge hdfresh
  refine wp_consequence (fun _ m2 h => ?_) (fun _ _ h => h.elim)
    (sub_arrays_correct da db d xs ys (List.replicate xs.length 0#W) _ _ m1 hwf1 ha1.2.2 hb1.2.2
      (fun hpos => vectorAt_arrayAt hv1 hd (by simpa using hpos)) hxn.symm hyn.symm (by simp; cxx_omega)
      (by cxx_omega) hle
      (fun hpos b' hd' hda' => by have := hdfresh b' hd'; have := hda_lt hpos b' hda'; cxx_omega)
      (fun hpos b' hd' hdb' => by have := hdfresh b' hd'; have := hdb_lt hpos b' hdb'; cxx_omega) dk hdk)
  obtain ⟨out, hout, hlo, hval, _, _, hk2, hsh2⟩ := h
  have hrb1 : rb < m.next := Mem.blk_lt_of_read hwf hret
  have hkeep : ∀ b', b' < m.next → m2.val b' = m1.val b' := fun b' hb' => hk2.val b' (by cxx_omega) (by cxx_omega)
  refine ⟨out, vectorAt_of_storage hv1 (fun b' hb' => ?_) (by simp; cxx_omega) (fun d' hd' => ?_), by cxx_omega, hval,
    by cxx_kept, fun d' hd' b' hb' => ?_⟩
  · simp [Ptr.block] at hb'; subst hb'; exact hkeep rb hrb1
  · have := vectorData_unique hd hd'; subst this
    exact ⟨fun hpos => hout (by simp at hpos; cxx_omega), fun b' es hb' hv => by obtain rfl := hdk b' hb'; exact hsh2 es hv⟩
  · have hd'' : vectorData m1 (.loc rb rp) d' :=
      vectorData_frame hd' (fun b'' hb'' => by
        simp [Ptr.block] at hb''; subst hb''; exact (hkeep rb hrb1).symm)
    have := vectorData_unique hd hd''; subst this
    exact hdfresh b' hb'

/-! ## `add_unsigned` -/

/-- **`get_longer_shorter(&a, &b)`** for spans `a` and `b`, returning its pair of pointers in the live
local `pair` object of block `pb`: the pointer to the longer span (`a` when they are as long),
then the other. It keeps the memory but for `pb` (`KeepsExcept`). -/
theorem get_longer_shorter_spans (a b da db : Ptr) (xs ys : List (BitVec W)) (pb : Nat) (m : Mem)
    (hwf : m.wf) (ha : spanAt 64 m a da xs) (hb : spanAt 64 m b db ys)
    (hpb : m.val pb = some (.struct [Val.indeterminate, Val.indeterminate]))
    (Q : Unit → Mem → Prop) (E : Exn → Mem → Prop)
    (hq : ∀ m', m'.read (.loc pb [0]) = some (.ptr (if xs.length < ys.length then b else a)) →
      m'.read (.loc pb [1]) = some (.ptr (if xs.length < ys.length then a else b)) → KeepsExcept (· = pb) m m' →
      Q () m') :
    wp (Cpp.yabil.bigint.impl.«get_longer_shorter(const std::span<const bigint_base_t> *, const std::span<const bigint_base_t> *)» a b (.loc pb [])) Q E m := by
  cxx_vcgen [Cpp.yabil.bigint.impl.«get_longer_shorter(const std::span<const bigint_base_t> *, const std::span<const bigint_base_t> *)»]
  cxx_mem
  have hfr2 : ∀ b', b' < m.next → ((m.allocate (Val.ptr a)).allocate (Val.ptr b)).val b' = m.val b' := by
    intro b' hb'; simp [Mem.val_allocate, show b' ≠ m.next by cxx_omega, show b' ≠ m.next + 1 by cxx_omega]
  rw [wp_span_size (spanAt_frame ha hwf hfr2)]
  cxx_mem
  rw [wp_span_size (spanAt_frame hb hwf hfr2)]
  have hpbn : pb < m.next := Mem.blk_lt_of_val hwf hpb
  have h1 : pb ≠ m.next := by cxx_omega
  have h2 : pb ≠ m.next + 1 := by cxx_omega
  cxx_mem [h1, h2, Ne.symm h1, Ne.symm h2, hpb]
  have hult : (BitVec.ofNat 64 xs.length).ult (BitVec.ofNat 64 ys.length) = decide (xs.length < ys.length) := by
    simp only [BitVec.ult, toNat_ofNat_lt ha.2.1, toNat_ofNat_lt hb.2.1]
  rw [hult]
  by_cases hlt : xs.length < ys.length
  · simp only [hlt, decide_true, true_implies, not_true_eq_false, false_implies, and_true]
    refine ⟨⟨_, (spanAt_frame ha hwf hfr2).1⟩, ⟨_, (spanAt_frame hb hwf hfr2).1⟩,
      hq _ ?_ ?_ (by cxx_kept)⟩
    · simp [Mem.read_loc, Mem.val_deallocate, h1, h2]; cxx_omega
    · simp [Mem.read_loc, Mem.val_deallocate, h1, h2]; cxx_omega
  · simp only [hlt, decide_false, Bool.false_eq_true, false_implies, not_false_eq_true, true_implies, true_and]
    refine ⟨⟨_, (spanAt_frame ha hwf hfr2).1⟩, ⟨_, (spanAt_frame hb hwf hfr2).1⟩,
      hq _ ?_ ?_ (by cxx_kept)⟩
    · simp [Mem.read_loc, Mem.val_deallocate, h1, h2]; cxx_omega
    · simp [Mem.read_loc, Mem.val_deallocate, h1, h2]; cxx_omega

/-- **`add_unsigned(a, b)`** for spans `a` and `b`, returning its vector in the live object `ret`: a
vector of `max(a.size(), b.size()) + 1` limbs holding `a + b`, with fresh storage. The memory is kept but
for the block of `ret` (`KeepsExcept`). -/
theorem add_unsigned_correct (a b da db : Ptr) (xs ys : List (BitVec W)) (rb : Nat) (rp : List Nat)
    (m : Mem) (hwf : m.wf) (ha : spanAt 64 m a da xs) (hb : spanAt 64 m b db ys) (old : Val)
    (hret : m.read (.loc rb rp) = some old) (hxl : xs.length < 2 ^ 59) (hyl : ys.length < 2 ^ 59)
    (hsa : a.block ≠ some rb) (hsb : b.block ≠ some rb) (hsda : 0 < xs.length → da.block ≠ some rb)
    (hsdb : 0 < ys.length → db.block ≠ some rb) :
    wpOk (Cpp.yabil.bigint.arithmetic.add_unsigned a b (.loc rb rp)) (fun _ m' =>
      ∃ zs : List (BitVec W), vectorAt 64 m' (.loc rb rp) (zs.map Storable.toVal) ∧
        zs.length = max xs.length ys.length + 1 ∧ value zs = value xs + value ys ∧ KeepsExcept (· = rb) m m' ∧
        (∀ d, vectorData m' (.loc rb rp) d → ∀ b', d.block = some b' → m.next ≤ b')) m := by
  cxx_vcgen [Cpp.yabil.bigint.arithmetic.add_unsigned]
  have hA : ∀ (v : Val) b', b' < m.next → (m.allocate v).val b' = m.val b' := by
    intro v b' hb'; simp [Mem.val_allocate, show b' ≠ m.next by cxx_omega]
  apply get_longer_shorter_spans a b da db xs ys m.next _ (Mem.wf_allocate hwf _) (spanAt_frame ha hwf (hA _))
    (spanAt_frame hb hwf (hA _)) (by simp; rfl)
  intro m1 hr0 hr1 hk1
  have hwf1 := hk1.wf
  have hn1 := hk1.next_le
  have hf1 := hk1.val
  have hrb : rb < m.next := Mem.blk_lt_of_read hwf hret
  obtain ⟨pL, dL, lL, pS, dS, lS, hpL, hpS, hL, hS, hlen, hsum, hmax, hLb, hSb, hLd, hSd⟩ :
      ∃ pL dL, ∃ lL : List (BitVec W), ∃ pS dS, ∃ lS : List (BitVec W),
        (if xs.length < ys.length then b else a) = pL ∧ (if xs.length < ys.length then a else b) = pS ∧
        spanAt 64 m pL dL lL ∧ spanAt 64 m pS dS lS ∧ lS.length ≤ lL.length ∧
        value lL + value lS = value xs + value ys ∧ lL.length = max xs.length ys.length ∧
        pL.block ≠ some rb ∧ pS.block ≠ some rb ∧ (0 < lL.length → dL.block ≠ some rb) ∧
        (0 < lS.length → dS.block ≠ some rb) := by
    by_cases h : xs.length < ys.length
    · exact ⟨b, db, ys, a, da, xs, by simp [h], by simp [h], hb, ha, by cxx_omega, by cxx_omega, by cxx_omega, hsb, hsa,
        hsdb, hsda⟩
    · exact ⟨a, da, xs, b, db, ys, by simp [h], by simp [h], ha, hb, by cxx_omega, rfl, by cxx_omega, hsa, hsb,
        hsda, hsdb⟩
  rw [hpL] at hr0
  rw [hpS] at hr1
  have hf1' : ∀ b', b' < m.next → b' ≠ m.next → m1.val b' = m.val b' := fun b' hb' hne => by
    rw [hf1 b' (by simp; cxx_omega) hne, hA _ b' hb']
  have hL1 := spanAt_keep hL hwf m.next hf1' (fun e => by have := spanAt_blk_lt hL hwf _ e; cxx_omega)
    (fun hpos e => by have := arrayAt_blk_lt (hL.2.2 hpos) hwf _ e; cxx_omega)
  have hS1 := spanAt_keep hS hwf m.next hf1' (fun e => by have := spanAt_blk_lt hS hwf _ e; cxx_omega)
    (fun hpos e => by have := arrayAt_blk_lt (hS.2.2 hpos) hwf _ e; cxx_omega)
  simp only [Ptr.field_loc, List.nil_append]
  refine ⟨_, hr0, pL, rfl, ?_⟩
  rw [wp_span_size hL1]
  have hret1 : m1.read (.loc rb rp) = some old := by
    rw [Mem.read_loc, hf1' rb hrb (by cxx_omega), ← Mem.read_loc]; exact hret
  refine ⟨⟨_, hL1.1⟩, ?_⟩
  cxx_step
  · exact max_size_ok (by rw [BitVec.toNat_add, toNat_ofNat_lt hL1.2.1]; simp; cxx_omega)
  apply wp_vector_ctor_n 64 _ rb rp _ m1 hwf1 old hret1
  rintro m2 hv2 ⟨hwf2, hn2, hf2, _⟩ hfresh2 _
  have hpn : m.next < m1.next := by simp at hn1; cxx_omega
  have hk2 : m2.val m.next = m1.val m.next := hf2 m.next hpn (by cxx_omega)
  have hr0' : m2.read (.loc m.next [0]) = some (.ptr pL) := by rw [Mem.read_of_val_eq hk2]; exact hr0
  have hr1' : m2.read (.loc m.next [1]) = some (.ptr pS) := by rw [Mem.read_of_val_eq hk2]; exact hr1
  have hL2 := spanAt_keep hL1 hwf1 rb hf2 hLb hLd
  have hS2 := spanAt_keep hS1 hwf1 rb hf2 hSb hSd
  have hLl := hL.2.1
  have hSl := hS.2.1
  have hn : (BitVec.ofNat 64 lL.length + 1#64).toNat = lL.length + 1 := by
    rw [BitVec.toNat_add, toNat_ofNat_lt hLl]; simp; cxx_omega
  rw [hn] at hv2
  replace hv2 : vectorAt 64 m2 (.loc rb rp) ((List.replicate (lL.length + 1) (0#W)).map Storable.toVal) := by
    rw [List.map_replicate]; exact hv2
  refine ⟨_, hr0', pL, rfl, ⟨_, hL2.1⟩, ?_⟩
  rw [wp_span_data hL2]
  refine ⟨_, hr0', pL, rfl, ⟨_, hL2.1⟩, ?_⟩
  rw [wp_span_size hL2]
  refine ⟨_, hr1', pS, rfl, ⟨_, hS2.1⟩, ?_⟩
  rw [wp_span_data hS2]
  refine ⟨_, hr1', pS, rfl, ⟨_, hS2.1⟩, ?_⟩
  rw [wp_span_size hS2]
  apply wp_vector_data hv2
  intro d hd
  have hdfresh := hfresh2 d hd
  have hdL_lt : 0 < lL.length → ∀ b', dL.block = some b' → b' < m.next :=
    fun hpos b' hb' => arrayAt_blk_lt (hL.2.2 hpos) hwf b' hb'
  have hdS_lt : 0 < lS.length → ∀ b', dS.block = some b' → b' < m.next :=
    fun hpos b' hb' => arrayAt_blk_lt (hS.2.2 hpos) hwf b' hb'
  have hdA := vectorAt_arrayAt hv2 hd (by simp)
  obtain ⟨dk, hdk, hdkf⟩ := exists_block_ge hdfresh
  refine wp_consequence (fun _ m3 h => ?_) (fun _ _ h => h.elim)
    (add_arrays_correct dL dS d lL lS (List.replicate (lL.length + 1) 0#W) _ _ m2 hwf2 hL2.2.2 hS2.2.2 hdA
      (toNat_ofNat_lt hLl).symm (toNat_ofNat_lt hSl).symm (by simp [toNat_ofNat_lt hLl])
      (by simp [toNat_ofNat_lt hLl]) (by rw [toNat_ofNat_lt hLl, toNat_ofNat_lt hSl]; exact hlen)
      (fun hpos b' hd' hdL' => by have := hdfresh b' hd'; have := hdL_lt hpos b' hdL'; cxx_omega)
      (fun hpos b' hd' hdS' => by have := hdfresh b' hd'; have := hdS_lt hpos b' hdS'; cxx_omega) dk hdk)
  obtain ⟨out, hout, hlo, hval, _, _, hk3, hsh3⟩ := h
  rw [toNat_ofNat_lt hLl] at hlo
  have hdpn : d.block ≠ some m.next := fun e => by have := hdfresh m.next e; cxx_omega
  have hkeep : ∀ b', b' < m1.next → m3.val b' = m2.val b' := fun b' hb' => hk3.val b' (by cxx_omega) (by cxx_omega)
  refine ⟨by rw [hkeep m.next hpn, hk2]; exact Mem.val_isSome_of_read hr0, ?_⟩
  have hrb1 : rb < m1.next := by cxx_omega
  have hv3 : vectorAt 64 m3 (.loc rb rp) (out.map Storable.toVal) :=
    vectorAt_of_storage (xs := out) hv2 (fun b' hb' => by
      simp only [Ptr.block, Option.some.injEq] at hb'; subst hb'; exact hkeep _ hrb1) (by simp; cxx_omega)
    (fun d' hd' => by
      have := vectorData_unique hd hd'; subst this
      exact ⟨fun _ => hout, fun b' es hb' hv => by obtain rfl := hdk b' hb'; exact hsh3 es hv⟩)
  have hvd3 : vectorData m3 (.loc rb rp) d :=
    vectorData_frame hd (fun b' hb' => by
      simp only [Ptr.block, Option.some.injEq] at hb'; subst hb'; exact hkeep _ hrb1)
  have hdeal : ∀ b', b' ≠ m.next → (m3.deallocate m.next).val b' = m3.val b' := fun b' hne => by
    simp [Mem.val_deallocate, hne]
  refine ⟨out, vectorAt_congr hv3 hvd3 (fun b' hb' => hdeal b' ?_) (fun b' hb' => hdeal b' ?_), by cxx_omega, by cxx_omega,
    by cxx_kept, fun d' hd' b' hb' => ?_⟩
  · simp only [Ptr.block, Option.some.injEq] at hb'; cxx_omega
  · intro e; subst e; exact hdpn hb'
  · have hd'' : vectorData m3 (.loc rb rp) d' := vectorData_frame hd' (fun b'' hb'' => by
      simp only [Ptr.block, Option.some.injEq] at hb''; subst hb''; exact (hdeal _ (by cxx_omega)).symm)
    have := vectorData_unique hvd3 hd''; subst this
    have := hdfresh b' hb'; cxx_omega

/-! ## `remove_trailing_zeros` and `normalize` -/

/-- Dropping zero limbs from the top keeps the value. -/
theorem value_take_of_zero_tail (xs : List (BitVec W)) (k : Nat)
    (h : ∀ j (hj : j < xs.length), k ≤ j → xs[j] = 0) : value (xs.take k) = value xs := by
  conv => rhs; rw [← List.take_append_drop k xs]
  rw [value_append, value_eq_zero_of_all_zero (xs.drop k) (fun x hx => ?_)]
  · simp
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    rw [List.getElem_drop]
    exact h _ _ (by cxx_omega)

theorem normalized_take (xs : List (BitVec W)) (k : Nat) (hk : k ≤ xs.length)
    (h : ∀ hk0 : 0 < k, xs[k - 1]'(by cxx_omega) ≠ 0) : Normalized (xs.take k) := by
  unfold Normalized
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simp
  · rw [List.getLast?_eq_getElem?]
    simp only [List.length_take, Nat.min_eq_left hk, List.getElem?_take]
    rw [ite_eq_left_of_eq_true _ _ (eq_true (by cxx_omega)), List.getElem?_eq_getElem (by cxx_omega)]
    simpa using h hk0

/-- A memory kept but for a vector's blocks has the other blocks. -/
theorem vectorBlocks_val {m m' : Mem} {p : Ptr} (hk : KeepsExcept (vectorBlocks m p) m m') (b : Nat)
    (hb : b < m.next) (hp : p.block ≠ some b) (hd : ∀ d, vectorData m p d → d.block ≠ some b) : m'.val b = m.val b :=
  hk.val b hb (by rintro (e | ⟨d, h, e⟩); exact hp e; exact hd d h e)

/-- `vectorBlocks_val` for a vector in block `tb`. -/
theorem objectBlocks_val {m m' : Mem} {tb : Nat} {p : List Nat} (hk : KeepsExcept (vectorBlocks m (.loc tb p)) m m')
    (b : Nat) (hb : b < m.next) (h1 : b ≠ tb) (hd : ∀ d, vectorData m (.loc tb p) d → d.block ≠ some b) :
    m'.val b = m.val b :=
  vectorBlocks_val hk b hb (fun e => h1 (by simp [Ptr.block] at e; exact e.symm)) hd

/-- A memory kept but for the blocks of a move of the vector `.loc ob op` into the object in block `tb` has the other
blocks. -/
theorem movedBlocks_val {m m' : Mem} {tb ob : Nat} {op : List Nat}
    (hk : KeepsExcept (fun b => b = tb ∨ vectorBlocks m (.loc ob op) b) m m') (b : Nat) (hb : b < m.next) (h1 : b ≠ tb)
    (h2 : b ≠ ob) (hd : ∀ d, vectorData m (.loc ob op) d → d.block ≠ some b) : m'.val b = m.val b :=
  hk.val b hb (by
    rintro (e | e | ⟨d, h, e⟩); exact h1 e; exact h2 (by simp [Ptr.block] at e; exact e.symm); exact hd d h e)

/-- **`impl::remove_trailing_zeros(data)`** on a vector holding `xs`: the vector ends normalized, no longer, and worth
the same; the memory is kept but for the vector's object and storage (`KeepsExcept`). -/
theorem remove_trailing_zeros_correct (p : Ptr) (xs : List (BitVec W)) (m : Mem) (hwf : m.wf)
    (h : vectorAt 64 m p (xs.map Storable.toVal)) :
    wpOk (Cpp.yabil.bigint.impl.remove_trailing_zeros p) (fun _ m' =>
      ∃ ys : List (BitVec W), vectorAt 64 m' p (ys.map Storable.toVal) ∧ value ys = value xs ∧ Normalized ys ∧
        ys.length ≤ xs.length ∧ KeepsExcept (vectorBlocks m p) m m' ∧ (∀ d, vectorData m p d → vectorData m' p d) ∧
        (∀ pb pp, p = .loc pb pp → ∀ q, PathDisjoint pp q → m'.read (.loc pb q) = m.read (.loc pb q))) m := by
  obtain ⟨pb, pp, rfl, hpb⟩ := vectorAt_blk_lt h hwf
  obtain ⟨d0, hd0⟩ := vectorAt_data h
  cxx_vcgen [Cpp.yabil.bigint.impl.remove_trailing_zeros, CxxStd.reverse_iterator.ctor, CxxStd.reverse_iterator.base]
  have hwf1 := Mem.wf_allocate hwf
  apply wp_vector_end (vectorAt_allocate (vectorAt_allocate h hwf _) (hwf1 _) _)
  intro d hd
  obtain rfl : d = d0 := vectorData_unique (vectorData_frame hd (fun b hb => by
    simp [Ptr.block] at hb; subst hb; cxx_frame)) hd0
  cxx_mem
  apply wp_vector_begin (vectorAt_frame h hwf (fun b hb => by cxx_frame))
  intro d' hd'
  obtain rfl : d' = d := vectorData_unique (vectorData_frame hd' (fun b hb => by
    simp [Ptr.block] at hb; subst hb; cxx_frame)) hd0
  cxx_frame
  simp only [List.length_map]
  apply wp_find_if_rev (fun x : BitVec W => x != 0) _ d' xs _
    (fun hpos => arrayAt_congr (vectorAt_arrayAt h hd0 hpos) (fun b hb => by
      have := arrayAt_blk_lt (vectorAt_arrayAt h hd0 hpos) hwf b hb; cxx_frame))
  · intro k hk
    cxx_unfold
    cxx_vcgen
    have hA := vectorAt_arrayAt h hd0 (by cxx_omega)
    refine ⟨_, read_offset_arrayAt (arrayAt_congr hA (fun b hb => ?_)) k hk, xs[k], by simp, rfl⟩
    have := arrayAt_blk_lt hA hwf b hb
    cxx_frame
  · intro k hkl hlast hzero
    cxx_frame
    apply wp_vector_begin (vectorAt_frame h hwf (fun b hb => by cxx_frame))
    intro d'' hd''
    obtain rfl : d'' = d' := vectorData_unique (vectorData_frame hd'' (fun b hb => by
      simp [Ptr.block] at hb; subst hb; cxx_frame)) hd0
    cxx_frame
    rw [wp_ptrDiff_offset_base (l := xs) (fun hpos => arrayAt_congr (vectorAt_arrayAt h hd0 hpos) (fun b hb => by
      have := arrayAt_blk_lt (vectorAt_arrayAt h hd0 hpos) hwf b hb; cxx_frame)) k hkl]
    have hxl := vectorAt_length_lt h
    simp only [List.length_map] at hxl
    have hkn : (BitVec.ofInt 64 (k : Int)).toNat = k := by
      rw [BitVec.toNat_ofInt]; cxx_omega
    apply (wp_vector_checkResize (vectorAt_frame h hwf (fun b hb => by cxx_frame)) _ _ _
      (.inl (by rw [hkn, List.length_map]; cxx_omega)) _ _).2
    apply wp_vector_resize_shrink _ _ _ (vectorAt_frame h hwf (fun b hb => by cxx_frame)) (by cxx_wf) _
      (by rw [hkn, List.length_map]; cxx_omega)
    intro m' hv' hk' hvd' hn' hpath'
    have hwf' := hk'.wf
    rw [hkn, ← List.map_take] at hv'
    have hst : ∀ b, d''.block = some b → b < m.next := vectorData_blk_lt h hd0 hwf
    have hdM : ∀ d, vectorData _ (Ptr.loc pb pp) d → d = d'' := fun d hd => vectorData_unique hd hd''
    have hvd2 := hvd' d'' hd''
    simp only [Mem.allocate_next, Mem.setVal_next, Mem.deallocate_next] at hn'
    have hkeep : ∀ b, b < m.next + 1 + 1 + 1 + 1 + 1 → b ≠ pb → (∀ b0, d''.block = some b0 → b ≠ b0) →
        m'.val b = _ := fun b hb hne hnd => hk'.val b (by simpa using hb) ⟨by simp [Ptr.block]; cxx_omega,
          fun d hd e => by rw [hdM d hd] at e; exact hnd b e rfl⟩
    have hdeal : ∀ b, b ≠ m.next + 1 + 1 + 1 + 1 → (m'.deallocate (m.next + 1 + 1 + 1 + 1)).val b = m'.val b :=
      fun b hb => by simp [Mem.val_deallocate, hb]
    refine ⟨?_, xs.take k, ?_, value_take_of_zero_tail xs k (fun j hj hle => by simpa using hzero j hj hle),
      normalized_take xs k hkl (fun hk0 => by simpa using hlast hk0), by simp; cxx_omega, ?_, fun d hd => ?_,
      fun pb' pp' he q hq => ?_⟩
    · rw [hkeep _ (by cxx_omega) (by cxx_omega) (fun b0 e => by have := hst b0 e; cxx_omega)]
      simp [Mem.val_deallocate, Mem.val_allocate, Mem.val_setVal]
    · refine vectorAt_congr hv' hvd2 (fun b hb => ?_) (fun b hb => ?_)
      · simp [Ptr.block] at hb; subst hb; exact hdeal _ (by cxx_omega)
      · exact hdeal _ (by have := hst b hb; cxx_omega)
    · cxx_kept
    · obtain rfl := vectorData_unique hd hd0
      exact vectorData_frame hvd2 (fun b hb => by simp [Ptr.block] at hb; subst hb; exact hdeal _ (by cxx_omega))
    · simp only [Ptr.loc.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      have hne4 : pb ≠ m.next + 1 + 1 + 1 + 1 := by cxx_omega
      simp only [Mem.allocate_next, Mem.setVal_next, Mem.deallocate_next, hne4, ↓reduceIte]
      rw [← Mem.read_loc, ← Mem.read_loc, hpath' _ _ rfl q hq, Mem.read_loc, Mem.read_loc]
      congr 1
      simp [Mem.val_deallocate, Mem.val_allocate, Mem.val_setVal, show pb ≠ m.next by cxx_omega,
        show pb ≠ m.next + 1 by cxx_omega, show pb ≠ m.next + 1 + 1 by cxx_omega, show pb ≠ m.next + 1 + 1 + 1 by cxx_omega,
        show pb ≠ m.next + 1 + 1 + 1 + 1 by cxx_omega]

/-- **`normalize()`** on a `BigInt` object at `this` whose vector holds `xs` and whose sign is `s`:
the trailing zero limbs go, and the sign becomes `Plus` (0) when nothing is left. The memory is kept but for `this`
and the vector's storage (`KeepsExcept`), and the rest of the block of `this` (the paths disjoint from `tp`) reads the
same. -/
theorem normalize_paths (tb : Nat) (tp : List Nat) (xs : List (BitVec W)) (s : BitVec 8) (m : Mem)
    (hwf : m.wf) (hv : vectorAt 64 m (.loc tb (tp ++ [0])) (xs.map Storable.toVal))
    (hs : m.read (.loc tb (tp ++ [1])) = some (.bv 8 s)) :
    wpOk (Cpp.yabil.bigint.BigInt.normalize (.loc tb tp)) (fun _ m' =>
      ∃ ys : List (BitVec W), vectorAt 64 m' (.loc tb (tp ++ [0])) (ys.map Storable.toVal) ∧
        m'.read (.loc tb (tp ++ [1])) = some (.bv 8 (if ys = [] then 0 else s)) ∧
        value ys = value xs ∧ Normalized ys ∧ ys.length ≤ xs.length ∧
        KeepsExcept (vectorBlocks m (.loc tb (tp ++ [0]))) m m' ∧
        (∀ d, vectorData m (.loc tb (tp ++ [0])) d → vectorData m' (.loc tb (tp ++ [0])) d) ∧
        (∀ q, PathDisjoint tp q → m'.read (.loc tb q) = m.read (.loc tb q))) m := by
  cxx_vcgen [Cpp.yabil.bigint.BigInt.normalize, Cpp.yabil.bigint.BigInt.is_zero]
  simp only [Ptr.field_loc]
  refine wp_consequence (fun _ m1 h => ?_) (fun _ _ h => h)
    (remove_trailing_zeros_correct (.loc tb (tp ++ [0])) xs m hwf hv)
  obtain ⟨ys, hv1, hval, hnorm, hlen, hk1, hvd1, hpath1⟩ := h
  have hdis : PathDisjoint (tp ++ [0]) (tp ++ [1]) := PathDisjoint.append_singleton (by decide)
  have hs1 : m1.read (.loc tb (tp ++ [1])) = some (.bv 8 s) := by rw [hpath1 _ _ rfl _ hdis, hs]
  rw [wp_vector_size hv1]
  have hyl := vectorAt_length_lt hv1
  simp only [List.length_map] at hyl
  have hz : (BitVec.ofNat 64 ys.length == 0#64) = decide (ys = []) := by
    by_cases h0 : ys = []
    · subst h0; simp
    · have : ys.length ≠ 0 := fun e => h0 (List.eq_nil_of_length_eq_zero e)
      have : BitVec.ofNat 64 ys.length ≠ 0#64 := fun e => this (by
        have := congrArg BitVec.toNat e; rw [toNat_ofNat_lt hyl] at this; simpa using this)
      simp [h0, this]
  rw [List.length_map, hz]
  have hfin : ∀ (t : BitVec 8), t = (if ys = [] then 0 else s) →
      ∃ m2, m1.write (.loc tb (tp ++ [1])) (Storable.toVal t) = some m2 ∧
        ∃ ys' : List (BitVec W), vectorAt 64 m2 (.loc tb (tp ++ [0])) (ys'.map Storable.toVal) ∧
          m2.read (.loc tb (tp ++ [1])) = some (.bv 8 (if ys' = [] then 0 else s)) ∧
          value ys' = value xs ∧ Normalized ys' ∧ ys'.length ≤ xs.length ∧
          KeepsExcept (vectorBlocks m (.loc tb (tp ++ [0]))) m m2 ∧
          (∀ d, vectorData m (.loc tb (tp ++ [0])) d → vectorData m2 (.loc tb (tp ++ [0])) d) ∧
          (∀ q, PathDisjoint tp q → m2.read (.loc tb q) = m.read (.loc tb q)) := by
    intro t ht
    obtain ⟨m2, hw2⟩ := Mem.write_exists m1 tb (tp ++ [1]) (Storable.toVal t) _ hs1
    refine ⟨m2, hw2, ys, vectorAt_write_disjoint hv1 hw2 hdis, by rw [Mem.read_write_same _ _ _ _ _ hw2, ht]; rfl,
      hval, hnorm, hlen, hk1.write hw2 (fun _ => Or.inl rfl),
      fun d hd => vectorData_write_disjoint (hvd1 d hd) hw2 hdis, fun q hq => ?_⟩
    rw [Mem.read_write_other _ _ _ _ _ _ _ hw2 (Or.inr (hq.append_left 1)), hpath1 _ _ rfl _ (hq.append_left 0)]
  by_cases h0 : ys = []
  · simp only [h0, decide_true, true_implies, not_true_eq_false, false_implies, and_true]
    exact ⟨read_of_read_append hs1, hfin 0 (by simp [h0])⟩
  · simp only [h0, decide_false, Bool.false_eq_true, false_implies, not_false_eq_true, true_implies, true_and]
    refine ⟨read_of_read_append hs1, _, hs1, s, by simp, hfin s (by simp [h0])⟩

/-- **`BigInt(std::vector<bigint_base_t> &&raw_data, Sign sign)`**, constructing in the live object
`this` (a struct of two fields) from a vector `raw` elsewhere: `this` gets the limbs without
their trailing zeros and the sign (`Plus` for zero), and `raw` is left empty; the other members of `raw`'s object
and of the object holding `this` (the paths of their blocks disjoint from `op` and from `tp`) keep their values, and
the memory is kept but for `this`, `raw` and `raw`'s storage (`KeepsExcept`). -/
theorem ctor_vector_sign_paths (tb : Nat) (tp : List Nat) (ob : Nat) (op : List Nat) (xs : List (BitVec W))
    (s : BitVec 8) (m : Mem) (hwf : m.wf) (v0 v1 : Val) (hthis : m.read (.loc tb tp) = some (.struct [v0, v1]))
    (hraw : vectorAt 64 m (.loc ob op) (xs.map Storable.toVal)) (htob : tb ≠ ob)
    (hsep : ∀ d, vectorData m (.loc ob op) d → d.block ≠ some tb) :
    wpOk (Cpp.yabil.bigint.BigInt.«ctor(std::vector<bigint_base_t> &&, Sign)» (.loc tb tp) (.loc ob op) s)
      (fun _ m' => ∃ ys : List (BitVec W), vectorAt 64 m' (.loc tb (tp ++ [0])) (ys.map Storable.toVal) ∧
        m'.read (.loc tb (tp ++ [1])) = some (.bv 8 (if ys = [] then 0 else s)) ∧
        value ys = value xs ∧ Normalized ys ∧
        m'.read (.loc ob op) = some (.struct [.ptr .null, .bv 64 0, .bv 64 0]) ∧
        KeepsExcept (fun b => b = tb ∨ vectorBlocks m (.loc ob op) b) m m' ∧
        (∀ d, vectorData m (.loc ob op) d → vectorData m' (.loc tb (tp ++ [0])) d) ∧
        (∀ q, PathDisjoint op q → m'.read (.loc ob q) = m.read (.loc ob q)) ∧
        (∀ q, PathDisjoint tp q → m'.read (.loc tb q) = m.read (.loc tb q))) m := by
  cxx_vcgen [Cpp.yabil.bigint.BigInt.«ctor(std::vector<bigint_base_t> &&, Sign)»]
  simp only [Ptr.field_loc]
  have hf0 : m.read (.loc tb (tp ++ [0])) = some v0 := by
    rw [← Ptr.field_loc, Mem.read_field m _ _ 0 hthis]; rfl
  have hf1 : m.read (.loc tb (tp ++ [1])) = some v1 := by
    rw [← Ptr.field_loc, Mem.read_field m _ _ 1 hthis]; rfl
  apply wp_vector_ctor_move tb (tp ++ [0]) ob op _ m hwf hraw v0 hf0 htob hsep
  intro m1 hv1 he1 hvd1 hk1 _ hpath1 hpathO
  have hwf1 := hk1.wf
  replace hpath1 := hpath1.loc
  replace hpathO := hpathO.loc
  have hdis : PathDisjoint (tp ++ [0]) (tp ++ [1]) := PathDisjoint.append_singleton (by decide)
  have hs1 : m1.read (.loc tb (tp ++ [1])) = some v1 := by rw [hpath1 _ hdis, hf1]
  obtain ⟨m2, hw2⟩ := Mem.write_exists m1 tb (tp ++ [1]) (Storable.toVal s) _ hs1
  refine ⟨m2, hw2, ?_⟩
  have hv2 := vectorAt_write_disjoint hv1 hw2 hdis
  have he2 : m2.read (.loc ob op) = some (.struct [.ptr .null, .bv 64 0, .bv 64 0]) := by
    rw [Mem.read_write_other _ _ _ _ _ _ _ hw2 (Or.inl htob), he1]
  refine wp_consequence (fun _ m3 h => ?_) (fun _ _ h => h.elim)
    (normalize_paths tb tp xs s m2 (Mem.wf_write hwf1 hw2) hv2 (Mem.read_write_same _ _ _ _ _ hw2))
  obtain ⟨ys, hv3, hs3, hval, hnorm, _, hk3, hvd3, hp3⟩ := h
  obtain ⟨d0, hd0⟩ := vectorAt_data hraw
  have hd0m2 := vectorData_write_disjoint (hvd1 d0 hd0) hw2 hdis
  have hd0ob := vectorData_block_ne_self hraw hd0
  have hob : ob < m.next := by
    obtain ⟨pb', pp', he, hlt⟩ := vectorAt_blk_lt hraw hwf
    simp only [Ptr.loc.injEq] at he; cxx_omega
  have hob3 : m3.val ob = m2.val ob :=
    hk3.val ob (by rw [Mem.write_next _ _ _ _ hw2]; cxx_omega) (by simp only [vectorBlocks, vectorData, Ptr.block] at hd0m2 hd0ob ⊢; grind)
  have hk : KeepsExcept (fun b => b = tb ∨ vectorBlocks m (.loc ob op) b) m m3 := by cxx_kept
  refine ⟨ys, hv3, hs3, hval, hnorm, ?_, hk,
    fun d hd => by rw [vectorData_unique hd hd0]; exact hvd3 d0 (vectorData_write_disjoint (hvd1 d0 hd0) hw2 hdis),
    fun q hq => by
      rw [Mem.read_of_val_eq hob3, Mem.read_write_other _ _ _ _ _ _ _ hw2 (Or.inl htob), hpathO q hq],
    fun q hq => by
      rw [hp3 q hq, Mem.read_write_other _ _ _ _ _ _ _ hw2 (Or.inr (hq.append_left 1)), hpath1 _ (hq.append_left 0)]⟩
  rw [Mem.read_of_val_eq hob3, he2]

/-- **`BigInt(std::vector<bigint_base_t> &&raw_data, Sign sign)`**, constructing in the live object
`this` (a struct of two fields) from a vector `raw` elsewhere: `this` gets the limbs without
their trailing zeros and the sign (`Plus` for zero), and `raw` is left empty; the memory is kept but for `this`,
`raw` and `raw`'s storage (`KeepsExcept`). -/
theorem ctor_vector_sign_correct (tb : Nat) (tp : List Nat) (ob : Nat) (op : List Nat) (xs : List (BitVec W))
    (s : BitVec 8) (m : Mem) (hwf : m.wf) (v0 v1 : Val) (hthis : m.read (.loc tb tp) = some (.struct [v0, v1]))
    (hraw : vectorAt 64 m (.loc ob op) (xs.map Storable.toVal)) (htob : tb ≠ ob)
    (hsep : ∀ d, vectorData m (.loc ob op) d → d.block ≠ some tb) :
    wpOk (Cpp.yabil.bigint.BigInt.«ctor(std::vector<bigint_base_t> &&, Sign)» (.loc tb tp) (.loc ob op) s)
      (fun _ m' => ∃ ys : List (BitVec W), vectorAt 64 m' (.loc tb (tp ++ [0])) (ys.map Storable.toVal) ∧
        m'.read (.loc tb (tp ++ [1])) = some (.bv 8 (if ys = [] then 0 else s)) ∧
        value ys = value xs ∧ Normalized ys ∧
        m'.read (.loc ob op) = some (.struct [.ptr .null, .bv 64 0, .bv 64 0]) ∧
        KeepsExcept (fun b => b = tb ∨ vectorBlocks m (.loc ob op) b) m m' ∧
        (∀ d, vectorData m (.loc ob op) d → vectorData m' (.loc tb (tp ++ [0])) d)) m := by
  refine wp_consequence (fun r m' h => ?_) (fun _ _ h => h)
    (ctor_vector_sign_paths tb tp ob op xs s m hwf v0 v1 hthis hraw htob hsep)
  obtain ⟨ys, h1, h2, h3, h4, h5, h6, h7, -, -⟩ := h
  exact ⟨ys, h1, h2, h3, h4, h5, h6, h7⟩

/-! ## `get_greater_lower_unsigned` -/

/-- **`impl::get_greater_lower_unsigned(a, b)`** on objects whose vectors hold `xs` and `ys`,
returning its pair of pointers in the live local `pair` of block `pb`: `(&b, &a)` when
`a.abs_lower(b)`, else `(&a, &b)`; the block holds just that pair. The memory is kept but for `pb`
(`KeepsExcept`). -/
theorem get_greater_lower_unsigned_correct (tb : Nat) (tp : List Nat) (ob : Nat) (op : List Nat)
    (xs ys : List (BitVec W)) (pb : Nat) (m : Mem) (hwf : m.wf)
    (hx : vectorAt 64 m (.loc tb (tp ++ [0])) (xs.map Storable.toVal))
    (hy : vectorAt 64 m (.loc ob (op ++ [0])) (ys.map Storable.toVal))
    (hpb : m.val pb = some (.struct [Val.indeterminate, Val.indeterminate])) (Q : Unit → Mem → Prop) (E : Exn → Mem → Prop)
    (hq : ∀ m', m'.val pb = some (.struct [.ptr (if absLowerB xs ys then .loc ob op else .loc tb tp),
        .ptr (if absLowerB xs ys then .loc tb tp else .loc ob op)]) → KeepsExcept (· = pb) m m' → Q () m') :
    wp (Cpp.yabil.bigint.impl.get_greater_lower_unsigned (.loc tb tp) (.loc ob op) (.loc pb [])) Q E m := by
  cxx_vcgen [Cpp.yabil.bigint.impl.get_greater_lower_unsigned]
  refine wp_consequence (fun r m1 h => ?_) (fun _ _ h => h.elim) (abs_lower_correct tb tp ob op xs ys m hwf hx hy)
  obtain ⟨rfl, hk1⟩ := h
  have hwf1 := hk1.wf
  have hn1 := hk1.next_le
  have hf1 := hk1.val
  have hpbn : pb < m.next := Mem.blk_lt_of_val hwf hpb
  have hpb1 : m1.val pb = some (.struct [Val.indeterminate, Val.indeterminate]) := by rw [hf1 _ hpbn, hpb]
  have h1 : pb ≠ m1.next := by cxx_omega
  have h2 : pb ≠ m1.next + 1 := by cxx_omega
  cxx_mem [h1, h2, Ne.symm h1, Ne.symm h2, hpb1]
  by_cases hl : absLowerB xs ys = true
  · simp only [hl, true_implies, Bool.true_eq_false, false_implies, and_true, not_true_eq_false]
    refine hq _ ?_ (by cxx_kept)
    simp [Mem.val_deallocate, h1, h2, hl]
  · simp only [hl, Bool.false_eq_true, false_implies, true_implies, true_and, not_false_eq_true]
    refine hq _ ?_ (by cxx_kept)
    simp [Mem.val_deallocate, h1, h2, hl]

/-! ## `BigInt::operator+` -/

/-- The value of the result of the branch that subtracts magnitudes: `c` tells whether the larger
operand is `this` (`x`), whose sign `sx` decides the result's sign; `y`'s sign `sy` is the other
one. -/
theorem toInt_sub_branch (xs ys zs : List (BitVec W)) (sx sy : BitVec 8) (c : Bool)
    (hsx : sx = 0 ∨ sx = 1) (hsy : sy = 0 ∨ sy = 1) (hsxy : sx ≠ sy) (hz : zs = [] ↔ value zs = 0)
    (hc : (c = true ∧ value zs + value ys = value xs) ∨ (c = false ∧ value zs + value xs = value ys)) :
    toInt zs (if zs = [] then 0 else
      if ((if c = true then 1#32 else 0#32) == if (sx == 0#8) = true then 1#32 else 0#32) = true then 0#8
      else 1#8) = toInt xs sx + toInt ys sy := by
  by_cases h0 : zs = []
  · subst h0
    simp only [↓reduceIte]
    rcases hsx with rfl | rfl <;> rcases hsy with rfl | rfl <;> simp at hsxy <;>
      rcases hc with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> simp [toInt, value] at h ⊢ <;> cxx_omega
  · have := mt hz.2 h0
    simp only [h0, ↓reduceIte]
    rcases hsx with rfl | rfl <;> rcases hsy with rfl | rfl <;> simp at hsxy <;>
      rcases hc with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> simp [toInt] <;> cxx_omega

/-- The value of the result of the branch that adds magnitudes, with `this`'s sign `sx`. -/
theorem toInt_add_branch (xs ys zs : List (BitVec W)) (sx : BitVec 8) (hsx : sx = 0 ∨ sx = 1)
    (hz : zs = [] ↔ value zs = 0) (h : value zs = value xs + value ys) :
    toInt zs (if zs = [] then 0 else sx) = toInt xs sx + toInt ys sx := by
  by_cases h0 : zs = []
  · subst h0
    simp [value] at h
    have : value xs = 0 ∧ value ys = 0 := by cxx_omega
    simp [toInt, value, this.1, this.2]
  · simp only [h0, ↓reduceIte]
    rcases hsx with rfl | rfl <;> simp [toInt, h] <;> cxx_omega

/-- Flipping the sign negates the value. -/
theorem toInt_flip (xs : List (BitVec W)) (s : BitVec 8) (hs : s = 0 ∨ s = 1) :
    toInt xs (if s = 0 then 1 else 0) = -toInt xs s := by
  rcases hs with rfl | rfl <;> simp [toInt]

set_option hygiene false in
/-- The common start of the proofs of `operator+` and `operator-`, after `cxx_vcgen`: the
operands' storage, the blocks below `m.next`, and `hkeepx`/`hkeepy` (the operands survive any change
that keeps the blocks below `m.next` other than the return slot's). -/
macro "bigint_op_frames" : tactic => `(tactic| (
    simp only [Ptr.field_loc]
    refine ⟨_, hsx, sx, by simp, _, hsy, sy, by simp, ?_⟩
    obtain ⟨dx, hdx⟩ := vectorAt_data hvx
    obtain ⟨dy, hdy⟩ := vectorAt_data hvy
    have hdxl := vectorData_blk_lt hvx hdx hwf
    have hdyl := vectorData_blk_lt hvy hdy hwf
    have htb : tb < m.next := by obtain ⟨_, _, he, h⟩ := vectorAt_blk_lt hvx hwf; simp at he; cxx_omega
    have hob : ob < m.next := by obtain ⟨_, _, he, h⟩ := vectorAt_blk_lt hvy hwf; simp at he; cxx_omega
    have hrb : rb < m.next := Mem.blk_lt_of_read hwf hret
    have hrx : dx.block ≠ some rb := hrsx dx hdx
    have hry : dy.block ≠ some rb := hrsy dy hdy
    -- Blocks below `m.next` other than the return slot's stay as in `m`: the operands are there.
    have hkeepx : ∀ m' : Mem, (∀ b, b < m.next → b ≠ rb → m'.val b = m.val b) →
        bigIntAt m' tb tp xs sx ∧ vectorData m' (.loc tb (tp ++ [0])) dx := fun m' hf => by
      have hvb : ∀ b, (Ptr.loc tb (tp ++ [0])).block = some b → m'.val b = m.val b := fun b hb => by
        simp [Ptr.block] at hb; subst hb; exact hf _ htb (Ne.symm hrt)
      refine ⟨⟨vectorAt_congr hvx hdx hvb (fun b hb => hf b (hdxl b hb) (fun e => hrx (e ▸ hb))), ?_⟩,
        vectorData_frame hdx hvb⟩
      rw [Mem.read_of_val_eq (hf _ htb (Ne.symm hrt)), hsx]
    have hkeepy : ∀ m' : Mem, (∀ b, b < m.next → b ≠ rb → m'.val b = m.val b) →
        bigIntAt m' ob op ys sy ∧ vectorData m' (.loc ob (op ++ [0])) dy := fun m' hf => by
      have hvb : ∀ b, (Ptr.loc ob (op ++ [0])).block = some b → m'.val b = m.val b := fun b hb => by
        simp [Ptr.block] at hb; subst hb; exact hf _ hob (Ne.symm hro)
      refine ⟨⟨vectorAt_congr hvy hdy hvb (fun b hb => hf b (hdyl b hb) (fun e => hry (e ▸ hb))), ?_⟩,
        vectorData_frame hdy hvb⟩
      rw [Mem.read_of_val_eq (hf _ hob (Ne.symm hro)), hsy]))

set_option hygiene false in
/-- The branch of `operator+`/`operator-` that adds the magnitudes and keeps `this`'s sign: proves
all of the postcondition except the value of the result, left as the last goal. -/
macro "bigint_op_add_branch" : tactic => `(tactic| (
    simp only [Mem.allocate_next]
    have hA : ∀ (v : Val) (M : Mem) b, b < M.next → (M.allocate v).val b = M.val b := by
      intro v M b hb; simp [Mem.val_allocate, show b ≠ M.next by cxx_omega]
    refine wp_span_ctor_vector (m.next + 1) [] _ xs _
      (vectorAt_frame hvx hwf (fun b hb => by rw [hA _ _ b (by simp; cxx_omega), hA _ _ b hb])) _
      (by simp [Mem.read_loc]; rfl) (fun d hd e => ?_) _ _ ?_
    · rw [vectorData_unique hd (vectorData_frame hdx (fun b hb => by
        simp [Ptr.block] at hb; subst hb; rw [hA _ _ _ (by simp; cxx_omega), hA _ _ _ htb]))] at e
      have := hdxl _ e; cxx_omega
    intro m1 d1 hs1 hd1 hcm1
    have hf1 := hcm1.val_ne
    have hwf1 := hcm1.wf (by cxx_wf)
    have hn1 := hcm1.next_eq
    simp only [Mem.allocate_next] at hn1
    have hf1' : ∀ b, b < m.next → m1.val b = m.val b := fun b hb => by
      rw [hf1 b (by cxx_omega)]; simp [Mem.val_allocate, show b ≠ m.next by cxx_omega, show b ≠ m.next + 1 by cxx_omega]
    obtain ⟨hy1, hdy1⟩ := hkeepy m1 (fun b hb _ => hf1' b hb)
    refine wp_span_ctor_vector m1.next [] _ ys _ (vectorAt_allocate hy1.1 hwf1 _) _
      (by simp [Mem.read_loc]; rfl) (fun d hd e => ?_) _ _ ?_
    · rw [vectorData_unique hd (vectorData_allocate hy1.1 hwf1 hdy1 _)] at e
      have := hdyl _ e; cxx_omega
    intro m2 d2 hs2 hd2 hcm2
    have hf2 := hcm2.val_ne
    have hwf2 := hcm2.wf (by cxx_wf)
    have hn2 := hcm2.next_eq
    simp only [Mem.allocate_next] at hn2
    have hf2' : ∀ b, b < m1.next → m2.val b = m1.val b := fun b hb => by
      rw [hf2 b (by cxx_omega)]; simp [Mem.val_allocate, show b ≠ m1.next by cxx_omega]
    have hs1' : spanAt 64 m2 (.loc (m.next + 1) []) d1 xs := spanAt_congr hs1
      (fun b hb => by simp [Ptr.block] at hb; subst hb; exact hf2' _ (by cxx_omega))
      (fun hpos b hb => hf2' b (by have := arrayAt_blk_lt (hs1.2.2 hpos) hwf1 b hb; cxx_omega))
    have hdx1 : d1 = dx := vectorData_unique hd1 (vectorData_frame hdx (fun b hb => by
      simp [Ptr.block] at hb; subst hb; simp [Mem.val_allocate, show tb ≠ m.next by cxx_omega,
        show tb ≠ m.next + 1 by cxx_omega]))
    have hdy2 : d2 = dy := vectorData_unique hd2 (vectorData_allocate hy1.1 hwf1 hdy1 _)
    subst hdx1 hdy2
    obtain ⟨old2, hret2⟩ : ∃ v, m2.read (.loc m.next []) = some v := ⟨_, by
      rw [Mem.read_of_val_eq (hf2' _ (by cxx_omega)), Mem.read_of_val_eq (hf1 _ (by cxx_omega))]
      simp [Mem.read_loc]; rfl⟩
    refine wp_consequence (fun _ m3 h => ?_) (fun _ _ h => h.elim)
      (add_unsigned_correct _ _ d1 d2 xs ys m.next [] m2 hwf2 hs1' hs2 _ hret2 hxl hyl (by simp [Ptr.block])
        (by simp [Ptr.block]; cxx_omega) (fun _ e => by have := hdxl _ e; cxx_omega)
        (fun _ e => by have := hdyl _ e; cxx_omega))
    obtain ⟨zs, hvz, hzl, hzv, hk3', hfresh3⟩ := h
    have hwf3 := hk3'.wf
    have hn3 := hk3'.next_le
    have hf3 := hk3'.val
    have hk3 : KeepsExcept (· = rb) m m3 := by cxx_kept
    have hf3' : ∀ b, b < m.next → m3.val b = m.val b := fun b hb => by
      rw [hf3 b (by cxx_omega) (by cxx_omega), hf2' b (by cxx_omega), hf1' b hb]
    obtain ⟨⟨hvx3, hsx3⟩, hdx3⟩ := hkeepx m3 (fun b hb _ => hf3' b hb)
    refine ⟨_, hsx3, sx, by simp, ?_⟩
    have hret3 : m3.read (.loc rb rp) = some (.struct [v0, v1]) := by rw [Mem.read_of_val_eq (hf3' _ hrb), hret]
    refine wp_consequence (fun _ m4 h => ?_) (fun _ _ h => h.elim)
      (ctor_vector_sign_paths rb rp m.next [] zs sx m3 hwf3 v0 v1 hret3 hvz (by cxx_omega)
        (fun d hd e => by have := hfresh3 d hd rb e; cxx_omega))
    obtain ⟨zs', hvz4, hsz4, hzv', hnz', hraw4, hk4', hvd4, -, hp4⟩ := h
    have hwf4 := hk4'.wf
    have hn4 := hk4'.next_le
    have hk4 : KeepsExcept (· = rb) m m4 := by cxx_kept
    have hkeep4 : KeepsExcept (fun b => b = m.next ∨ b = rb) m2 m4 := by cxx_kept
    apply wp_vector_dtor hwf4 (vectorAt_empty_of_read hraw4)
    intro m5 hk5 hn5 _
    have hf5 := hk5.val_of_next_eq hwf4 hn5
    have hwf5 := hk5.wf
    have hu5 := hk5.untouched
    -- The moved-from vector has no storage, so its destructor changes nothing.
    have hm5 : ∀ b, m5.val b = m4.val b := fun b => hf5 b (fun d hd => by
      unfold vectorData at hd; rw [Mem.read_field m4 _ _ 0 hraw4] at hd
      simp at hd; subst hd; simp [Ptr.block])
    have hv1s : ∃ fs, m4.val (m.next + 1) = some (.struct fs) := by
      rw [hkeep4.val _ (by cxx_omega) (by cxx_omega), hf2' _ (by cxx_omega)]
      have := hs1.1; rw [Mem.read_loc] at this
      cases hv : m1.val (m.next + 1) <;> simp_all
    have hv2s : ∃ fs, m4.val m1.next = some (.struct fs) := by
      rw [hkeep4.val _ (by cxx_omega) (by cxx_omega)]
      have := hs2.1; rw [Mem.read_loc] at this
      rcases hv : m2.val m1.next with _ | v
      · simp [hv] at this
      · rw [hv] at this; simp [Val.get] at this; subst this; exact ⟨_, rfl⟩
    have hv0s : m4.val m.next = some (.struct [.ptr .null, .bv 64 0, .bv 64 0]) := by
      have := hraw4; rw [Mem.read_loc] at this
      cases hv : m4.val m.next <;> simp_all
    obtain ⟨fs1, hfs1⟩ := hv1s
    obtain ⟨fs2, hfs2⟩ := hv2s
    have hM : ∀ b, b < m.next → (((m5.deallocate m.next).deallocate m1.next).deallocate (m.next + 1)).val b =
        m4.val b := fun b hb => by
      simp [Mem.val_deallocate, show b ≠ m.next by cxx_omega, show b ≠ m1.next by cxx_omega,
        show b ≠ m.next + 1 by cxx_omega, hm5]
    refine ⟨by rw [hm5, hv0s]; rfl, by simp [Mem.val_deallocate, show m1.next ≠ m.next by cxx_omega, hm5, hfs2],
      by simp [Mem.val_deallocate, show m.next + 1 ≠ m1.next by cxx_omega, hm5, hfs1], zs',
      if zs' = [] then 0 else sx, ⟨?_, ?_⟩, ⟨hnz', fun h => by simp [h], ?_⟩, ?_,
      (hkeepx _ (fun b hb hne => by rw [hM b hb, hk4.val b hb hne])).1,
      (hkeepy _ (fun b hb hne => by rw [hM b hb, hk4.val b hb hne])).1, by cxx_kept, fun d hd b' hb' => by
        -- The result's storage is the one `add_unsigned` allocated.
        obtain ⟨d0, hd0⟩ := vectorAt_data hvz
        have hdm : vectorData m4 (.loc rb (rp ++ [0])) d := vectorData_frame hd (fun b hb => by
          simp [Ptr.block] at hb; subst hb
          simp [Mem.val_deallocate, show rb ≠ m.next by cxx_omega, show rb ≠ m1.next by cxx_omega,
            show rb ≠ m.next + 1 by cxx_omega, hm5])
        rw [vectorData_unique hdm (hvd4 d0 hd0)] at hb'
        have := hfresh3 d0 hd0 b' hb'; cxx_omega, fun q hq => by
        rw [Mem.read_deallocate_other (by cxx_omega), Mem.read_deallocate_other (by cxx_omega),
          Mem.read_deallocate_other (by cxx_omega), Mem.read_of_val_eq (hm5 rb), hp4 q hq,
          Mem.read_of_val_eq (hf3' rb hrb)]⟩
    · have h5 : vectorAt 64 m5 (.loc rb (rp ++ [0])) (zs'.map Storable.toVal) :=
        vectorAt_frame hvz4 hwf4 (fun b _ => hm5 b)
      refine vectorAt_deallocate_struct (vectorAt_deallocate_struct (vectorAt_deallocate_struct h5
        (by rw [hm5]; exact hv0s) (by simp [Ptr.block]; cxx_omega)) (fs := fs2) ?_ (by simp [Ptr.block]; cxx_omega))
        (fs := fs1) ?_ (by simp [Ptr.block]; cxx_omega)
      · simp [Mem.val_deallocate, show m1.next ≠ m.next by cxx_omega, hm5, hfs2]
      · simp [Mem.val_deallocate, show m.next + 1 ≠ m1.next by cxx_omega, show m.next + 1 ≠ m.next by cxx_omega, hm5, hfs1]
    · rw [Mem.read_deallocate_other (by cxx_omega), Mem.read_deallocate_other (by cxx_omega), Mem.read_deallocate_other (by cxx_omega),
        Mem.read_of_val_eq (hm5 rb), hsz4]
    · by_cases hz : zs' = [] <;> rcases hsx01 with h | h <;> simp [hz, h]))

set_option hygiene false in
/-- The branch of `operator+`/`operator-` that subtracts the smaller magnitude from the larger
one: proves all of the postcondition except the value of the result, left as the last goal. -/
macro "bigint_op_sub_branch" : tactic => `(tactic| (
    have hA : ∀ (v : Val) (M : Mem) b, b < M.next → (M.allocate v).val b = M.val b := by
      intro v M b hb; simp [Mem.val_allocate, show b ≠ M.next by cxx_omega]
    -- The larger operand `g` and the smaller `l`, as `get_greater_lower_unsigned(other, *this)`
    -- orders them.
    obtain ⟨gb, gp, lb, lp, gs, ls, dg, dl, hgs, hgk, hlk, hgb, hlb, hgr, hlr, hdgl, hdll, hdgr, hdlr,
        hle, hlen, hgl⟩ : ∃ gb gp lb lp gs ls dg dl,
        (if absLowerB ys xs then (tb, tp, ob, op, xs, ys) else (ob, op, tb, tp, ys, xs)) =
          (gb, gp, lb, lp, gs, ls) ∧
        (∀ m' : Mem, (∀ b, b < m.next → b ≠ rb → m'.val b = m.val b) →
          vectorAt 64 m' (.loc gb (gp ++ [0])) (gs.map Storable.toVal) ∧ vectorData m' (.loc gb (gp ++ [0])) dg) ∧
        (∀ m' : Mem, (∀ b, b < m.next → b ≠ rb → m'.val b = m.val b) →
          vectorAt 64 m' (.loc lb (lp ++ [0])) (ls.map Storable.toVal) ∧ vectorData m' (.loc lb (lp ++ [0])) dl) ∧
        gb < m.next ∧ lb < m.next ∧ gb ≠ rb ∧ lb ≠ rb ∧
        (∀ b, dg.block = some b → b < m.next) ∧ (∀ b, dl.block = some b → b < m.next) ∧
        dg.block ≠ some rb ∧ dl.block ≠ some rb ∧ value ls ≤ value gs ∧ ls.length ≤ gs.length ∧
        gs.length < 2 ^ 59 := by
      by_cases hl : absLowerB ys xs = true
      · have := (absLowerB_iff ys xs hny hnx).1 hl
        refine ⟨tb, tp, ob, op, xs, ys, dx, dy, by simp [hl],
          fun m' hf => ⟨(hkeepx m' hf).1.1, (hkeepx m' hf).2⟩, fun m' hf => ⟨(hkeepy m' hf).1.1, (hkeepy m' hf).2⟩,
          htb, hob, Ne.symm hrt, Ne.symm hro, hdxl, hdyl, hrx, hry, by cxx_omega, ?_, hxl⟩
        exact Classical.byContradiction fun h => by have := value_lt_of_length_lt xs ys hny (by cxx_omega); cxx_omega
      · have := mt (absLowerB_iff ys xs hny hnx).2 hl
        refine ⟨ob, op, tb, tp, ys, xs, dy, dx, by simp [hl],
          fun m' hf => ⟨(hkeepy m' hf).1.1, (hkeepy m' hf).2⟩, fun m' hf => ⟨(hkeepx m' hf).1.1, (hkeepx m' hf).2⟩,
          hob, htb, Ne.symm hro, Ne.symm hrt, hdyl, hdxl, hry, hrx, by cxx_omega, ?_, hyl⟩
        exact Classical.byContradiction fun h => by have := value_lt_of_length_lt ys xs hnx (by cxx_omega); cxx_omega
    have hgp : (if absLowerB ys xs then Ptr.loc tb tp else .loc ob op) = .loc gb gp := by
      split <;> simp_all
    have hlp : (if absLowerB ys xs then Ptr.loc ob op else .loc tb tp) = .loc lb lp := by
      split <;> simp_all
    refine get_greater_lower_unsigned_correct ob op tb tp ys xs m.next _ (by cxx_wf)
      (vectorAt_frame hvy hwf (fun b hb => hA _ _ b hb)) (vectorAt_frame hvx hwf (fun b hb => hA _ _ b hb))
      (by simp [Mem.val_allocate]; rfl) _ _ (fun m1 hpv hk1 => ?_)
    have hwf1 := hk1.wf
    have hn1 := hk1.next_le
    have hf1 := hk1.val
    rw [hgp, hlp] at hpv
    simp only [Mem.allocate_next] at hn1 ⊢
    have hf1' : ∀ b, b < m.next → m1.val b = m.val b := fun b hb => by
      rw [hf1 b (by simp only [Mem.allocate_next]; cxx_omega) (by cxx_omega)]; exact hA _ _ b hb
    have hpm : m.next < m1.next := by cxx_omega
    -- The span of the larger operand's limbs, in block `m1.next + 1`.
    obtain ⟨hvg1, hdg1⟩ := hgk m1 (fun b hb _ => hf1' b hb)
    have hdis : gb ≠ tb ∨ gp = tp := by
      by_cases hl : absLowerB ys xs = true
      · rw [if_pos hl] at hgp; cases hgp; exact .inr rfl
      · rw [if_neg hl] at hgp; cases hgp
        rcases hxy with h | h
        · exact .inl (Ne.symm h)
        · exact .inr h.symm
    obtain ⟨ug, hug⟩ := vectorAt_obj hvg1
    refine ⟨_, by simp [Mem.read_loc, hpv, Val.get]; rfl, _, rfl, ?_⟩
    rw [wp_ptrEq_objects ⟨ug, hug⟩ (bigIntAt_obj ⟨vectorAt_frame hvx hwf (fun b hb => hf1' b hb), by rw [Mem.read_of_val_eq (hf1' tb htb), hsx]⟩)
      hdis]
    refine ⟨_, by rw [Mem.read_of_val_eq (hf1' tb htb), hsx], sx, by simp, _,
      by simp [Mem.read_loc, Mem.val_allocate, show m.next ≠ m1.next by cxx_omega,
        show m.next ≠ m1.next + 1 by cxx_omega, hpv, Val.get]; rfl, _, rfl,
      ⟨ug, by rw [Mem.read_of_val_eq (hA _ _ gb (by simp; cxx_omega)), Mem.read_of_val_eq (hA _ _ gb (by cxx_omega))]
              exact hug⟩, ?_⟩
    simp only [Ptr.field_loc]
    refine wp_span_ctor_vector (m1.next + 1) [] _ gs _
      (vectorAt_frame hvg1 hwf1 (fun b hb => by rw [hA _ _ b (by simp; cxx_omega), hA _ _ b hb])) _
      (by simp [Mem.read_loc]; rfl) (fun d hd e => ?_) _ _ ?_
    · rw [vectorData_unique hd (vectorData_frame hdg1 (fun b hb => by
        simp [Ptr.block] at hb; subst hb; rw [hA _ _ _ (by simp; cxx_omega), hA _ _ _ (by cxx_omega)]))] at e
      have := hdgl _ e; cxx_omega
    intro m2 d1 hs1 hd1 hcm2
    have hf2 := hcm2.val_ne
    have hwf2 := hcm2.wf (by cxx_wf)
    have hn2 := hcm2.next_eq
    simp only [Mem.allocate_next] at hn2
    have hf2' : ∀ b, b < m1.next → m2.val b = m1.val b := fun b hb => by
      rw [hf2 b (by cxx_omega)]; simp [Mem.val_allocate, show b ≠ m1.next by cxx_omega, show b ≠ m1.next + 1 by cxx_omega]
    have hd1g : d1 = dg := vectorData_unique hd1 (vectorData_frame hdg1 (fun b hb => by
      simp [Ptr.block] at hb; subst hb; rw [hA _ _ _ (by simp; cxx_omega), hA _ _ _ (by cxx_omega)]))
    subst d1
    -- The span of the smaller operand's limbs, in block `m2.next`.
    obtain ⟨hvl2, hdl2⟩ := hlk m2 (fun b hb _ => by rw [hf2' b (by cxx_omega), hf1' b hb])
    refine ⟨_, by rw [Mem.read_of_val_eq (hA _ _ _ (by cxx_omega)), Mem.read_of_val_eq (hf2' _ hpm)]
                  simp [Mem.read_loc, hpv, Val.get]; rfl, _, rfl, vectorAt_obj (vectorAt_allocate hvl2 hwf2 _), ?_⟩
    try simp only [Ptr.field_loc]
    refine wp_span_ctor_vector m2.next [] _ ls _ (vectorAt_allocate hvl2 hwf2 _) _
      (by simp [Mem.read_loc]; rfl) (fun d hd e => ?_) _ _ ?_
    · rw [vectorData_unique hd (vectorData_allocate hvl2 hwf2 hdl2 _)] at e
      have := hdll _ e; cxx_omega
    intro m3 d2 hs2 hd2 hcm3
    have hf3 := hcm3.val_ne
    have hwf3 := hcm3.wf (by cxx_wf)
    have hn3 := hcm3.next_eq
    simp only [Mem.allocate_next] at hn3
    have hd2l : d2 = dl := vectorData_unique hd2 (vectorData_allocate hvl2 hwf2 hdl2 _)
    subst d2
    have hf3' : ∀ b, b < m2.next → m3.val b = m2.val b := fun b hb => by rw [hf3 b (by cxx_omega), hA _ _ b hb]
    have hs1' : spanAt 64 m3 (.loc (m1.next + 1) []) dg gs := spanAt_congr hs1
      (fun b hb => by simp [Ptr.block] at hb; subst hb; exact hf3' _ (by cxx_omega))
      (fun _ b hb => hf3' b (by have := hdgl b hb; cxx_omega))
    obtain ⟨old3, hret3⟩ : ∃ v, m3.read (.loc m1.next []) = some v := ⟨_, by
      rw [Mem.read_of_val_eq (hf3' _ (by cxx_omega)), Mem.read_of_val_eq (hf2 _ (by cxx_omega))]
      simp [Mem.read_loc, Mem.val_allocate]; rfl⟩
    refine wp_consequence (fun _ m4 h => ?_) (fun _ _ h => h.elim)
      (sub_unsigned_correct _ _ dg dl gs ls m1.next [] m3 hwf3 hs1' hs2 _ hret3 hlen hle hgl (by simp [Ptr.block])
        (by simp [Ptr.block]; cxx_omega) (fun _ e => by have := hdgl _ e; cxx_omega)
        (fun _ e => by have := hdll _ e; cxx_omega))
    obtain ⟨zs, hvz, hzl, hzv, hk4', hfresh4⟩ := h
    have hwf4 := hk4'.wf
    have hn4 := hk4'.next_le
    have hf4 := hk4'.val
    have hk4 : KeepsExcept (· = rb) m m4 := by cxx_kept
    have hf4' : ∀ b, b < m.next → m4.val b = m.val b := fun b hb => by
      rw [hf4 b (by cxx_omega) (by cxx_omega), hf3' b (by cxx_omega), hf2' b (by cxx_omega), hf1' b hb]
    have hret4 : m4.read (.loc rb rp) = some (.struct [v0, v1]) := by rw [Mem.read_of_val_eq (hf4' _ hrb), hret]
    refine wp_consequence (fun _ m5 h => ?_) (fun _ _ h => h.elim)
      (ctor_vector_sign_paths rb rp m1.next [] zs _ m4 hwf4 v0 v1 hret4 hvz (by cxx_omega)
        (fun d hd e => by have := hfresh4 d hd rb e; cxx_omega))
    obtain ⟨zs', hvz5, hsz5, hzv', hnz', hraw5, hk5', hvd5, -, hp5⟩ := h
    have hwf5 := hk5'.wf
    have hn5 := hk5'.next_le
    have hk5 : KeepsExcept (· = rb) m m5 := by cxx_kept
    have hkeep5 : KeepsExcept (fun b => b = m1.next ∨ b = rb) m3 m5 := by cxx_kept
    apply wp_vector_dtor hwf5 (vectorAt_empty_of_read hraw5)
    intro m6 hk6 hn6 _
    have hf6 := hk6.val_of_next_eq hwf5 hn6
    have hwf6 := hk6.wf
    have hu6 := hk6.untouched
    -- The moved-from vector has no storage, so its destructor changes nothing.
    have hm6 : ∀ b, m6.val b = m5.val b := fun b => hf6 b (fun d hd => by
      unfold vectorData at hd; rw [Mem.read_field m5 _ _ 0 hraw5] at hd
      simp at hd; subst hd; simp [Ptr.block])
    -- The four blocks freed on return hold structs: the vector, the two spans and the pair.
    have hv0 : m6.val m1.next = some (.struct [.ptr .null, .bv 64 0, .bv 64 0]) := by
      rw [hm6]; exact val_of_read_nil hraw5
    obtain ⟨fs1, hfs1⟩ : ∃ fs, m6.val (m1.next + 1) = some (.struct fs) := ⟨_, by
      rw [hm6, hkeep5.val _ (by cxx_omega) (by cxx_omega), hf3' _ (by cxx_omega)]
      exact val_of_read_nil hs1.1⟩
    obtain ⟨fs2, hfs2⟩ : ∃ fs, m6.val m2.next = some (.struct fs) := ⟨_, by
      rw [hm6, hkeep5.val _ (by cxx_omega) (by cxx_omega)]
      exact val_of_read_nil hs2.1⟩
    have hvp : m6.val m.next = some (.struct [.ptr (.loc gb gp), .ptr (.loc lb lp)]) := by
      rw [hm6, hkeep5.val _ (by cxx_omega) (by cxx_omega), hf3' _ (by cxx_omega), hf2' _ hpm, hpv]
    have hM : ∀ b, b < m.next → ((((m6.deallocate m1.next).deallocate m2.next).deallocate (m1.next + 1)).deallocate
        m.next).val b = m5.val b := fun b hb => by
      simp [Mem.val_deallocate, show b ≠ m.next by cxx_omega, show b ≠ m1.next by cxx_omega, show b ≠ m2.next by cxx_omega,
        show b ≠ m1.next + 1 by cxx_omega, hm6]
    refine ⟨by rw [hv0]; rfl, by simp [Mem.val_deallocate, show m2.next ≠ m1.next by cxx_omega, hfs2],
      by simp [Mem.val_deallocate, show m1.next + 1 ≠ m2.next by cxx_omega, hfs1],
      by simp [Mem.val_deallocate, show m.next ≠ m2.next by cxx_omega, show m.next ≠ m1.next by cxx_omega,
        show m.next ≠ m1.next + 1 by cxx_omega, hvp], zs', _, ⟨?_, by
          rw [Mem.read_deallocate_other (by cxx_omega), Mem.read_deallocate_other (by cxx_omega),
            Mem.read_deallocate_other (by cxx_omega), Mem.read_deallocate_other (by cxx_omega),
            Mem.read_of_val_eq (hm6 rb), hsz5]⟩, ⟨hnz', ?_, ?_⟩, ?_,
      (hkeepx _ (fun b hb hne => by rw [hM b hb, hk5.val b hb hne])).1,
      (hkeepy _ (fun b hb hne => by rw [hM b hb, hk5.val b hb hne])).1, by cxx_kept, fun d hd b' hb' => by
        -- The result's storage is the one `sub_unsigned` allocated.
        obtain ⟨d0, hd0⟩ := vectorAt_data hvz
        have hdm : vectorData m5 (.loc rb (rp ++ [0])) d := vectorData_frame hd (fun b hb => by
          simp [Ptr.block] at hb; subst hb
          simp [Mem.val_deallocate, show rb ≠ m.next by cxx_omega, show rb ≠ m1.next by cxx_omega,
            show rb ≠ m2.next by cxx_omega, show rb ≠ m1.next + 1 by cxx_omega, hm6])
        rw [vectorData_unique hdm (hvd5 d0 hd0)] at hb'
        have := hfresh4 d0 hd0 b' hb'; cxx_omega, fun q hq => by
        rw [Mem.read_deallocate_other (by cxx_omega), Mem.read_deallocate_other (by cxx_omega),
          Mem.read_deallocate_other (by cxx_omega), Mem.read_deallocate_other (by cxx_omega),
          Mem.read_of_val_eq (hm6 rb), hp5 q hq, Mem.read_of_val_eq (hf4' rb hrb)]⟩
    · have h6 : vectorAt 64 m6 (.loc rb (rp ++ [0])) (zs'.map Storable.toVal) :=
        vectorAt_frame hvz5 hwf5 (fun b _ => hm6 b)
      refine vectorAt_deallocate_struct (vectorAt_deallocate_struct (vectorAt_deallocate_struct
        (vectorAt_deallocate_struct h6 hv0 (by simp [Ptr.block]; cxx_omega)) (fs := fs2) ?_
        (by simp [Ptr.block]; cxx_omega)) (fs := fs1) ?_ (by simp [Ptr.block]; cxx_omega))
        (fs := [.ptr (.loc gb gp), .ptr (.loc lb lp)]) ?_ (by simp [Ptr.block]; cxx_omega)
      · simp [Mem.val_deallocate, show m2.next ≠ m1.next by cxx_omega, hfs2]
      · simp [Mem.val_deallocate, show m1.next + 1 ≠ m2.next by cxx_omega, hfs1]
      · simp [Mem.val_deallocate, show m.next ≠ m2.next by cxx_omega, show m.next ≠ m1.next by cxx_omega,
          show m.next ≠ m1.next + 1 by cxx_omega, hvp]
    · intro h; simp [h]
    · split <;> (try split) <;> by_cases hs0 : sx = 0#8 <;> simp [hs0]))

/-- **`BigInt::operator+`**: for `BigInt` objects `x` (`this`) and `y` (`other`) whose
limb vectors are normalized (the class invariant every constructor establishes) and whose sign is
`Plus` or `Minus`, `x + y`, constructed in the return slot `ret`, is in canonical form and stands
for the integer sum; `x` and `y` are unchanged, the memory is kept but for `ret`'s block (`KeepsExcept`), and the rest
of that block (the paths disjoint from `rp`) reads the same. -/
theorem operator_plus_correct (tb : Nat) (tp : List Nat) (ob : Nat) (op : List Nat) (rb : Nat) (rp : List Nat)
    (xs ys : List (BitVec W)) (sx sy : BitVec 8) (m : Mem) (hwf : m.wf)
    (hx : bigIntAt m tb tp xs sx) (hy : bigIntAt m ob op ys sy) (hnx : Normalized xs) (hny : Normalized ys)
    (hsx01 : sx = 0 ∨ sx = 1) (hsy01 : sy = 0 ∨ sy = 1) (hxl : xs.length < 2 ^ 59) (hyl : ys.length < 2 ^ 59)
    (v0 v1 : Val) (hret : m.read (.loc rb rp) = some (.struct [v0, v1])) (hrt : rb ≠ tb) (hro : rb ≠ ob)
    (hxy : tb ≠ ob ∨ tp = op) (hrsx : ∀ d, vectorData m (.loc tb (tp ++ [0])) d → d.block ≠ some rb)
    (hrsy : ∀ d, vectorData m (.loc ob (op ++ [0])) d → d.block ≠ some rb) :
    wpOk (Cpp.yabil.bigint.BigInt.«operator+» (.loc tb tp) (.loc ob op) (.loc rb rp)) (fun _ m' =>
      ∃ zs : List (BitVec W), ∃ sz : BitVec 8, bigIntAt m' rb rp zs sz ∧ WellFormed zs sz ∧
        toInt zs sz = toInt xs sx + toInt ys sy ∧ bigIntAt m' tb tp xs sx ∧ bigIntAt m' ob op ys sy ∧
        KeepsExcept (· = rb) m m' ∧
        (∀ d, vectorData m' (.loc rb (rp ++ [0])) d → ∀ b', d.block = some b' → m.next ≤ b') ∧
        (∀ q, PathDisjoint rp q → m'.read (.loc rb q) = m.read (.loc rb q))) m := by
  obtain ⟨hvx, hsx⟩ := hx
  obtain ⟨hvy, hsy⟩ := hy
  cxx_vcgen [Cpp.yabil.bigint.BigInt.«operator+»]
  bigint_op_frames
  refine ⟨fun hss => ?_, fun hss => ?_⟩
  · -- Same signs: add the magnitudes, keep the sign.
    have hs : sx = sy := by simpa using hss
    bigint_op_add_branch
    rw [← hs]
    exact toInt_add_branch xs ys zs' sx hsx01 (eq_nil_iff_val_eq_zero zs' hnz') (by rw [hzv', hzv])
  · -- Different signs: subtract the smaller magnitude from the larger one, whose sign the result has.
    have hsxy : sx ≠ sy := by simpa using hss
    bigint_op_sub_branch
    have hsum : value zs' + value ls = value gs := by rw [hzv', hzv]; cxx_omega
    have hne : Ptr.loc ob op ≠ Ptr.loc tb tp := fun e => by
      injection e with e1 e2; subst e1 e2; rw [hsx] at hsy; simp at hsy; exact hsxy hsy
    refine toInt_sub_branch xs ys zs' sx sy _ hsx01 hsy01 hsxy (eq_nil_iff_val_eq_zero zs' hnz') ?_
    by_cases hl : absLowerB ys xs = true
    · simp only [hl, ite_true, Prod.mk.injEq] at hgs
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hgs
      exact Or.inl ⟨by simp, hsum⟩
    · simp only [hl, Bool.false_eq_true, ite_false, Prod.mk.injEq] at hgs
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hgs
      exact Or.inr ⟨by simpa using hne, hsum⟩

/-- **`BigInt::operator-`**, with the hypotheses of `operator_plus_correct`: `x - y`
is in canonical form and stands for the integer difference. -/
theorem operator_minus_correct (tb : Nat) (tp : List Nat) (ob : Nat) (op : List Nat) (rb : Nat) (rp : List Nat)
    (xs ys : List (BitVec W)) (sx sy : BitVec 8) (m : Mem) (hwf : m.wf)
    (hx : bigIntAt m tb tp xs sx) (hy : bigIntAt m ob op ys sy) (hnx : Normalized xs) (hny : Normalized ys)
    (hsx01 : sx = 0 ∨ sx = 1) (hsy01 : sy = 0 ∨ sy = 1) (hxl : xs.length < 2 ^ 59) (hyl : ys.length < 2 ^ 59)
    (v0 v1 : Val) (hret : m.read (.loc rb rp) = some (.struct [v0, v1])) (hrt : rb ≠ tb) (hro : rb ≠ ob)
    (hxy : tb ≠ ob ∨ tp = op) (hrsx : ∀ d, vectorData m (.loc tb (tp ++ [0])) d → d.block ≠ some rb)
    (hrsy : ∀ d, vectorData m (.loc ob (op ++ [0])) d → d.block ≠ some rb) :
    wpOk (Cpp.yabil.bigint.BigInt.«operator-(const BigInt &) const» (.loc tb tp) (.loc ob op) (.loc rb rp))
      (fun _ m' => ∃ zs : List (BitVec W), ∃ sz : BitVec 8, bigIntAt m' rb rp zs sz ∧ WellFormed zs sz ∧
        toInt zs sz = toInt xs sx - toInt ys sy ∧ bigIntAt m' tb tp xs sx ∧ bigIntAt m' ob op ys sy ∧
        KeepsExcept (· = rb) m m' ∧
        (∀ d, vectorData m' (.loc rb (rp ++ [0])) d → ∀ b', d.block = some b' → m.next ≤ b') ∧
        (∀ q, PathDisjoint rp q → m'.read (.loc rb q) = m.read (.loc rb q))) m := by
  obtain ⟨hvx, hsx⟩ := hx
  obtain ⟨hvy, hsy⟩ := hy
  cxx_vcgen [Cpp.yabil.bigint.BigInt.«operator-(const BigInt &) const»]
  bigint_op_frames
  refine ⟨fun hss => ?_, fun hss => ?_⟩
  · -- Different signs: add the magnitudes, keep `this`'s sign.
    have hsxy : sx ≠ sy := by simpa using hss
    bigint_op_add_branch
    rw [toInt_add_branch xs ys zs' sx hsx01 (eq_nil_iff_val_eq_zero zs' hnz') (by rw [hzv', hzv])]
    rcases hsx01 with rfl | rfl <;> rcases hsy01 with rfl | rfl <;> simp at hsxy <;> simp [toInt] <;> cxx_omega
  · -- Same signs: subtract the smaller magnitude from the larger one; the result has `this`'s
    -- sign when `this` is the larger, else the opposite one.
    have hs : sx = sy := by simpa using hss
    bigint_op_sub_branch
    have hsum : value zs' + value ls = value gs := by rw [hzv', hzv]; cxx_omega
    rw [Int.sub_eq_add_neg, ← hs, ← toInt_flip ys sx hsx01]
    refine toInt_sub_branch xs ys zs' sx _ _ hsx01 (by rcases hsx01 with rfl | rfl <;> simp)
      (by rcases hsx01 with rfl | rfl <;> simp) (eq_nil_iff_val_eq_zero zs' hnz') ?_
    by_cases hl : absLowerB ys xs = true
    · simp only [hl, ite_true, Prod.mk.injEq] at hgs
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hgs
      exact Or.inl ⟨by simp, hsum⟩
    · simp only [hl, Bool.false_eq_true, ite_false, Prod.mk.injEq] at hgs
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hgs
      by_cases he : Ptr.loc ob op = Ptr.loc tb tp
      · -- `x - x`: the same object, so the same limbs.
        injection he with e1 e2
        subst e1 e2
        have := vectorAt_unique_of hvx hvy
        subst this
        exact Or.inl ⟨by simp, hsum⟩
      · exact Or.inr ⟨by simpa using he, hsum⟩

end OperatorPlusProofs

