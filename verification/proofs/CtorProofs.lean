/-
Proofs about the life of a `BigInt` object, for 64- and 32-bit limbs: the integer constructors
(libs/bigint/include/<lib>/bigint/impl/BigIntImpl.h), the default, copy and move constructors, the move assignment,
and the destructor (`~BigInt()`, with the free of the object's block). `BigInt(UnsignedInteger, Sign)` initialises an empty vector and the sign, returns at once for 0, and
otherwise pushes the limbs (one limb, or with 32-bit limbs and a 64-bit integer, `reserve(2)` and two limbs) and
normalizes. `BigInt(SignedInteger)` calls it with the magnitude (a lambda) and the sign.
-/
import Gen.Bigint
import CxxTactic
import OperatorPlusProofs

open Cxx CxxStd

namespace CtorProofs

open BigIntBasics Limbs OperatorPlusProofs

/-- What a constructor (or a function returning a `BigInt`) leaves in `this` (`tb`, `tp`) for the integer `n`: a
canonical `BigInt` of value `n`, only the block of `this` changed below `m.next`, the limbs in storage allocated after
`m`, and the rest of the block of `this` (the paths disjoint from `tp`, e.g. the other members of a struct or the
other elements of an array holding `this`) reading the same. -/
abbrev CtorPost (m : Mem) (tb : Nat) (tp : List Nat) (n : Int) (m' : Mem) : Prop :=
  ∃ xs : List (BitVec W), ∃ sx : BitVec 8, bigIntAt m' tb tp xs sx ∧ WellFormed xs sx ∧ toInt xs sx = n ∧
    m'.wf ∧ m.next ≤ m'.next ∧ (∀ b', b' < m.next → b' ≠ tb → m'.val b' = m.val b') ∧
    (∀ d, vectorData m' (.loc tb (tp ++ [0])) d → ∀ b', d.block = some b' → m.next ≤ b') ∧
    (∀ q, PathDisjoint tp q → m'.read (.loc tb q) = m.read (.loc tb q))

/-- The integer that `sign` applied to the magnitude `n` stands for. -/
abbrev signed (s : BitVec 8) (n : Nat) : Int := if s = 1 then -(n : Int) else n

/-- The first field of `this`, the vector, before the member initialisers of an integer constructor. -/
theorem ctor_field0 {tb : Nat} {tp : List Nat} {m : Mem} {v0 v1 : Val}
    (hthis : m.read (.loc tb tp) = some (.struct [v0, v1])) : m.read (.loc tb (tp ++ [0])) = some v0 := by
  rw [← Ptr.field_loc, Mem.read_field m _ _ 0 hthis]; rfl

/-- After the member initialisers of an integer constructor (`vector()`, by `wp_vector_ctor`, then the sign): `this`
holds an empty vector without storage and the sign; nothing else changed, and in the block of `this` only `this`. -/
theorem ctor_init {tb : Nat} {tp : List Nat} {m m1 : Mem} {v0 v1 : Val} (hwf : m.wf)
    (hthis : m.read (.loc tb tp) = some (.struct [v0, v1])) (hv : vectorAt 64 m1 (.loc tb (tp ++ [0])) [])
    (hd : vectorData m1 (.loc tb (tp ++ [0])) .null) (hc : ChangesOnly (.loc tb (tp ++ [0])) m m1) (s : BitVec 8) :
    ∃ m2, m1.write (.loc tb (tp ++ [1])) (Storable.toVal s) = some m2 ∧
      m2.wf ∧ m2.next = m.next ∧ tb < m.next ∧
      m2.read (.loc tb (tp ++ [0])) = some (.struct [.ptr .null, .bv 64 0, .bv 64 0]) ∧
      m2.read (.loc tb (tp ++ [1])) = some (.bv 8 s) ∧ (∀ b, b ≠ tb → m2.val b = m.val b) ∧
      (∀ q, PathDisjoint tp q → m2.read (.loc tb q) = m.read (.loc tb q)) := by
  have hdis : PathDisjoint (tp ++ [0]) (tp ++ [1]) := PathDisjoint.append_singleton (by decide)
  have hp1 := hc.paths.loc
  have hf1 : m1.read (.loc tb (tp ++ [1])) = some v1 := by
    rw [hp1 _ hdis, ← Ptr.field_loc, Mem.read_field m _ _ 1 hthis]; rfl
  obtain ⟨m2, hw2⟩ := Mem.write_exists m1 tb (tp ++ [1]) (Storable.toVal s) _ hf1
  refine ⟨m2, hw2, Mem.wf_write (hc.wf hwf) hw2, by rw [Mem.write_next _ _ _ _ hw2, hc.next_eq],
    Mem.blk_lt_of_read hwf hthis, ?_, Mem.read_write_same _ _ _ _ _ hw2, fun b hb => ?_, fun q hq => ?_⟩
  · rw [Mem.read_write_other _ _ _ _ _ _ _ hw2 (Or.inr hdis.symm)]; exact read_of_vectorAt_nil hv hd
  · rw [Mem.val_write_other _ _ _ _ _ _ hw2 (Ne.symm hb), hc.val b (by simp [Ptr.block]; exact Ne.symm hb)]
  · rw [Mem.read_write_other _ _ _ _ _ _ _ hw2 (Or.inr (hq.append_left 1)), hp1 _ (hq.append_left 0)]

/-- `number == 0`: the constructor stores `Plus` and returns the empty `BigInt`. -/
theorem ctor_zero {tb : Nat} {tp : List Nat} {m m2 : Mem} {s : BitVec 8} (hwf2 : m2.wf) (hn2 : m2.next = m.next)
    (he : m2.read (.loc tb (tp ++ [0])) = some (.struct [.ptr .null, .bv 64 0, .bv 64 0]))
    (hs2 : m2.read (.loc tb (tp ++ [1])) = some (.bv 8 s)) (hf2 : ∀ b, b ≠ tb → m2.val b = m.val b)
    (hp2 : ∀ q, PathDisjoint tp q → m2.read (.loc tb q) = m.read (.loc tb q)) :
    ∃ m3, m2.write (.loc tb (tp ++ [1])) (Storable.toVal (0#8)) = some m3 ∧ CtorPost m tb tp 0 m3 := by
  have hdis : PathDisjoint (tp ++ [0]) (tp ++ [1]) := PathDisjoint.append_singleton (by decide)
  obtain ⟨m3, hw3⟩ := Mem.write_exists m2 tb (tp ++ [1]) (Storable.toVal (0#8)) _ hs2
  have he3 : m3.read (.loc tb (tp ++ [0])) = some (.struct [.ptr .null, .bv 64 0, .bv 64 0]) := by
    rw [Mem.read_write_other _ _ _ _ _ _ _ hw3 (Or.inr hdis.symm)]; exact he
  refine ⟨m3, hw3, [], 0, ⟨vectorAt_empty_of_read he3, Mem.read_write_same _ _ _ _ _ hw3⟩,
    ⟨by simp [Normalized], fun _ => rfl, Or.inl rfl⟩, by simp [toInt, value], Mem.wf_write hwf2 hw3,
    by rw [Mem.write_next _ _ _ _ hw3, hn2]; exact Nat.le_refl _,
    fun b _ hne => by rw [Mem.val_write_other _ _ _ _ _ _ hw3 (Ne.symm hne), hf2 b hne],
    fun d hd b' hb' => by rw [vectorData_of_empty he3 hd] at hb'; simp [Ptr.block] at hb',
    fun q hq => by rw [Mem.read_write_other _ _ _ _ _ _ _ hw3 (Or.inr (hq.append_left 1)), hp2 q hq]⟩

/-- While an integer constructor pushes limbs: `this` holds the limbs `L` and the sign `s`, only the block of
`this` changed below `m.next`, the limbs are in storage allocated by the constructor, and the rest of the block of
`this` reads the same. -/
abbrev Building (m : Mem) (tb : Nat) (tp : List Nat) (L : List (BitVec W)) (s : BitVec 8) (M : Mem) : Prop :=
  bigIntAt M tb tp L s ∧ M.wf ∧ m.next ≤ M.next ∧ tb < m.next ∧ (∀ b, b < m.next → b ≠ tb → M.val b = m.val b) ∧
    (∀ d, vectorData M (.loc tb (tp ++ [0])) d → ∀ b, d.block = some b → m.next ≤ b) ∧
    (∀ q, PathDisjoint tp q → M.read (.loc tb q) = m.read (.loc tb q))

/-- The state after the member initialisers is a `Building` state with no limbs. -/
theorem building_init {tb : Nat} {tp : List Nat} {m m2 : Mem} {s : BitVec 8} (hwf2 : m2.wf) (hn2 : m2.next = m.next)
    (htb : tb < m.next) (he : m2.read (.loc tb (tp ++ [0])) = some (.struct [.ptr .null, .bv 64 0, .bv 64 0]))
    (hs2 : m2.read (.loc tb (tp ++ [1])) = some (.bv 8 s)) (hf2 : ∀ b, b ≠ tb → m2.val b = m.val b)
    (hp2 : ∀ q, PathDisjoint tp q → m2.read (.loc tb q) = m.read (.loc tb q)) :
    Building m tb tp [] s m2 :=
  ⟨⟨vectorAt_empty_of_read he, hs2⟩, hwf2, by cxx_omega, htb, fun b _ hne => hf2 b hne,
    fun d hd b hb => by rw [vectorData_of_empty he hd] at hb; simp [Ptr.block] at hb, hp2⟩

/-- One pushed limb `a`: it goes through a temporary cell (`M.next`) into `push_back`, and the cell is freed. -/
theorem push_cell {tb : Nat} {tp : List Nat} {m M : Mem} {L : List (BitVec W)} {s : BitVec 8}
    {E : Exn → Mem → Prop} (hB : Building m tb tp L s M)
    (hgrow : CxxTarget.stdImpl.grow L.length L.length (L.length + 1) < 2 ^ 64)
    (a : BitVec W) (Q : Mem → Prop) (hQ : ∀ M', Building m tb tp (L ++ [a]) s M' → Q M') :
    wp (vector.push_back 64 CxxTarget.stdImpl Val.indeterminate (Ptr.loc tb (tp ++ [0])) (Storable.toVal a))
      (fun _ m' => (m'.val M.next).isSome = true ∧ Q (m'.deallocate M.next)) E
      (M.allocate (Storable.toVal a)) := by
  refine wp_of_wpOk ?_
  obtain ⟨⟨hv, hsM⟩, hwfM, hnM, htb, hfrM, hfreshM, hpM⟩ := hB
  have hdis : PathDisjoint (tp ++ [0]) (tp ++ [1]) := PathDisjoint.append_singleton (by decide)
  have hA : ∀ b, b < M.next → (M.allocate (Storable.toVal a)).val b = M.val b := fun b hb => by
    simp [Mem.val_allocate, show b ≠ M.next by cxx_omega]
  -- The old storage, seen from the memory with the cell.
  have hback : ∀ d0, vectorData (M.allocate (Storable.toVal a)) (.loc tb (tp ++ [0])) d0 →
      vectorData M (.loc tb (tp ++ [0])) d0 := fun d0 hd0 =>
    vectorData_frame hd0 (fun b hb => by simp [Ptr.block] at hb; subst hb; exact (hA _ (by cxx_omega)).symm)
  refine wp_vector_push_back _ _ (vectorAt_frame hv hwfM hA) (Mem.wf_allocate hwfM _) (by simpa using hgrow) _ _ _
    (fun m4 hv4 hkm4 hold4 hpath4 => ?_)
  have hwf4 := hkm4.wf
  have hn4 := hkm4.next_le
  have hf4 := hkm4.val₂
  simp only [Mem.allocate_next] at hn4 hf4 hold4
  have hold_lt : ∀ d0, vectorData (M.allocate (Storable.toVal a)) (.loc tb (tp ++ [0])) d0 →
      ∀ b, d0.block = some b → m.next ≤ b ∧ b < M.next := fun d0 hd0 b hb =>
    ⟨hfreshM d0 (hback d0 hd0) b hb, vectorData_blk_lt hv (hback d0 hd0) hwfM b hb⟩
  have hcell : m4.val M.next = (M.allocate (Storable.toVal a)).val M.next := hf4 _ (by cxx_omega)
    (by simp [Ptr.block]; cxx_omega) (fun d0 hd0 e => by have := hold_lt d0 hd0 _ e; cxx_omega)
  refine ⟨by rw [hcell]; simp [Mem.val_allocate], hQ _ ?_⟩
  have hf5 : ∀ b, b ≠ M.next → (m4.deallocate M.next).val b = m4.val b := fun b hb => by
    simp [Mem.val_deallocate, hb]
  obtain ⟨d, hd⟩ := vectorAt_data hv4
  -- The storage after the push: the old one or a fresh block, never the cell.
  have hdc : ∀ b, d.block = some b → b ≠ M.next ∧ m.next ≤ b := fun b hb => by
    by_cases hlt : b < M.next + 1
    · have := hold_lt d (hold4 d b hd hb hlt) b hb; cxx_omega
    · cxx_omega
  have hd5 : vectorData (m4.deallocate M.next) (.loc tb (tp ++ [0])) d :=
    vectorData_frame hd (fun b' hb' => by simp [Ptr.block] at hb'; subst hb'; exact hf5 _ (by cxx_omega))
  refine ⟨⟨vectorAt_congr (by simpa using hv4) hd (fun b hb => hf5 b (by simp [Ptr.block] at hb; cxx_omega))
      (fun b hb => hf5 b (hdc b hb).1), ?_⟩, Mem.wf_deallocate hwf4 (by cxx_omega), by simp; cxx_omega, htb,
    fun b hb hne => ?_, fun d' hd' b' hb' => ?_, fun q hq => ?_⟩
  · rw [Mem.read_of_val_eq (hf5 tb (by cxx_omega)), hpath4 tb (tp ++ [0]) rfl (tp ++ [1]) hdis,
      Mem.read_of_val_eq (hA tb (by cxx_omega))]
    exact hsM
  · rw [hf5 b (by cxx_omega), hf4 b (by cxx_omega) (by simp [Ptr.block]; cxx_omega)
      (fun d0 hd0 e => by have := hold_lt d0 hd0 _ e; cxx_omega), hA b (by cxx_omega), hfrM b hb hne]
  · rw [vectorData_unique hd' hd5] at hb'
    exact (hdc b' hb').2
  · rw [Mem.read_of_val_eq (hf5 tb (by cxx_omega)), hpath4 tb (tp ++ [0]) rfl q (hq.append_left 0),
      Mem.read_of_val_eq (hA tb (by cxx_omega)), hpM q hq]

/-- The closing `normalize()` of an integer constructor: the canonical `BigInt` of `s` applied to `value L`. -/
theorem normalize_building {tb : Nat} {tp : List Nat} {m M : Mem} {L : List (BitVec W)} {s : BitVec 8}
    (hs : s = 0 ∨ s = 1) (hB : Building m tb tp L s M) :
    wp (Cpp.yabil.bigint.BigInt.normalize (Ptr.loc tb tp)) (fun _ m' => CtorPost m tb tp (signed s (value L)) m')
      (fun _ _ => False) M := by
  obtain ⟨⟨hv, hsM⟩, hwfM, hnM, htb, hfrM, hfreshM, hpM⟩ := hB
  refine wp_consequence (fun _ m6 h => ?_) (fun _ _ h => h) (normalize_paths tb tp L s M hwfM hv hsM)
  obtain ⟨ys, hv6, hs6, hval6, hnorm6, -, hk6, hvd6, hp6⟩ := h
  have hwf6 := hk6.wf
  have hn6 := hk6.next_le
  have hfr6 := objectBlocks_val hk6
  obtain ⟨d, hd⟩ := vectorAt_data hv
  refine ⟨ys, if ys = [] then 0 else s, ⟨hv6, hs6⟩, ⟨hnorm6, fun h => by simp [h], ?_⟩, ?_, hwf6, by cxx_omega,
    fun b hb hne => ?_, fun d' hd' b' hb' => ?_, fun q hq => by rw [hp6 q hq, hpM q hq]⟩
  · by_cases h : ys = []
    · simp [h]
    · simpa [h] using hs
  · by_cases h : ys = []
    · have : value L = 0 := by rw [← hval6, h]; simp [value]
      simp [h, toInt, this, signed, value]
    · simp only [h, ite_false]
      rw [toInt_ofSign _ _ hs, hval6]
      rcases hs with rfl | rfl <;> simp [signed]
  · rw [hfr6 b (by cxx_omega) hne (fun d0 hd0 e => by have := hfreshM d0 hd0 b e; cxx_omega), hfrM b hb hne]
  · rw [vectorData_unique hd' (hvd6 d hd)] at hb'
    exact hfreshM d hd b' hb'

/-- `number != 0` with one limb `a` (of magnitude `n`): push it, then `normalize()`. -/
theorem ctor_push_one {tb : Nat} {tp : List Nat} {m m2 : Mem} {s : BitVec 8} {E E' : Exn → Mem → Prop}
    (hs : s = 0 ∨ s = 1) (hwf2 : m2.wf)
    (hn2 : m2.next = m.next) (htb : tb < m.next)
    (he : m2.read (.loc tb (tp ++ [0])) = some (.struct [.ptr .null, .bv 64 0, .bv 64 0]))
    (hs2 : m2.read (.loc tb (tp ++ [1])) = some (.bv 8 s)) (hf2 : ∀ b, b ≠ tb → m2.val b = m.val b)
    (hp2 : ∀ q, PathDisjoint tp q → m2.read (.loc tb q) = m.read (.loc tb q))
    (a : BitVec W) (n : Nat) (ha : a.toNat = n) :
    wp (vector.push_back 64 CxxTarget.stdImpl Val.indeterminate (Ptr.loc tb (tp ++ [0])) (Storable.toVal a))
      (fun _ m' => (m'.val m2.next).isSome = true ∧
        wp (Cpp.yabil.bigint.BigInt.normalize (Ptr.loc tb tp)) (fun _ m' => CtorPost m tb tp (signed s n) m')
          E' (m'.deallocate m2.next))
      E (m2.allocate (Storable.toVal a)) :=
  push_cell (building_init hwf2 hn2 htb he hs2 hf2 hp2) (by decide) a _ (fun M' hB => by
    have := normalize_building hs hB
    rw [List.nil_append, value_singleton, ha] at this
    exact wp_of_wpOk this)

/-- **`BigInt(unsigned int number, Sign sign)`**, constructing in the live object `this` (a struct of two fields):
the canonical `BigInt` of `sign` applied to `number`. -/
theorem ctor_unsigned_correct (tb : Nat) (tp : List Nat) (number : BitVec 32) (s : BitVec 8) (hs : s = 0 ∨ s = 1)
    (m : Mem) (hwf : m.wf) (v0 v1 : Val) (hthis : m.read (.loc tb tp) = some (.struct [v0, v1])) :
    wpOk (Cpp.yabil.bigint.BigInt.«ctor<unsigned int>» (.loc tb tp) number s)
      (fun _ m' => CtorPost m tb tp (signed s number.toNat) m') m := by
  cxx_vcgen [Cpp.yabil.bigint.BigInt.«ctor<unsigned int>»]
  simp only [Ptr.field_loc]
  refine wp_vector_ctor (ctor_field0 hthis) _ _ (fun m1 hv1 hd1 hc1 => ?_)
  obtain ⟨m2, hw2, hwf2, hn2, htb, he, hs2, hf2, hp2⟩ := ctor_init hwf hthis hv1 hd1 hc1 s
  refine ⟨m2, hw2, fun hz => ?_, fun hz => ?_⟩
  · have hn0 : number = 0 := by simpa using hz
    have h0 : signed s number.toNat = 0 := by simp [hn0, signed]
    rw [h0]
    exact ctor_zero hwf2 hn2 he hs2 hf2 hp2
  · have hnz : number.toNat ≠ 0 := fun h => by
      simp only [beq_iff_eq] at hz; exact hz (BitVec.eq_of_toNat_eq (by simpa using h))
    -- The constructor's `try` around its body: the body returns normally.
    simp only [← wp_exceptT_run, wp_exceptT_pure, wp_pure]
    refine ⟨_, by simp [Mem.read_loc, Mem.val_allocate], _, Storable.ofVal_toVal _,
      ctor_push_one hs hwf2 hn2 htb he hs2 hf2 hp2 _ _ ?_⟩
    first | rfl | simp

/-- The magnitude the lambda of `BigInt(SignedInteger)` returns, and the sign the constructor passes, stand for
`number`. -/
theorem signed_int {w : Nat} (hw : 0 < w) (number : BitVec w) :
    signed (if number.slt 0#w = true then 1#8 else 0#8) (if number.slt 0#w = true then -number else number).toNat =
      number.toInt := by
  have h1 := BitVec.toInt_eq_toNat_cond number
  have h2 := BitVec.toNat_neg number
  have hlt := number.isLt
  have hslt : number.slt 0#w = decide (number.toInt < 0) := by simp [BitVec.slt]
  have hp : 2 ^ w = 2 * 2 ^ (w - 1) := by rw [← Nat.pow_succ']; congr 1; cxx_omega
  unfold signed
  rw [hslt]
  by_cases h : number.toInt < 0
  · simp only [h, decide_true, ite_true, show (1#8 = 1) = True from by decide, h2]
    split at h1
    · cxx_omega
    · rw [Nat.mod_eq_of_lt (by cxx_omega)]; cxx_omega
  · simp only [h, decide_false, Bool.false_eq_true, ite_false, show (0#8 = 1) = False from by decide]
    split at h1 <;> cxx_omega

/-- **`BigInt(int number)`**, constructing in the live object `this`: the canonical `BigInt` of `number`. The
argument lives in a cell (`m.next`) that the lambda (a struct holding a pointer to it, `m.next + 1`) reads. -/
theorem ctor_int_correct (tb : Nat) (tp : List Nat) (number : BitVec 32)
    (m : Mem) (hwf : m.wf) (v0 v1 : Val) (hthis : m.read (.loc tb tp) = some (.struct [v0, v1])) :
    wpOk (Cpp.yabil.bigint.BigInt.«ctor<int>» (.loc tb tp) number)
      (fun _ m' => CtorPost m tb tp number.toInt m') m := by
  cxx_vcgen [Cpp.yabil.bigint.BigInt.«ctor<int>», Cpp.yabil.bigint.BigInt.«ctor<int>».lambda_1.«operator()»]
  simp only [Ptr.field_loc, Mem.allocate_next, List.nil_append]
  have htb : tb < m.next := Mem.blk_lt_of_read hwf hthis
  have hr0 : ((m.allocate (Storable.toVal number)).allocate
      CppClass.yabil.bigint.BigInt.«ctor<int>».lambda_1.indeterminate).read (.loc (m.next + 1) [0]) =
      some Val.indeterminate := by
    simp [Mem.read_loc, Mem.val_allocate, CppClass.yabil.bigint.BigInt.«ctor<int>».lambda_1.indeterminate]
  obtain ⟨m', hw⟩ := Mem.write_exists _ (m.next + 1) [0] (Storable.toVal (Ptr.loc m.next [])) _ hr0
  have hA : ∀ b, b < m.next → m'.val b = m.val b := fun b hb => by
    rw [Mem.val_write_other _ _ _ _ _ _ hw (by cxx_omega)]
    simp [Mem.val_allocate, show b ≠ m.next by cxx_omega, show b ≠ m.next + 1 by cxx_omega]
  have hrf : m'.read (.loc (m.next + 1) [0]) = some (Storable.toVal (Ptr.loc m.next [])) :=
    Mem.read_write_same _ _ _ _ _ hw
  have hrn : m'.read (.loc m.next []) = some (Storable.toVal number) := by
    rw [Mem.read_of_val_eq (Mem.val_write_other _ _ _ _ _ _ hw (by cxx_omega))]
    simp [Mem.read_loc, Mem.val_allocate]
  have hwf' : m'.wf := Mem.wf_write (Mem.wf_allocate (Mem.wf_allocate hwf _) _) hw
  have hn' : m'.next = m.next + 2 := by rw [Mem.write_next _ _ _ _ hw]; simp
  have hthis' : m'.read (.loc tb tp) = some (.struct [v0, v1]) := by rw [Mem.read_of_val_eq (hA tb htb)]; exact hthis
  have hsgn : (if number.slt 0#32 = true then 1#8 else 0#8) = 0 ∨ (if number.slt 0#32 = true then 1#8 else 0#8) = 1 := by
    split <;> simp
  have key : ∀ (E : Exn → Mem → Prop) (u : BitVec 32),
      signed (if number.slt 0#32 = true then 1#8 else 0#8) u.toNat = number.toInt →
      wp (Cpp.yabil.bigint.BigInt.«ctor<unsigned int>» (Ptr.loc tb tp) u (if number.slt 0#32 = true then 1#8 else 0#8))
        (fun _ m'' => (m''.val (m.next + 1)).isSome = true ∧ ((m''.deallocate (m.next + 1)).val m.next).isSome = true ∧
          CtorPost m tb tp number.toInt ((m''.deallocate (m.next + 1)).deallocate m.next))
        E m' := by
    intro E u hu
    refine wp_consequence (fun _ m'' h => ?_) (fun _ _ h => h.elim)
      (ctor_unsigned_correct tb tp u _ hsgn m' hwf' v0 v1 hthis')
    obtain ⟨xs, sx, hbi, hwfx, hval, hwf'', hn'', hfr'', hfresh'', hp''⟩ := h
    have hD : ∀ b, b < m.next → ((m''.deallocate (m.next + 1)).deallocate m.next).val b = m''.val b := fun b hb => by
      simp [Mem.val_deallocate, show b ≠ m.next by cxx_omega, show b ≠ m.next + 1 by cxx_omega]
    refine ⟨by rw [hfr'' _ (by cxx_omega) (by cxx_omega)]; exact Mem.val_isSome_of_read hrf,
      by simp only [Mem.val_deallocate, show m.next ≠ m.next + 1 by cxx_omega, ite_false]
         rw [hfr'' _ (by cxx_omega) (by cxx_omega)]; exact Mem.val_isSome_of_read hrn,
      xs, sx, bigIntAt_congr hbi (hD tb htb) (fun d hd b hb => ?_), hwfx, by rw [hval, hu],
      Mem.wf_deallocate (Mem.wf_deallocate hwf'' (by cxx_omega)) (by simp; cxx_omega), by simp; cxx_omega,
      fun b hb hne => by rw [hD b hb, hfr'' b (by cxx_omega) hne, hA b hb], fun d hd b' hb' => ?_,
      fun q hq => by rw [Mem.read_of_val_eq (hD tb htb), hp'' q hq, Mem.read_of_val_eq (hA tb htb)]⟩
    · have := hfresh'' d hd b hb
      simp [Mem.val_deallocate, show b ≠ m.next by cxx_omega, show b ≠ m.next + 1 by cxx_omega]
    · have hd'' : vectorData m'' (.loc tb (tp ++ [0])) d :=
        vectorData_frame hd (fun b hb => by simp [Ptr.block] at hb; subst hb; exact (hD _ htb).symm)
      have := hfresh'' d hd'' b' hb'; cxx_omega
  refine ⟨m', hw, _, hrf, _, Storable.ofVal_toVal _, _, hrn, _, Storable.ofVal_toVal _, fun hneg => ?_, fun hpos => ?_⟩
  · refine ⟨_, hrf, _, Storable.ofVal_toVal _, _, hrn, _, Storable.ofVal_toVal _, _, hrn, _, Storable.ofVal_toVal _,
      key _ _ ?_⟩
    have := signed_int (by decide) number; simp only [hneg, ite_true] at this ⊢; exact this
  · refine ⟨_, hrf, _, Storable.ofVal_toVal _, _, hrn, _, Storable.ofVal_toVal _, _, hrn, _, Storable.ofVal_toVal _,
      key _ _ ?_⟩
    have := signed_int (by decide) number; simp only [hpos, ite_false, Bool.false_eq_true] at this ⊢; exact this

/-- **`BigInt(T number, Sign sign)`** for a 64-bit unsigned `T` (`unsigned long` and `unsigned long long`, one of
which is `uint64_t`): the canonical `BigInt` of `sign` applied to `number`. With 64-bit limbs one limb is pushed;
with 32-bit limbs the vector reserves two and the loop pushes the low and the high half. -/
theorem ctor_uint64_correct {f : Ptr → BitVec 64 → BitVec 8 → CxxM Unit} (tb : Nat) (tp : List Nat) (number : BitVec 64)
    (s : BitVec 8) (hs : s = 0 ∨ s = 1) (m : Mem) (hwf : m.wf) (v0 v1 : Val)
    (hthis : m.read (.loc tb tp) = some (.struct [v0, v1]))
    (hf : CtorU64 f := by first | with_reducible exact .inl rfl | with_reducible exact .inr rfl) :
    wpOk (f (.loc tb tp) number s)
      (fun _ m' => CtorPost m tb tp (signed s number.toNat) m') m := by
  rcases hf with rfl | rfl
  all_goals
    cxx_vcgen [cxx_fn% yabil.bigint.BigInt.ctor "BigInt<unsigned long>(",
      cxx_fn% yabil.bigint.BigInt.ctor "BigInt<unsigned long long>("]
    simp only [Ptr.field_loc]
    refine wp_vector_ctor (ctor_field0 hthis) _ _ (fun m1 hv1 hd1 hc1 => ?_)
    obtain ⟨m2, hw2, hwf2, hn2, htb, he, hs2, hf2, hp2⟩ := ctor_init hwf hthis hv1 hd1 hc1 s
    refine ⟨m2, hw2, fun hz => ?_, fun hz => ?_⟩
    · have hn0 : number = 0 := by simpa using hz
      have h0 : signed s number.toNat = 0 := by simp [hn0, signed]
      rw [h0]
      exact ctor_zero hwf2 hn2 he hs2 hf2 hp2
    · have hnz : number.toNat ≠ 0 := fun h => by
        simp only [beq_iff_eq] at hz; exact hz (BitVec.eq_of_toNat_eq (by simpa using h))
      -- The constructor's `try` around its body: the body returns normally.
      simp only [← wp_exceptT_run, wp_exceptT_pure, wp_pure]
      first
      | -- 64-bit limbs: one limb.
        refine ⟨_, by simp [Mem.read_loc, Mem.val_allocate], _, Storable.ofVal_toVal _,
          ctor_push_one hs hwf2 hn2 htb he hs2 hf2 hp2 _ _ ?_⟩
        first | rfl | simp
      | -- 32-bit limbs: `reserve(2)`, then two limbs.
        have hdis : PathDisjoint (tp ++ [0]) (tp ++ [1]) := PathDisjoint.append_singleton (by decide)
        apply (wp_vector_checkReserve (vectorAt_empty_of_read he) _ _ _ (.inr (max_size_ok (by decide))) _ _).2
        refine wp_vector_reserve Val.indeterminate (vectorAt_empty_of_read he) hwf2 (2#64) _ _
          (fun M d c hr hcap hc hst hv hMwf hnext hfr hold hpath _ => ?_)
        have hnull : ∀ d0, vectorData m2 (.loc tb (tp ++ [0])) d0 → d0 = .null := fun d0 hd0 => vectorData_of_empty he hd0
        have hB : Building m tb tp [] s M := by
          refine ⟨⟨hv, by rw [hpath _ hdis]; exact hs2⟩, hMwf, by cxx_omega, htb, fun b hb hne => ?_, fun d' hd' b hb => ?_,
            fun q hq => by rw [hpath _ (hq.append_left 0), hp2 q hq]⟩
          · rw [hfr b (by cxx_omega) hne (fun d0 hd0 e => by rw [hnull d0 hd0] at e; simp [Ptr.block] at e), hf2 b hne]
          · have hdd : d' = d := vectorData_unique hd' (by unfold vectorData; rw [Mem.read_field _ _ _ 0 hr]; rfl)
            subst hdd
            rcases hst with ⟨hc0, _⟩ | ⟨b0, rfl, -⟩
            · simp at hcap; cxx_omega
            · simp [Ptr.block] at hb; subst hb
              refine Nat.le_of_not_lt (fun hlt => ?_)
              have := hnull _ (hold b0 rfl (by cxx_omega)); simp at this
        rw [wp_forever_step]
        simp only [show (0#64).ult 2#64 = true from rfl, Bool.true_eq_false, ite_false, wp_bind, Cxx.wp_site, wp_shiftAmount,
          wp_pure, wp_alloc, wp_load, wp_free_loc]
        refine ⟨by decide, by decide, _, by simp only [Mem.read_loc, Mem.val_allocate, ↓reduceIte]; rfl, _, Storable.ofVal_toVal _, ?_⟩
        refine push_cell hB (by decide) _ _ (fun M1 hB1 => ?_)
        rw [wp_forever_step]
        simp only [show (0#64 + 1#64).ult 2#64 = true from rfl, Bool.true_eq_false, ite_false, wp_bind, Cxx.wp_site, wp_shiftAmount,
          wp_pure, wp_alloc, wp_load, wp_free_loc]
        refine ⟨by decide, by decide, _, by simp only [Mem.read_loc, Mem.val_allocate, ↓reduceIte]; rfl, _, Storable.ofVal_toVal _, ?_⟩
        refine push_cell hB1 (by simp; decide) _ _ (fun M2 hB2 => ?_)
        rw [wp_forever_step]
        simp only [show (0#64 + 1#64 + 1#64).ult 2#64 = false from rfl, ite_true, wp_pure]
        have hval : value ([] ++ [BitVec.setWidth 32 (number >>> (0#64 * 32#64).toNat)] ++
            [BitVec.setWidth 32 (number >>> ((0#64 + 1#64) * 32#64).toNat)]) = number.toNat := by
          have hlt := number.isLt
          simp only [List.nil_append, List.singleton_append, value, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
            Nat.shiftRight_eq_div_pow]
          simp only [show (0#64 * 32#64).toNat = 0 from rfl, show ((0#64 + 1#64) * 32#64).toNat = 32 from rfl] at *
          simp only [Nat.reducePow] at hlt ⊢
          cxx_omega
        have := normalize_building hs hB2
        rw [hval] at this
        exact wp_of_wpOk this

/-- **`BigInt(T number)`** for a 64-bit signed `T` (`long` and `long long`, one of which is `int64_t`), constructing
in the live object `this`: the canonical `BigInt` of `number`. The argument lives in a cell (`m.next`) that the lambda
(a struct holding a pointer to it, `m.next + 1`) reads. -/
theorem ctor_int64_correct {f : Ptr → BitVec 64 → CxxM Unit} (tb : Nat) (tp : List Nat) (number : BitVec 64)
    (m : Mem) (hwf : m.wf) (v0 v1 : Val) (hthis : m.read (.loc tb tp) = some (.struct [v0, v1]))
    (hf : CtorI64 f := by first | with_reducible exact .inl rfl | with_reducible exact .inr rfl) :
    wpOk (f (.loc tb tp) number)
      (fun _ m' => CtorPost m tb tp number.toInt m') m := by
  rcases hf with rfl | rfl
  all_goals
    cxx_vcgen [cxx_fn% yabil.bigint.BigInt.ctor "BigInt<long>(", cxx_fn% yabil.bigint.BigInt.ctor "BigInt<long long>(",
      cxx_fn% yabil.bigint.BigInt.ctor.lambda_1.«operator()» "BigInt(long)::",
      cxx_fn% yabil.bigint.BigInt.ctor.lambda_1.«operator()» "BigInt(long long)::"]
    simp only [Ptr.field_loc, Mem.allocate_next, List.nil_append]
    have htb : tb < m.next := Mem.blk_lt_of_read hwf hthis
    -- The lambda's indeterminate struct, whose `CppClass` name depends on the standard library.
    have hr0 : ((m.allocate (Storable.toVal number)).allocate (.struct [Val.indeterminate])).read
        (.loc (m.next + 1) [0]) = some Val.indeterminate := by
      simp [Mem.read_loc, Mem.val_allocate]
    obtain ⟨m', hw⟩ := Mem.write_exists _ (m.next + 1) [0] (Storable.toVal (Ptr.loc m.next [])) _ hr0
    have hA : ∀ b, b < m.next → m'.val b = m.val b := fun b hb => by
      rw [Mem.val_write_other _ _ _ _ _ _ hw (by cxx_omega)]
      simp [Mem.val_allocate, show b ≠ m.next by cxx_omega, show b ≠ m.next + 1 by cxx_omega]
    have hrf : m'.read (.loc (m.next + 1) [0]) = some (Storable.toVal (Ptr.loc m.next [])) :=
      Mem.read_write_same _ _ _ _ _ hw
    have hrn : m'.read (.loc m.next []) = some (Storable.toVal number) := by
      rw [Mem.read_of_val_eq (Mem.val_write_other _ _ _ _ _ _ hw (by cxx_omega))]
      simp [Mem.read_loc, Mem.val_allocate]
    have hwf' : m'.wf := Mem.wf_write (Mem.wf_allocate (Mem.wf_allocate hwf _) _) hw
    have hn' : m'.next = m.next + 2 := by rw [Mem.write_next _ _ _ _ hw]; simp
    have hthis' : m'.read (.loc tb tp) = some (.struct [v0, v1]) := by rw [Mem.read_of_val_eq (hA tb htb)]; exact hthis
    have hsgn : (if number.slt 0#64 = true then 1#8 else 0#8) = 0 ∨ (if number.slt 0#64 = true then 1#8 else 0#8) = 1 := by
      split <;> simp
    -- The unsigned constructor it calls, `BigInt(std::make_unsigned_t<T>, Sign)`.
    have key : ∀ (g : Ptr → BitVec 64 → BitVec 8 → CxxM Unit), CtorU64 g → ∀ (E : Exn → Mem → Prop) (u : BitVec 64),
        signed (if number.slt 0#64 = true then 1#8 else 0#8) u.toNat = number.toInt →
        wp (g (Ptr.loc tb tp) u (if number.slt 0#64 = true then 1#8 else 0#8))
          (fun _ m'' => (m''.val (m.next + 1)).isSome = true ∧ ((m''.deallocate (m.next + 1)).val m.next).isSome = true ∧
            CtorPost m tb tp number.toInt ((m''.deallocate (m.next + 1)).deallocate m.next))
          E m' := by
      intro g hg E u hu
      refine wp_consequence (fun _ m'' h => ?_) (fun _ _ h => h.elim)
        (ctor_uint64_correct tb tp u _ hsgn m' hwf' v0 v1 hthis' hg)
      obtain ⟨xs, sx, hbi, hwfx, hval, hwf'', hn'', hfr'', hfresh'', hp''⟩ := h
      have hD : ∀ b, b < m.next → ((m''.deallocate (m.next + 1)).deallocate m.next).val b = m''.val b := fun b hb => by
        simp [Mem.val_deallocate, show b ≠ m.next by cxx_omega, show b ≠ m.next + 1 by cxx_omega]
      refine ⟨by rw [hfr'' _ (by cxx_omega) (by cxx_omega)]; exact Mem.val_isSome_of_read hrf,
        by simp only [Mem.val_deallocate, show m.next ≠ m.next + 1 by cxx_omega, ite_false]
           rw [hfr'' _ (by cxx_omega) (by cxx_omega)]; exact Mem.val_isSome_of_read hrn,
        xs, sx, bigIntAt_congr hbi (hD tb htb) (fun d hd b hb => ?_), hwfx, by rw [hval, hu],
        Mem.wf_deallocate (Mem.wf_deallocate hwf'' (by cxx_omega)) (by simp; cxx_omega), by simp; cxx_omega,
        fun b hb hne => by rw [hD b hb, hfr'' b (by cxx_omega) hne, hA b hb], fun d hd b' hb' => ?_,
        fun q hq => by rw [Mem.read_of_val_eq (hD tb htb), hp'' q hq, Mem.read_of_val_eq (hA tb htb)]⟩
      · have := hfresh'' d hd b hb
        simp [Mem.val_deallocate, show b ≠ m.next by cxx_omega, show b ≠ m.next + 1 by cxx_omega]
      · have hd'' : vectorData m'' (.loc tb (tp ++ [0])) d :=
          vectorData_frame hd (fun b hb => by simp [Ptr.block] at hb; subst hb; exact (hD _ htb).symm)
        have := hfresh'' d hd'' b' hb'; cxx_omega
    refine ⟨m', hw, _, hrf, _, Storable.ofVal_toVal _, _, hrn, _, Storable.ofVal_toVal _, fun hneg => ?_, fun hpos => ?_⟩
    · refine ⟨_, hrf, _, Storable.ofVal_toVal _, _, hrn, _, Storable.ofVal_toVal _, _, hrn, _, Storable.ofVal_toVal _,
        key _ (by first | with_reducible exact .inl rfl | with_reducible exact .inr rfl) _ _ ?_⟩
      have := signed_int (by decide) number; simp only [hneg, ite_true] at this ⊢; exact this
    · refine ⟨_, hrf, _, Storable.ofVal_toVal _, _, hrn, _, Storable.ofVal_toVal _, _, hrn, _, Storable.ofVal_toVal _,
        key _ (by first | with_reducible exact .inl rfl | with_reducible exact .inr rfl) _ _ ?_⟩
      have := signed_int (by decide) number; simp only [hpos, ite_false, Bool.false_eq_true] at this ⊢; exact this

/-- `ctor_copy_correct` with the frame of the paths of `this`'s block outside `this` (another member of the object
holding `this` keeps its value). -/
theorem ctor_copy_paths (tb : Nat) (tp : List Nat) (ob : Nat) (op : List Nat) (xs : List (BitVec W)) (sx : BitVec 8)
    (m : Mem) (hwf : m.wf) (hx : bigIntAt m ob op xs sx) (v0 v1 : Val)
    (hthis : m.read (.loc tb tp) = some (.struct [v0, v1])) (hto : tb ≠ ob)
    (hsep : ∀ d, vectorData m (.loc ob (op ++ [0])) d → d.block ≠ some tb) :
    wpOk (Cpp.yabil.bigint.BigInt.«ctor(const BigInt &)» (.loc tb tp) (.loc ob op)) (fun _ m' =>
      bigIntAt m' tb tp xs sx ∧ m'.wf ∧ m.next ≤ m'.next ∧ (∀ b, b < m.next → b ≠ tb → m'.val b = m.val b) ∧
        (∀ d, vectorData m' (.loc tb (tp ++ [0])) d → ∀ b, d.block = some b → m.next ≤ b) ∧
        (∀ q, PathDisjoint tp q → m'.read (.loc tb q) = m.read (.loc tb q))) m := by
  unfold Cpp.yabil.bigint.BigInt.«ctor(const BigInt &)»
  simp only [wp_bind, Ptr.field_loc, wp_load, wp_store, wp_pure]
  have hdis : PathDisjoint (tp ++ [0]) (tp ++ [1]) := PathDisjoint.append_singleton (by decide)
  have hf0 : m.read (.loc tb (tp ++ [0])) = some v0 := by rw [← Ptr.field_loc, Mem.read_field m _ _ 0 hthis]; rfl
  have hf1 : m.read (.loc tb (tp ++ [1])) = some v1 := by rw [← Ptr.field_loc, Mem.read_field m _ _ 1 hthis]; rfl
  refine wp_vector_ctor_copy 64 _ tb (tp ++ [0]) _ _ m hwf hx.1 v0 hf0 _ _
    (fun m' hv hkm' hfresh _ hpath => ?_)
  have hwf' := hkm'.wf
  have hn := hkm'.next_le
  have hf := hkm'.val
  replace hpath := hpath.loc
  have hob : ob < m.next := Mem.blk_lt_of_read hwf hx.2
  have hs' : m'.read (.loc ob (op ++ [1])) = some (.bv 8 sx) := by
    rw [Mem.read_of_val_eq (hf ob hob (Ne.symm hto))]; exact hx.2
  have h1' : m'.read (.loc tb (tp ++ [1])) = some v1 := by rw [hpath _ hdis]; exact hf1
  obtain ⟨m'', hw⟩ := Mem.write_exists m' tb (tp ++ [1]) (Storable.toVal sx) _ h1'
  refine ⟨_, hs', sx, Storable.ofVal_toVal _, m'', hw, ⟨vectorAt_write_disjoint hv hw hdis, Mem.read_write_same _ _ _ _ _ hw⟩,
    Mem.wf_write hwf' hw, by rw [Mem.write_next _ _ _ _ hw]; exact hn, fun b hb hne => ?_, fun d hd b hb => ?_,
    fun q hq => ?_⟩
  · rw [Mem.val_write_other _ _ _ _ _ _ hw (Ne.symm hne), hf b hb hne]
  · obtain ⟨d', hd'⟩ := vectorAt_data hv
    rw [vectorData_unique hd (vectorData_write_disjoint hd' hw hdis)] at hb
    exact hfresh d' hd' b hb
  · rw [Mem.read_write_other _ _ _ _ _ _ _ hw (Or.inr (PathDisjoint.append_left hq 1)),
      hpath _ (PathDisjoint.append_left hq 0)]

/-- **`BigInt(const BigInt &other)`** (the implicit copy constructor), constructing in the live object `this` (another
block than `other`, outside `other`'s storage): `this` holds `other`'s limbs and sign in fresh storage; only the block
of `this` changes below `m.next`. -/
theorem ctor_copy_correct (tb : Nat) (tp : List Nat) (ob : Nat) (op : List Nat) (xs : List (BitVec W)) (sx : BitVec 8)
    (m : Mem) (hwf : m.wf) (hx : bigIntAt m ob op xs sx) (v0 v1 : Val)
    (hthis : m.read (.loc tb tp) = some (.struct [v0, v1])) (hto : tb ≠ ob)
    (hsep : ∀ d, vectorData m (.loc ob (op ++ [0])) d → d.block ≠ some tb) :
    wpOk (Cpp.yabil.bigint.BigInt.«ctor(const BigInt &)» (.loc tb tp) (.loc ob op)) (fun _ m' =>
      bigIntAt m' tb tp xs sx ∧ m'.wf ∧ m.next ≤ m'.next ∧ (∀ b, b < m.next → b ≠ tb → m'.val b = m.val b) ∧
        (∀ d, vectorData m' (.loc tb (tp ++ [0])) d → ∀ b, d.block = some b → m.next ≤ b)) m :=
  wp_consequence (fun _ _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩) (fun _ _ h => h)
    (ctor_copy_paths tb tp ob op xs sx m hwf hx v0 v1 hthis hto hsep)

/-- `ctor_move_correct` with the frames of the paths outside `this` in its block and outside `other` in `other`'s
block (another member of the objects holding them keeps its value). -/
theorem ctor_move_paths (tb : Nat) (tp : List Nat) (ob : Nat) (op : List Nat) (xs : List (BitVec W)) (sx : BitVec 8)
    (m : Mem) (hwf : m.wf) (hx : bigIntAt m ob op xs sx) (v0 v1 : Val)
    (hthis : m.read (.loc tb tp) = some (.struct [v0, v1])) (hto : tb ≠ ob)
    (hsep : ∀ d, vectorData m (.loc ob (op ++ [0])) d → d.block ≠ some tb) :
    wpOk (Cpp.yabil.bigint.BigInt.«ctor(BigInt &&)» (.loc tb tp) (.loc ob op)) (fun _ m' =>
      bigIntAt m' tb tp xs sx ∧ m'.read (.loc ob (op ++ [0])) = some (.struct [.ptr .null, .bv 64 0, .bv 64 0]) ∧
        (bigIntAt m' ob op [] 0 ∧ WellFormed [] 0) ∧
        (∀ d, vectorData m (.loc ob (op ++ [0])) d → vectorData m' (.loc tb (tp ++ [0])) d) ∧
        (∀ b, b ≠ tb → b ≠ ob → m'.val b = m.val b) ∧ m'.wf ∧ m'.next = m.next ∧
        (∀ q, PathDisjoint tp q → m'.read (.loc tb q) = m.read (.loc tb q)) ∧
        (∀ q, PathDisjoint op q → m'.read (.loc ob q) = m.read (.loc ob q))) m := by
  unfold Cpp.yabil.bigint.BigInt.«ctor(BigInt &&)»
  rw [wpOk, wp_noexceptGuard]
  simp only [wp_bind, Ptr.field_loc, wp_load, wp_store, wp_pure]
  have hdis : PathDisjoint (tp ++ [0]) (tp ++ [1]) := PathDisjoint.append_singleton (by decide)
  have hdisO : PathDisjoint (op ++ [0]) (op ++ [1]) := PathDisjoint.append_singleton (by decide)
  have hf0 : m.read (.loc tb (tp ++ [0])) = some v0 := by rw [← Ptr.field_loc, Mem.read_field m _ _ 0 hthis]; rfl
  have hf1 : m.read (.loc tb (tp ++ [1])) = some v1 := by rw [← Ptr.field_loc, Mem.read_field m _ _ 1 hthis]; rfl
  obtain ⟨d0, hd0⟩ := vectorAt_data hx.1
  have hd0o : d0.block ≠ some ob := vectorData_block_ne_self hx.1 hd0
  refine wp_vector_ctor_move tb (tp ++ [0]) ob (op ++ [0]) _ m hwf hx.1 v0 hf0 hto hsep _ _
    (fun m' hv hempty hvd hk hn hpathT hpathO => ?_)
  have hfr := fun b h1 h2 => hk.val_of_next_eq hwf hn b ⟨h1, h2⟩
  have hwf' := hk.wf
  replace hpathT := hpathT.loc
  replace hpathO := hpathO.loc
  have hs' : m'.read (.loc ob (op ++ [1])) = some (.bv 8 sx) := by rw [hpathO _ hdisO]; exact hx.2
  have h1' : m'.read (.loc tb (tp ++ [1])) = some v1 := by rw [hpathT _ hdis]; exact hf1
  obtain ⟨m'', hw⟩ := Mem.write_exists m' tb (tp ++ [1]) (Storable.toVal sx) _ h1'
  have hs'' : m''.read (.loc ob (op ++ [1])) = some (.bv 8 sx) := by
    rw [Mem.read_write_other _ _ _ _ _ _ _ hw (Or.inl hto)]; exact hs'
  obtain ⟨m3, hw3⟩ := Mem.write_exists m'' ob (op ++ [1]) (Storable.toVal (0#8)) _ hs''
  have htb3 : m3.val tb = m''.val tb := Mem.val_write_other _ _ _ _ _ _ hw3 (Ne.symm hto)
  have hvd'' : vectorData m'' (.loc tb (tp ++ [0])) d0 := vectorData_write_disjoint (hvd d0 hd0) hw hdis
  have hx'' : bigIntAt m'' tb tp xs sx := ⟨vectorAt_write_disjoint hv hw hdis, Mem.read_write_same _ _ _ _ _ hw⟩
  have hempty3 : m3.read (.loc ob (op ++ [0])) = some (.struct [.ptr .null, .bv 64 0, .bv 64 0]) := by
    rw [Mem.read_write_other _ _ _ _ _ _ _ hw3 (Or.inr hdisO.symm), Mem.read_write_other _ _ _ _ _ _ _ hw (Or.inl hto)]
    exact hempty
  refine ⟨_, hs', sx, Storable.ofVal_toVal _, m'', hw, m3, hw3,
    bigIntAt_congr hx'' htb3 (fun d hd b hb => Mem.val_write_other _ _ _ _ _ _ hw3 (fun e => by
      subst e; rw [vectorData_unique hd hvd''] at hb; exact hd0o hb)),
    hempty3, ⟨⟨by simpa using vectorAt_empty_of_read hempty3, Mem.read_write_same _ _ _ _ _ hw3⟩,
      by simp [Normalized], fun _ => rfl, Or.inl rfl⟩,
    fun d hd => vectorData_frame (vectorData_write_disjoint (hvd d hd) hw hdis) (fun b hb => by
      simp [Ptr.block] at hb; subst hb; exact htb3),
    fun b hb hb' => by
      rw [Mem.val_write_other _ _ _ _ _ _ hw3 (Ne.symm hb'), Mem.val_write_other _ _ _ _ _ _ hw (Ne.symm hb),
        hfr b hb hb'],
    Mem.wf_write (Mem.wf_write hwf' hw) hw3, by rw [Mem.write_next _ _ _ _ hw3, Mem.write_next _ _ _ _ hw, hn],
    fun q hq => ?_, fun q hq => ?_⟩
  · rw [Mem.read_of_val_eq htb3, Mem.read_write_other _ _ _ _ _ _ _ hw (Or.inr (PathDisjoint.append_left hq 1)),
      hpathT _ (PathDisjoint.append_left hq 0)]
  · rw [Mem.read_write_other _ _ _ _ _ _ _ hw3 (Or.inr (PathDisjoint.append_left hq 1)),
      Mem.read_write_other _ _ _ _ _ _ _ hw (Or.inl hto)]
    exact hpathO _ (PathDisjoint.append_left hq 0)

/-- **`BigInt(BigInt &&other)`** (the move constructor), constructing in the live object `this` (another block than
`other`, outside `other`'s storage): `this` takes `other`'s limbs (the same storage) and sign; `other` is left a
canonical zero: an empty vector without storage and `Plus`. Only the blocks of `this` and `other` change. -/
theorem ctor_move_correct (tb : Nat) (tp : List Nat) (ob : Nat) (op : List Nat) (xs : List (BitVec W)) (sx : BitVec 8)
    (m : Mem) (hwf : m.wf) (hx : bigIntAt m ob op xs sx) (v0 v1 : Val)
    (hthis : m.read (.loc tb tp) = some (.struct [v0, v1])) (hto : tb ≠ ob)
    (hsep : ∀ d, vectorData m (.loc ob (op ++ [0])) d → d.block ≠ some tb) :
    wpOk (Cpp.yabil.bigint.BigInt.«ctor(BigInt &&)» (.loc tb tp) (.loc ob op)) (fun _ m' =>
      bigIntAt m' tb tp xs sx ∧ m'.read (.loc ob (op ++ [0])) = some (.struct [.ptr .null, .bv 64 0, .bv 64 0]) ∧
        (bigIntAt m' ob op [] 0 ∧ WellFormed [] 0) ∧
        (∀ d, vectorData m (.loc ob (op ++ [0])) d → vectorData m' (.loc tb (tp ++ [0])) d) ∧
        (∀ b, b ≠ tb → b ≠ ob → m'.val b = m.val b) ∧ m'.wf ∧ m'.next = m.next) m :=
  wp_consequence (fun _ _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩)
    (fun _ _ h => h) (ctor_move_paths tb tp ob op xs sx m hwf hx v0 v1 hthis hto hsep)

/-- `~BigInt()` of an object at `(t, [])` whose storage is outside block `t`, then the free of `t`: afterwards
block `t` and the blocks of the storage may differ, nothing else changes. -/
theorem dtor_free_temp {M : Mem} {t : Nat} {zs : List (BitVec W)} {s : BitVec 8} (hwf : M.wf)
    (h : bigIntAt M t [] zs s) (hst : ∀ d, vectorData M (.loc t ([] ++ [0])) d → d.block ≠ some t)
    (Q : Mem → Prop) (E : Exn → Mem → Prop)
    (hK : ∀ M', M'.wf → M'.next = M.next →
      (∀ b, b ≠ t → (∀ d, vectorData M (.loc t ([] ++ [0])) d → d.block ≠ some b) → M'.val b = M.val b) →
      Q M') :
    wp (Cpp.yabil.bigint.BigInt.dtor (.loc t [])) (fun _ m' => (m'.val t).isSome = true ∧ Q (m'.deallocate t)) E M := by
  have ht : t < M.next := Mem.blk_lt_of_read hwf h.2
  cxx_vcgen [Cpp.yabil.bigint.BigInt.dtor]
  simp only [Ptr.field_loc]
  apply wp_vector_dtor hwf h.1
  intro M1 hkM1 hn1 _
  have hf1 := hkM1.val_of_next_eq hwf hn1
  have hwf1 := hkM1.wf
  refine ⟨by rw [hf1 t (hst · ·)]; exact Mem.val_isSome_of_read h.2, hK _ (Mem.wf_deallocate hwf1 (by cxx_omega))
    (by simp; cxx_omega) (fun b hb hd => ?_)⟩
  simp only [Mem.val_deallocate, hb, ite_false]
  exact hf1 b hd

/-- `~BigInt()` of the object at `(t, tp)`: only its storage changes. -/
theorem bigint_dtor {M : Mem} {t : Nat} {tp : List Nat} {zs : List (BitVec W)} {s : BitVec 8} (hwf : M.wf)
    (h : bigIntAt M t tp zs s) (Q : Unit → Mem → Prop) (E : Exn → Mem → Prop)
    (hK : ∀ M', M'.wf → M'.next = M.next →
      (∀ b, (∀ d, vectorData M (.loc t (tp ++ [0])) d → d.block ≠ some b) → M'.val b = M.val b) → Q () M') :
    wp (Cpp.yabil.bigint.BigInt.dtor (.loc t tp)) Q E M := by
  cxx_vcgen [Cpp.yabil.bigint.BigInt.dtor]
  simp only [Ptr.field_loc]
  exact wp_vector_dtor hwf h.1 _ _ (fun M1 hk1 hn1 _ => hK M1 hk1.wf hn1 (hk1.val_of_next_eq hwf hn1))

/-- **`BigInt()`** in the live object `this`: an empty vector and `Plus`; only the block of `this` changes, and there
only `this` (the paths disjoint from `tp` read the same). -/
theorem ctor_default_correct (tb : Nat) (tp : List Nat) (m : Mem) (hwf : m.wf) (v0 v1 : Val)
    (hthis : m.read (.loc tb tp) = some (.struct [v0, v1])) :
    wpOk (Cpp.yabil.bigint.BigInt.«ctor()» (.loc tb tp)) (fun _ m' => bigIntAt m' tb tp [] 0 ∧
      m'.read (.loc tb (tp ++ [0])) = some (.struct [.ptr .null, .bv 64 0, .bv 64 0]) ∧ m'.wf ∧ m'.next = m.next ∧
      (∀ b, b ≠ tb → m'.val b = m.val b) ∧ (∀ q, PathDisjoint tp q → m'.read (.loc tb q) = m.read (.loc tb q))) m := by
  unfold Cpp.yabil.bigint.BigInt.«ctor()»
  rw [wpOk, wp_noexceptGuard]
  simp only [wp_bind, Ptr.field_loc]
  refine wp_vector_ctor (ctor_field0 hthis) _ _ (fun m1 hv1 hd1 hc1 => ?_)
  obtain ⟨m2, hw2, hwf2, hn2, -, he, hs, hf, hp⟩ := ctor_init hwf hthis hv1 hd1 hc1 (0#8)
  simp only [wp_store, wp_pure]
  exact ⟨m2, hw2, ⟨by simpa using vectorAt_empty_of_read he, hs⟩, he, hwf2, hn2, hf, hp⟩

/-- What a constructor leaves in a new object at `M.next`: limbs `xs`, sign `sx`, the blocks below `M.next` unchanged,
fresh storage. -/
def NewObj (M M' : Mem) (xs : List (BitVec W)) (sx : BitVec 8) : Prop :=
  bigIntAt M' M.next [] xs sx ∧ M'.wf ∧ M.next + 1 ≤ M'.next ∧ (∀ b, b < M.next → M'.val b = M.val b) ∧
    ∀ b, StoreIn M' M.next b → M.next + 1 ≤ b

/-- `BigInt x{other};` in a new block. -/
theorem new_copy_correct (M : Mem) (hwf : M.wf) (ob : Nat) (op : List Nat) (xs : List (BitVec W)) (sx : BitVec 8)
    (hx : bigIntAt M ob op xs sx) :
    wpOk (Cpp.yabil.bigint.BigInt.«ctor(const BigInt &)» (.loc M.next []) (.loc ob op))
      (fun _ M' => NewObj M M' xs sx) (M.allocate CppClass.yabil.bigint.BigInt.indeterminate) := by
  obtain ⟨v0, v1, hr⟩ := alloc_bigint_read M
  have hob : ob < M.next := Mem.blk_lt_of_read hwf hx.2
  obtain ⟨d, hd⟩ := vectorAt_data hx.1
  have hdl := vectorData_blk_lt hx.1 hd hwf
  refine wp_consequence (fun _ M' h => ?_) (fun _ _ h => h)
    (ctor_copy_correct M.next [] ob op xs sx _ (Mem.wf_allocate hwf _) (bigIntAt_frame hx hwf (alloc_val M _)) v0 v1
      hr (by cxx_omega) (fun d' hd' e => by
        rw [vectorData_unique hd' (vectorData_frame' hd hob (alloc_val M _))] at e; have := hdl _ e; cxx_omega))
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  exact ⟨h1, h2, by simp at h3; cxx_omega, fun b hb => by rw [h4 b (by simp; cxx_omega) (by cxx_omega), alloc_val M _ b hb],
    fun b ⟨d', hd', e⟩ => by have := h5 d' hd' b e; simp at this; cxx_omega⟩

/-- `BigInt x{n};` of an `int` in a new block. -/
theorem new_int_correct (M : Mem) (hwf : M.wf) (n : BitVec 32) :
    wpOk (Cpp.yabil.bigint.BigInt.«ctor<int>» (.loc M.next []) n)
      (fun _ M' => ∃ zs sz, NewObj M M' zs sz ∧ WellFormed zs sz ∧ toInt zs sz = n.toInt)
      (M.allocate CppClass.yabil.bigint.BigInt.indeterminate) := by
  obtain ⟨v0, v1, hr⟩ := alloc_bigint_read M
  refine wp_consequence (fun _ M' h => ?_) (fun _ _ h => h)
    (ctor_int_correct M.next [] n _ (Mem.wf_allocate hwf _) v0 v1 hr)
  obtain ⟨zs, sz, h1, hw, hv, h2, h3, h4, h5, -⟩ := h
  exact ⟨zs, sz, ⟨h1, h2, by simp at h3; cxx_omega, fun b hb => by rw [h4 b (by simp; cxx_omega) (by cxx_omega),
    alloc_val M _ b hb], fun b ⟨d', hd', e⟩ => by have := h5 d' hd' b e; simp at this; cxx_omega⟩, hw, hv⟩

/-- **`BigInt::operator=(BigInt &&other)`** (the move assignment), `this` and `other` in different blocks: `this`
takes `other`'s limbs (the same storage) and sign; `other` is left a canonical zero: an empty vector without storage
and `Plus`. Only the blocks of `this`, `other` and `this`'s old storage may change. -/
theorem move_assign_correct (tb : Nat) (tp : List Nat) (ob : Nat) (op : List Nat) (xs ys : List (BitVec W))
    (sx sy : BitVec 8) (m : Mem) (hwf : m.wf) (hx : bigIntAt m tb tp xs sx) (hy : bigIntAt m ob op ys sy)
    (htob : tb ≠ ob) (hsep : ∀ d, vectorData m (.loc ob (op ++ [0])) d → d.block ≠ some tb)
    (hsep₀ : ∀ d₀, vectorData m (.loc tb (tp ++ [0])) d₀ → ∀ b, d₀.block = some b →
      b ≠ ob ∧ ∀ d, vectorData m (.loc ob (op ++ [0])) d → d.block ≠ some b) :
    wpOk (cxx_fn% yabil.bigint.BigInt.«operator=» "&&" (.loc tb tp) (.loc ob op)) (fun r m' => r = .loc tb tp ∧
      bigIntAt m' tb tp ys sy ∧ m'.read (.loc ob (op ++ [0])) = some (.struct [.ptr .null, .bv 64 0, .bv 64 0]) ∧
      (bigIntAt m' ob op [] 0 ∧ WellFormed [] 0) ∧
      (∀ d, vectorData m (.loc ob (op ++ [0])) d → vectorData m' (.loc tb (tp ++ [0])) d) ∧
      (∀ b, b ≠ tb → b ≠ ob → (∀ d₀, vectorData m (.loc tb (tp ++ [0])) d₀ → d₀.block ≠ some b) →
        m'.val b = m.val b) ∧
      m'.wf ∧ m'.next = m.next ∧ (∀ q, PathDisjoint tp q → m'.read (.loc tb q) = m.read (.loc tb q)) ∧
      (∀ q, PathDisjoint op q → m'.read (.loc ob q) = m.read (.loc ob q))) m := by
  cxx_vcgen [cxx_fn% yabil.bigint.BigInt.«operator=» "&&"]
  simp only [Ptr.field_loc]
  have hdis : PathDisjoint (tp ++ [0]) (tp ++ [1]) := PathDisjoint.append_singleton (by decide)
  have hdisO : PathDisjoint (op ++ [0]) (op ++ [1]) := PathDisjoint.append_singleton (by decide)
  obtain ⟨d0, hd0⟩ := vectorAt_data hy.1
  have hd0o : d0.block ≠ some ob := vectorData_block_ne_self hy.1 hd0
  rw [wp_ptrEq_objects (bigIntAt_obj hx) (bigIntAt_obj hy) (Or.inl htob)]
  have hne : (Ptr.loc tb tp == Ptr.loc ob op) = false := by simp [htob]
  refine ⟨fun _ => ?_, fun h => absurd hne h⟩
  refine wp_vector_assign_move _ tb (tp ++ [0]) ob (op ++ [0]) _ _ m hwf hx.1 hy.1 htob hsep hsep₀ _ _
    (fun m' hv hempty hvd hk hn hpathT hpathO => ?_)
  have hfr := fun b h1 h2 h3 => hk.val_of_next_eq hwf hn b ⟨h1, h2, h3⟩
  have hwf' := hk.wf
  replace hpathT := hpathT.loc
  replace hpathO := hpathO.loc
  have hnull : vectorData m' (.loc ob (op ++ [0])) .null := vectorData_of_read hempty
  refine wp_vector_clear _ (vectorAt_empty_of_read hempty) hwf' _ _ (fun m2 hv2e hk2 hd2 hn2 hp2 => ?_)
  have hempty2 := read_of_vectorAt_nil hv2e (hd2 _ hnull)
  have hc2 := changesOnly_of_clear hwf' hnull hk2 hn2 hp2
  have h2tb : m2.val tb = m'.val tb := hc2.val tb (fun e => htob (by simpa [Ptr.block] using e.symm))
  have hpath2 := hc2.paths.loc
  have hvd2 : vectorData m2 (.loc tb (tp ++ [0])) d0 := vectorData_frame (hvd d0 hd0) (fun b hb => by
    simp [Ptr.block] at hb; subst hb; exact h2tb)
  have hv2 := vectorAt_congr hv (hvd d0 hd0) (fun b hb => by simp [Ptr.block] at hb; subst hb; exact h2tb)
    (fun b hb => hc2.val b (fun e => hd0o (hb.trans e.symm)))
  have hs' : m2.read (.loc ob (op ++ [1])) = some (.bv 8 sy) := by rw [hpath2 _ hdisO, hpathO _ hdisO]; exact hy.2
  have h1' : m2.read (.loc tb (tp ++ [1])) = some (.bv 8 sx) := by
    rw [Mem.read_of_val_eq h2tb, hpathT _ hdis]; exact hx.2
  obtain ⟨m'', hw⟩ := Mem.write_exists m2 tb (tp ++ [1]) (Storable.toVal sy) _ h1'
  have hs'' : m''.read (.loc ob (op ++ [1])) = some (.bv 8 sy) := by
    rw [Mem.read_write_other _ _ _ _ _ _ _ hw (Or.inl htob)]; exact hs'
  obtain ⟨m3, hw3⟩ := Mem.write_exists m'' ob (op ++ [1]) (Storable.toVal (0#8)) _ hs''
  have htb3 : m3.val tb = m''.val tb := Mem.val_write_other _ _ _ _ _ _ hw3 (Ne.symm htob)
  have hvd'' : vectorData m'' (.loc tb (tp ++ [0])) d0 := vectorData_write_disjoint hvd2 hw hdis
  have hx'' : bigIntAt m'' tb tp ys sy := ⟨vectorAt_write_disjoint hv2 hw hdis, Mem.read_write_same _ _ _ _ _ hw⟩
  have hempty3 : m3.read (.loc ob (op ++ [0])) = some (.struct [.ptr .null, .bv 64 0, .bv 64 0]) := by
    rw [Mem.read_write_other _ _ _ _ _ _ _ hw3 (Or.inr hdisO.symm), Mem.read_write_other _ _ _ _ _ _ _ hw (Or.inl htob)]
    exact hempty2
  refine ⟨_, hs', sy, Storable.ofVal_toVal _, m'', hw, m3, hw3,
    bigIntAt_congr hx'' htb3 (fun d hd b hb => Mem.val_write_other _ _ _ _ _ _ hw3 (fun e => by
      subst e; rw [vectorData_unique hd hvd''] at hb; exact hd0o hb)),
    hempty3, ⟨⟨by simpa using vectorAt_empty_of_read hempty3, Mem.read_write_same _ _ _ _ _ hw3⟩,
      by simp [Normalized], fun _ => rfl, Or.inl rfl⟩,
    fun d hd => vectorData_frame (vectorData_write_disjoint (vectorData_frame (hvd d hd) (fun b hb => by
      simp [Ptr.block] at hb; subst hb; exact h2tb)) hw hdis) (fun b hb => by
      simp [Ptr.block] at hb; subst hb; exact htb3),
    fun b hb hb' hb'' => by
      rw [Mem.val_write_other _ _ _ _ _ _ hw3 (Ne.symm hb'), Mem.val_write_other _ _ _ _ _ _ hw (Ne.symm hb),
        hc2.val b (fun e => hb' (by simpa [Ptr.block] using e.symm)), hfr b hb hb' hb''],
    Mem.wf_write (Mem.wf_write (hc2.wf hwf') hw) hw3,
    by rw [Mem.write_next _ _ _ _ hw3, Mem.write_next _ _ _ _ hw, hc2.next_eq, hn],
    fun q hq => ?_, fun q hq => ?_⟩
  · rw [Mem.read_of_val_eq htb3, Mem.read_write_other _ _ _ _ _ _ _ hw (Or.inr (PathDisjoint.append_left hq 1)),
      Mem.read_of_val_eq h2tb, hpathT _ (PathDisjoint.append_left hq 0)]
  · rw [Mem.read_write_other _ _ _ _ _ _ _ hw3 (Or.inr (PathDisjoint.append_left hq 1)),
      Mem.read_write_other _ _ _ _ _ _ _ hw (Or.inl htob), hpath2 _ (PathDisjoint.append_left hq 0)]
    exact hpathO _ (PathDisjoint.append_left hq 0)

/-- **`BigInt::operator=(BigInt &&other)`** into itself (`x = std::move(x)`, `this` and `other` the same pointer):
the memory is unchanged, so `x` keeps its limbs and sign. -/
theorem move_assign_self_correct (tb : Nat) (tp : List Nat) (xs : List (BitVec W)) (sx : BitVec 8) (m : Mem)
    (hx : bigIntAt m tb tp xs sx) :
    wpOk (cxx_fn% yabil.bigint.BigInt.«operator=» "&&" (.loc tb tp) (.loc tb tp)) (fun r m' =>
      r = .loc tb tp ∧ m' = m ∧ bigIntAt m' tb tp xs sx) m := by
  cxx_vcgen [cxx_fn% yabil.bigint.BigInt.«operator=» "&&"]
  rw [wp_ptrEq_self]
  exact ⟨fun h => absurd h (by decide), fun _ => ⟨rfl, hx⟩⟩

/-- **`BigInt::operator=(const BigInt &other)`** into itself (`x = x`, `this` and `other` the same pointer): the vector
assigned to itself changes nothing, and the store of the sign writes the value it holds, so the memory is unchanged and
`x` keeps its limbs and sign. -/
theorem copy_assign_self_correct (tb : Nat) (tp : List Nat) (xs : List (BitVec W)) (sx : BitVec 8) (m : Mem)
    (hx : bigIntAt m tb tp xs sx) :
    wpOk (Cpp.yabil.bigint.BigInt.«operator=(const BigInt &)» (.loc tb tp) (.loc tb tp)) (fun r m' =>
      r = .loc tb tp ∧ m' = m ∧ bigIntAt m' tb tp xs sx) m := by
  unfold wpOk Cpp.yabil.bigint.BigInt.«operator=(const BigInt &)»
  rw [wp_bind]
  cxx_step
  cxx_vcgen
  simp only [Ptr.field_loc]
  exact ⟨_, hx.2, sx, Storable.ofVal_toVal _, m, Mem.write_of_read hx.2, rfl, hx⟩

/-- What `~BigInt()` of an object at `(t, [])` with its storage in `[lo, hi)` and the free of `t` leave. -/
def DPost (M : Mem) (t lo hi : Nat) (M' : Mem) : Prop :=
  M'.wf ∧ M'.next = M.next ∧ ∀ b, b ≠ t → (b < lo ∨ hi ≤ b) → M'.val b = M.val b

theorem dtor_band {M : Mem} {t lo hi : Nat} {zs : List (BitVec W)} {s : BitVec 8} (hwf : M.wf)
    (h : ObjIn M t zs s lo hi) (htlo : t < lo) (E : Exn → Mem → Prop) :
    wp (Cpp.yabil.bigint.BigInt.dtor (.loc t []))
      (fun _ m' => (m'.val t).isSome = true ∧ DPost M t lo hi (m'.deallocate t)) E M :=
  dtor_free_temp hwf h.1 (fun d hd e => by have := h.2 d hd t e; cxx_omega) _ E (fun M' a b c => ⟨a, b, fun x hx1 hx2 =>
    c x hx1 (fun d hd e => by have := h.2 d hd x e; cxx_omega)⟩)

end CtorProofs
