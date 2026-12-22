/-
Proofs about `check_base` of libs/bigint/src/impl/StrConversion.cpp (line 47) and the functions that call it first,
for 64- and 32-bit limbs: for a base outside 2 to 16, `to_string`, `to_str`, `from_string` and `BigInt(str, base)` throw
an exception of type `std::invalid_argument`. The theorems state the type of the exception only, not its message
(`"Invalid base: " + std::to_string(base) + ". It must be from 2 to 16."` in the code), which the proof steps through
but does not keep.
-/
import Gen.Bigint
import CxxTactic
import CtorProofs
import Strings

open Cxx CxxStd
namespace CheckBaseProofs
open BigIntBasics CtorProofs Strings

/-- The bytes of `"Invalid base: "`. -/
def invalidBase : List (BitVec 8) := [73, 110, 118, 97, 108, 105, 100, 32, 98, 97, 115, 101, 58, 32]

/-- The bytes of `". It must be from 2 to 16."`. -/
def mustBe : List (BitVec 8) :=
  [46, 32, 73, 116, 32, 109, 117, 115, 116, 32, 98, 101, 32, 102, 114, 111, 109, 32, 50, 32, 116, 111, 32, 49, 54, 46]

/-- The two literals of `check_base`'s message, as at the start of the program. -/
def BaseLits (m : Mem) : Prop :=
  m.read Cpp.string_literal_118337B9EFCDC335 = some (.array ((invalidBase ++ [0]).map Storable.toVal)) ∧
  m.read Cpp.string_literal_606C3C47FB11027A = some (.array ((mustBe ++ [0]).map Storable.toVal))

/-- `BaseLits` holds in `Cpp.initialMem impl`, the memory the program starts with, on every implementation `impl`. -/
theorem baseLits_initial (impl : Implementation) : BaseLits (Cpp.initialMem impl) := by
  simp only [BaseLits, Cpp.string_literal_118337B9EFCDC335.eq_loc, Cpp.string_literal_606C3C47FB11027A.eq_loc]
  simp [Cpp.initialMem, Mem.read_loc, invalidBase, mustBe]

/-- **`check_base(base)`** for a base outside 2 to 16 throws an exception of type `std::invalid_argument` (the
code builds its message in three strings and destroys them on the way out; the theorem states only the type). -/
theorem check_base_throws (base : BitVec 32) (hb : base.toNat < 2 ∨ 16 < base.toNat) (m : Mem) (hwf : m.wf)
    (hl : BaseLits m) (Q : Unit → Mem → Prop) (E : Exn → Mem → Prop)
    (hE : ∀ e M', e.type = "std::invalid_argument" → M'.wf → m.next ≤ M'.next → (∀ b, b < m.next → M'.val b = m.val b) →
      E e M') :
    wp (Cpp.yabil.bigint.impl.anonymous.check_base base) Q E m := by
  cxx_vcgen [Cpp.yabil.bigint.impl.anonymous.check_base]
  refine ⟨fun _ => ?_, fun h => absurd (by simp [BitVec.ult]; cxx_omega) h⟩
  simp only [Mem.allocate_next]
  have hib : Cpp.string_literal_118337B9EFCDC335.memoryBlock < m.next := Mem.blk_lt_of_read hwf hl.1
  have hmb : Cpp.string_literal_606C3C47FB11027A.memoryBlock < m.next := Mem.blk_lt_of_read hwf hl.2
  -- `__t1` (the exception) at `m.next`, the strings `__t2`, `__t3`, `__t4` after it.
  have hM3 : ∀ b, b < m.next → ((((m.allocate CppClass.std.invalid_argument.indeterminate).allocate
      CppClass.std.string_i8.indeterminate).allocate CppClass.std.string_i8.indeterminate).allocate
      CppClass.std.string_i8.indeterminate).val b = m.val b := fun b hb => by
    rw [alloc_val _ _ b (by simp [Mem.allocate_next]; cxx_omega), alloc_val _ _ b (by simp [Mem.allocate_next]; cxx_omega),
      alloc_val _ _ b (by simp [Mem.allocate_next]; cxx_omega), alloc_val _ _ b hb]
  have hwf3 := Mem.wf_allocate (Mem.wf_allocate (Mem.wf_allocate (Mem.wf_allocate hwf
    CppClass.std.invalid_argument.indeterminate) CppClass.std.string_i8.indeterminate)
    CppClass.std.string_i8.indeterminate) CppClass.std.string_i8.indeterminate
  have hr : ∀ k, k < 4 → ∃ v, ((((m.allocate CppClass.std.invalid_argument.indeterminate).allocate
      CppClass.std.string_i8.indeterminate).allocate CppClass.std.string_i8.indeterminate).allocate
      CppClass.std.string_i8.indeterminate).read (.loc (m.next + k) []) = some v := fun k hk => by
    rcases (by cxx_omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;>
      simp [Mem.read_loc, Mem.val_allocate, Mem.allocate_next]
  have hn3 : ((((m.allocate CppClass.std.invalid_argument.indeterminate).allocate
      CppClass.std.string_i8.indeterminate).allocate CppClass.std.string_i8.indeterminate).allocate
      CppClass.std.string_i8.indeterminate).next = m.next + 4 := by simp [Mem.allocate_next]
  generalize ((((m.allocate CppClass.std.invalid_argument.indeterminate).allocate
      CppClass.std.string_i8.indeterminate).allocate CppClass.std.string_i8.indeterminate).allocate
      CppClass.std.string_i8.indeterminate) = M3 at hM3 hwf3 hr hn3 ⊢
  simp only [Nat.add_assoc] at hr ⊢
  obtain ⟨v4, hr4⟩ := hr 3 (by cxx_omega)
  obtain ⟨v3, hr3⟩ := hr 2 (by cxx_omega)
  obtain ⟨v2, hr2⟩ := hr 1 (by cxx_omega)
  obtain ⟨v1, hr1⟩ := hr 0 (by cxx_omega)
  -- `std::to_string(base)` into `__t4`.
  refine wp_string_to_string_unsigned hwf3 hr4 base (by decide) _ _ (fun A hsA hkA hdA _ => ?_)
  have hwfA := hkA.wf
  have hnA := hkA.next_le
  have hfrA := hkA.val
  have hA : ∀ b, b < m.next + 4 → b ≠ m.next + 3 → A.val b = M3.val b := fun b hb hne =>
    hfrA b (by cxx_omega) (by simp [Ptr.block]; cxx_omega)
  -- `"Invalid base: " + __t4` into `__t3`.
  refine wp_string_cstr_concat hwfA (by rw [Mem.read_of_val_eq (hA _ (by cxx_omega) (by cxx_omega))]; exact hr3)
    (arrayAt_lit ((Mem.read_of_val_eq (show A.val Cpp.string_literal_118337B9EFCDC335.memoryBlock = m.val Cpp.string_literal_118337B9EFCDC335.memoryBlock by
      rw [hA _ (by cxx_omega) (by cxx_omega), hM3 _ hib])).trans hl.1))
    (by decide) hsA (fun pb pp ob op h1 h2 => Or.inl (by simp only [Ptr.loc.injEq] at h1 h2; cxx_omega))
    (fun e he h => by have := hdA e (m.next + 2) he h; cxx_omega)
    (by
      have := decimal_length_le (v := 32) (base.toNat : Int) (by simpa using base.isLt)
      simp [invalidBase]; cxx_omega) _ _
    (fun B hs3 hs4 hkB hdB _ => ?_)
  have hwfB := hkB.wf
  have hnB := hkB.next_le
  have hfrB := hkB.val
  simp only [Nat.reduceAdd, Nat.add_zero] at hs3 hfrB hdB hr1 ⊢
  have hB : ∀ b, b < m.next + 4 → b ≠ m.next + 3 → b ≠ m.next + 2 → B.val b = M3.val b := fun b hb h3 h2 => by
    rw [hfrB b (by cxx_omega) (by simp [Ptr.block]; cxx_omega), hA b hb h3]
  -- `__t3 + ". It must be from 2 to 16."` into `__t2`.
  refine wp_string_concat_cstr hwfB (by rw [Mem.read_of_val_eq (hB _ (by cxx_omega) (by cxx_omega) (by cxx_omega))]; exact hr2) hs3
    (arrayAt_lit ((Mem.read_of_val_eq (show B.val Cpp.string_literal_606C3C47FB11027A.memoryBlock = m.val Cpp.string_literal_606C3C47FB11027A.memoryBlock by
      rw [hB _ (by cxx_omega) (by cxx_omega) (by cxx_omega), hM3 _ hmb])).trans hl.2))
    (by decide) (fun pb pp ob op h1 h2 => Or.inl (by simp only [Ptr.loc.injEq] at h1 h2; cxx_omega))
    (fun e he h => by have := hdB e (m.next + 1) he h; cxx_omega)
    (by
      have := decimal_length_le (v := 32) (base.toNat : Int) (by simpa using base.isLt)
      simp [invalidBase, mustBe]; cxx_omega) _ _
    (fun C hs2 hs3' hkC hdC _ => ?_)
  have hwfC := hkC.wf
  have hnC := hkC.next_le
  have hfrC := hkC.val
  have hC : ∀ b, b < B.next → b ≠ m.next + 1 → C.val b = B.val b := fun b hb h =>
    hfrC b hb (by simp [Ptr.block]; cxx_omega)
  obtain ⟨vR, hR⟩ : ∃ v, C.read (.loc m.next []) = some v := ⟨_, by
    rw [Mem.read_of_val_eq (hC _ (by cxx_omega) (by cxx_omega)), Mem.read_of_val_eq (hB _ (by cxx_omega) (by cxx_omega) (by cxx_omega))]
    exact hr1⟩
  -- `std::invalid_argument(__t2)` in `__t1`: its characters in a new block `C.next`.
  simp only [wp_stdexcept_ctor_string _ hs2, wp_storeVal]
  obtain ⟨D, hw⟩ := Mem.write_exists (C.allocate (.array (string.charVals
    (invalidBase ++ string.decimal ↑base.toNat ++ mustBe)))) m.next [] (.struct [.ptr ((Ptr.loc C.next []).field 0)]) vR
    (by rw [alloc_read_old _ _ _ (by cxx_omega)]; exact hR)
  refine ⟨D, hw, ?_⟩
  have hwfD := Mem.wf_write (Mem.wf_allocate hwfC _) hw
  have hnD : D.next = C.next + 1 := by rw [Mem.write_next _ _ _ _ hw]; simp
  have hD : ∀ b, b < C.next → b ≠ m.next → D.val b = C.val b := fun b hb hne => by
    rw [Mem.val_write_other _ _ _ _ _ _ hw (by cxx_omega), alloc_val _ _ b hb]
  -- `~__t2`: its storage is in `[B.next, C.next)`.
  have hd2 : ∀ d b, stringData D (.loc (m.next + 1) []) d → d.block = some b → B.next ≤ b := fun d b hd hb =>
    hdC d b ((stringData_of_val (hD _ (by cxx_omega) (by cxx_omega))).mp hd) hb
  refine string_dtor_free (string_keep hs2 hwfC (fun b => b < C.next ∧ b ≠ m.next) ⟨by cxx_omega, by cxx_omega⟩
    (fun d b hd hb => ⟨stringData_blk_lt hs2 hwfC hd b hb, by have := hdC d b hd hb; cxx_omega⟩)
    (fun b _ hP => hD b hP.1 hP.2)) hwfD _ _ (fun D1 hwf1 hn1 hf1 => ?_)
  have hD1 : ∀ b, b < B.next → b ≠ m.next → b ≠ m.next + 1 → D1.val b = C.val b := fun b hb h0 h1 => by
    rw [hf1 b h1 (fun d hd e => by have := hd2 d b hd e; cxx_omega), hD b (by cxx_omega) h0]
  -- `~__t3`: its storage is in `[A.next, B.next)`.
  have hd3B : ∀ d, stringData C (.loc (m.next + 2) []) d → stringData B (.loc (m.next + 2) []) d := fun d hd =>
    (stringData_of_val (hC _ (by cxx_omega) (by cxx_omega))).mp hd
  have hd3 : ∀ d b, stringData D1 (.loc (m.next + 2) []) d → d.block = some b → A.next ≤ b ∧ b < B.next :=
    fun d b hd hb =>
      have hd' := hd3B d ((stringData_of_val (hD1 _ (by cxx_omega) (by cxx_omega) (by cxx_omega))).mp hd)
      ⟨hdB d b hd' hb, stringData_blk_lt hs3 hwfB hd' b hb⟩
  refine string_dtor_free (string_keep hs3' hwfC (fun b => b < B.next ∧ b ≠ m.next ∧ b ≠ m.next + 1)
    ⟨by cxx_omega, by cxx_omega, by cxx_omega⟩
    (fun d b hd hb => ⟨stringData_blk_lt hs3 hwfB (hd3B d hd) b hb, by have := hdB d b (hd3B d hd) hb; cxx_omega,
      by have := hdB d b (hd3B d hd) hb; cxx_omega⟩)
    (fun b _ hP => hD1 b hP.1 hP.2.1 hP.2.2)) hwf1 _ _ (fun D2 hwf2 hn2 hf2 => ?_)
  have hD2 : ∀ b, b < A.next → b ≠ m.next → b ≠ m.next + 1 → b ≠ m.next + 2 → D2.val b = B.val b :=
    fun b hb h0 h1 h2 => by
      rw [hf2 b h2 (fun d hd e => by have := hd3 d b hd e; cxx_omega), hD1 b (by cxx_omega) h0 h1, hC b (by cxx_omega) h1]
  -- `~__t4`: its storage is in `[M3.next, A.next)`.
  have hd4A : ∀ d, stringData B (.loc (m.next + 3) []) d → stringData A (.loc (m.next + 3) []) d := fun d hd =>
    (stringData_of_val (hfrB _ (by cxx_omega) (by simp [Ptr.block]))).mp hd
  have hd4 : ∀ d b, stringData D2 (.loc (m.next + 3) []) d → d.block = some b → M3.next ≤ b ∧ b < A.next :=
    fun d b hd hb =>
      have hd' := hd4A d ((stringData_of_val (hD2 _ (by cxx_omega) (by cxx_omega) (by cxx_omega)
        (by cxx_omega))).mp hd)
      ⟨hdA d b hd' hb, stringData_blk_lt hsA hwfA hd' b hb⟩
  refine string_dtor_free (string_keep hs4 hwfB (fun b => b < A.next ∧ b ≠ m.next ∧ b ≠ m.next + 1 ∧ b ≠ m.next + 2)
    ⟨by cxx_omega, by cxx_omega, by cxx_omega, by cxx_omega⟩
    (fun d b hd hb => have hd' := hd4A d hd
      ⟨stringData_blk_lt hsA hwfA hd' b hb, by have := hdA d b hd' hb; cxx_omega, by have := hdA d b hd' hb; cxx_omega,
        by have := hdA d b hd' hb; cxx_omega⟩)
    (fun b _ hP => hD2 b hP.1 hP.2.1 hP.2.2.1 hP.2.2.2)) hwf2 _ _ (fun D3 hwf3' hn3' hf3 => ?_)
  refine hE _ _ rfl hwf3' (by cxx_omega) (fun b hb => ?_)
  rw [hf3 b (by cxx_omega) (fun d hd e => by have := hd4 d b hd e; cxx_omega), hD2 b (by cxx_omega) (by cxx_omega) (by cxx_omega)
    (by cxx_omega), hB b (by cxx_omega) (by cxx_omega) (by cxx_omega), hM3 b hb]

/-- The throws for a base outside 2 to 16: a `std::invalid_argument`, the blocks below `m.next` unchanged. -/
abbrev ThrowsBase (m : Mem) (e : Exn) (m' : Mem) : Prop :=
  e.type = "std::invalid_argument" ∧ m'.wf ∧ m.next ≤ m'.next ∧ ∀ b, b < m.next → m'.val b = m.val b

/-- **`to_string(number, base)`** for a base outside 2 to 16 throws `std::invalid_argument` (from `check_base`). -/
theorem to_string_throws_base (nb : Nat) (np : List Nat) (base : BitVec 32) (hb : base.toNat < 2 ∨ 16 < base.toNat)
    (rb : Nat) (rp : List Nat) (m : Mem) (hwf : m.wf) (hl : BaseLits m) (Q : Unit → Mem → Prop) :
    wp (Cpp.yabil.bigint.impl.to_string (.loc nb np) base (.loc rb rp)) Q (ThrowsBase m) m := by
  rw [Cpp.yabil.bigint.impl.to_string, wp_bind]
  exact check_base_throws base hb m hwf hl _ _ (fun e M' h1 h2 h3 h4 => ⟨h1, h2, h3, h4⟩)

/-- **`number.to_str(base)`** for a base outside 2 to 16 throws `std::invalid_argument`. -/
theorem to_str_throws_base (nb : Nat) (np : List Nat) (base : BitVec 32) (hb : base.toNat < 2 ∨ 16 < base.toNat)
    (rb : Nat) (rp : List Nat) (m : Mem) (hwf : m.wf) (hl : BaseLits m) (Q : Unit → Mem → Prop) :
    wp (Cpp.yabil.bigint.BigInt.to_str (.loc nb np) base (.loc rb rp)) Q (ThrowsBase m) m := by
  rw [Cpp.yabil.bigint.BigInt.to_str, wp_bind]
  exact to_string_throws_base nb np base hb rb rp m hwf hl _

/-- **`from_string(str, base)`** for a base outside 2 to 16 throws `std::invalid_argument` (from `check_base`). -/
theorem from_string_throws_base (str : Ptr) (base : BitVec 32) (hb : base.toNat < 2 ∨ 16 < base.toNat)
    (rb : Nat) (rp : List Nat) (m : Mem) (hwf : m.wf) (hl : BaseLits m) (Q : Unit → Mem → Prop) :
    wp (Cpp.yabil.bigint.impl.from_string str base (.loc rb rp)) Q (ThrowsBase m) m := by
  rw [Cpp.yabil.bigint.impl.from_string, wp_bind]
  exact check_base_throws base hb m hwf hl _ _ (fun e M' h1 h2 h3 h4 => ⟨h1, h2, h3, h4⟩)

/-- **`BigInt(str, base)`** for a base outside 2 to 16 throws `std::invalid_argument`: `from_string` throws into the
temporary, and the catch destroys the (still empty) vector of `this` and rethrows. -/
theorem ctor_string_throws_base (tb : Nat) (tp : List Nat) (str : Ptr) (base : BitVec 32)
    (hb : base.toNat < 2 ∨ 16 < base.toNat) (m : Mem) (hwf : m.wf) (hl : BaseLits m) (v0 v1 : Val)
    (hthis : m.read (.loc tb tp) = some (.struct [v0, v1])) (htl : tb ≠ Cpp.string_literal_118337B9EFCDC335.memoryBlock ∧ tb ≠ Cpp.string_literal_606C3C47FB11027A.memoryBlock) (Q : Unit → Mem → Prop) :
    wp (Cpp.yabil.bigint.BigInt.«ctor(const std::string_view &, unsigned int)» (.loc tb tp) str base) Q
      (fun e m' => e.type = "std::invalid_argument" ∧ m'.wf ∧ m.next ≤ m'.next ∧
        ∀ b, b < m.next → b ≠ tb → m'.val b = m.val b) m := by
  cxx_vcgen [Cpp.yabil.bigint.BigInt.«ctor(const std::string_view &, unsigned int)»]
  simp only [Ptr.field_loc]
  refine wp_vector_ctor (ctor_field0 hthis) _ _ (fun m1 hv1 hd1 hc1 => ?_)
  obtain ⟨m2, hw2, hwf2, hn2, htb, he, -, hf2, -⟩ := ctor_init hwf hthis hv1 hd1 hc1 0#8
  refine ⟨m2, hw2, ?_⟩
  have hA : ∀ b, b < m2.next → (m2.allocate CppClass.yabil.bigint.BigInt.indeterminate).val b = m2.val b :=
    alloc_val _ _
  have hl2 : BaseLits (m2.allocate CppClass.yabil.bigint.BigInt.indeterminate) := by
    have hib : Cpp.string_literal_118337B9EFCDC335.memoryBlock < m.next := Mem.blk_lt_of_read hwf hl.1
    have hmb : Cpp.string_literal_606C3C47FB11027A.memoryBlock < m.next := Mem.blk_lt_of_read hwf hl.2
    refine ⟨?_, ?_⟩
    · rw [Cpp.string_literal_118337B9EFCDC335.eq_loc, Mem.read_of_val_eq (hA _ (by cxx_omega)), Mem.read_of_val_eq (hf2 _ (Ne.symm htl.1)),
        ← Cpp.string_literal_118337B9EFCDC335.eq_loc]; exact hl.1
    · rw [Cpp.string_literal_606C3C47FB11027A.eq_loc, Mem.read_of_val_eq (hA _ (by cxx_omega)), Mem.read_of_val_eq (hf2 _ (Ne.symm htl.2)),
        ← Cpp.string_literal_606C3C47FB11027A.eq_loc]; exact hl.2
  refine wp_consequence (fun _ _ h => h) (fun e M' ⟨h1, h2, h3, h4⟩ => ?_)
    (from_string_throws_base str base hb m2.next [] _ (Mem.wf_allocate hwf2 _) hl2 _)
  -- The free of the temporary `from_string` threw into, then `~vector()` of `this`'s still empty vector.
  have hr : (M'.deallocate m2.next).read (.loc tb (tp ++ [0])) = some (.struct [.ptr .null, .bv 64 0, .bv 64 0]) := by
    rw [Mem.read_deallocate_other (by cxx_omega), Mem.read_of_val_eq (h4 tb (by simp; cxx_omega)),
      Mem.read_of_val_eq (hA tb (by cxx_omega))]; exact he
  refine ⟨by rw [h4 _ (by simp)]; simp [Mem.val_allocate], ?_⟩
  refine wp_vector_dtor (Mem.wf_deallocate h2 (b := m2.next) (by simp at h3; cxx_omega)) (vectorAt_empty_of_read hr) _ _
    (fun m4 hkm4 hn4 _ => ?_)
  have hfr4 := hkm4.val_of_next_eq (Mem.wf_deallocate h2 (b := m2.next) (by simp at h3; cxx_omega)) hn4
  have hwf4 := hkm4.wf
  have hm4 : ∀ b, m4.val b = (M'.deallocate m2.next).val b := fun b => hfr4 b (fun d hd e' => by
    unfold vectorData at hd; rw [Mem.read_field _ _ _ 0 hr] at hd
    simp at hd; subst hd; simp [Ptr.block] at e')
  exact ⟨h1, hwf4, by simp at h3 hn4; cxx_omega, fun b hb hbt => by
    rw [hm4, Mem.val_deallocate_ne (by cxx_omega), h4 b (by simp; cxx_omega), hA b (by cxx_omega), hf2 b hbt]⟩

end CheckBaseProofs
