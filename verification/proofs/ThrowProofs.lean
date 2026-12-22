/-
Throwing the library's exceptions. No function of the library is named here; the project's sources must use
`std::invalid_argument` (its class value is generated only then).
-/
import Gen.Bigint
import CxxTactic

open Cxx CxxStd

namespace ThrowProofs

/-- Throwing `std::invalid_argument` with a literal message. -/
theorem wp_throw_invalid_argument {α : Type} (lit : Ptr) (k : Unit → CxxM α) (Q : α → Mem → Prop)
    (E : Exn → Mem → Prop) (m : Mem) (he : ∀ e m', e.type = "std::invalid_argument" → E e m') :
    wp (do
      let p ← alloc CppClass.std.invalid_argument.indeterminate
      stdexcept.ctor_literal p lit
      let r ← (throw (Exn.mk "std::invalid_argument" ["std::invalid_argument", "std::logic_error",
        "std::exception"] p) : CxxM Unit)
      k r) Q E m := by
  simp only [wp_bind, wp_alloc, stdexcept.ctor_literal, wp_storeVal, wp_throw]
  obtain ⟨m', hw⟩ := Mem.write_exists (m.allocate CppClass.std.invalid_argument.indeterminate) m.next []
    (.struct [.ptr lit]) CppClass.std.invalid_argument.indeterminate (by simp [Mem.read_loc, Mem.val_allocate])
  exact ⟨m', hw, he _ _ rfl⟩

/-- A `std::invalid_argument` constructed from a literal just after its allocation: the exception object is the one
new block, the blocks below `m.next` keep their values. -/
theorem ctor_literal_frame (m : Mem) (hwf : m.wf) (lit : Ptr) (P : Mem → Prop) (E : Exn → Mem → Prop)
    (hP : ∀ M', M'.wf → M'.next = m.next + 1 → (∀ b, b < m.next → M'.val b = m.val b) → P M') :
    wp (stdexcept.ctor_literal (Ptr.loc m.next []) lit) (fun _ m' => P m') E
      (m.allocate CppClass.std.invalid_argument.indeterminate) := by
  simp only [stdexcept.ctor_literal, wp_storeVal]
  obtain ⟨M, hw⟩ := Mem.write_exists (m.allocate CppClass.std.invalid_argument.indeterminate) m.next []
    (.struct [.ptr lit]) CppClass.std.invalid_argument.indeterminate (by simp [Mem.read_loc, Mem.val_allocate])
  refine ⟨M, hw, hP M (Mem.wf_write (Mem.wf_allocate hwf _) hw) (by rw [Mem.write_next _ _ _ _ hw]; simp)
    (fun b hb => ?_)⟩
  rw [Mem.val_write_other _ _ _ _ _ _ hw (by cxx_omega)]
  simp [Mem.val_allocate, show b ≠ m.next by cxx_omega]

/-- Throwing `std::invalid_argument` with a literal message: the exception object is the one new block, the blocks
below `m.next` keep their values. -/
theorem wp_throw_invalid_argument_frame {α : Type} (lit : Ptr) (k : Unit → CxxM α) (Q : α → Mem → Prop)
    (E : Exn → Mem → Prop) (m : Mem) (hwf : m.wf)
    (he : ∀ e m', e.type = "std::invalid_argument" → m'.wf → m'.next = m.next + 1 →
      (∀ b, b < m.next → m'.val b = m.val b) → E e m') :
    wp (do
      let p ← alloc CppClass.std.invalid_argument.indeterminate
      stdexcept.ctor_literal p lit
      let r ← (throw (Exn.mk "std::invalid_argument" ["std::invalid_argument", "std::logic_error",
        "std::exception"] p) : CxxM Unit)
      k r) Q E m := by
  simp only [wp_bind, wp_alloc]
  exact ctor_literal_frame m hwf lit _ E (fun M' a b c => by simp only [wp_throw]; exact he _ _ rfl a b c)

end ThrowProofs
