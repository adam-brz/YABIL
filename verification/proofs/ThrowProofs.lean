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

end ThrowProofs
