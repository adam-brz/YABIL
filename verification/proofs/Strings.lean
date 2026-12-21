/-
`std::string` objects and string literals in memory: what keeps a string, where its storage is, and its destructor
followed by the free of its block. No function of the library is named here.
-/
import Gen.Bigint
import CxxTactic

open Cxx CxxStd

namespace Strings

/-- A string literal's block holds its characters and the terminating zero. -/
theorem arrayAt_lit {m : Mem} {b : Nat} {l : List (BitVec 8)}
    (h : m.read (.loc b []) = some (.array (l.map Storable.toVal))) : arrayAt m ((Ptr.loc b []).field 0) l :=
  ⟨b, [], 0, _, by rw [Ptr.field_loc], h, by simp, fun k hk => by simp⟩

/-- The storage pointer of a string object is the same in a memory where its block holds the same value. -/
theorem stringData_of_val {m m' : Mem} {b : Nat} {p : List Nat} {d : Ptr} (h : m'.val b = m.val b) :
    stringData m' (.loc b p) d ↔ stringData m (.loc b p) d := by
  unfold stringData; rw [Ptr.field_loc, Mem.read_of_val_eq h]

/-- A string object in block `p` stays when the blocks that satisfy `P` keep their values and `P` holds for `p` and
its storage. -/
theorem string_keep {M M' : Mem} {p : Nat} {cs : List (BitVec 8)} (h : stringAt 64 M (.loc p []) cs) (hwf : M.wf)
    (P : Nat → Prop) (hp : P p) (hd : ∀ d b, stringData M (.loc p []) d → d.block = some b → P b)
    (hf : ∀ b, b < M.next → P b → M'.val b = M.val b) : stringAt 64 M' (.loc p []) cs := by
  obtain ⟨pb, pp, he, hlt⟩ := stringAt_blk_lt h hwf
  simp only [Ptr.loc.injEq] at he
  obtain ⟨b', hd', hv'⟩ := stringAt_data h
  refine stringAt_congr h (Mem.read_of_val_eq (hf p (by cxx_omega) hp)) (fun d b hdd hb => hf b ?_ (hd d b hdd hb))
  rw [stringData_unique hdd hd'] at hb
  simp [Ptr.block] at hb
  subst hb
  exact Mem.blk_lt_of_val hwf hv'

/-- `~string()` of the string object in block `p` and the free of `p`: only `p` and the string's storage change. -/
theorem string_dtor_free {M : Mem} {p : Nat} {cs : List (BitVec 8)} (h : stringAt 64 M (.loc p []) cs) (hwf : M.wf)
    (Q : Mem → Prop) (E : Exn → Mem → Prop)
    (hK : ∀ M', M'.wf → M'.next = M.next →
      (∀ b, b ≠ p → (∀ d, stringData M (.loc p []) d → d.block ≠ some b) → M'.val b = M.val b) → Q M') :
    wp (string.dtor 64 (.loc p [])) (fun _ m' => (m'.val p).isSome = true ∧ Q (m'.deallocate p)) E M := by
  obtain ⟨pb, pp, he, hlt⟩ := stringAt_blk_lt h hwf
  simp only [Ptr.loc.injEq] at he
  have hne : ∀ d, stringData M (.loc p []) d → d.block ≠ some p := fun d hd e => by
    obtain ⟨b', hd', hv'⟩ := stringAt_data h
    obtain ⟨b'', hr, _⟩ := id h
    rw [stringData_unique hd hd'] at e
    simp [Ptr.block] at e
    subst e
    simp [Mem.read_loc, hv'] at hr
  obtain ⟨b'', hr, _⟩ := id h
  refine wp_string_dtor h hwf _ _ (fun M' hk _ hn' => ⟨?_, hK _ (Mem.wf_deallocate hk.wf (by cxx_omega))
    (by simp [hn']) (fun b hb hd => by rw [Mem.val_deallocate_ne hb, hk.val_of_next_eq hwf hn' b hd])⟩)
  rw [hk.val_of_next_eq hwf hn' p hne]
  exact Mem.val_isSome_of_read hr

end Strings
