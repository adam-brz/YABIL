/-
Proof about the output of a BigInt to a stream (libs/bigint/src/io.cpp:12, `out << bigint.to_str()`), for 64- and
32-bit limbs: on a string stream, the decimal text of the number is appended, padded on the left with the stream's fill
up to its width, which is then reset.
-/
import Gen.Bigint
import CxxTactic
import ToStringPow2Proofs

open Cxx CxxStd
namespace StreamProofs
open BigIntBasics Limbs ToString10Proofs ToStringPow2Proofs

/-- **`operator<<(std::ostream &out, const BigInt &bigint)`** (`io.cpp:12`) on a string stream `out` holding `cs`: for a
canonical `bigint`, `out` gets the decimal text of its value (a `-` then the digits for a negative one), padded on the
left with the fill up to the width, which is reset to 0; the call returns `out`, and below `m.next` only the stream's
block changes. -/
theorem operator_shl_stream_correct (ob : Nat) (op : List Nat) (nb : Nat) (np : List Nat) (xs : List (BitVec W))
    (s : BitVec 8) (cs : List (BitVec 8)) (base : Nat) (fill : BitVec 8) (width : Nat) (m : Mem) (hwf : m.wf)
    (hout : sstreamAt m (.loc ob op) cs base fill width) (hx : bigIntAt m nb np xs s) (hw : WellFormed xs s)
    (hlx : xs.length < 2 ^ 50)
    (hlit : m.read Cpp.string_literal_4907F150260F32CE = some (.array [.bv 8 48, .bv 8 0]))
    (hlen : cs.length + max width (string.decimal (toInt xs s)).length < 2 ^ 64) :
    wpOk (Cpp.yabil.bigint.«operator<<» (.loc ob op) (.loc nb np)) (fun r m' => r = .loc ob op ∧
      sstreamAt m' (.loc ob op) (cs ++ List.replicate (width - (string.decimal (toInt xs s)).length) fill ++
        string.decimal (toInt xs s)) base fill 0 ∧
      m'.wf ∧ m.next ≤ m'.next ∧ (∀ b, b < m.next → b ≠ ob → m'.val b = m.val b)) m := by
  cxx_vcgen [Cpp.yabil.bigint.«operator<<»]
  have hob : ob < m.next := by obtain ⟨_, _, hr, _⟩ := hout; exact Mem.blk_lt_of_read hwf hr
  have hnb : nb < m.next := Mem.blk_lt_of_read hwf hx.2
  have hfrA : ∀ (v : Val) b, b < m.next → (m.allocate v).val b = m.val b := fun v b hb => by
    simp [Mem.val_allocate, show b ≠ m.next by cxx_omega]
  have hlitA : ∀ v, (m.allocate v).read Cpp.string_literal_4907F150260F32CE = some (.array [.bv 8 48, .bv 8 0]) := by
    intro v
    obtain ⟨lb, lp, hL⟩ : ∃ lb lp, Cpp.string_literal_4907F150260F32CE = Ptr.loc lb lp := ⟨_, _, rfl⟩
    rw [hL] at hlit ⊢
    rw [Mem.read_of_val_eq (hfrA v lb (Mem.blk_lt_of_read hwf hlit))]; exact hlit
  refine wp_consequence (fun _ m1 h => ?_) (fun _ _ h => h.elim)
    (to_str_correct nb np xs s 10 (by decide) (by decide) m.next [] _ _ (Mem.wf_allocate hwf _)
      (bigIntAt_congr hx (hfrA _ _ hnb) (fun d hd b hb => hfrA _ _ (vectorData_blk_lt hx.1 hd hwf b hb)))
      hw hlx (by simp [Mem.read_loc, Mem.val_allocate]; rfl) (by cxx_omega)
      (fun d hd e => by
        have := vectorData_blk_lt hx.1 ((vectorData_iff (hfrA _ _ hnb) _ d).mp hd) hwf _ e
        cxx_omega)
      (hlitA _))
  rw [toText, ← decimal_sign] at h
  obtain ⟨hs1, hfresh1, hfr1, hwf1, hn1⟩ := h
  simp only [Mem.allocate_next] at hfresh1 hfr1 hn1
  have hm1 : ∀ b, b < m.next → m1.val b = m.val b := fun b hb => by rw [hfr1 b (by cxx_omega) (by cxx_omega), hfrA _ _ hb]
  have hout1 : sstreamAt m1 (.loc ob op) cs base fill width := sstreamAt_frame hout hwf (fun b hb e => hm1 b hb)
  generalize hD : string.decimal (toInt xs s) = D at hs1 hfresh1 hlen ⊢
  unfold output.string
  rw [wp_bind, wp_string_chars hs1, wp_bind]
  have hlen' : (cs ++ output.padded fill width (output.text D)).length < 2 ^ 64 := by
    simp only [List.length_append, output.padded_length, output.text_length]; cxx_omega
  refine wp_output_put_sstream hout1 _ hlen' _ _ (fun m2 hst2 hcm2 => ?_)
  obtain ⟨hfr2, hwf2, hn2, _, _⟩ := hcm2
  rw [wp_pure]
  have hst : ∀ d b, stringData m1 (.loc m.next []) d → d.block = some b → b ≠ ob := fun d b hd hb => by
    have := hfresh1 d b hd hb; cxx_omega
  have hs2 : stringAt 64 m2 (.loc m.next []) D := stringAt_congr hs1
    (Mem.read_of_val_eq (hfr2 _ (by simp [Ptr.block]; cxx_omega))) (fun d b hd hb => hfr2 b (by
      simp [Ptr.block]; exact Ne.symm (hst d b hd hb)))
  refine wp_string_dtor hs2 (hwf2 hwf1) _ _ (fun m3 hkm3 _ hn3 => ?_)
  have hfr3 := hkm3.val_of_next_eq (hwf2 hwf1) hn3
  have hwf3 := hkm3.wf
  have hd2 : ∀ d, stringData m2 (.loc m.next []) d → stringData m1 (.loc m.next []) d := fun d hd => by
    unfold stringData at hd ⊢
    simp only [Ptr.field_loc] at hd ⊢
    rw [Mem.read_of_val_eq (hfr2 _ (by simp [Ptr.block]; cxx_omega))] at hd; exact hd
  have hm3 : ∀ b, b < m.next + 1 → m3.val b = m2.val b := fun b hb => hfr3 b (fun d hd e => by
    have := hfresh1 d b (hd2 d hd) e; cxx_omega)
  have hpad : output.padded fill width (output.text D) = List.replicate (width - D.length) fill ++ D := by
    simp only [output.padded, output.bytes_text, output.text_length]
  rw [hpad, ← List.append_assoc] at hst2
  have hD3 : ∀ b, b < m.next → (m3.deallocate m.next).val b = m2.val b := fun b hb => by
    simp only [Mem.val_deallocate, show b ≠ m.next by cxx_omega, ite_false]; exact hm3 b (by cxx_omega)
  refine ⟨by rw [hm3 _ (by cxx_omega), hfr2 _ (by simp [Ptr.block]; cxx_omega)]; exact Mem.val_isSome_of_read hs1.choose_spec.1,
    sstreamAt_frame hst2 (hwf2 hwf1) (fun b hb e => by
      simp [Ptr.block] at e; subst e; exact hD3 _ hob),
    Mem.wf_deallocate hwf3 (by cxx_omega), by simp; cxx_omega, fun b hb hne => ?_⟩
  rw [hD3 b hb, hfr2 b (by simp [Ptr.block]; exact Ne.symm hne), hm1 b hb]

end StreamProofs
