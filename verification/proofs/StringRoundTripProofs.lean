/-
The round trip of a number through its text, for 64- and 32-bit limbs: the characters `to_str(base)` writes, the sign
then the digits of the absolute value (`toText`, with `to_str_correct` in ToStringPow2Proofs), read back by `parseSpec`
(`parseSpec_toText`), by `BigInt(str, base)` (`ctor_to_text_correct`), and by the client function
`yabil::verification::round_trip(number, base)` of client.cpp (`round_trip_correct`).
-/
import Gen.Bigint
import CxxTactic
import FromStringBaseProofs
import ToStringPow2Proofs

open Cxx CxxStd
namespace StringRoundTripProofs
open BigIntBasics FromStringBaseProofs FromStringProofs Limbs Strings ToStringAnyProofs ToStringPow2Proofs

/-- A digit's character (`0`-`9`, `a`-`f`) reads back as the digit. -/
theorem digitOf_digitChar : ∀ d : Nat, d < 16 → digitOf (BitVec.ofNat 8 (Nat.digitChar d).toNat) = d := by
  decide

/-- The characters of the digits of `n` are digits of `b`. -/
theorem digits_ok {b : Nat} (hb : 2 ≤ b ∧ b ≤ 16) (n : Nat) : ∀ c ∈ digits b n, digitOk b c = true := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have hc : ∀ d, d < b → digitOk b (BitVec.ofNat 8 (Nat.digitChar d).toNat) = true := fun d hd => by
      simp only [digitOk, digitOf_digitChar d (by cxx_omega), decide_eq_true_eq]; cxx_omega
    by_cases h : n < b
    · rw [digits_of_lt h]; simpa using hc n h
    · rw [digits_of_le (by cxx_omega) (by cxx_omega)]
      intro c hm
      rcases List.mem_append.mp hm with hm | hm
      · exact ih (n / b) (Nat.div_lt_self (by cxx_omega) (by cxx_omega)) c hm
      · simp at hm; subst hm; exact hc _ (Nat.mod_lt _ (by cxx_omega))

/-- The digits of `n` stand for `n`. -/
theorem digitsValue_digits {b : Nat} (hb : 2 ≤ b ∧ b ≤ 16) (n : Nat) : digitsValue b (digits b n) = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n < b
    · rw [digits_of_lt h]; simp [digitsValue, digitOf_digitChar n (by cxx_omega)]
    · rw [digits_of_le (by cxx_omega) (by cxx_omega), digitsValue_snoc, ih (n / b) (Nat.div_lt_self (by cxx_omega) (by cxx_omega)),
        digitOf_digitChar _ (by have := Nat.mod_lt n (show b > 0 by cxx_omega); cxx_omega)]
      simp only [Int.toNat_natCast]
      exact Nat.div_add_mod' n b

/-- There is at least one digit. -/
theorem digits_ne_nil {b : Nat} (hb : 2 ≤ b) (n : Nat) : digits b n ≠ [] := by
  by_cases h : n < b
  · rw [digits_of_lt h]; simp
  · rw [digits_of_le (by cxx_omega) (by cxx_omega)]; simp

/-- A digit is no sign. -/
theorem not_sign_of_ok {b : Nat} {c : BitVec 8} (h : digitOk b c = true) : c ≠ 45 ∧ c ≠ 43 := by
  have h0 : ∀ c : BitVec 8, c = 45 ∨ c = 43 → digitOf c = -1 := by decide
  simp only [digitOk, decide_eq_true_eq] at h
  refine ⟨fun e => ?_, fun e => ?_⟩ <;> have := h0 c (by simp [e]) <;> cxx_omega

/-- **The characters of `to_str(b)` parse back**: `parseSpec b (toText b xs s)` is the number `xs, s`. -/
theorem parseSpec_toText (b : Nat) (hb : 2 ≤ b ∧ b ≤ 16) (xs : List (BitVec W)) (s : BitVec 8) :
    parseSpec b (toText b xs s) = some (toInt xs s) := by
  unfold toText
  generalize toInt xs s = z
  obtain ⟨c, t, he⟩ := List.exists_cons_of_ne_nil (digits_ne_nil hb.1 z.natAbs)
  have hok := digits_ok hb z.natAbs
  have hval := digitsValue_digits hb z.natAbs
  rw [he] at hok hval
  have hc := not_sign_of_ok (hok c (by simp))
  have hall : (c :: t).all (digitOk b) = true := List.all_eq_true.mpr hok
  by_cases hz : z < 0
  · simp only [hz, ite_true, List.singleton_append, parseSpec, he]
    simp [hall, hval]
    cxx_omega
  · simp only [hz, ite_false, List.nil_append, he, parseSpec, hc.1, hc.2]
    simp [hall, hval]
    cxx_omega

/-- **`BigInt(str, b)` of the characters `to_str(b)` writes is the number again**: for a view of `toText b xs s`
(outside the object `this`), the literals of `check_conversion` as at the start, `this` ends canonical and stands
for `toInt xs s`, in storage of its own, the rest of the block of `this` (the paths disjoint from `tp`) reads the
same, and nothing is thrown. -/
theorem ctor_to_text_correct (b : Nat) (hb2 : 2 ≤ b) (hb16 : b ≤ 16) (xs : List (BitVec W)) (s : BitVec 8)
    (tb : Nat) (tp : List Nat) (str : Ptr) (m : Mem) (hwf : m.wf) (h : viewAt 64 m str (toText b xs s))
    (hlen : (toText b xs s).length < 2 ^ 50) (hl : ConvLits m) (v0 v1 : Val)
    (hthis : m.read (.loc tb tp) = some (.struct [v0, v1])) (hstr : ∀ sb sp, str = .loc sb sp → sb ≠ tb)
    (hsep : ∀ d, viewData m str d → d.block ≠ some tb) :
    wpOk (Cpp.yabil.bigint.BigInt.«ctor(const std::string_view &, unsigned int)» (.loc tb tp) str
      (BitVec.ofNat 32 b)) (fun _ m' => ∃ ys sy, bigIntAt m' tb tp ys sy ∧ WellFormed ys sy ∧
        toInt ys sy = toInt xs s ∧ m'.wf ∧ m.next ≤ m'.next ∧
        (∀ b', b' < m.next → b' ≠ tb → m'.val b' = m.val b') ∧
        (∀ d b', vectorData m' (.loc tb (tp ++ [0])) d → d.block = some b' → m.next ≤ b') ∧
        (∀ q, PathDisjoint tp q → m'.read (.loc tb q) = m.read (.loc tb q))) m := by
  have hbv : (BitVec.ofNat 32 b).toNat = b := Nat.mod_eq_of_lt (by cxx_omega)
  have hp := parseSpec_toText b ⟨hb2, hb16⟩ xs s
  refine wp_consequence (fun _ m' hP => ?_) (fun _ _ hE => ?_)
    (ctor_string_correct tb tp str _ hlen _ (by rw [hbv]; cxx_omega) m hwf h hl v0 v1 hthis hstr hsep)
  · obtain ⟨n, hn, ys, sy, hby, hwy, hty, hrest⟩ := hP
    rw [hbv, hp] at hn
    cases hn
    exact ⟨ys, sy, hby, hwy, hty, hrest⟩
  · rw [hbv, hp] at hE
    exact absurd hE.1 (by simp)

/-- The characters `to_str(b)` writes for a number of fewer than `2^40` limbs are fewer than `2^50`. -/
theorem toText_length_lt (b : Nat) (hb : 2 ≤ b) (xs : List (BitVec W)) (s : BitVec 8) (hxl : xs.length < 2 ^ 40) :
    (toText b xs s).length < 2 ^ 50 := by
  have hd := digits_length_le hb (W * xs.length + 1) (toInt xs s).natAbs (by cxx_omega)
    (by rw [natAbs_toInt]; exact Nat.lt_of_lt_of_le (value_lt xs) (Nat.pow_le_pow_right (by decide) (by cxx_omega)))
  have hW : W ≤ 64 := by decide
  have := Nat.mul_le_mul_right xs.length hW
  unfold toText
  simp only [List.length_append]
  split <;> simp <;> cxx_omega

/-- **`yabil::verification::round_trip(number, base)`** (`BigInt(number.to_str(base), base)`, client.cpp) for a
canonical `number` of fewer than `2^40` limbs and every base from 2 to 16, into the live object at `(rb, rp)`, the
literals of `to_string` and `check_conversion` as at the start: the result is canonical and stands for the same
integer as `number`, in storage of its own, and nothing is thrown; the temporary string and view are freed, no
block below `m.next` other than `rb` changes, and the rest of `rb` (the paths disjoint from `rp`) reads the same. -/
theorem round_trip_correct (nb : Nat) (np : List Nat) (xs : List (BitVec W)) (s : BitVec 8) (b : Nat)
    (hb2 : 2 ≤ b) (hb16 : b ≤ 16) (rb : Nat) (rp : List Nat) (v0 v1 : Val) (m : Mem) (hwf : m.wf)
    (hx : bigIntAt m nb np xs s) (hw : WellFormed xs s) (hxl : xs.length < 2 ^ 40)
    (hret : m.read (.loc rb rp) = some (.struct [v0, v1]))
    (hlit : m.read Cpp.string_literal_4907F150260F32CE = some (.array [.bv 8 48, .bv 8 0])) (hl : ConvLits m) :
    wpOk (Cpp.yabil.verification.round_trip (.loc nb np) (BitVec.ofNat 32 b) (.loc rb rp))
      (fun _ m' => ∃ ys sy, bigIntAt m' rb rp ys sy ∧ WellFormed ys sy ∧ toInt ys sy = toInt xs s ∧ m'.wf ∧
        m.next ≤ m'.next ∧ (∀ b', b' < m.next → b' ≠ rb → m'.val b' = m.val b') ∧
        (∀ d b', vectorData m' (.loc rb (rp ++ [0])) d → d.block = some b' → m.next ≤ b') ∧
        (∀ q, PathDisjoint rp q → m'.read (.loc rb q) = m.read (.loc rb q))) m := by
  have hnb : nb < m.next := Mem.blk_lt_of_read hwf hx.2
  have hrbm : rb < m.next := Mem.blk_lt_of_read hwf hret
  have hz : Cpp.string_literal_4907F150260F32CE.memoryBlock < m.next := by
    rw [Cpp.string_literal_4907F150260F32CE.eq_loc] at hlit; exact Mem.blk_lt_of_read hwf hlit
  have hc1 : Cpp.string_literal_82683723CC06759E.memoryBlock < m.next := Mem.blk_lt_of_read hwf hl.1
  have hc2 : Cpp.string_literal_C0D00CC892FF84B.memoryBlock < m.next := Mem.blk_lt_of_read hwf hl.2
  unfold Cpp.yabil.verification.round_trip
  simp only [wpOk, wp_bind, wp_alloc, wp_onThrow, Mem.allocate_next]
  -- The view at `m.next` and the string at `m.next + 1`.
  generalize hA : (m.allocate CppClass.std.string_view_i8.indeterminate).allocate
    CppClass.std.string_i8.indeterminate = A
  have hAn : A.next = m.next + 1 + 1 := by rw [← hA]; simp
  have hAwf : A.wf := by rw [← hA]; exact Mem.wf_allocate (Mem.wf_allocate hwf _) _
  have hAv : ∀ b', b' < m.next → A.val b' = m.val b' := fun b' hb' => by
    rw [← hA, alloc_val _ _ b' (by simp; cxx_omega), alloc_val _ _ b' hb']
  -- `number.to_str(base)` into the string.
  refine wp_consequence (fun _ M1 hB => ?_) (fun _ _ h => h.elim)
    (to_str_correct nb np xs s b hb2 hb16 (m.next + 1) [] [Val.indeterminate, Val.indeterminate] A hAwf
      (bigIntAt_frame hx hwf hAv) hw (by cxx_omega) (by rw [← hA]; simp [Mem.read_loc, Mem.val_allocate]; rfl)
      (by cxx_omega)
      (fun d hd e => by
        have := vectorData_blk_lt hx.1 ((vectorData_iff (hAv nb hnb) _ d).mp hd) hwf _ e
        cxx_omega)
      (by rw [Cpp.string_literal_4907F150260F32CE.eq_loc, Mem.read_of_val_eq (hAv _ hz),
        ← Cpp.string_literal_4907F150260F32CE.eq_loc]; exact hlit))
  obtain ⟨hs1, hfresh1, hfr1, hwf1, hn1⟩ := hB
  have hM1 : ∀ b', b' < m.next → M1.val b' = m.val b' := fun b' hb' => by
    rw [hfr1 b' (by cxx_omega) (by cxx_omega), hAv b' hb']
  obtain ⟨b0, hd0, hv0⟩ := stringAt_data hs1
  have hb0 : A.next ≤ b0 := hfresh1 _ b0 hd0 rfl
  have hb0' : b0 < M1.next := Mem.blk_lt_of_val hwf1 hv0
  -- `std::string_view(str)` in the view.
  refine wp_string_view_ctor_string hwf1
    (by rw [Mem.read_of_val_eq (hfr1 _ (by cxx_omega) (by cxx_omega)), ← hA]; simp [Mem.read_loc, Mem.val_allocate]; rfl)
    hs1 (fun pb pp ob op h1 h2 => Or.inl (by simp only [Ptr.loc.injEq] at h1 h2; cxx_omega))
    (fun d hd e => by
      obtain ⟨c, rfl, _⟩ := stringAt_data_eq hs1 hd
      simp [Ptr.block] at e; have := hfresh1 _ c hd (by simp [Ptr.block]); cxx_omega)
    _ _ (fun M2 hv2 hs2 hd2 hcM2 => ?_)
  have hwf2 := hcM2.wf hwf1
  have hn2 := hcM2.next_eq
  have hfr2 := hcM2.val_lt
  have hM2 : ∀ b', b' < M1.next → b' ≠ m.next → M2.val b' = M1.val b' := fun b' hb' hne =>
    hfr2 b' hb' (by simp [Ptr.block]; cxx_omega)
  -- `BigInt(view, base)` into `ret`.
  refine wp_consequence (fun _ M3 hP => ?_) (fun _ _ h => h.elim)
    (ctor_to_text_correct b hb2 hb16 xs s rb rp (.loc m.next []) M2 hwf2 hv2 (toText_length_lt b hb2 xs s hxl)
      (convLits_of_val hl (by rw [hM2 _ (by cxx_omega) (by cxx_omega), hM1 _ hc1])
        (by rw [hM2 _ (by cxx_omega) (by cxx_omega), hM1 _ hc2]))
      v0 v1 (by rw [Mem.read_of_val_eq (hM2 _ (by cxx_omega) (by cxx_omega)), Mem.read_of_val_eq (hM1 _ hrbm)]; exact hret)
      (fun sb sp e => by simp only [Ptr.loc.injEq] at e; cxx_omega)
      (fun d hd e => by
        rw [viewData_unique hd (hd2 _ hd0).2] at e; simp [Ptr.block] at e; cxx_omega))
  obtain ⟨ys, sy, hby, hwy, hty, hwf3, hn3, hfr3, hst3, hp3⟩ := hP
  have hM3 : ∀ b', b' < M2.next → b' ≠ rb → M3.val b' = M2.val b' := hfr3
  -- `~string_view` (nothing to do), `~string()` and the frees of the two blocks.
  simp only [wp_bind, wp_free_loc, wp_pure]
  have hvd := (hd2 _ hd0).2
  unfold viewData at hvd
  rw [Ptr.field_loc] at hvd
  refine ⟨by rw [hM3 _ (by cxx_omega) (by cxx_omega)]; exact Mem.val_isSome_of_read hvd, ?_⟩
  have hdS : ∀ d, stringData M2 (.loc (m.next + 1) []) d → d = .loc b0 [0] := fun d hd =>
    stringData_unique hd (hd2 _ hd0).1
  have hM3d : ∀ b', b' < M2.next → b' ≠ rb → b' ≠ m.next → (M3.deallocate m.next).val b' = M2.val b' :=
    fun b' h1 h2 h3 => by rw [Mem.val_deallocate_ne h3, hM3 _ h1 h2]
  have hs3 : stringAt 64 (M3.deallocate m.next) (.loc (m.next + 1) []) (toText b xs s) :=
    stringAt_congr hs2 (Mem.read_of_val_eq (hM3d _ (by cxx_omega) (by cxx_omega) (by cxx_omega)))
      (fun d c hd e => by
        rw [hdS d hd] at e; simp [Ptr.block] at e; subst e
        exact hM3d _ (by cxx_omega) (by cxx_omega) (by cxx_omega))
  have hdS' : ∀ d, stringData (M3.deallocate m.next) (.loc (m.next + 1) []) d → d = .loc b0 [0] := fun d hd =>
    hdS d ((stringData_of_val (hM3d _ (by cxx_omega) (by cxx_omega) (by cxx_omega))).mp hd)
  refine wp_string_dtor hs3 (Mem.wf_deallocate hwf3 (by cxx_omega)) _ _ (fun M4 hkM4 _ hn4 => ?_)
  have hfr4 := hkM4.val_of_next_eq (Mem.wf_deallocate hwf3 (by cxx_omega)) hn4
  have hwf4 := hkM4.wf
  have hM4 : ∀ b', b' ≠ b0 → M4.val b' = (M3.deallocate m.next).val b' := fun b' hb' =>
    hfr4 b' (fun d hd e => by rw [hdS' d hd] at e; simp [Ptr.block] at e; cxx_omega)
  have hM5 : ∀ b', b' ≠ m.next + 1 → b' ≠ b0 → b' ≠ m.next → (M4.deallocate (m.next + 1)).val b' = M3.val b' :=
    fun b' h1 h2 h3 => by rw [Mem.val_deallocate_ne h1, hM4 _ h2, Mem.val_deallocate_ne h3]
  have hn45 : (M4.deallocate (m.next + 1)).next = M3.next := by simp [hn4]
  obtain ⟨_, hr2, _⟩ := id hs2
  refine ⟨by rw [hM4 _ (by cxx_omega), hM3d _ (by cxx_omega) (by cxx_omega) (by cxx_omega)]; exact Mem.val_isSome_of_read hr2,
    ys, sy, bigIntAt_congr hby (hM5 _ (by cxx_omega) (by cxx_omega) (by cxx_omega)) (fun d hd c hc => by
      have := hst3 d c hd hc
      exact hM5 _ (by cxx_omega) (by cxx_omega) (by cxx_omega)), hwy, hty,
    Mem.wf_deallocate hwf4 (by rw [hn4]; simp; cxx_omega), by rw [hn45]; cxx_omega, fun b' hb' hne => ?_,
    fun d c hd hc => ?_, fun q hq => ?_⟩
  · rw [hM5 _ (by cxx_omega) (by cxx_omega) (by cxx_omega), hM3 _ (by cxx_omega) hne, hM2 _ (by cxx_omega) (by cxx_omega), hM1 _ hb']
  · have := hst3 d c ((vectorData_iff (hM5 _ (by cxx_omega) (by cxx_omega) (by cxx_omega)) _ d).mp hd) hc
    cxx_omega
  · rw [Mem.read_of_val_eq (hM5 rb (by cxx_omega) (by cxx_omega) (by cxx_omega)), hp3 q hq,
      Mem.read_of_val_eq (hM2 rb (by cxx_omega) (by cxx_omega)), Mem.read_of_val_eq (hM1 rb hrbm)]

end StringRoundTripProofs
