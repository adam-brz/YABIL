/-
Proofs about the string parsers of libs/bigint/src/impl/StrConversion.cpp, for 64- and 32-bit limbs:
`extract_sign_and_check_digits` (line 75), `from_string_any` (line 222), `from_string_2` (line 257) and
`from_string_16` (line 356), with `get_digit_value` (line 12) and `check_conversion` (line 25) of
libs/bigint/src/StringConversionUtils.cpp.

`parseSpec base cs` is the integer the characters `cs` stand for in `base`, or `none`: `from_string_2_correct` and
`from_string_16_correct` give a canonical result with `toInt = parseSpec base cs` (`Parsed`), or the throw of
`std::invalid_argument` when `parseSpec base cs = none` (`ParseFails`). `fromStringPow2` is the code of both
functions with the base and the window as parameters, checked against each by `rfl`. `from_string_any_correct` gives
`Parsed` as well, or the throw `ParseFailsAny`, in which the catch has destroyed the result; `fromStringAny` is its
code with the limb type's parameters, checked against it by `rfl`.
-/
import Gen.Bigint
import CxxTactic
import AddAssignProofs
import CheckBaseProofs
import OperatorMulProofs
import SignParityProofs

open Cxx CxxStd
namespace FromStringProofs
open AddAssignProofs BigIntBasics CheckBaseProofs CtorProofs Limbs OperatorMulProofs OperatorPlusProofs SignParityProofs
  Strings

/-! ## What a string stands for -/

/-- `std::tolower(static_cast<unsigned char>(c))` in the "C" locale. -/
def lowerCode (c : BitVec 8) : Nat := if ctype.upper c.toNat then c.toNat + 32 else c.toNat

/-- `get_digit_value(std::tolower(static_cast<unsigned char>(c)))`: the value of `0`-`9`, `a`-`f` or `A`-`F`,
else -1. -/
def digitOf (c : BitVec 8) : Int :=
  if 97 ≤ lowerCode c ∧ lowerCode c ≤ 102 then (lowerCode c : Int) - 97 + 10
  else if 48 ≤ lowerCode c ∧ lowerCode c ≤ 57 then (lowerCode c : Int) - 48 else -1

/-- `check_conversion(c, static_cast<unsigned>(digitOf c), base)` does not throw: `c` is a digit of `base`. -/
def digitOk (base : Nat) (c : BitVec 8) : Bool := decide (0 ≤ digitOf c ∧ digitOf c < base)

/-- The number digits stand for in `base`, most significant first. -/
def digitsValue (base : Nat) (ds : List (BitVec 8)) : Nat :=
  ds.foldl (fun acc c => acc * base + (digitOf c).toNat) 0

/-- A leading `-` or `+` (code points 45 and 43). -/
def hasSign (cs : List (BitVec 8)) : Bool := cs.head? == some 45 || cs.head? == some 43

/-- The digits of `cs`: after its sign, if any (`hasSign ? str.substr(1) : str`). -/
def digitsOf (cs : List (BitVec 8)) : List (BitVec 8) := if hasSign cs then cs.drop 1 else cs

/-- The sign byte of `cs`: `Sign::Minus` (1) after a leading `-`, else `Sign::Plus` (0). -/
def signOf (cs : List (BitVec 8)) : BitVec 8 := if cs.head? = some 45 then 1 else 0

/-- `cs` is a number in `base`: a sign, if any, then at least one digit of `base`. -/
def validDigits (base : Nat) (cs : List (BitVec 8)) : Bool :=
  !(digitsOf cs).isEmpty && (digitsOf cs).all (digitOk base)

/-- The number `str` stands for in `base`, as documented: an optional `+` or `-`, then at least one digit (`0`-`9`,
`a`-`f` or `A`-`F`, below `base`); the empty string is 0. `none`: invalid. -/
def parseSpec (base : Nat) : List (BitVec 8) → Option Int
  | [] => some 0
  | first :: rest =>
    let digits := if first = 45 ∨ first = 43 then rest else first :: rest
    if digits = [] then none
    else if digits.all (digitOk base) then some ((if first = 45 then -1 else 1) * (digitsValue base digits : Int))
    else none

/-- `parseSpec` of a nonempty string: the signed value of its digits when they are valid. -/
theorem parseSpec_eq (base : Nat) (cs : List (BitVec 8)) (hne : cs ≠ []) :
    parseSpec base cs = if validDigits base cs then
      some ((if signOf cs = 1 then -1 else 1) * (digitsValue base (digitsOf cs) : Int)) else none := by
  obtain ⟨c, rest, rfl⟩ := List.exists_cons_of_ne_nil hne
  have hs : (hasSign (c :: rest) = true) ↔ (c = 45 ∨ c = 43) := by simp [hasSign]
  have hd : digitsOf (c :: rest) = if c = 45 ∨ c = 43 then rest else c :: rest := by
    by_cases hc : c = 45 ∨ c = 43
    · simp only [digitsOf, hs.mpr hc, hc, ite_true, List.drop_succ_cons, List.drop_zero]
    · simp only [digitsOf, hc, ite_false]; rw [ite_eq_right_iff.mpr (fun h => absurd (hs.mp h) hc)]
  have hsg : signOf (c :: rest) = if c = 45 then 1 else 0 := by simp [signOf]
  simp only [parseSpec, validDigits, hd, hsg]
  generalize (if c = 45 ∨ c = 43 then rest else c :: rest) = ds
  by_cases h45 : c = 45 <;> cases ds <;> simp [h45]

/-! ## `get_digit_value` and `check_conversion` -/

/-- The bytes of `"Cannot convert character: "`. -/
def cannotConvert : List (BitVec 8) :=
  [67, 97, 110, 110, 111, 116, 32, 99, 111, 110, 118, 101, 114, 116, 32, 99, 104, 97, 114, 97, 99, 116, 101, 114, 58,
    32]

/-- The bytes of `" to number of base: "`. -/
def toNumberOfBase : List (BitVec 8) :=
  [32, 116, 111, 32, 110, 117, 109, 98, 101, 114, 32, 111, 102, 32, 98, 97, 115, 101, 58, 32]

/-- The two literals of `check_conversion`'s message, as at the start of the program. -/
def ConvLits (m : Mem) : Prop :=
  m.read Cpp.string_literal_82683723CC06759E = some (.array ((cannotConvert ++ [0]).map Storable.toVal)) ∧
  m.read Cpp.string_literal_C0D00CC892FF84B = some (.array ((toNumberOfBase ++ [0]).map Storable.toVal))

/-- `ConvLits` holds in `Cpp.initialMem impl`, the memory the program starts with, on every implementation `impl`. -/
theorem convLits_initial (impl : Implementation) : ConvLits (Cpp.initialMem impl) := by
  simp only [ConvLits, Cpp.string_literal_82683723CC06759E.eq_loc, Cpp.string_literal_C0D00CC892FF84B.eq_loc]
  simp [Cpp.initialMem, Mem.read_loc, cannotConvert, toNumberOfBase]

/-- **`get_digit_value(std::tolower(c))`** of an `unsigned char` `c`: `digitOf c`, the memory unchanged. -/
theorem get_digit_value_lower (c : BitVec 8) (m : Mem) :
    wpOk (Cpp.yabil.bigint.get_digit_value (if ctype.upper c.toNat = true then c.setWidth 32 + 32 else c.setWidth 32))
      (fun r m' => m' = m ∧ r = BitVec.ofInt 32 (digitOf c)) m := by
  cxx_vcgen [Cpp.yabil.bigint.get_digit_value]
  revert c
  decide +kernel

/-- `check_conversion(c, digitOf c, base)` decides `digitOk`: it throws exactly for a character that is not a
digit of `base`. -/
theorem ule_digitOf (c : BitVec 8) (base : BitVec 32) :
    BitVec.ule base (BitVec.ofInt 32 (digitOf c)) = !digitOk base.toNat c := by
  have hd : digitOf c = -1 ∨ (0 ≤ digitOf c ∧ digitOf c ≤ 15) := by
    have : ∀ c : BitVec 8, digitOf c = -1 ∨ (0 ≤ digitOf c ∧ digitOf c ≤ 15) := by decide
    exact this c
  have hb := base.isLt
  rcases hd with h | h
  · have h1 : (BitVec.ofInt 32 (-1)).toNat = 4294967295 := by decide
    rw [h]; simp only [BitVec.ule, h1, digitOk, h]; simp; cxx_omega
  · have : (BitVec.ofInt 32 (digitOf c)).toNat = (digitOf c).toNat := by
      rw [BitVec.toNat_ofInt]; cxx_omega
    simp only [BitVec.ule, this, digitOk]
    rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]; cxx_omega

/-- **`check_conversion(c, converted, base)`** for a digit of `base`: nothing. -/
theorem check_conversion_ok (c : BitVec 8) (base : BitVec 32) (hc : digitOk base.toNat c = true) (m : Mem)
    (Q : Unit → Mem → Prop) (E : Exn → Mem → Prop) (hq : Q () m) :
    wp (Cpp.yabil.bigint.check_conversion c (BitVec.ofInt 32 (digitOf c)) base) Q E m := by
  unfold Cpp.yabil.bigint.check_conversion
  rw [ule_digitOf, hc]
  simpa using hq

/-! ### The throw of `check_conversion` -/

/-- A string whose object and storage blocks keep their values keeps its characters and its storage. -/
theorem string_keep' {M M' : Mem} {p s : Nat} {cs : List (BitVec 8)} (h : stringAt 64 M (.loc p []) cs)
    (hs : stringData M (.loc p []) (.loc s [0])) (hp : M'.val p = M.val p) (hsv : M'.val s = M.val s) :
    stringAt 64 M' (.loc p []) cs ∧ stringData M' (.loc p []) (.loc s [0]) :=
  ⟨stringAt_congr h (Mem.read_of_val_eq hp) (fun d b hd hb => by
    rw [stringData_unique hd hs] at hb; simp [Ptr.block] at hb; subst hb; exact hsv),
   (stringData_of_val hp).mpr hs⟩

/-- The storage block of a string a spec made: from `lo` on, below the memory's `next`. -/
theorem string_store {M : Mem} {p lo : Nat} {cs : List (BitVec 8)} (h : stringAt 64 M (.loc p []) cs) (hwf : M.wf)
    (hf : ∀ d b, stringData M (.loc p []) d → d.block = some b → lo ≤ b) :
    ∃ s, stringData M (.loc p []) (.loc s [0]) ∧ lo ≤ s ∧ s < M.next := by
  obtain ⟨s, hs, hv⟩ := stringAt_data h
  exact ⟨s, hs, hf _ s hs rfl, Mem.blk_lt_of_val hwf hv⟩

/-- `~string()` and the free of the string object in block `p` with storage `s`: only `p` and `s` change. -/
theorem string_dtor_free' {M : Mem} {p s : Nat} {cs : List (BitVec 8)} (h : stringAt 64 M (.loc p []) cs)
    (hwf : M.wf) (hs : stringData M (.loc p []) (.loc s [0])) (Q : Mem → Prop) (E : Exn → Mem → Prop)
    (hK : ∀ M', M'.wf → M'.next = M.next → (∀ b, b ≠ p → b ≠ s → M'.val b = M.val b) → Q M') :
    wp (string.dtor 64 (.loc p [])) (fun _ m' => (m'.val p).isSome = true ∧ Q (m'.deallocate p)) E M :=
  string_dtor_free h hwf Q E fun M' h1 h2 h3 => hK M' h1 h2 fun b hp hb => h3 b hp fun d hd e => hb (by
    rw [stringData_unique hd hs] at e; simpa [Ptr.block] using e.symm)

/-- `~string()` of the string object in block `p` with storage `s`, before the free of `p`: only `s` changes. -/
theorem string_dtor_then {M : Mem} {p s : Nat} {cs : List (BitVec 8)} (h : stringAt 64 M (.loc p []) cs)
    (hwf : M.wf) (hs : stringData M (.loc p []) (.loc s [0])) (R : Mem → Prop) (E : Exn → Mem → Prop)
    (hK : ∀ M', M'.wf → M'.next = M.next → (∀ b, b ≠ s → M'.val b = M.val b) → R M') :
    wp (string.dtor 64 (.loc p [])) (fun _ m' => (m'.val p).isSome = true ∧ R m') E M := by
  have hne : ∀ d, stringData M (.loc p []) d → d.block ≠ some p := fun d hd e => by
    obtain ⟨b', hd', hv'⟩ := stringAt_data h
    obtain ⟨b'', hr, _⟩ := id h
    rw [stringData_unique hd hd'] at e
    simp [Ptr.block] at e
    subst e
    simp [Mem.read_loc, hv'] at hr
  obtain ⟨b'', hr, _⟩ := id h
  have hfs : ∀ b, b ≠ s → ∀ d, stringData M (.loc p []) d → d.block ≠ some b := fun b hb d hd e => hb (by
    rw [stringData_unique hd hs] at e; simpa [Ptr.block] using e.symm)
  refine wp_string_dtor h hwf _ _ (fun M' hk _ hn' => ⟨?_, hK M' hk.wf hn' (fun b hb =>
    hk.val_of_next_eq hwf hn' b (hfs b hb))⟩)
  rw [hk.val_of_next_eq hwf hn' p hne]
  exact Mem.val_isSome_of_read hr

/-- **`check_conversion(c, digitOf c, base)`** for a character that is not a digit of `base` throws an exception of
type `std::invalid_argument` (the code builds its message, `"Cannot convert character: " + std::string(1, c) +
" to number of base: " + std::to_string(base)`, in five strings and destroys them on the way out; the theorem states
only the type). -/
theorem check_conversion_throws (c : BitVec 8) (base : BitVec 32) (hc : digitOk base.toNat c = false) (m : Mem)
    (hwf : m.wf) (hl : ConvLits m) (Q : Unit → Mem → Prop) (E : Exn → Mem → Prop)
    (hE : ∀ e M', ThrowsBase m e M' → E e M') :
    wp (Cpp.yabil.bigint.check_conversion c (BitVec.ofInt 32 (digitOf c)) base) Q E m := by
  unfold Cpp.yabil.bigint.check_conversion
  rw [ule_digitOf, hc]
  simp only [Bool.not_false, ite_true, wp_bind, wp_alloc, Mem.allocate_next]
  have hcc : Cpp.string_literal_82683723CC06759E.memoryBlock < m.next := Mem.blk_lt_of_read hwf hl.1
  have htn : Cpp.string_literal_C0D00CC892FF84B.memoryBlock < m.next := Mem.blk_lt_of_read hwf hl.2
  -- `__t1` (the exception) at `m.next`, the strings `__t2` to `__t5` after it.
  have hM4 : ∀ b, b < m.next → (((((m.allocate CppClass.std.invalid_argument.indeterminate).allocate
      CppClass.std.string_i8.indeterminate).allocate CppClass.std.string_i8.indeterminate).allocate
      CppClass.std.string_i8.indeterminate).allocate CppClass.std.string_i8.indeterminate).val b = m.val b :=
    fun b hb => by
      rw [alloc_val _ _ b (by simp [Mem.allocate_next]; cxx_omega), alloc_val _ _ b (by simp [Mem.allocate_next]; cxx_omega),
        alloc_val _ _ b (by simp [Mem.allocate_next]; cxx_omega), alloc_val _ _ b (by simp [Mem.allocate_next]; cxx_omega),
        alloc_val _ _ b hb]
  have hwf4 := Mem.wf_allocate (Mem.wf_allocate (Mem.wf_allocate (Mem.wf_allocate (Mem.wf_allocate hwf
    CppClass.std.invalid_argument.indeterminate) CppClass.std.string_i8.indeterminate)
    CppClass.std.string_i8.indeterminate) CppClass.std.string_i8.indeterminate) CppClass.std.string_i8.indeterminate
  have hr : ∀ k, k < 5 → ∃ v, (((((m.allocate CppClass.std.invalid_argument.indeterminate).allocate
      CppClass.std.string_i8.indeterminate).allocate CppClass.std.string_i8.indeterminate).allocate
      CppClass.std.string_i8.indeterminate).allocate CppClass.std.string_i8.indeterminate).read
      (.loc (m.next + k) []) = some v := fun k hk => by
    rcases (by cxx_omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) with rfl | rfl | rfl | rfl | rfl <;>
      simp [Mem.read_loc, Mem.val_allocate, Mem.allocate_next]
  have hn4 : (((((m.allocate CppClass.std.invalid_argument.indeterminate).allocate
      CppClass.std.string_i8.indeterminate).allocate CppClass.std.string_i8.indeterminate).allocate
      CppClass.std.string_i8.indeterminate).allocate CppClass.std.string_i8.indeterminate).next = m.next + 5 := by
    simp [Mem.allocate_next]
  generalize (((((m.allocate CppClass.std.invalid_argument.indeterminate).allocate
      CppClass.std.string_i8.indeterminate).allocate CppClass.std.string_i8.indeterminate).allocate
      CppClass.std.string_i8.indeterminate).allocate CppClass.std.string_i8.indeterminate) = M4 at hM4 hwf4 hr hn4 ⊢
  simp only [Nat.add_assoc, Nat.reduceAdd] at hr ⊢
  obtain ⟨v5, hr5⟩ := hr 4 (by cxx_omega)
  obtain ⟨v4, hr4⟩ := hr 3 (by cxx_omega)
  obtain ⟨v3, hr3⟩ := hr 2 (by cxx_omega)
  obtain ⟨v2, hr2⟩ := hr 1 (by cxx_omega)
  obtain ⟨v1, hr1⟩ := hr 0 (by cxx_omega)
  simp only [Nat.add_zero] at hr1
  -- `std::string(1, c)` into `__t5`.
  rw [wp_onThrow]
  refine wp_string_ctor_n_char hwf4 hr5 (1#64) (by decide) c _ _ (fun A hs5 hkA hdA _ => ?_)
  have hwfA := hkA.wf
  have hnA := hkA.next_le
  have hfrA := hkA.val
  obtain ⟨s5, hd5, hs5l, hs5h⟩ := string_store hs5 hwfA hdA
  have hA : ∀ b, b < m.next + 5 → b ≠ m.next + 4 → A.val b = M4.val b := fun b hb hne =>
    hfrA b (by cxx_omega) (by simp [Ptr.block]; cxx_omega)
  -- `"Cannot convert character: " + __t5` into `__t4`.
  refine wp_string_cstr_concat hwfA (by rw [Mem.read_of_val_eq (hA _ (by cxx_omega) (by cxx_omega))]; exact hr4)
    (arrayAt_lit ((Mem.read_of_val_eq (show A.val Cpp.string_literal_82683723CC06759E.memoryBlock = m.val Cpp.string_literal_82683723CC06759E.memoryBlock by
      rw [hA _ (by cxx_omega) (by cxx_omega), hM4 _ hcc])).trans hl.1))
    (by decide) hs5 (fun pb pp ob op h1 h2 => Or.inl (by simp only [Ptr.loc.injEq] at h1 h2; cxx_omega))
    (fun e he h => by rw [stringData_unique he hd5] at h; simp [Ptr.block] at h; cxx_omega)
    (by simp [cannotConvert]) _ _ (fun B hs4 hs5B hkB hdB _ => ?_)
  have hwfB := hkB.wf
  have hnB := hkB.next_le
  have hfrB := hkB.val
  obtain ⟨s4, hd4, hs4l, hs4h⟩ := string_store hs4 hwfB hdB
  have hB : ∀ b, b < A.next → b ≠ m.next + 3 → B.val b = A.val b := fun b hb hne =>
    hfrB b hb (by simp [Ptr.block]; cxx_omega)
  have hd5B : stringData B (.loc (m.next + 4) []) (.loc s5 [0]) :=
    (stringData_of_val (hB _ (by cxx_omega) (by cxx_omega))).mpr hd5
  -- `__t4 + " to number of base: "` into `__t3`.
  refine wp_string_concat_cstr hwfB
    (by rw [Mem.read_of_val_eq (hB _ (by cxx_omega) (by cxx_omega)), Mem.read_of_val_eq (hA _ (by cxx_omega) (by cxx_omega))]
        exact hr3) hs4
    (arrayAt_lit ((Mem.read_of_val_eq (show B.val Cpp.string_literal_C0D00CC892FF84B.memoryBlock = m.val Cpp.string_literal_C0D00CC892FF84B.memoryBlock by
      rw [hB _ (by cxx_omega) (by cxx_omega), hA _ (by cxx_omega) (by cxx_omega), hM4 _ htn])).trans hl.2))
    (by decide) (fun pb pp ob op h1 h2 => Or.inl (by simp only [Ptr.loc.injEq] at h1 h2; cxx_omega))
    (fun e he h => by rw [stringData_unique he hd4] at h; simp [Ptr.block] at h; cxx_omega)
    (by simp [cannotConvert, toNumberOfBase]) _ _ (fun C hs3 hs4C hkC hdC _ => ?_)
  have hwfC := hkC.wf
  have hnC := hkC.next_le
  have hfrC := hkC.val
  obtain ⟨s3, hd3, hs3l, hs3h⟩ := string_store hs3 hwfC hdC
  have hC : ∀ b, b < B.next → b ≠ m.next + 2 → C.val b = B.val b := fun b hb hne =>
    hfrC b hb (by simp [Ptr.block]; cxx_omega)
  have hd4C : stringData C (.loc (m.next + 3) []) (.loc s4 [0]) :=
    (stringData_of_val (hC _ (by cxx_omega) (by cxx_omega))).mpr hd4
  -- `std::to_string(base)` into `__t6`, a block of its own.
  have hwfC' := Mem.wf_allocate hwfC CppClass.std.string_i8.indeterminate
  refine wp_string_to_string_unsigned hwfC' (by simp [Mem.read_loc, Mem.val_allocate]; rfl) base (by decide) _ _
    (fun D hs6 hkD hdD _ => ?_)
  have hwfD := hkD.wf
  have hnD := hkD.next_le
  have hfrD := hkD.val
  simp only [Mem.allocate_next] at hnD hfrD hdD
  obtain ⟨s6, hd6, hs6l, hs6h⟩ := string_store hs6 hwfD hdD
  have hD : ∀ b, b < C.next → D.val b = C.val b := fun b hb => by
    rw [hfrD b (by cxx_omega) (by simp [Ptr.block]; cxx_omega), alloc_val _ _ b hb]
  -- `__t3 + __t6` into `__t2`.
  refine wp_string_concat hwfD
    (by rw [Mem.read_of_val_eq (hD _ (by cxx_omega)), Mem.read_of_val_eq (hC _ (by cxx_omega) (by cxx_omega)),
        Mem.read_of_val_eq (hB _ (by cxx_omega) (by cxx_omega)), Mem.read_of_val_eq (hA _ (by cxx_omega) (by cxx_omega))]
        exact hr2)
    ((string_keep' hs3 hd3 (hD _ (by cxx_omega)) (hD _ (by cxx_omega))).1) hs6
    (fun pb pp ob op h1 h2 => Or.inl (by simp only [Ptr.loc.injEq] at h1 h2; cxx_omega))
    (fun pb pp ob op h1 h2 => Or.inl (by simp only [Ptr.loc.injEq] at h1 h2; cxx_omega))
    (fun e he h => by
      rw [stringData_unique he (string_keep' hs3 hd3 (hD _ (by cxx_omega)) (hD _ (by cxx_omega))).2] at h
      simp [Ptr.block] at h; cxx_omega)
    (fun e he h => by rw [stringData_unique he hd6] at h; simp [Ptr.block] at h; cxx_omega)
    (by
      have := decimal_length_le (v := 32) (base.toNat : Int) (by simpa using base.isLt)
      simp [cannotConvert, toNumberOfBase]; cxx_omega) _ _
    (fun F hs2 hs3F hs6F hkF hdF _ => ?_)
  have hwfF := hkF.wf
  have hnF := hkF.next_le
  have hfrF := hkF.val
  obtain ⟨s2, hd2, hs2l, hs2h⟩ := string_store hs2 hwfF hdF
  have hF : ∀ b, b < D.next → b ≠ m.next + 1 → F.val b = D.val b := fun b hb hne =>
    hfrF b hb (by simp [Ptr.block]; cxx_omega)
  -- `std::invalid_argument(__t2)` in `__t1`: its characters in a new block `F.next`.
  have hR : ∃ v, F.read (.loc m.next []) = some v := ⟨_, by
    rw [Mem.read_of_val_eq (hF _ (by cxx_omega) (by cxx_omega)), Mem.read_of_val_eq (hD _ (by cxx_omega)),
      Mem.read_of_val_eq (hC _ (by cxx_omega) (by cxx_omega)), Mem.read_of_val_eq (hB _ (by cxx_omega) (by cxx_omega)),
      Mem.read_of_val_eq (hA _ (by cxx_omega) (by cxx_omega))]
    exact hr1⟩
  obtain ⟨vR, hR⟩ := hR
  simp only [wp_stdexcept_ctor_string _ hs2, wp_storeVal]
  obtain ⟨G, hw⟩ := Mem.write_exists (F.allocate (.array (string.charVals
    (cannotConvert ++ [c] ++ toNumberOfBase ++ string.decimal ↑base.toNat)))) m.next []
    (.struct [.ptr ((Ptr.loc F.next []).field 0)]) vR (by rw [alloc_read_old _ _ _ (by cxx_omega)]; exact hR)
  refine ⟨G, hw, ?_⟩
  have hwfG := Mem.wf_write (Mem.wf_allocate hwfF _) hw
  have hnG : G.next = F.next + 1 := by rw [Mem.write_next _ _ _ _ hw]; simp
  have hG : ∀ b, b < F.next → b ≠ m.next → G.val b = F.val b := fun b hb hne => by
    rw [Mem.val_write_other _ _ _ _ _ _ hw (by cxx_omega), alloc_val _ _ b hb]
  -- The five strings, as they are when the exception is thrown.
  have hGF : ∀ b, b < D.next → b ≠ m.next → b ≠ m.next + 1 → G.val b = D.val b := fun b hb h0 h1 => by
    rw [hG b (by cxx_omega) h0, hF b hb h1]
  have hGB : ∀ b, b < B.next → b ≠ m.next → b ≠ m.next + 1 → b ≠ m.next + 2 → G.val b = B.val b :=
    fun b hb h0 h1 h2 => by rw [hGF b (by cxx_omega) h0 h1, hD b (by cxx_omega), hC b hb h2]
  have k2 := string_keep' hs2 hd2 (hG _ (by cxx_omega) (by cxx_omega)) (hG _ (by cxx_omega) (by cxx_omega))
  have k6 := string_keep' hs6F ((stringData_of_val (hF _ (by cxx_omega) (by cxx_omega))).mpr hd6)
    (hG _ (by cxx_omega) (by cxx_omega)) (hG _ (by cxx_omega) (by cxx_omega))
  have k3 := string_keep' (M' := G) hs3 hd3 (by rw [hGF _ (by cxx_omega) (by cxx_omega) (by cxx_omega), hD _ (by cxx_omega)])
    (by rw [hGF _ (by cxx_omega) (by cxx_omega) (by cxx_omega), hD _ (by cxx_omega)])
  have k4 := string_keep' (M' := G) hs4C hd4C (by rw [hGF _ (by cxx_omega) (by cxx_omega) (by cxx_omega), hD _ (by cxx_omega)])
    (by rw [hGF _ (by cxx_omega) (by cxx_omega) (by cxx_omega), hD _ (by cxx_omega)])
  have k5 := string_keep' hs5B hd5B (hGB _ (by cxx_omega) (by cxx_omega) (by cxx_omega) (by cxx_omega))
    (hGB _ (by cxx_omega) (by cxx_omega) (by cxx_omega) (by cxx_omega))
  simp only [wp_onThrow, wp_throw, wpOk, wp_bind, wp_free_loc]
  -- `~__t2`, `~__t6`, `~__t3`, `~__t4`, `~__t5`, each followed by its free.
  refine string_dtor_free' k2.1 hwfG k2.2 _ _ (fun G1 hwf1 hn1 hf1 => ?_)
  have k6' := string_keep' k6.1 k6.2 (hf1 _ (by cxx_omega) (by cxx_omega)) (hf1 _ (by cxx_omega) (by cxx_omega))
  refine string_dtor_free' k6'.1 hwf1 k6'.2 _ _ (fun G2 hwf2 hn2 hf2 => ?_)
  have e2 : ∀ b, b ≠ m.next + 1 → b ≠ s2 → b ≠ C.next → b ≠ s6 → G2.val b = G.val b :=
    fun b h1 h2 h3 h4 => by
    rw [hf2 b h3 h4, hf1 b h1 h2]
  have k3' := string_keep' k3.1 k3.2 (e2 _ (by cxx_omega) (by cxx_omega) (by cxx_omega) (by cxx_omega))
    (e2 _ (by cxx_omega) (by cxx_omega) (by cxx_omega) (by cxx_omega))
  refine string_dtor_free' k3'.1 hwf2 k3'.2 _ _ (fun G3 hwf3 hn3 hf3 => ?_)
  have e3 : ∀ b, b ≠ m.next + 1 → b ≠ s2 → b ≠ C.next → b ≠ s6 → b ≠ m.next + 2 → b ≠ s3 →
      G3.val b = G.val b :=
    fun b h1 h2 h3 h4 h5 h6 => by rw [hf3 b h5 h6, e2 b h1 h2 h3 h4]
  have k4' := string_keep' k4.1 k4.2 (e3 _ (by cxx_omega) (by cxx_omega) (by cxx_omega) (by cxx_omega) (by cxx_omega) (by cxx_omega))
    (e3 _ (by cxx_omega) (by cxx_omega) (by cxx_omega) (by cxx_omega) (by cxx_omega) (by cxx_omega))
  refine string_dtor_free' k4'.1 hwf3 k4'.2 _ _ (fun G4 hwf4 hn4 hf4 => ?_)
  have e4 : ∀ b, b < m.next ∨ (m.next + 4 ≤ b ∧ b < A.next) → G4.val b = G.val b := fun b hb => by
    rw [hf4 b (by cxx_omega) (by cxx_omega), e3 b (by cxx_omega) (by cxx_omega) (by cxx_omega) (by cxx_omega) (by cxx_omega) (by cxx_omega)]
  have k5' := string_keep' k5.1 k5.2 (e4 _ (.inr ⟨by cxx_omega, by cxx_omega⟩)) (e4 _ (.inr ⟨by cxx_omega, by cxx_omega⟩))
  refine string_dtor_free' k5'.1 hwf4 k5'.2 _ _ (fun G5 hwf5 hn5 hf5 => ?_)
  refine hE _ _ ⟨rfl, hwf5, by cxx_omega, fun b hb => ?_⟩
  rw [hf5 b (by cxx_omega) (by cxx_omega), e4 b (.inl hb), hGB b (by cxx_omega) (by cxx_omega) (by cxx_omega) (by cxx_omega),
    hB b (by cxx_omega) (by cxx_omega), hA b (by cxx_omega) (by cxx_omega), hM4 b hb]

/-! ## `extract_sign_and_check_digits` -/

/-- The range-for over the digits of `extract_sign_and_check_digits`, at `d` with the characters `ds`: when every
character is a digit of `base`, it ends at `d + ds.size()` with the memory unchanged; otherwise
`check_conversion` throws at the first character that is not. -/
theorem scan_digits (base : BitVec 32) (d : Ptr) (ds : List (BitVec 8)) (M : Mem) (hwf : M.wf) (hl : ConvLits M)
    (hA : 0 < ds.length → arrayAt M d ds) (Q : Ptr → Mem → Prop) (E : Exn → Mem → Prop)
    (hq : (∀ c ∈ ds, digitOk base.toNat c = true) → Q (d.offset ds.length) M)
    (hE : (∃ c ∈ ds, digitOk base.toNat c = false) → ∀ e M', ThrowsBase M e M' → E e M') :
    wp (forIn forever d fun _ __s => do
        let __t13 ← Cxx.ptrEq __s (d.offset ds.length)
        if (!__t13) = false then pure (ForInStep.done __s) else do
          let __t14 ← load __s
          let __t15 ← ctype.tolower (BitVec.setWidth 32 __t14)
          let __t16 ← Cpp.yabil.bigint.get_digit_value __t15
          Cpp.yabil.bigint.check_conversion __t14 __t16 base
          let __t17 ← ptrAdd __s 1
          pure (ForInStep.yield __t17)) Q E M := by
  apply wp_forever _ _ (fun p M' => M' = M ∧ ∃ k, k ≤ ds.length ∧ p = d.offset k ∧
      ∀ j (_ : j < k) (hj : j < ds.length), digitOk base.toNat ds[j] = true)
    (fun p _ => (d.lastIndex + ds.length) - p.lastIndex)
  · exact ⟨rfl, 0, by cxx_omega, by simp [Ptr.offset_zero], fun j hj => absurd hj (by cxx_omega)⟩
  rintro p M' ⟨hM, k, hk, rfl, hall⟩
  subst M'
  simp only [wp_bind]
  rw [wp_ptrEq_range hA k ds.length hk (Nat.le_refl _)]
  by_cases hkn : k = ds.length
  · subst hkn
    simp only [decide_true, Bool.not_true, ite_true, wp_pure]
    refine hq fun c hc => ?_
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
    exact hall j hj hj
  have hk' : k < ds.length := by cxx_omega
  have hA' := hA (by cxx_omega)
  simp only [hkn, decide_false, Bool.not_false, Bool.true_eq_false, ite_false, wp_bind]
  rw [wp_load_arrayAt hA' k hk', wp_ctype_tolower]
  refine wp_consequence (fun r M2 h => ?_) (fun _ _ h => h.elim) (get_digit_value_lower ds[k] _)
  obtain ⟨rfl, rfl⟩ := h
  by_cases hok : digitOk base.toNat ds[k] = true
  · refine check_conversion_ok _ base hok _ _ _ ?_
    rw [wp_ptrAdd_offset_arrayAt hA' k 1 (by cxx_omega) (by cxx_omega), wp_pure]
    refine ⟨⟨rfl, k + 1, by cxx_omega, by rw [show ((k : Int) + 1) = ((k + 1 : Nat) : Int) by cxx_omega],
      fun j hj hjn => ?_⟩, ?_⟩
    · by_cases hjk : j = k
      · subst hjk; exact hok
      · exact hall j (by cxx_omega) hjn
    · rw [show ((k : Int) + 1) = ((k + 1 : Nat) : Int) by cxx_omega, arrayAt_lastIndex_offset hA',
        arrayAt_lastIndex_offset hA']
      cxx_omega
  · exact check_conversion_throws _ base (by simpa using hok) _ hwf hl _ _
      (hE ⟨ds[k], List.getElem_mem hk', by simpa using hok⟩)

/-- A view copied to `q` (its value read at `q`, its characters' block unchanged) holds the same characters from
the same data pointer. -/
theorem viewAt_move {M M' : Mem} {p q : Ptr} {ds : List (BitVec 8)} (h : viewAt 64 M p ds)
    (hr : M'.read q = M.read p) (hb : ∀ d b, viewData M p d → d.block = some b → M'.val b = M.val b) :
    viewAt 64 M' q ds ∧ ∀ d, viewData M p d → viewData M' q d := by
  obtain ⟨b, i, es, hr0, hb0, hlen, hcs, hlt⟩ := h
  have hd0 : viewData M p (.loc b [i]) := by unfold viewData; rw [Mem.read_field _ _ _ 0 hr0]; rfl
  refine ⟨⟨b, i, es, by rw [hr, hr0], by rw [hb _ b hd0 rfl, hb0], hlen, hcs, hlt⟩, fun d hd => ?_⟩
  rw [viewData_unique hd hd0]
  unfold viewData; rw [Mem.read_field _ _ _ 0 (hr.trans hr0)]; rfl

theorem viewData_of_val {m m' : Mem} {b : Nat} {p : List Nat} {d : Ptr} (h : m'.val b = m.val b) :
    viewData m' (.loc b p) d ↔ viewData m (.loc b p) d := by
  unfold viewData; rw [Ptr.field_loc, Mem.read_of_val_eq h]

/-- The end of `extract_sign_and_check_digits`: the view `digits` (block `N + 1`) and the sign (block `N`) are
copied into the pair at `(rb, rp)`, and the two locals end. -/
theorem extract_finish (rb : Nat) (rp : List Nat) (N : Nat) (M1 : Mem) (ds : List (BitVec 8)) (sb : BitVec 8)
    (hrb : rb < N) (hwf1 : M1.wf) (hn1 : N + 1 < M1.next) (hv : viewAt 64 M1 (.loc (N + 1) []) ds)
    (hs : M1.read (.loc N []) = some (Storable.toVal sb))
    (h0 : ∃ v, M1.read (.loc rb (rp ++ [0])) = some v) (h1 : ∃ v, M1.read (.loc rb (rp ++ [1])) = some v)
    (hsep : ∀ d b, viewData M1 (.loc (N + 1) []) d → d.block = some b → b ≠ rb ∧ b < N)
    (Q : Unit → Mem → Prop)
    (hq : ∀ m', viewAt 64 m' (.loc rb (rp ++ [0])) ds → m'.read (.loc rb (rp ++ [1])) = some (.bv 8 sb) →
      (∀ d, viewData M1 (.loc (N + 1) []) d → viewData m' (.loc rb (rp ++ [0])) d) →
      (∀ b, b ≠ rb → b ≠ N → b ≠ N + 1 → m'.val b = M1.val b) → m'.wf → m'.next = M1.next →
      Q () m') :
    ∃ v, M1.read (.loc (N + 1) []) = some v ∧ ∃ m2, M1.write ((Ptr.loc rb rp).field 0) v = some m2 ∧
      ∃ v, m2.read (.loc N []) = some v ∧ ∃ a : BitVec 8, Storable.ofVal v = some a ∧
        ∃ m3, m2.write ((Ptr.loc rb rp).field 1) (Storable.toVal a) = some m3 ∧ (m3.val (N + 1)).isSome = true ∧
          ((m3.deallocate (N + 1)).val N).isSome = true ∧ Q () ((m3.deallocate (N + 1)).deallocate N) := by
  obtain ⟨_, _, _, hrv, _⟩ := id hv
  obtain ⟨v0, h0⟩ := h0
  obtain ⟨v1, h1⟩ := h1
  simp only [Ptr.field_loc]
  obtain ⟨m2, hw2⟩ := Mem.write_exists M1 rb (rp ++ [0]) _ v0 h0
  have hdis : PathDisjoint (rp ++ [1]) (rp ++ [0]) := PathDisjoint.append_singleton (by decide)
  have hs2 : m2.read (.loc N []) = some (Storable.toVal sb) := by
    rw [Mem.read_write_other _ _ _ _ _ _ _ hw2 (.inl (by cxx_omega)), hs]
  obtain ⟨m3, hw3⟩ := Mem.write_exists m2 rb (rp ++ [1]) (Storable.toVal sb) v1
    (by rw [Mem.read_write_other _ _ _ _ _ _ _ hw2 (.inr hdis.symm), h1])
  have hf : ∀ b, b ≠ rb → m3.val b = M1.val b := fun b hb => by
    rw [Mem.val_write_other _ _ _ _ _ _ hw3 (Ne.symm hb), Mem.val_write_other _ _ _ _ _ _ hw2 (Ne.symm hb)]
  have hsome : ∀ b, b ≠ rb → (M1.read (.loc b [])).isSome → (m3.val b).isSome := fun b hb h => by
    rw [hf b hb]; rw [Mem.read_loc] at h; cases hh : M1.val b <;> simp_all
  refine ⟨_, hrv, m2, hw2, _, hs2, sb, Storable.ofVal_toVal _, m3, hw3, hsome _ (by cxx_omega) (by simp [hrv]),
    by rw [Mem.val_deallocate_ne (by cxx_omega)]; exact hsome _ (by cxx_omega) (by simp [hs]), ?_⟩
  have hF : ∀ b, b ≠ rb → b ≠ N → b ≠ N + 1 → ((m3.deallocate (N + 1)).deallocate N).val b = M1.val b :=
    fun b h1 h2 h3 => by
      rw [Mem.val_deallocate_ne h2, Mem.val_deallocate_ne h3, hf b h1]
  have hmv := viewAt_move (M' := (m3.deallocate (N + 1)).deallocate N) (q := .loc rb (rp ++ [0])) hv
    (by rw [Mem.read_deallocate_other (by cxx_omega), Mem.read_deallocate_other (by cxx_omega),
      Mem.read_write_other _ _ _ _ _ _ _ hw3 (.inr hdis), Mem.read_write_same _ _ _ _ _ hw2, hrv])
    (fun d b hd hb => have := hsep d b hd hb; hF b this.1 (by cxx_omega) (by cxx_omega))
  have hn3 : m3.next = M1.next := by rw [Mem.write_next _ _ _ _ hw3, Mem.write_next _ _ _ _ hw2]
  refine hq _ hmv.1 ?_ hmv.2 hF (Mem.wf_deallocate (Mem.wf_deallocate (Mem.wf_write (Mem.wf_write hwf1 hw2) hw3)
    (by cxx_omega)) (by simp; cxx_omega)) (by simp [hn3])
  rw [Mem.read_deallocate_other (by cxx_omega), Mem.read_deallocate_other (by cxx_omega), Mem.read_write_same _ _ _ _ _ hw3]
  rfl

/-- The literals of `check_conversion` in a memory that keeps their blocks. -/
theorem convLits_of_val {m m' : Mem} (hl : ConvLits m) (hcc : m'.val Cpp.string_literal_82683723CC06759E.memoryBlock = m.val Cpp.string_literal_82683723CC06759E.memoryBlock)
    (htn : m'.val Cpp.string_literal_C0D00CC892FF84B.memoryBlock = m.val Cpp.string_literal_C0D00CC892FF84B.memoryBlock) : ConvLits m' :=
  ⟨by rw [Cpp.string_literal_82683723CC06759E.eq_loc, Mem.read_of_val_eq hcc, ← Cpp.string_literal_82683723CC06759E.eq_loc]; exact hl.1,
   by rw [Cpp.string_literal_C0D00CC892FF84B.eq_loc, Mem.read_of_val_eq htn, ← Cpp.string_literal_C0D00CC892FF84B.eq_loc]; exact hl.2⟩

/-- **`extract_sign_and_check_digits(str, base)`** of a view of `cs ≠ []`, into the live pair at `(rb, rp)` (its
first field a view, its second a `Sign`), with the characters of `str` outside block `rb`: when `cs` is a sign, if
any, then digits of `base` only (`validDigits`), the pair holds the view of the digits (in the characters of `str`)
and the sign, and no block below `m.next` other than `rb` changes; otherwise `std::invalid_argument` is thrown (by
the check of a lone sign or by `check_conversion`). -/
theorem extract_sign_and_check_digits_correct (str : Ptr) (cs : List (BitVec 8)) (hne : cs ≠ []) (base : BitVec 32)
    (rb : Nat) (rp : List Nat) (m : Mem) (hwf : m.wf) (h : viewAt 64 m str cs) (hl : ConvLits m)
    (h0 : ∃ v, m.read (.loc rb (rp ++ [0])) = some v) (h1 : ∃ v, m.read (.loc rb (rp ++ [1])) = some v)
    (hsep : ∀ d, viewData m str d → d.block ≠ some rb) (Q : Unit → Mem → Prop) (E : Exn → Mem → Prop)
    (hq : validDigits base.toNat cs = true → ∀ m', viewAt 64 m' (.loc rb (rp ++ [0])) (digitsOf cs) →
      m'.read (.loc rb (rp ++ [1])) = some (.bv 8 (signOf cs)) →
      (∀ e, viewData m' (.loc rb (rp ++ [0])) e → ∃ b, e.block = some b ∧ b < m.next ∧ b ≠ rb) →
      (∀ e, viewData m' (.loc rb (rp ++ [0])) e → ∀ d, viewData m str d → e.block = d.block) →
      m'.wf → m.next ≤ m'.next → (∀ b, b < m.next → b ≠ rb → m'.val b = m.val b) → Q () m')
    (hE : validDigits base.toNat cs = false → ∀ e m', ThrowsBase m e m' → E e m') :
    wp (Cpp.yabil.bigint.impl.anonymous.extract_sign_and_check_digits str base (.loc rb rp)) Q E m := by
  obtain ⟨c, rest, rfl⟩ := List.exists_cons_of_ne_nil hne
  obtain ⟨cb, ci, es, hd, hcb, -⟩ := viewAt_data h
  have hcbn : cb < m.next := Mem.blk_lt_of_val hwf hcb
  have hcbr : cb ≠ rb := fun e => hsep _ hd (by simp [Ptr.block, e])
  have hrb : rb < m.next := by obtain ⟨v, hv⟩ := h0; exact Mem.blk_lt_of_read hwf hv
  obtain ⟨sb, sp, rfl⟩ : ∃ sb sp, str = .loc sb sp := by
    obtain ⟨_, _, _, hr, _⟩ := h; cases str with | null => simp [Mem.read] at hr | loc b p => exact ⟨b, p, rfl⟩
  have hsb : sb < m.next := by obtain ⟨_, _, _, hr, _⟩ := h; exact Mem.blk_lt_of_read hwf hr
  have hlt' : rest.length + 1 < 2 ^ 64 := by simpa using viewAt_length_lt h
  have hc := read_offset_arrayAt (viewAt_arrayAt h hd) 0 (by simp)
  rw [show ((0 : Nat) : Int) = 0 from rfl, Ptr.offset_zero, List.getElem_cons_zero] at hc
  have h45 : ∀ x : BitVec 8, (BitVec.signExtend 32 x == 45#32) = (x == 45) := by decide
  have h43 : ∀ x : BitVec 8, (BitVec.signExtend 32 x == 43#32) = (x == 43) := by decide
  have hcc : Cpp.string_literal_82683723CC06759E.memoryBlock < m.next := Mem.blk_lt_of_read hwf hl.1
  have htn : Cpp.string_literal_C0D00CC892FF84B.memoryBlock < m.next := Mem.blk_lt_of_read hwf hl.2
  -- The two locals, `sign` in block `m.next` and `digits` in block `m.next + 1`.
  have hM0 : ∀ (v w : Val) b, b < m.next → ((m.allocate v).allocate w).val b = m.val b := fun v w b hb => by
    rw [alloc_val _ _ b (by simp; cxx_omega), alloc_val _ _ b hb]
  have hwf0 : ∀ v w : Val, ((m.allocate v).allocate w).wf := fun v w => Mem.wf_allocate (Mem.wf_allocate hwf _) _
  have hv0 : ∀ v w : Val, viewAt 64 ((m.allocate v).allocate w) (.loc sb sp) (c :: rest) := fun v w =>
    viewAt_allocate (viewAt_allocate h hwf _) (Mem.wf_allocate hwf _) _
  have hd0 : ∀ v w : Val, viewData ((m.allocate v).allocate w) (.loc sb sp) (.loc cb [ci]) := fun v w =>
    viewData_allocate (viewAt_allocate h hwf _) (Mem.wf_allocate hwf _) (viewData_allocate h hwf hd _) _
  cxx_vcgen [Cpp.yabil.bigint.impl.anonymous.extract_sign_and_check_digits]
  cxx_step
  refine ⟨fun _ => ?_, fun h0 => by simp [BitVec.ult, Nat.mod_eq_of_lt hlt'] at h0⟩
  cxx_step
  · simp
  intro d1 hd1
  obtain rfl := viewData_unique hd1 hd
  refine ⟨_, hc, c, Storable.ofVal_toVal _, fun hy => ?_, fun hn => ?_⟩
  · have hs : c = 45 ∨ c = 43 := by simpa [h45, h43] using hy
    have hb : (c == 45 || c == 43) = true := by simpa using hs
    have hds : digitsOf (c :: rest) = rest := by simp [digitsOf, hasSign]; exact fun h => hs.resolve_left h
    have hsg : signOf (c :: rest) = if c = 45 then 1 else 0 := by simp [signOf]
    simp only [h45, h43, hb, ite_true, not_true_eq_false, false_implies, and_true, Mem.allocate_next]
    cxx_step
    by_cases hr0 : rest = []
    · -- A lone sign.
      subst hr0
      refine ⟨fun _ => ?_, fun hne1 => absurd (by simp) hne1⟩
      simp only [stdexcept.ctor_literal, wp_storeVal]
      obtain ⟨m2, hw⟩ := Mem.write_exists (m.allocate CppClass.std.invalid_argument.indeterminate) m.next []
        (.struct [.ptr (Cpp.string_literal_494275C80F517F59.field 0)]) _ (by simp [Mem.read_loc, Mem.val_allocate]; rfl)
      refine ⟨m2, hw, hE (by simp [validDigits, hds]) _ _ ⟨rfl, Mem.wf_write (Mem.wf_allocate hwf _) hw,
        by rw [Mem.write_next _ _ _ _ hw]; simp, fun b hb => ?_⟩⟩
      rw [Mem.val_write_other _ _ _ _ _ _ hw (by cxx_omega), alloc_val _ _ b hb]
    have hlen1 : (BitVec.ofNat 64 (c :: rest).length == 1#64) = false := by
      rw [beq_eq_false_iff_ne]; intro he
      have := congrArg BitVec.toNat he
      simp [Nat.mod_eq_of_lt hlt'] at this
      exact hr0 this
    refine ⟨fun h => absurd h (by rw [hlen1]; simp), fun _ _ => ?_⟩
    -- `digits` is `str.substr(1)`.
    cxx_step
    case hwf => exact hwf0 _ _
    case hold => simp [Mem.read_loc]; rfl
    case hs => exact hv0 _ _
    case hpos => simp
    case hob => intro pb pp ob op h1 h2; left; simp at h1 h2; cxx_omega
    case hsep => intro e he hb'; obtain rfl := viewData_unique he (hd0 _ _); simp [Ptr.block] at hb'; cxx_omega
    intro M1 hv1 _ hd1 hcM1
    have hwf1 := hcM1.wf (by cxx_wf)
    have hn1 := hcM1.next_eq
    have hfr1 := hcM1.val_lt
    have hrest : ((c :: rest).drop (1#64).toNat).take (18446744073709551615#64).toNat = rest := by
      simp only [BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow, List.drop_succ_cons, List.drop_zero]
      exact List.take_of_length_le (by cxx_omega)
    rw [hrest] at hv1
    have hd1' : viewData M1 (.loc (m.next + 1) []) (.loc cb [ci + 1]) := by
      have := hd1 _ (hd0 _ _)
      rwa [show (Ptr.loc cb [ci]).offset ((1#64).toNat : Int) = .loc cb [ci + 1] by simp [Ptr.offset]] at this
    simp only [Mem.allocate_next] at hn1 hfr1
    have hfr1' : ∀ b, b < m.next → M1.val b = m.val b := fun b hb' => by
      rw [hfr1 b (by cxx_omega) (by simp [Ptr.block]; cxx_omega), hM0 _ _ b hb']
    have hs1 : M1.read (.loc m.next []) = some (Storable.toVal (if (c == 45) = true then 1#8 else 0#8)) := by
      rw [Mem.read_of_val_eq (hfr1 _ (by cxx_omega) (by simp [Ptr.block])), alloc_read_old _ _ _ (by simp)]
      simp [Mem.read_loc, Mem.val_allocate]
    cxx_step
    intro d2 hd2
    obtain rfl := viewData_unique hd2 hd1'
    cxx_step
    intro d3 hd3
    obtain rfl := viewData_unique hd3 hd1'
    refine scan_digits base _ rest M1 hwf1 (convLits_of_val hl (hfr1' _ (by cxx_omega)) (hfr1' _ (by cxx_omega)))
      (fun _ => viewAt_arrayAt hv1 hd1') _ _ (fun hall => ?_) (fun hbad e M' hT => ?_)
    · refine extract_finish rb rp m.next M1 rest _ hrb hwf1 (by cxx_omega) hv1 hs1
        (by obtain ⟨v, hv⟩ := h0; exact ⟨v, by rw [Mem.read_of_val_eq (hfr1' rb hrb)]; exact hv⟩)
        (by obtain ⟨v, hv⟩ := h1; exact ⟨v, by rw [Mem.read_of_val_eq (hfr1' rb hrb)]; exact hv⟩)
        (fun d b hd hb' => by rw [viewData_unique hd hd1'] at hb'; simp [Ptr.block] at hb'; cxx_omega) _
        (fun m' hv' hs' hd' hfr' hwf' hnx => ?_)
      have hval : validDigits base.toNat (c :: rest) = true := by
        simp only [validDigits, hds, List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff]
        exact ⟨hr0, hall⟩
      refine hq hval m' (by rw [hds]; exact hv') (by rw [hsg]; simpa using hs')
        (fun e he => ⟨cb, by rw [viewData_unique he (hd' _ hd1')]; rfl, hcbn, hcbr⟩)
        (fun e he d hd'' => by rw [viewData_unique he (hd' _ hd1'), viewData_unique hd'' hd] <;> rfl) hwf' (by cxx_omega)
        (fun b hb hbr => by rw [hfr' b hbr (by cxx_omega) (by cxx_omega), hfr1' b hb])
    · obtain ⟨x, hx, hxb⟩ := hbad
      have hval : validDigits base.toNat (c :: rest) = false := by
        rw [Bool.eq_false_iff]; intro hv
        simp only [validDigits, hds, List.all_eq_true, Bool.and_eq_true] at hv
        simp [hv.2 x hx] at hxb
      obtain ⟨hty, hwfM, hnM, hfrM⟩ := hT
      obtain ⟨_, _, _, hrv, _⟩ := hv1
      refine ⟨by rw [hfrM _ (by cxx_omega)]; exact Mem.val_isSome_of_read hrv,
        by rw [Mem.val_deallocate_ne (by cxx_omega), hfrM _ (by cxx_omega)]; exact Mem.val_isSome_of_read hs1,
        hE hval e _ ⟨hty, Mem.wf_deallocate (Mem.wf_deallocate hwfM (by cxx_omega)) (by simp; cxx_omega), by simp; cxx_omega,
          fun b hb => ?_⟩⟩
      rw [Mem.val_deallocate_ne (by cxx_omega), Mem.val_deallocate_ne (by cxx_omega),
        hfrM b (by cxx_omega), hfr1' b hb]
  · have hs : ¬(c = 45 ∨ c = 43) := by simpa [h45, h43] using hn
    have hb : (c == 45 || c == 43) = false := by simpa using hs
    have hn45 : c ≠ 45 := fun e => hs (.inl e)
    simp only [h45, h43, hb, Bool.false_eq_true, ite_false, false_implies, true_and, Mem.allocate_next,
      not_false_eq_true, true_implies]
    have hn43 : c ≠ 43 := fun e => hs (.inr e)
    have hds : digitsOf (c :: rest) = c :: rest := by simp [digitsOf, hasSign]; exact ⟨hn45, hn43⟩
    have hsg : signOf (c :: rest) = 0 := by unfold signOf; simp; exact hn45
    -- `digits` is a copy of `str`.
    cxx_step
    case hwf => exact hwf0 _ _
    case hold => simp [Mem.read_loc]; rfl
    case ho => exact hv0 _ _
    case hob => intro pb pp ob op h1 h2; left; simp at h1 h2; cxx_omega
    case hsep => intro e he hb'; obtain rfl := viewData_unique he (hd0 _ _); simp [Ptr.block] at hb'; cxx_omega
    intro M1 hv1 _ hd1 hcM1
    have hwf1 := hcM1.wf (by cxx_wf)
    have hn1 := hcM1.next_eq
    have hfr1 := hcM1.val_lt
    have hd1' := hd1 _ (hd0 _ _)
    simp only [Mem.allocate_next] at hn1 hfr1
    have hfr1' : ∀ b, b < m.next → M1.val b = m.val b := fun b hb' => by
      rw [hfr1 b (by cxx_omega) (by simp [Ptr.block]; cxx_omega), hM0 _ _ b hb']
    have hs1 : M1.read (.loc m.next []) = some (Storable.toVal (0#8 : BitVec 8)) := by
      rw [Mem.read_of_val_eq (hfr1 _ (by cxx_omega) (by simp [Ptr.block])), alloc_read_old _ _ _ (by simp)]
      simp [Mem.read_loc, Mem.val_allocate]
    cxx_step
    intro d2 hd2
    obtain rfl := viewData_unique hd2 hd1'
    cxx_step
    intro d3 hd3
    obtain rfl := viewData_unique hd3 hd1'
    refine scan_digits base _ (c :: rest) M1 hwf1 (convLits_of_val hl (hfr1' _ (by cxx_omega)) (hfr1' _ (by cxx_omega)))
      (fun _ => viewAt_arrayAt hv1 hd1') _ _ (fun hall => ?_) (fun hbad e M' hT => ?_)
    · refine extract_finish rb rp m.next M1 (c :: rest) 0 hrb hwf1 (by cxx_omega) hv1 hs1
        (by obtain ⟨v, hv⟩ := h0; exact ⟨v, by rw [Mem.read_of_val_eq (hfr1' rb hrb)]; exact hv⟩)
        (by obtain ⟨v, hv⟩ := h1; exact ⟨v, by rw [Mem.read_of_val_eq (hfr1' rb hrb)]; exact hv⟩)
        (fun d b hd hb' => by rw [viewData_unique hd hd1'] at hb'; simp [Ptr.block] at hb'; cxx_omega) _
        (fun m' hv' hs' hd' hfr' hwf' hnx => ?_)
      have hval : validDigits base.toNat (c :: rest) = true := by
        simp only [validDigits, hds, List.isEmpty_cons, Bool.not_false, Bool.true_and, List.all_eq_true]
        exact hall
      refine hq hval m' (by rw [hds]; exact hv') (by rw [hsg]; exact hs')
        (fun e he => ⟨cb, by rw [viewData_unique he (hd' _ hd1')]; rfl, hcbn, hcbr⟩)
        (fun e he d hd'' => by rw [viewData_unique he (hd' _ hd1'), viewData_unique hd'' hd] <;> rfl) hwf' (by cxx_omega)
        (fun b hb hbr => by rw [hfr' b hbr (by cxx_omega) (by cxx_omega), hfr1' b hb])
    · obtain ⟨x, hx, hxb⟩ := hbad
      have hval : validDigits base.toNat (c :: rest) = false := by
        rw [Bool.eq_false_iff]; intro hv
        simp only [validDigits, hds, List.isEmpty_cons, Bool.not_false, Bool.true_and, List.all_eq_true] at hv
        simp [hv x hx] at hxb
      obtain ⟨hty, hwfM, hnM, hfrM⟩ := hT
      obtain ⟨_, _, _, hrv, _⟩ := hv1
      refine ⟨by rw [hfrM _ (by cxx_omega)]; exact Mem.val_isSome_of_read hrv,
        by rw [Mem.val_deallocate_ne (by cxx_omega), hfrM _ (by cxx_omega)]; exact Mem.val_isSome_of_read hs1,
        hE hval e _ ⟨hty, Mem.wf_deallocate (Mem.wf_deallocate hwfM (by cxx_omega)) (by simp; cxx_omega), by simp; cxx_omega,
          fun b hb => ?_⟩⟩
      rw [Mem.val_deallocate_ne (by cxx_omega), Mem.val_deallocate_ne (by cxx_omega),
        hfrM b (by cxx_omega), hfr1' b hb]

/-! ## The value of the digits -/

theorem digitsValue_append (base : Nat) (a b : List (BitVec 8)) :
    digitsValue base (a ++ b) = digitsValue base a * base ^ b.length + digitsValue base b := by
  have key : ∀ (l : List (BitVec 8)) (acc : Nat), l.foldl (fun acc c => acc * base + (digitOf c).toNat) acc =
      acc * base ^ l.length + l.foldl (fun acc c => acc * base + (digitOf c).toNat) 0 := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons c l ih =>
      intro acc
      simp only [List.foldl_cons, List.length_cons]
      rw [ih, ih (0 * base + _), Nat.pow_succ, Nat.zero_mul, Nat.zero_add, Nat.add_mul, Nat.add_assoc, Nat.mul_assoc,
        Nat.mul_comm base (base ^ l.length)]
  unfold digitsValue
  rw [List.foldl_append, key]

/-- A digit of a base up to 16 is one of `std::stoull`'s, with the same value. -/
theorem digitValue_of_ok : ∀ c : BitVec 8, digitOk 16 c = true → string.digitValue c = some (digitOf c).toNat := by
  decide +kernel

theorem digitOk_16 {B : Nat} {c : BitVec 8} (hB : B ≤ 16) (h : digitOk B c = true) : digitOk 16 c = true := by
  simp only [digitOk, decide_eq_true_eq] at h ⊢; cxx_omega

theorem filterMap_digitValue {B : Nat} (hB : B ≤ 16) :
    ∀ ch : List (BitVec 8), (∀ c ∈ ch, digitOk B c = true) →
    ch.filterMap string.digitValue = ch.map (fun c => (digitOf c).toNat)
  | [], _ => rfl
  | c :: t, h => by
    rw [List.filterMap_cons, digitValue_of_ok c (digitOk_16 hB (h c (by simp))),
      filterMap_digitValue hB t (fun x hx => h x (by simp [hx]))]
    rfl

/-- What `std::stoull` reads from a window of digits of `B`: all of it, and their value, below `B ^ length`. -/
theorem readInteger_window {B : Nat} (hB : 2 ≤ B ∧ B ≤ 16) (ch : List (BitVec 8)) (hne : ch ≠ [])
    (hd : ∀ c ∈ ch, digitOk B c = true) :
    string.readInteger ch B = (ch.length, (digitsValue B ch : Int)) ∧ digitsValue B ch < B ^ ch.length := by
  have hd' : ∀ c ∈ ch, ∃ d, string.digitValue c = some d ∧ d < B := fun c hc =>
    ⟨_, digitValue_of_ok c (digitOk_16 hB.2 (hd c hc)), by
      have := hd c hc; simp only [digitOk, decide_eq_true_eq] at this; cxx_omega⟩
  have hv : (ch.filterMap string.digitValue).foldl (fun v d => v * B + d) 0 = digitsValue B ch := by
    rw [filterMap_digitValue hB.2 ch hd, List.foldl_map]; rfl
  refine ⟨by rw [readInteger_of_digits (by cxx_omega) hne hd', hv], ?_⟩
  have := CxxStd.digitsValue_lt hd'
  rwa [hv] at this

/-! ## `from_string_2` and `from_string_16` -/

/-- The code of `from_string_2` and `from_string_16`, which differ only in the base `bs`, the window size `wsz`
(the digits of one limb), and, with the limb width, the vector's initial value `vind`, its element size `esz` and the
conversion `cvt` of a window's value to a limb: `from_string_2_eq` and `from_string_16_eq` check, by `rfl`, that each
is this code. -/
def fromStringPow2 (bs : BitVec 32) (wsz : BitVec 64) (vind : Val) (esz : Nat) (cvt : BitVec 64 → BitVec W)
    (str : Ptr) (__ret : Ptr) : CxxM Unit := do
  -- `std::pair<std::string_view, Sign>` (its `CppClass` name depends on the standard library).
  let arg ← alloc (.struct [CppClass.std.string_view_i8.indeterminate, Val.indeterminate])
  onThrow (Cpp.yabil.bigint.impl.anonymous.extract_sign_and_check_digits str bs arg) (free arg)
  try
    let data ← alloc vind
    CxxStd.vector.ctor 64 data
    try
      let __t1 ← CxxStd.string_view.size 64 (Ptr.field arg 0)
      let __t2 ← Arith.udiv __t1 wsz
      let __t3 := (__t2 + (1#64))
      CxxStd.vector.checkReserve 64 CxxTarget.stdImpl esz data __t3
      CxxStd.vector.reserve 64 Val.indeterminate data __t3
      let processed ← alloc (Storable.toVal ((0#64) : (BitVec 64)))
      try
        let __t4 ← CxxStd.string_view.size 64 (Ptr.field arg 0)
        let window_end ← alloc (Storable.toVal (__t4 : (BitVec 64)))
        try
          for _ in forever do
            let __t6 : (BitVec 64) ← load window_end
            if !((BitVec.ult (0#64) __t6)) then break
            let __t7 : (BitVec 64) ← load window_end
            let __t8 ← alloc (Storable.toVal (wsz : (BitVec 64)))
            let __t9 ← CxxStd.algorithm.min_ (CxxStd.algorithm.lessU (w := 64)) window_end __t8
            let __t10 : (BitVec 64) ← load __t9
            let window_start : (BitVec 64) := (__t7 - __t10)
            free __t8
            let __t11 : (BitVec 64) ← load window_end
            let window_len : (BitVec 64) := (__t11 - window_start)
            let number_chunk ← alloc CppClass.std.string_view_i8.indeterminate
            onThrow (CxxStd.string_view.substr 64 number_chunk (Ptr.field arg 0) window_start window_len)
              (free number_chunk)
            try
              let __t12 ← alloc CppClass.std.string_i8.indeterminate
              CxxStd.string.ctor_view 64 __t12 number_chunk
              let __t14 : CxxM Unit := do
                CxxStd.string.dtor 64 __t12
                free __t12
              let __t13 ← (onThrow (CxxStd.string.to_unsigned 64 64 __t12 processed bs) __t14)
              let chunk_value : (BitVec 64) := __t13
              CxxStd.string.dtor 64 __t12
              free __t12
              let __t15 : (BitVec 64) ← load processed
              if (__t15 != window_len) then
                let __t16 ← alloc CppClass.std.invalid_argument.indeterminate
                CxxStd.stdexcept.ctor_literal __t16 (Ptr.field Cpp.string_literal_494275C80F517F59 0)
                throw (Exn.mk "std::invalid_argument"
                  ["std::invalid_argument", "std::logic_error", "std::exception"] __t16)
              let __t17 ← alloc (Storable.toVal ((cvt chunk_value) : (BitVec W)))
              let __t18 : (BitVec W) ← load __t17
              CxxStd.vector.push_back 64 CxxTarget.stdImpl Val.indeterminate data (Storable.toVal (__t18 : (BitVec W)))
              free __t17
              store window_end (window_start : (BitVec 64))
              pure ()
            finally
              free number_chunk
          let result : Ptr := __ret
          Cpp.yabil.bigint.BigInt.«ctor(std::vector<bigint_base_t> &&, Sign)» result data (0#8)
          try
            let __t19 : (BitVec 8) ← load (Ptr.field arg 1)
            Cpp.yabil.bigint.BigInt.set_sign result __t19
            return ()
          catch __t20 =>
            Cpp.yabil.bigint.BigInt.dtor result
            throw __t20
          pure ()
        finally
          free window_end
      finally
        free processed
    finally
      CxxStd.vector.dtor 64 data
      free data
  finally
    free arg

/-- A vector in block `D` whose block and storage block keep their values keeps its elements and its storage. -/
theorem vec_keep {M M' : Mem} {D : Nat} {l : List Val} (h : vectorAt 64 M (.loc D []) l)
    (hf : ∀ b, b = D ∨ (∃ d, vectorData M (.loc D []) d ∧ d.block = some b) → M'.val b = M.val b) :
    vectorAt 64 M' (.loc D []) l ∧ ∀ d, vectorData M (.loc D []) d → vectorData M' (.loc D []) d := by
  obtain ⟨d, hd⟩ := vectorAt_data h
  have hD := hf D (.inl rfl)
  exact ⟨vectorAt_congr h hd (fun b hb => by simp [Ptr.block] at hb; subst hb; exact hD)
    (fun b hb => hf b (.inr ⟨d, hd, hb⟩)),
    fun d' hd' => vectorData_frame hd' (fun b hb => by simp [Ptr.block] at hb; subst hb; exact hD)⟩

/-- What `from_string_2`, `from_string_16` and `from_string_any` give back in `(rb, rp)` from the characters `cs`: the
number they stand for in `base` (`parseSpec`), canonical, in storage of its own; no block below `m.next` other than `rb`
changes, and the rest of `rb` (the paths disjoint from `rp`) reads the same. -/
def Parsed (base : Nat) (cs : List (BitVec 8)) (m : Mem) (rb : Nat) (rp : List Nat) (m' : Mem) : Prop :=
  ∃ n, parseSpec base cs = some n ∧ ∃ xs s, bigIntAt m' rb rp xs s ∧ WellFormed xs s ∧ toInt xs s = n ∧
    m'.wf ∧ m.next ≤ m'.next ∧ (∀ b, b < m.next → b ≠ rb → m'.val b = m.val b) ∧
    (∀ d b, vectorData m' (.loc rb (rp ++ [0])) d → d.block = some b → m.next ≤ b) ∧
    (∀ q, PathDisjoint rp q → m'.read (.loc rb q) = m.read (.loc rb q))

/-- The throw of `from_string_2` and `from_string_16` for characters `cs` that are not a number in `base`. -/
def ParseFails (base : Nat) (cs : List (BitVec 8)) (m : Mem) (e : Exn) (m' : Mem) : Prop :=
  parseSpec base cs = none ∧ ThrowsBase m e m'

set_option maxHeartbeats 4000000 in
/-- **`fromStringPow2`** (the code of `from_string_2` and `from_string_16`) for a base `B` whose `S` digits fill a limb
(`B ^ S = 2 ^ W`). -/
theorem fromStringPow2_correct (bs : BitVec 32) (wsz : BitVec 64) (vind : Val) (esz : Nat)
    (cvt : BitVec 64 → BitVec W) (B S : Nat) (hB : bs.toNat = B) (hB2 : 2 ≤ B ∧ B ≤ 16) (hS : wsz.toNat = S)
    (hS2 : 2 ≤ S) (hBS : B ^ S = 2 ^ W) (hesz : 0 < esz ∧ esz ≤ 8)
    (hcvt : ∀ x : BitVec 64, cvt x = x.setWidth W)
    (str : Ptr) (cs : List (BitVec 8)) (hne : cs ≠ []) (hlen : cs.length < 2 ^ 60) (rb : Nat) (rp : List Nat)
    (m : Mem) (hwf : m.wf) (h : viewAt 64 m str cs) (hl : ConvLits m) (v0 v1 : Val)
    (hret : m.read (.loc rb rp) = some (.struct [v0, v1])) (hsep : ∀ d, viewData m str d → d.block ≠ some rb) :
    wp (fromStringPow2 bs wsz vind esz cvt str (.loc rb rp)) (fun _ m' => Parsed B cs m rb rp m')
      (ParseFails B cs m) m := by
  have hrb : rb < m.next := Mem.blk_lt_of_read hwf hret
  have hcc : Cpp.string_literal_82683723CC06759E.memoryBlock < m.next := Mem.blk_lt_of_read hwf hl.1
  have htn : Cpp.string_literal_C0D00CC892FF84B.memoryBlock < m.next := Mem.blk_lt_of_read hwf hl.2
  obtain ⟨cb, ci, ces, hd, hcb, -⟩ := viewAt_data h
  have hcbn : cb < m.next := Mem.blk_lt_of_val hwf hcb
  have hcbr : cb ≠ rb := fun e => hsep _ hd (by simp [Ptr.block, e])
  have hBn : bs.toNat = B := hB
  cxx_vcgen [fromStringPow2]
  -- `arg` in block `A = m.next`; `extract_sign_and_check_digits` fills it.
  have hwfA := Mem.wf_allocate hwf (.struct [CppClass.std.string_view_i8.indeterminate, Val.indeterminate])
  refine extract_sign_and_check_digits_correct str cs hne bs m.next [] _ hwfA (viewAt_allocate h hwf _)
    (convLits_of_val hl (alloc_val _ _ _ hcc) (alloc_val _ _ _ htn))
    ⟨_, by
      simp [Mem.read_loc, Mem.val_allocate, CppClass.std.string_view_i8.indeterminate]
      rfl⟩
    ⟨_, by
      simp [Mem.read_loc, Mem.val_allocate, CppClass.std.string_view_i8.indeterminate]
      rfl⟩
    (fun e he hb => by
      obtain rfl := viewData_unique he (viewData_allocate h hwf hd _)
      simp [Ptr.block] at hb; cxx_omega) _ _ (fun hval M1 hv1 hs1 hd1 _ hwf1 hn1 hfr1 => ?_)
    (fun hval e M' hT => ⟨by rw [hT.2.2.2 _ (by simp)]; simp [Mem.val_allocate],
      by rw [parseSpec_eq _ _ hne, ← hB, hval]; rfl, hT.1,
      Mem.wf_deallocate hT.2.1 (b := m.next) (by have := hT.2.2.1; simp at this; cxx_omega),
      by have := hT.2.2.1; simp at this ⊢; cxx_omega, fun b hb => by
        rw [Mem.val_deallocate_ne (by cxx_omega), hT.2.2.2 b (by simp; cxx_omega), alloc_val _ _ b hb]⟩)
  simp only [List.nil_append] at hv1 hs1 hd1
  simp only [Mem.allocate_next] at hn1 hfr1
  have hA1 : ∀ b, b < m.next → M1.val b = m.val b := fun b hb => by
    rw [hfr1 b (by cxx_omega) (by cxx_omega), alloc_val _ _ b hb]
  obtain ⟨cb1, ci1, -, hdv1, -, -⟩ := viewAt_data hv1
  have hcb1 : cb1 < m.next := by
    obtain ⟨b1, hb1e, hb1lt, hb1ne⟩ := hd1 _ hdv1
    simp only [Ptr.block, Option.some.injEq] at hb1e; simp only [Mem.allocate_next] at hb1lt; cxx_omega
  -- `data` in block `D = M1.next`, an empty vector.
  rw [vector.ctor, wp_storeVal]
  obtain ⟨Mv, hwv⟩ := Mem.write_exists (M1.allocate vind) M1.next [] (.struct [.ptr .null, .bv 64 0, .bv 64 0]) vind
    (by simp [Mem.read_loc, Mem.val_allocate])
  refine ⟨Mv, hwv, ?_⟩
  have hrv := Mem.read_write_same _ _ _ _ _ hwv
  have hvv : vectorAt 64 Mv (.loc M1.next []) [] := vectorAt_empty_of_read hrv
  have hwfv := Mem.wf_write (Mem.wf_allocate hwf1 vind) hwv
  have hnv : Mv.next = M1.next + 1 := by rw [Mem.write_next _ _ _ _ hwv]; simp
  have hVv : ∀ b, b < M1.next → Mv.val b = M1.val b := fun b hb => by
    rw [Mem.val_write_other _ _ _ _ _ _ hwv (by cxx_omega), alloc_val _ _ b hb]
  have hv1v : viewAt 64 Mv (.loc m.next [0]) (digitsOf cs) := viewAt_frame hv1 hwf1 hVv
  simp only [Ptr.field_loc, List.nil_append]
  rw [wp_string_view_size hv1v]
  have hn60 : (digitsOf cs).length < 2 ^ 60 := by
    have : (digitsOf cs).length ≤ cs.length := by unfold digitsOf; split <;> simp
    cxx_omega
  have hk64 : (digitsOf cs).length < 2 ^ 64 := by cxx_omega
  have hkS : (digitsOf cs).length / S ≤ (digitsOf cs).length / 2 := Nat.div_le_div_left hS2 (by decide)
  have hq3 : (BitVec.ofNat 64 (digitsOf cs).length / wsz + 1#64).toNat = (digitsOf cs).length / S + 1 := by
    rw [BitVec.toNat_add, BitVec.toNat_udiv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64, hS]
    simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    generalize (digitsOf cs).length / S = q at hkS ⊢
    cxx_omega
  refine ⟨by intro e; rw [e] at hS; simp at hS; cxx_omega, ?_⟩
  have hq60 : (BitVec.ofNat 64 (digitsOf cs).length / wsz + 1#64).toNat < 2 ^ 60 := by
    rw [hq3]; generalize (digitsOf cs).length / S = q at hkS ⊢; cxx_omega
  rw [wp_vector_checkReserve hvv _ _ _ (.inr (max_size_ok hq60 hesz))]
  apply wp_vector_reserve _ hvv hwfv
  intro Mr dr cr hrr hcr hclt hst hvr hwfr hnr hfrr hdr hpathr _
  have hdr0 : vectorData Mv (.loc M1.next []) .null := by unfold vectorData; rw [Mem.read_field _ _ _ 0 hrv]; rfl
  have hvdr : vectorData Mr (.loc M1.next []) dr := by unfold vectorData; rw [Mem.read_field _ _ _ 0 hrr]; rfl
  have hsto : ∀ b, dr.block = some b → M1.next < b ∧ b < Mr.next := by
    intro b hb
    rcases hst with ⟨_, rfl⟩ | ⟨b', rfl, -, hbv⟩
    · simp [Ptr.block] at hb
    simp only [Ptr.block, Option.some.injEq] at hb
    rw [← hb]
    refine ⟨Nat.lt_of_not_le fun hle => ?_, Mem.blk_lt_of_val hwfr hbv⟩
    have := vectorData_unique (hdr b' rfl (by cxx_omega)) hdr0
    cases this
  have hVr : ∀ b, b < M1.next → Mr.val b = M1.val b := fun b hb => by
    rw [hfrr b (by cxx_omega) (by cxx_omega) (fun d0 hd0 => by rw [vectorData_unique hd0 hdr0]; simp [Ptr.block]), hVv b hb]
  rw [wp_string_view_size (viewAt_allocate (viewAt_frame hv1 hwf1 hVr) hwfr _)]
  simp only [Mem.allocate_next]
  -- The loop over the windows, from the end: `window_end` (block `Mr.next + 1`) is `k`, `data` holds `L`.
  have hok : ∀ c ∈ digitsOf cs, digitOk B c = true := by
    have := hval; simp only [validDigits, Bool.and_eq_true, List.all_eq_true] at this; rw [← hB]; exact this.2
  generalize hds : digitsOf cs = ds at hv1 hn60 hk64 hkS hq3 hq60 hok
  apply wp_forever _ _ (fun _ M => ∃ (k : Nat) (L : List (BitVec W)), k ≤ ds.length ∧
      (k = 0 ∨ S * L.length = ds.length - k) ∧
      value L = digitsValue B (ds.drop k) ∧
      M.read (.loc (Mr.next + 1) []) = some (Storable.toVal (BitVec.ofNat 64 k)) ∧
      (∃ x : BitVec 64, M.read (.loc Mr.next []) = some (Storable.toVal x)) ∧
      vectorAt 64 M (.loc M1.next []) (L.map Storable.toVal) ∧
      (∀ d b, vectorData M (.loc M1.next []) d → d.block = some b →
        M1.next < b ∧ b ≠ Mr.next ∧ b ≠ Mr.next + 1 ∧ b < M.next) ∧
      (∀ b, b < M1.next → M.val b = M1.val b) ∧ M.wf ∧ Mr.next + 2 ≤ M.next)
    (fun _ M => match M.read (.loc (Mr.next + 1) []) with | some (.bv _ x) => x.toNat | _ => 0)
  · refine ⟨ds.length, [], Nat.le_refl _, .inr (by simp), by simp [value, digitsValue], ?_, ⟨0#64, ?_⟩, ?_, ?_, ?_,
      ?_, ?_⟩
    · simp [Mem.read_loc, Mem.val_allocate]
    · simp [Mem.read_loc, Mem.val_allocate]
    · exact vectorAt_frame hvr hwfr (fun b hb => by rw [alloc_val _ _ b (by simp; cxx_omega), alloc_val _ _ b hb])
    · intro d b hd hb
      have hd' : vectorData Mr (.loc M1.next []) d := (viewData_of_val (b := M1.next) (by
        rw [alloc_val _ _ _ (by simp; cxx_omega), alloc_val _ _ _ (by cxx_omega)])).mp hd
      rw [vectorData_unique hd' hvdr] at hb
      have := hsto b hb
      exact ⟨this.1, by cxx_omega, by cxx_omega, by simp; cxx_omega⟩
    · intro b hb; rw [alloc_val _ _ b (by simp; cxx_omega), alloc_val _ _ b (by cxx_omega), hVr b hb]
    · exact Mem.wf_allocate (Mem.wf_allocate hwfr _) _
    · simp
  rintro ⟨⟩ M ⟨k, L, hk, hkL, hvalL, hWE, ⟨x, hP⟩, hvM, hstoM, hfrM, hwfM, hnM⟩
  cxx_vcgen
  have hkv : (BitVec.ofNat 64 k).toNat = k := Nat.mod_eq_of_lt (by cxx_omega)
  refine ⟨_, hWE, _, Storable.ofVal_toVal _, fun hk0 => ?_, fun hk0 => ?_⟩
  · -- The loop ends with `window_end = 0`: `data` holds the digits' value.
    have hk00 : k = 0 := by simp [BitVec.ult, hkv] at hk0; cxx_omega
    subst hk00
    simp only [List.drop_zero] at hvalL
    obtain ⟨dM, hdM⟩ := vectorAt_data hvM
    have hdMb : ∀ b, dM.block = some b → M1.next < b ∧ b ≠ Mr.next ∧ b ≠ Mr.next + 1 ∧ b < M.next :=
      fun b hb => hstoM dM b hdM hb
    have hretM : M.read (.loc rb rp) = some (.struct [v0, v1]) := by
      rw [Mem.read_of_val_eq (hfrM rb (by cxx_omega)), Mem.read_of_val_eq (hA1 rb hrb)]; exact hret
    -- `BigInt result{std::move(data)}`.
    refine wp_consequence (fun r m' h => ?_) (fun _ _ h => h.elim)
      (ctor_vector_sign_paths rb rp M1.next [] L 0#8 M hwfM v0 v1 hretM hvM (by cxx_omega)
        (fun d hd e => by rw [vectorData_unique hd hdM] at e; have := hdMb rb e; cxx_omega))
    obtain ⟨ys, hvy, hsy, hvaly, hny, hraw, hk7, hvd7, -, hp7⟩ := h
    have hwf7 := hk7.wf
    have hn7 := hk7.next_le
    have hf7 := movedBlocks_val hk7
    have hf7' : ∀ b, b < M1.next → b ≠ rb → m'.val b = M.val b := fun b hb hbr =>
      hf7 b (by cxx_omega) hbr (by cxx_omega) (fun d hd e => by
        rw [vectorData_unique hd hdM] at e; have := hdMb b e; cxx_omega)
    have hA7 : m'.read (.loc m.next [1]) = some (Storable.toVal (signOf cs)) := by
      rw [Mem.read_of_val_eq (hf7' _ (by cxx_omega) (by cxx_omega)), Mem.read_of_val_eq (hfrM _ (by cxx_omega))]; exact hs1
    refine ⟨_, hA7, signOf cs, Storable.ofVal_toVal _, ?_⟩
    have hbig : bigIntAt m' rb rp ys 0 := ⟨hvy, by simpa using hsy⟩
    have hwfy : WellFormed ys 0 := ⟨hny, fun _ => rfl, .inl rfl⟩
    -- `result.set_sign(sign)`.
    refine set_sign_correct rb rp ys 0 m' hbig hwfy hwf7 (signOf cs) (by unfold signOf; split <;> simp) _ _
      (fun m8 hb8 hw8 ht8 hwf8 hn8 hf8 hvd8 hp8 => ?_)
    have hold8 : ∀ b, b < M1.next → b ≠ rb → m8.val b = M.val b := fun b hb hbr => by
      rw [hf8 b hbr, hf7' b hb hbr]
    have hWE8 : (m8.val (Mr.next + 1)).isSome = true := by
      rw [hf8 _ (by cxx_omega), hf7 _ (by cxx_omega) (by cxx_omega) (by cxx_omega) (fun d hd e => by
        rw [vectorData_unique hd hdM] at e; have := hdMb _ e; cxx_omega)]
      exact Mem.val_isSome_of_read hWE
    have hP8 : (m8.val Mr.next).isSome = true := by
      rw [hf8 _ (by cxx_omega), hf7 _ (by cxx_omega) (by cxx_omega) (by cxx_omega) (fun d hd e => by
        rw [vectorData_unique hd hdM] at e; have := hdMb _ e; cxx_omega)]
      exact Mem.val_isSome_of_read hP
    refine ⟨hWE8, by rw [Mem.val_deallocate_ne (by cxx_omega)]; exact hP8, ?_⟩
    -- `~vector()` of the moved-from `data`, then the frees.
    have hr9 : ((m8.deallocate (Mr.next + 1)).deallocate Mr.next).read (.loc M1.next []) =
        some (.struct [.ptr .null, .bv 64 0, .bv 64 0]) := by
      rw [Mem.read_deallocate_other (by cxx_omega), Mem.read_deallocate_other (by cxx_omega),
        Mem.read_of_val_eq (hf8 _ (by cxx_omega))]; exact hraw
    have hwf9 := Mem.wf_deallocate (Mem.wf_deallocate hwf8 (b := Mr.next + 1) (by cxx_omega)) (b := Mr.next)
      (by simp; cxx_omega)
    refine wp_vector_dtor hwf9 (vectorAt_empty_of_read hr9) _ _ (fun m10 hkm10 hn10 _ => ?_)
    have hfr10 := hkm10.val_of_next_eq hwf9 hn10
    have hwf10 := hkm10.wf
    simp only [Mem.deallocate_next] at hn10
    have hm10 : ∀ b, m10.val b = ((m8.deallocate (Mr.next + 1)).deallocate Mr.next).val b := fun b =>
      hfr10 b (fun d hd => by
        unfold vectorData at hd; rw [Mem.read_field _ _ _ 0 hr9] at hd; simp at hd; subst hd; simp [Ptr.block])
    have hF : ∀ b, b ≠ M1.next → b ≠ m.next → b ≠ Mr.next → b ≠ Mr.next + 1 →
        ((m10.deallocate M1.next).deallocate m.next).val b = m8.val b := fun b h1 h2 h3 h4 => by
      rw [Mem.val_deallocate_ne h2, Mem.val_deallocate_ne h1, hm10,
        Mem.val_deallocate_ne h3, Mem.val_deallocate_ne h4]
    have hD10 : (m10.val M1.next).isSome = true := by
      rw [hm10, Mem.val_deallocate_ne (by cxx_omega), Mem.val_deallocate_ne (by cxx_omega),
        hf8 _ (by cxx_omega)]
      exact Mem.val_isSome_of_read hraw
    have hA10 : ((m10.deallocate M1.next).val m.next).isSome = true := by
      rw [Mem.val_deallocate_ne (by cxx_omega), hm10, Mem.val_deallocate_ne (by cxx_omega),
        Mem.val_deallocate_ne (by cxx_omega), hold8 _ (by cxx_omega) (by cxx_omega), hfrM _ (by cxx_omega)]
      exact Mem.val_isSome_of_read hs1
    refine ⟨hD10, hA10, ?_⟩
    -- The result.
    have hsto8 : ∀ d, vectorData m8 (.loc rb (rp ++ [0])) d → ∀ b, d.block = some b →
        M1.next < b ∧ b ≠ Mr.next ∧ b ≠ Mr.next + 1 ∧ b < M.next := by
      intro d hd b hb
      obtain ⟨d7, hd7⟩ := vectorAt_data hvy
      have := hvd8 d7 hd7
      rw [vectorData_unique hd this, vectorData_unique hd7 (hvd7 dM hdM)] at hb
      exact hdMb b hb
    have hkeep : ∀ d, vectorData m8 (.loc rb (rp ++ [0])) d → ∀ b, d.block = some b →
        ((m10.deallocate M1.next).deallocate m.next).val b = m8.val b := by
      intro d hd b hb
      obtain ⟨h1, h2, h3, -⟩ := hsto8 d hd b hb
      exact hF b (by cxx_omega) (by cxx_omega) h2 h3
    refine ⟨(if signOf cs = 1 then -1 else 1) * (digitsValue B ds : Int), ?_, ys, if ys = [] then 0 else signOf cs,
      bigIntAt_congr hb8 (hF rb (by cxx_omega) (by cxx_omega) (by cxx_omega) (by cxx_omega)) hkeep,
      hw8, ?_, Mem.wf_deallocate (Mem.wf_deallocate hwf10 (b := M1.next) (by cxx_omega)) (b := m.next) (by simp; cxx_omega),
      by simp; cxx_omega,
      fun b hb hbr => ?_, fun d b hd hb => ?_, fun q hq => by
        rw [Mem.read_of_val_eq (hF rb (by cxx_omega) (by cxx_omega) (by cxx_omega) (by cxx_omega)), hp8 q hq, hp7 q hq,
          Mem.read_of_val_eq (hfrM rb (by cxx_omega)), Mem.read_of_val_eq (hA1 rb hrb)]⟩
    · rw [parseSpec_eq _ _ hne, ← hB, hval, hds]; rfl
    · rw [ht8, hvaly, hvalL]; split <;> simp
    · rw [hF b (by cxx_omega) (by cxx_omega) (by cxx_omega) (by cxx_omega), hold8 b (by cxx_omega) hbr, hfrM b (by cxx_omega), hA1 b hb]
    · have hd8 : vectorData m8 (.loc rb (rp ++ [0])) d :=
        (viewData_of_val (hF _ (by cxx_omega) (by cxx_omega) (by cxx_omega) (by cxx_omega))).mp hd
      have := hsto8 d hd8 b hb
      cxx_omega
  have hk0' : 0 < k := by simp [BitVec.ult, hkv] at hk0; cxx_omega
  refine ⟨_, hWE, _, Storable.ofVal_toVal _, ?_⟩
  have hWEa : (M.allocate (Storable.toVal wsz)).read (.loc (Mr.next + 1) []) =
      some (.bv 64 (BitVec.ofNat 64 k)) := by rw [alloc_read_old _ _ _ (by cxx_omega), hWE]; rfl
  rw [wp_min_lessU hWEa (by simp [Mem.read_loc, Mem.val_allocate]; rfl)]
  have hmin : ∃ v, (M.allocate (Storable.toVal wsz)).read
      (if wsz.toNat < (BitVec.ofNat 64 k).toNat then .loc M.next [] else .loc (Mr.next + 1) []) = some v ∧
      Storable.ofVal v = some (BitVec.ofNat 64 (min k S)) := by
    rw [hkv]
    by_cases hlt : S < k
    · rw [ite_eq_left (by cxx_omega)]
      refine ⟨_, by simp [Mem.read_loc, Mem.val_allocate]; rfl, ?_⟩
      rw [Nat.min_eq_right (by cxx_omega), ← hS, BitVec.ofNat_toNat, BitVec.setWidth_eq]; rfl
    · rw [ite_eq_right (by cxx_omega), Nat.min_eq_left (by cxx_omega), hWEa]; exact ⟨_, rfl, rfl⟩
  obtain ⟨vm, hvm, hofm⟩ := hmin
  refine ⟨vm, hvm, _, hofm, by simp [Mem.val_allocate], Storable.toVal (BitVec.ofNat 64 k),
    by rw [Mem.read_deallocate_other (by cxx_omega), hWEa]; rfl, _, Storable.ofVal_toVal _, ?_⟩
  simp only [Mem.deallocate_next, Mem.allocate_next]
  have hws : BitVec.ofNat 64 k - BitVec.ofNat 64 (min k S) = BitVec.ofNat 64 (k - min k S) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, hkv, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by cxx_omega : min k S < 2 ^ 64),
      Nat.mod_eq_of_lt (by cxx_omega : k - min k S < 2 ^ 64)]
    cxx_omega
  have hwl : BitVec.ofNat 64 k - BitVec.ofNat 64 (k - min k S) = BitVec.ofNat 64 (min k S) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, hkv, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by cxx_omega : min k S < 2 ^ 64),
      Nat.mod_eq_of_lt (by cxx_omega : k - min k S < 2 ^ 64)]
    cxx_omega
  rw [hws, hwl]
  -- The memory before `number_chunk` is made, and the view of the digits there.
  have hMc : ∀ b, b < M.next → (((M.allocate (Storable.toVal wsz)).deallocate M.next).allocate
      CppClass.std.string_view_i8.indeterminate).val b = M.val b := fun b hb => by
    rw [alloc_val ((M.allocate (Storable.toVal wsz)).deallocate M.next) _ b (by simp; cxx_omega),
      Mem.val_deallocate_ne (by cxx_omega), alloc_val _ _ b hb]
  have hwfc := Mem.wf_allocate (Mem.wf_deallocate (Mem.wf_allocate hwfM (Storable.toVal wsz)) (b := M.next) (by simp))
    CppClass.std.string_view_i8.indeterminate
  have hM1c : ∀ b, b < M1.next → (((M.allocate (Storable.toVal wsz)).deallocate M.next).allocate
      CppClass.std.string_view_i8.indeterminate).val b = M1.val b := fun b hb => by
    rw [hMc b (by cxx_omega), hfrM b hb]
  -- `number_chunk = number_str.substr(window_start, window_len)`, in block `M.next + 1`.
  have hvc := viewAt_frame hv1 hwf1 hM1c
  cxx_step
  case hold => simp [Mem.read_loc, Mem.val_allocate]; rfl
  case hpos => rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by cxx_omega)]; cxx_omega
  case hob => intro pb pp ob op h1 h2; left; simp at h1 h2; cxx_omega
  case hsep =>
    intro e he hb
    rw [viewData_of_val (hM1c _ (by cxx_omega))] at he
    rw [viewData_unique he hdv1] at hb; simp [Ptr.block] at hb; cxx_omega
  intro Md hvd hsd hdd hcMd
  have hwfd := hcMd.wf (by cxx_wf)
  have hnd := hcMd.next_eq
  have hfrd := hcMd.val_lt
  have hpathd := hcMd.paths
  simp only [Mem.allocate_next, Mem.deallocate_next] at hnd hfrd
  have hwsv : (BitVec.ofNat 64 (k - min k S)).toNat = k - min k S := Nat.mod_eq_of_lt (by cxx_omega)
  have hlnv : (BitVec.ofNat 64 (min k S)).toNat = min k S := Nat.mod_eq_of_lt (by cxx_omega)
  rw [hwsv, hlnv] at hvd
  rw [hwsv] at hdd
  have hMd : ∀ b, b < M.next → Md.val b = M.val b := fun b hb => by
    rw [hfrd b (by cxx_omega) (by simp [Ptr.block]; cxx_omega), hMc b hb]
  have hdc : viewData Md (.loc (M.next + 1) []) (.loc cb1 [ci1 + (k - min k S)]) := by
    have := hdd _ ((viewData_of_val (hM1c _ (by cxx_omega))).mpr hdv1)
    rwa [show (Ptr.loc cb1 [ci1]).offset ((k - min k S : Nat) : Int) = .loc cb1 [ci1 + (k - min k S)] by
      simp [Ptr.offset]; cxx_omega] at this
  generalize hch : (ds.drop (k - min k S)).take (min k S) = ch at hvd
  -- `std::string{number_chunk}`, in block `Md.next`.
  cxx_step
  case hwf => exact Mem.wf_allocate hwfd _
  case hold => simp [Mem.read_loc, Mem.val_allocate]; rfl
  case hv => exact viewAt_allocate hvd hwfd _
  case hob => intro pb pp ob op h1 h2; left; simp at h1 h2; cxx_omega
  case hsep =>
    intro e he hb
    rw [viewData_unique he (viewData_allocate hvd hwfd hdc _)] at hb; simp [Ptr.block] at hb; cxx_omega
  intro Mf hsf hvf hkMf hfreshf hpathf
  have hwff := hkMf.wf
  have hnf := hkMf.next_le
  have hfrf := hkMf.val
  simp only [Mem.allocate_next] at hnf hfrf hfreshf
  have hMf : ∀ b, b < M.next → Mf.val b = M.val b := fun b hb => by
    rw [hfrf b (by cxx_omega) (by simp [Ptr.block]; cxx_omega), alloc_val _ _ b (by cxx_omega), hMd b hb]
  -- `std::stoull` reads the whole window: its digits, all valid, and their value, which fits a limb.
  have hchl : ch.length = min k S := by rw [← hch]; simp; cxx_omega
  have hchne : ch ≠ [] := fun e => by rw [e] at hchl; simp at hchl; cxx_omega
  have hchd : ∀ c ∈ ch, digitOk B c = true := fun c hc =>
    hok c (by rw [← hch] at hc; exact List.mem_of_mem_drop (List.mem_of_mem_take hc))
  obtain ⟨hri, hrlt⟩ := readInteger_window hB2 ch hchne hchd
  have hW64 : W ≤ 64 := by decide
  have hfitW : digitsValue B ch < 2 ^ W := Nat.lt_of_lt_of_le hrlt
    (by rw [hchl, ← hBS]; exact Nat.pow_le_pow_right (by cxx_omega) (by cxx_omega))
  have hfit64 : digitsValue B ch < 2 ^ 64 := Nat.lt_of_lt_of_le hfitW (Nat.pow_le_pow_right (by decide) hW64)
  rw [wp_string_to_unsigned hsf (.loc Mr.next []) bs (by unfold ValidBase; cxx_omega) (by rw [hB, hri]; simp; cxx_omega)
    (by rw [hB, hri]; simpa using hfit64)]
  rw [ite_eq_right (by simp), hB, hri]
  have hPf : Mf.read (.loc Mr.next []) = some (Storable.toVal x) := by
    rw [Mem.read_of_val_eq (hMf _ (by cxx_omega)), hP]
  obtain ⟨Mg, hwg⟩ := Mem.write_exists Mf Mr.next [] (Storable.toVal (BitVec.ofNat 64 ch.length)) _ hPf
  refine ⟨Mg, hwg, ?_⟩
  -- `~string()` of the copy.
  obtain ⟨sc, hdsc, hscl, hsch⟩ := string_store hsf hwff hfreshf
  have hkg := string_keep' (M' := Mg) hsf hdsc (Mem.val_write_other _ _ _ _ _ _ hwg (by cxx_omega))
    (Mem.val_write_other _ _ _ _ _ _ hwg (by cxx_omega))
  have hwfg := Mem.wf_write hwff hwg
  refine string_dtor_then hkg.1 hwfg hkg.2 _ _ (fun Mh hwfh hnh hfrh => ?_)
  have hnf' : Mf.next = Mg.next := (Mem.write_next _ _ _ _ hwg).symm
  -- `processed` is the window's length.
  have hPh : (Mh.deallocate Md.next).read (.loc Mr.next []) = some (Storable.toVal (BitVec.ofNat 64 ch.length)) := by
    rw [Mem.read_deallocate_other (by cxx_omega), Mem.read_of_val_eq (hfrh _ (by cxx_omega)), Mem.read_write_same _ _ _ _ _ hwg]
  refine ⟨_, hPh, _, Storable.ofVal_toVal _, fun hne => absurd hne (by rw [hchl]; simp), fun _ => ?_⟩
  refine ⟨_, by simp [Mem.read_loc, Mem.val_allocate]; rfl, _, Storable.ofVal_toVal _, ?_⟩
  -- `data.push_back(chunk_value)`.
  have hwfh' := Mem.wf_deallocate hwfh (b := Md.next) (by cxx_omega)
  have hwfi := Mem.wf_allocate hwfh' (Storable.toVal (cvt (BitVec.ofInt 64 (ch.length, (digitsValue B ch : Int)).2)))
  have hMi : ∀ b, b < M.next → b ≠ Mr.next → ((Mh.deallocate Md.next).allocate
      (Storable.toVal (cvt (BitVec.ofInt 64 (ch.length, (digitsValue B ch : Int)).2)))).val b = M.val b :=
    fun b hb hbp => by
      rw [alloc_val _ _ b (by simp; cxx_omega), Mem.val_deallocate_ne (by cxx_omega), hfrh b (by cxx_omega),
        Mem.val_write_other _ _ _ _ _ _ hwg (Ne.symm hbp), hMf b hb]
  have hkL' : S * L.length = ds.length - k := hkL.resolve_left (by cxx_omega)
  have hLn : L.length ≤ ds.length := by
    have : L.length ≤ S * L.length := Nat.le_mul_of_pos_left _ (by cxx_omega)
    cxx_omega
  obtain ⟨hvi, hvdi⟩ := vec_keep hvM (fun b hb => hMi b (by
      rcases hb with rfl | ⟨d, hd', hb'⟩
      · cxx_omega
      · have := hstoM d b hd' hb'; cxx_omega) (by
      rcases hb with rfl | ⟨d, hd', hb'⟩
      · cxx_omega
      · exact (hstoM d b hd' hb').2.1))
  have hg := CxxTarget.stdImpl.grow_le L.length L.length (L.length + 1)
  have hPi : ((Mh.deallocate Md.next).allocate
      (Storable.toVal (cvt (BitVec.ofInt 64 (ch.length, (digitsValue B ch : Int)).2)))).read (.loc Mr.next []) =
      some (Storable.toVal (BitVec.ofNat 64 ch.length)) := by rw [alloc_read_old _ _ _ (by simp; cxx_omega), hPh]
  have hnMi : ((Mh.deallocate Md.next).allocate
      (Storable.toVal (cvt (BitVec.ofInt 64 (ch.length, (digitsValue B ch : Int)).2)))).next = Mh.next + 1 := by simp
  have hYs : (((Mh.deallocate Md.next).allocate
      (Storable.toVal (cvt (BitVec.ofInt 64 (ch.length, (digitsValue B ch : Int)).2)))).val Mh.next).isSome = true := by
    simp [Mem.val_allocate]
  have hN1 : (((Mh.deallocate Md.next).allocate
      (Storable.toVal (cvt (BitVec.ofInt 64 (ch.length, (digitsValue B ch : Int)).2)))).val (M.next + 1)).isSome =
      true := by
    rw [alloc_val _ _ _ (by simp; cxx_omega), Mem.val_deallocate_ne (by cxx_omega), hfrh _ (by cxx_omega),
      Mem.val_write_other _ _ _ _ _ _ hwg (by cxx_omega)]
    obtain ⟨_, _, _, hr, _⟩ := hvf; exact Mem.val_isSome_of_read hr
  generalize ((Mh.deallocate Md.next).allocate
      (Storable.toVal (cvt (BitVec.ofInt 64 (ch.length, (digitsValue B ch : Int)).2)))) = Mi at *
  refine wp_vector_push_back CxxTarget.stdImpl Val.indeterminate hvi hwfi (by simp; cxx_omega) _ _ _
    (fun Mj hvj hkMj hdj hpathj => ?_)
  have hwfj := hkMj.wf
  have hnj := hkMj.next_le
  have hfrj := hkMj.val₂
  obtain ⟨dM, hdM⟩ := vectorAt_data hvM
  have hdMi := hvdi dM hdM
  have hJ : ∀ b, b < Mi.next → b ≠ M1.next → dM.block ≠ some b → Mj.val b = Mi.val b := fun b hb h1 h2 =>
    hfrj b hb (by simp [Ptr.block]; cxx_omega) (fun d hd => by rw [vectorData_unique hd hdMi]; exact h2)
  have hdMb : ∀ b, dM.block = some b → M1.next < b ∧ b ≠ Mr.next ∧ b ≠ Mr.next + 1 ∧ b < M.next :=
    fun b hb => hstoM dM b hdM hb
  have hstoJ : ∀ d b, vectorData Mj (.loc M1.next []) d → d.block = some b →
      (M1.next < b ∧ b ≠ Mr.next ∧ b ≠ Mr.next + 1 ∧ b < M.next) ∨ (Mi.next ≤ b ∧ b < Mj.next) := by
    intro d b hd hb
    have hlt := vectorData_blk_lt hvj hd hwfj b hb
    by_cases hbi : b < Mi.next
    · left; rw [vectorData_unique (hdj d b hd hb hbi) hdMi] at hb; exact hdMb b hb
    · right; cxx_omega
  have hY : Mh.next ≥ M.next + 3 := by cxx_omega
  have hrWE : (Mj.deallocate Mh.next).read (.loc (Mr.next + 1) []) = some (Storable.toVal (BitVec.ofNat 64 k)) := by
    rw [Mem.read_deallocate_other (by cxx_omega), Mem.read_of_val_eq (hJ _ (by cxx_omega) (by cxx_omega)
      (fun e => by have := hdMb _ e; cxx_omega)), Mem.read_of_val_eq (hMi _ (by cxx_omega) (by cxx_omega)), hWE]
  obtain ⟨Ml, hwl⟩ := Mem.write_exists (Mj.deallocate Mh.next) (Mr.next + 1) []
    (Storable.toVal (BitVec.ofNat 64 (k - min k S))) _ hrWE
  have hMm : ∀ b, b ≠ M.next + 1 → b ≠ Mr.next + 1 → b ≠ Mh.next →
      (Ml.deallocate (M.next + 1)).val b = Mj.val b :=
    fun b h1 h2 h3 => by
      rw [Mem.val_deallocate_ne h1, Mem.val_write_other _ _ _ _ _ _ hwl (Ne.symm h2),
        Mem.val_deallocate_ne h3]
  have hnl : Ml.next = Mj.next := by rw [Mem.write_next _ _ _ _ hwl]; rfl
  refine ⟨by rw [hJ _ (by cxx_omega) (by cxx_omega) (fun e => by have := hdMb _ e; cxx_omega)]; exact hYs, Ml, hwl,
    by rw [Mem.val_write_other _ _ _ _ _ _ hwl (by cxx_omega), Mem.val_deallocate_ne (by cxx_omega),
      hJ _ (by cxx_omega) (by cxx_omega) (fun e => by have := hdMb _ e; cxx_omega)]; exact hN1, ?_, ?_⟩
  · -- The invariant, for `window_start` and one more limb.
    have hx : (cvt (BitVec.ofNat 64 (digitsValue B ch))).toNat = digitsValue B ch := by
      rw [hcvt, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfit64, Nat.mod_eq_of_lt hfitW]
    have hsplit : ds.drop (k - min k S) = ch ++ ds.drop k := by
      rw [← hch]
      have : ds.drop k = (ds.drop (k - min k S)).drop (min k S) := by rw [List.drop_drop]; congr 1; cxx_omega
      rw [this, List.take_append_drop]
    have hpow : B ^ (ds.drop k).length = 2 ^ (W * L.length) := by
      rw [List.length_drop, ← hkL', Nat.pow_mul, hBS, ← Nat.pow_mul]
    obtain ⟨hvm', hvdm⟩ := vec_keep (M' := Ml.deallocate (M.next + 1)) hvj (fun b hb => hMm b (by
        rcases hb with rfl | ⟨d, hd', hb'⟩
        · cxx_omega
        · rcases hstoJ d b hd' hb' with h | h <;> cxx_omega) (by
        rcases hb with rfl | ⟨d, hd', hb'⟩
        · cxx_omega
        · rcases hstoJ d b hd' hb' with h | h <;> cxx_omega) (by
        rcases hb with rfl | ⟨d, hd', hb'⟩
        · cxx_omega
        · rcases hstoJ d b hd' hb' with h | h <;> cxx_omega))
    refine ⟨k - min k S, L ++ [cvt (BitVec.ofNat 64 (digitsValue B ch))], by cxx_omega, ?_, ?_, ?_,
      ⟨BitVec.ofNat 64 ch.length, ?_⟩,
      ?_, ?_, ?_,
      Mem.wf_deallocate (Mem.wf_write (Mem.wf_deallocate hwfj (by cxx_omega)) hwl) (by cxx_omega), by cxx_omega⟩
    · by_cases hlt : S < k
      · right; rw [List.length_append, List.length_singleton, Nat.mul_succ]; cxx_omega
      · left; cxx_omega
    · rw [value_append_single, hx, hvalL, hsplit, digitsValue_append, hpow, Nat.mul_comm (digitsValue B ch),
        Nat.add_comm]
    · rw [Mem.read_deallocate_other (by cxx_omega), Mem.read_write_same _ _ _ _ _ hwl]
    · rw [Mem.read_deallocate_other (by cxx_omega), Mem.read_write_other _ _ _ _ _ _ _ hwl (.inl (by cxx_omega)),
        Mem.read_deallocate_other (by cxx_omega), Mem.read_of_val_eq (hJ _ (by cxx_omega) (by cxx_omega)
          (fun e => by have := hdMb _ e; cxx_omega)), hPi]
    · simpa [List.map_append] using hvm'
    · intro d b hd hb
      have hdj' : vectorData Mj (.loc M1.next []) d :=
        (viewData_of_val (b := M1.next) (hMm _ (by cxx_omega) (by cxx_omega) (by cxx_omega))).mp hd
      rcases hstoJ d b hdj' hb with h | h
      · exact ⟨h.1, h.2.1, h.2.2.1, by cxx_omega⟩
      · exact ⟨by cxx_omega, by cxx_omega, by cxx_omega, by cxx_omega⟩
    · intro b hb
      rw [hMm b (by cxx_omega) (by cxx_omega) (by cxx_omega), hJ b (by cxx_omega) (by cxx_omega) (fun e => by have := hdMb _ e; cxx_omega),
        hMi b (by cxx_omega) (by cxx_omega), hfrM b hb]
  · -- The measure: `window_end` decreases.
    rw [Mem.read_deallocate_other (by cxx_omega), Mem.read_write_same _ _ _ _ _ hwl, hWE]
    show (BitVec.ofNat 64 (k - min k S)).toNat < (BitVec.ofNat 64 k).toNat
    rw [hkv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by cxx_omega)]
    cxx_omega

/-- `from_string_2` is `fromStringPow2` for base 2, a window of `W` digits per limb. -/
theorem from_string_2_eq (str ret : Ptr) : ∃ vind esz cvt, (0 < esz ∧ esz ≤ 8) ∧
    (∀ x : BitVec 64, cvt x = x.setWidth W) ∧
    Cpp.yabil.bigint.impl.anonymous.from_string_2 str ret =
      fromStringPow2 2#32 (BitVec.ofNat 64 W) vind esz cvt str ret :=
  ⟨_, _, _, by decide, fun x => by first | rfl | exact (BitVec.setWidth_eq x).symm, rfl⟩

/-- `from_string_16` is `fromStringPow2` for base 16, a window of `W / 4` digits per limb. -/
theorem from_string_16_eq (str ret : Ptr) : ∃ vind esz cvt, (0 < esz ∧ esz ≤ 8) ∧
    (∀ x : BitVec 64, cvt x = x.setWidth W) ∧
    Cpp.yabil.bigint.impl.anonymous.from_string_16 str ret =
      fromStringPow2 16#32 (BitVec.ofNat 64 (W / 4)) vind esz cvt str ret :=
  ⟨_, _, _, by decide, fun x => by first | rfl | exact (BitVec.setWidth_eq x).symm, rfl⟩

/-- **`from_string_2(str)`** of a view of `cs ≠ []` (fewer than `2^60` characters), into the live `BigInt` object at
`(rb, rp)` (outside the characters of `str`), the literals of `check_conversion` as at the start: for a valid binary
string the result is canonical with `toInt = parseSpec 2 cs`, in storage of its own (`Parsed`); otherwise
`std::invalid_argument` (`ParseFails`). -/
theorem from_string_2_correct (str : Ptr) (cs : List (BitVec 8)) (hne : cs ≠ []) (hlen : cs.length < 2 ^ 60)
    (rb : Nat) (rp : List Nat) (m : Mem) (hwf : m.wf) (h : viewAt 64 m str cs) (hl : ConvLits m) (v0 v1 : Val)
    (hret : m.read (.loc rb rp) = some (.struct [v0, v1])) (hsep : ∀ d, viewData m str d → d.block ≠ some rb) :
    wp (Cpp.yabil.bigint.impl.anonymous.from_string_2 str (.loc rb rp)) (fun _ m' => Parsed 2 cs m rb rp m')
      (ParseFails 2 cs m) m := by
  obtain ⟨vind, esz, cvt, hesz, hcvt, heq⟩ := from_string_2_eq str (.loc rb rp)
  rw [heq]
  exact fromStringPow2_correct _ _ vind esz cvt 2 W rfl (by decide) (by simp; decide) (by decide) rfl hesz hcvt str
    cs hne
    hlen rb rp m hwf h hl v0 v1 hret hsep

/-- **`from_string_16(str)`**: as `from_string_2_correct`, for hexadecimal digits (`0`-`9`, `a`-`f`, `A`-`F`). -/
theorem from_string_16_correct (str : Ptr) (cs : List (BitVec 8)) (hne : cs ≠ []) (hlen : cs.length < 2 ^ 60)
    (rb : Nat) (rp : List Nat) (m : Mem) (hwf : m.wf) (h : viewAt 64 m str cs) (hl : ConvLits m) (v0 v1 : Val)
    (hret : m.read (.loc rb rp) = some (.struct [v0, v1])) (hsep : ∀ d, viewData m str d → d.block ≠ some rb) :
    wp (Cpp.yabil.bigint.impl.anonymous.from_string_16 str (.loc rb rp)) (fun _ m' => Parsed 16 cs m rb rp m')
      (ParseFails 16 cs m) m := by
  obtain ⟨vind, esz, cvt, hesz, hcvt, heq⟩ := from_string_16_eq str (.loc rb rp)
  rw [heq]
  exact fromStringPow2_correct _ _ vind esz cvt 16 (W / 4) rfl (by decide) (by simp; decide) (by decide) (by decide)
    hesz
    hcvt str cs hne hlen rb rp m hwf h hl v0 v1 hret hsep

/-! ## `from_string_any` -/

/-- The value of digits with one more digit at the end. -/
theorem digitsValue_snoc (B : Nat) (l : List (BitVec 8)) (c : BitVec 8) :
    digitsValue B (l ++ [c]) = digitsValue B l * B + (digitOf c).toNat := by
  rw [digitsValue_append]; simp [digitsValue]

/-- The value of digits of `B` is below `B ^ length`. -/
theorem digitsValue_lt_pow {B : Nat} (l : List (BitVec 8)) (h : ∀ c ∈ l, digitOk B c = true) :
    digitsValue B l < B ^ l.length := by
  have := CxxStd.foldl_digits_lt (base := B) (l.map fun c => (digitOf c).toNat) 0 (fun d hd => by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hd
    have := h c hc; simp only [digitOk, decide_eq_true_eq] at this; cxx_omega)
  unfold digitsValue
  rw [List.foldl_map, List.length_map] at this
  simpa using this

/-- A canonical number below `16 ^ j` has at most `j` limbs. -/
theorem length_le_of_value_lt_pow16 {xs : List (BitVec W)} (hn : Normalized xs) {j : Nat} (h : value xs < 16 ^ j) :
    xs.length ≤ j := by
  by_cases h0 : xs = []
  · simp [h0]
  have hp := pow_le_val xs hn h0
  have hW : 4 ≤ W := by decide
  refine Nat.le_of_not_lt fun hlt => ?_
  have : 2 ^ (4 * j) ≤ 2 ^ (W * (xs.length - 1)) :=
    Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul hW (by cxx_omega))
  have e : 2 ^ (4 * j) = 16 ^ j := by rw [Nat.pow_mul]
  cxx_omega

/-- The throw of `from_string_any` for characters `cs` that are not a number in `base`: a `std::invalid_argument`,
and no block below `m.next` changed but `rb`, whose `BigInt` the catch destroyed; the block `rb` is still there. -/
def ParseFailsAny (base : Nat) (cs : List (BitVec 8)) (m : Mem) (rb : Nat) (e : Exn) (m' : Mem) : Prop :=
  parseSpec base cs = none ∧ e.type = "std::invalid_argument" ∧ m'.wf ∧ m.next ≤ m'.next ∧
    (∀ b, b < m.next → b ≠ rb → m'.val b = m.val b) ∧ (m'.val rb).isSome = true

/-- The result of `from_string_any` while it reads the digits, at `(rb, rp)`: canonical, worth `v`, its storage in
blocks from `lo` on. -/
def AccAt (M : Mem) (rb : Nat) (rp : List Nat) (lo v : Nat) : Prop :=
  ∃ xs s, bigIntAt M rb rp xs s ∧ WellFormed xs s ∧ toInt xs s = v ∧
    ∀ d b, vectorData M (.loc rb (rp ++ [0])) d → d.block = some b → lo ≤ b

/-- A `BigInt` whose block and storage keep their values keeps its limbs, sign and storage. -/
theorem bigint_keep {M M' : Mem} {t : Nat} {tp : List Nat} {xs : List (BitVec W)} {s : BitVec 8}
    (h : bigIntAt M t tp xs s) (ht : M'.val t = M.val t)
    (hs : ∀ d b, vectorData M (.loc t (tp ++ [0])) d → d.block = some b → M'.val b = M.val b) :
    bigIntAt M' t tp xs s ∧ ∀ d, vectorData M' (.loc t (tp ++ [0])) d ↔ vectorData M (.loc t (tp ++ [0])) d :=
  ⟨bigIntAt_congr h ht (fun d hd b hb => hs d b hd hb), fun _ => viewData_of_val ht⟩

/-- `BigInt{int}` of `get_digit_value`'s result holds `digitOf`. -/
theorem toInt_digitOf : ∀ c : BitVec 8, (BitVec.ofInt 32 (digitOf c)).toInt = digitOf c := by decide

/-- A canonical number worth the value of digits of `B ≤ 16` has at most as many limbs as digits. -/
theorem length_le_digits {xs : List (BitVec W)} {s : BitVec 8} {B : Nat} (hB : B ≤ 16) {l : List (BitVec 8)}
    (hw : WellFormed xs s) (hl : ∀ c ∈ l, digitOk B c = true) (h : toInt xs s = digitsValue B l) :
    xs.length ≤ l.length := by
  refine length_le_of_value_lt_pow16 hw.1 ?_
  rw [value_eq_of_toInt h]
  exact Nat.lt_of_lt_of_le (digitsValue_lt_pow l hl) (Nat.pow_le_pow_left hB _)

set_option maxHeartbeats 4000000 in
/-- The loop of `from_string_any` over the characters of `str` from the second: for each, `check_conversion`, then
`result *= BigInt{base}; result += BigInt{converted}`. From `result` worth the value of `pre`, it ends worth the value
of `pre` and the characters after the first when they are digits of `base`; otherwise `check_conversion` throws. -/
theorem any_loop (str : Ptr) (cs : List (BitVec 8)) (base : BitVec 32) (hb : 2 ≤ base.toNat ∧ base.toNat ≤ 16)
    (rb : Nat) (rp : List Nat) (lo : Nat) (pre : List (BitVec 8))
    (hpre : pre.length ≤ 1) (hpreok : ∀ c ∈ pre, digitOk base.toNat c = true) (hlen : cs.length < 2 ^ 50)
    (hne : cs ≠ []) (cb ci : Nat) (M : Mem) (hwf : M.wf) (h : viewAt 64 M str cs) (hd : viewData M str (.loc cb [ci]))
    (hl : ConvLits M)
    (hacc : AccAt M rb rp lo (digitsValue base.toNat pre)) (hlo : lo ≤ M.next) (hrb : rb < lo)
    (hstr : ∀ sb sp, str = .loc sb sp → sb < lo ∧ sb ≠ rb) (hcb : cb < lo ∧ cb ≠ rb)
    (hcc : Cpp.string_literal_82683723CC06759E.memoryBlock < lo ∧ Cpp.string_literal_82683723CC06759E.memoryBlock ≠ rb) (htn : Cpp.string_literal_C0D00CC892FF84B.memoryBlock < lo ∧ Cpp.string_literal_C0D00CC892FF84B.memoryBlock ≠ rb)
    (Q : Ptr → Mem → Prop) (E : Exn → Mem → Prop)
    (hq : (∀ c ∈ cs.drop 1, digitOk base.toNat c = true) → ∀ M', M'.wf → M.next ≤ M'.next →
      AccAt M' rb rp lo (digitsValue base.toNat (pre ++ cs.drop 1)) →
      (∀ b, b < lo → b ≠ rb → M'.val b = M.val b) →
      (∀ q, PathDisjoint rp q → M'.read (.loc rb q) = M.read (.loc rb q)) → Q ((Ptr.loc cb [ci]).offset cs.length) M')
    (hE : (∃ c ∈ cs.drop 1, digitOk base.toNat c = false) → ∀ e M', e.type = "std::invalid_argument" → M'.wf →
      M.next ≤ M'.next → (∃ v, AccAt M' rb rp lo v) → (∀ b, b < lo → b ≠ rb → M'.val b = M.val b) → E e M') :
    wp (forIn forever ((Ptr.loc cb [ci]).offset 1) fun _ __s => do
        let __t14 ← string_view.end_ 64 str
        let __t15 ← Cxx.ptrEq __s __t14
        if (!__t15) = false then pure (ForInStep.done __s)
          else do
            let __t16 : BitVec 8 ← load __s
            let __t17 ← ctype.tolower (BitVec.setWidth 32 __t16)
            let __t18 ← Cpp.yabil.bigint.get_digit_value __t17
            let __t19 : BitVec 8 ← load __s
            Cpp.yabil.bigint.check_conversion __t19 __t18 base
            let __t20 ← alloc CppClass.yabil.bigint.BigInt.indeterminate
            onThrow (Cpp.yabil.bigint.BigInt.«ctor<unsigned int>» __t20 base 0#8) (free __t20)
            let _ ← onThrow (Cpp.yabil.bigint.BigInt.«operator*=» (Ptr.loc rb rp) __t20) do
              Cpp.yabil.bigint.BigInt.dtor __t20
              free __t20
            Cpp.yabil.bigint.BigInt.dtor __t20
            free __t20
            let __t24 ← alloc CppClass.yabil.bigint.BigInt.indeterminate
            onThrow (Cpp.yabil.bigint.BigInt.«ctor<int>» __t24 __t18) (free __t24)
            let _ ← onThrow (Cpp.yabil.bigint.BigInt.«operator+=» (Ptr.loc rb rp) __t24) do
              Cpp.yabil.bigint.BigInt.dtor __t24
              free __t24
            Cpp.yabil.bigint.BigInt.dtor __t24
            free __t24
            let __t28 ← ptrAdd __s 1
            pure (ForInStep.yield __t28)) Q E M := by
  obtain ⟨sb, sp, rfl⟩ : ∃ sb sp, str = .loc sb sp := by
    obtain ⟨_, _, _, hr, _⟩ := h; cases str with | null => simp [Mem.read] at hr | loc b p => exact ⟨b, p, rfl⟩
  have hsb := hstr sb sp rfl
  have hn := viewAt_length_lt h
  have hn0 : 0 < cs.length := List.length_pos_iff.mpr hne
  apply wp_forever _ _ (fun p M' => ∃ j, 1 ≤ j ∧ j ≤ cs.length ∧ p = (Ptr.loc cb [ci]).offset j ∧
      (∀ i (_ : 1 ≤ i) (_ : i < j) (hi : i < cs.length), digitOk base.toNat cs[i] = true) ∧
      AccAt M' rb rp lo (digitsValue base.toNat (pre ++ (cs.drop 1).take (j - 1))) ∧
      (∀ b, b < lo → b ≠ rb → M'.val b = M.val b) ∧ M'.wf ∧ M.next ≤ M'.next ∧
      (∀ q, PathDisjoint rp q → M'.read (.loc rb q) = M.read (.loc rb q)))
    (fun p _ => ((Ptr.loc cb [ci]).lastIndex + cs.length) - p.lastIndex)
  · exact ⟨1, by cxx_omega, by cxx_omega, rfl, fun i h1 h2 => absurd h2 (by cxx_omega), by simpa using hacc,
      fun b _ _ => rfl, hwf, Nat.le_refl _, fun _ _ => rfl⟩
  rintro p M' ⟨j, hj1, hjn, rfl, hok, hacc', hfr', hwf', hn', hpM'⟩
  have hv' := viewAt_move (M' := M') (q := .loc sb sp) h (Mem.read_of_val_eq (hfr' sb hsb.1 hsb.2))
    (fun d b hd' hb' => by
      rw [viewData_unique hd' hd] at hb'; simp only [Ptr.block, Option.some.injEq] at hb'
      rw [← hb']; exact hfr' _ hcb.1 hcb.2)
  have hA' := viewAt_arrayAt hv'.1 (hv'.2 _ hd)
  simp only [wp_bind]
  refine wp_string_view_end hv'.1 _ _ (fun d0 hd0 => ?_)
  obtain rfl := viewData_unique hd0 (hv'.2 _ hd)
  rw [wp_ptrEq_range (fun _ => hA') j cs.length hjn (Nat.le_refl _)]
  by_cases hjn' : j = cs.length
  · -- The end: every character after the first was a digit.
    subst hjn'
    simp only [decide_true, Bool.not_true, ite_true, wp_pure]
    refine hq (fun c hc => ?_) M' hwf' hn' ?_ hfr' hpM'
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
      simp only [List.getElem_drop]
      exact hok (1 + i) (by cxx_omega) (by simp at hi; cxx_omega) _
    · rwa [List.take_of_length_le (by simp)] at hacc'
  have hj' : j < cs.length := by cxx_omega
  simp only [hjn', decide_false, Bool.not_false, Bool.true_eq_false, ite_false, wp_bind]
  rw [wp_load_arrayAt hA' j hj', wp_ctype_tolower]
  refine wp_consequence (fun r M2 h => ?_) (fun _ _ h => h.elim) (get_digit_value_lower cs[j] M')
  obtain ⟨hM2, rfl⟩ := h
  subst M2
  rw [wp_load_arrayAt hA' j hj']
  have hlit : ConvLits M' := convLits_of_val hl (hfr' _ hcc.1 hcc.2) (hfr' _ htn.1 htn.2)
  by_cases hbad : digitOk base.toNat cs[j] = false
  · obtain ⟨xs, sx, hbx, hwx, htx, hsx⟩ := hacc'
    exact check_conversion_throws _ base hbad M' hwf' hlit _ _ (fun e M'' ⟨hty, hwf'', hn'', hfr''⟩ =>
      hE ⟨cs[j], List.mem_iff_getElem.mpr ⟨j - 1, by simp; cxx_omega, by simp; congr 1; cxx_omega⟩, hbad⟩
        e M'' hty hwf'' (by cxx_omega) ⟨_, xs, sx, (bigint_keep hbx (hfr'' rb (by cxx_omega)) (fun d b hd hb =>
          hfr'' b (vectorData_blk_lt hbx.1 hd hwf' b hb))).1, hwx, htx, fun d b hd hb =>
          hsx d b ((bigint_keep hbx (hfr'' rb (by cxx_omega)) (fun d b hd hb =>
            hfr'' b (vectorData_blk_lt hbx.1 hd hwf' b hb))).2 d |>.mp hd) hb⟩
        (fun b hb hbr => by rw [hfr'' b (by cxx_omega), hfr' b hb hbr]))
  have hokj : digitOk base.toNat cs[j] = true := by simpa using hbad
  refine check_conversion_ok _ base hokj _ _ _ ?_
  -- `result` holds `xs`, worth the value `V` of the digits so far.
  obtain ⟨xs, sx, hbx, hwx, htx, hsx⟩ := hacc'
  have hB16 := hb.2
  have hpok : ∀ c ∈ pre ++ (cs.drop 1).take (j - 1), digitOk base.toNat c = true := by
    intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · exact hpreok c hc
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
      simp only [List.getElem_take, List.getElem_drop]
      exact hok (1 + i) (by cxx_omega) (by simp at hi; cxx_omega) _
  have hVlt := digitsValue_lt_pow _ hpok
  have hplen : (pre ++ (cs.drop 1).take (j - 1)).length ≤ j := by simp; cxx_omega
  have hlx := length_le_digits hB16 hwx hpok htx
  have hV16 : digitsValue base.toNat (pre ++ (cs.drop 1).take (j - 1)) < 16 ^ j :=
    Nat.lt_of_lt_of_le hVlt (Nat.le_trans (Nat.pow_le_pow_left hB16 _) (Nat.pow_le_pow_right (by decide) hplen))
  have hxst : ∀ d b, vectorData M' (.loc rb (rp ++ [0])) d → d.block = some b → lo ≤ b ∧ b < M'.next :=
    fun d b hd hb => ⟨hsx d b hd hb, vectorData_blk_lt hbx.1 hd hwf' b hb⟩
  -- `BigInt{base}` in block `X = M'.next`.
  rw [wp_alloc, wp_onThrow]
  obtain ⟨u0, u1, hu⟩ := alloc_bigint_read M'
  refine wp_consequence (fun _ M2 h2 => ?_) (fun _ _ h => h.elim)
    (ctor_unsigned_correct M'.next [] base 0#8 (.inl rfl) _ (Mem.wf_allocate hwf' _) u0 u1 hu)
  obtain ⟨ys, sy, hby, hwy, hty, hwf2, hn2, hfr2, hst2, -⟩ := h2
  simp only [Mem.allocate_next] at hn2 hfr2 hst2
  simp only [signed] at hty
  have hf2 : ∀ b, b < M'.next → M2.val b = M'.val b := fun b hb => by
    rw [hfr2 b (by cxx_omega) (by cxx_omega), alloc_val _ _ b hb]
  have hbx2 := bigint_keep hbx (hf2 rb (by cxx_omega)) (fun d b hd hb => hf2 b (hxst d b hd hb).2)
  have hly : ys.length ≤ 2 := length_le_of_value_lt_pow16 hwy.1
    (by rw [value_eq_of_toInt hty, show (16 : Nat) ^ 2 = 256 from rfl]; cxx_omega)
  -- `result *= BigInt{base}`.
  rw [wp_onThrow]
  refine wp_consequence (fun _ M3 h3 => ?_) (fun _ _ h => h.elim)
    (mulAssign_correct rb rp M'.next [] xs ys sx sy M2 hwf2 hbx2.1 hby hwx.2.2 hwy.2.2 (by cxx_omega)
      (by cxx_omega))
  obtain ⟨-, zs, sz, hbz, hwz, htz, hwf3, hn3, hfr3, hst3, hp3⟩ := h3
  have hxst2 : ∀ d b, vectorData M2 (.loc rb (rp ++ [0])) d → d.block = some b → lo ≤ b ∧ b < M'.next :=
    fun d b hd hb => hxst d b ((hbx2.2 d).mp hd) hb
  have hf3 : ∀ b, b < M2.next → b ≠ rb → (b < lo ∨ M'.next ≤ b) → M3.val b = M2.val b := fun b hb hbr hbl =>
    hfr3 b hb hbr (fun d hd e => by have := hxst2 d b hd e; cxx_omega)
  have hzst : ∀ d b, vectorData M3 (.loc rb (rp ++ [0])) d → d.block = some b → M2.next ≤ b ∧ b < M3.next :=
    fun d b hd hb => ⟨hst3 d hd b hb, vectorData_blk_lt hbz.1 hd hwf3 b hb⟩
  -- `~BigInt()` and the free of the temporary.
  have hby3 := bigint_keep hby (hf3 _ (by cxx_omega) (by cxx_omega) (.inr (by cxx_omega)))
    (fun d b hd hb => hf3 b (vectorData_blk_lt hby.1 hd hwf2 b hb) (by have := hst2 d hd b hb; cxx_omega)
      (.inr (by have := hst2 d hd b hb; cxx_omega)))
  simp only [wp_free_loc]
  refine dtor_free_temp hwf3 hby3.1 (fun d hd e => by
      have := hst2 d ((hby3.2 d).mp hd) _ e; cxx_omega) _ _ (fun M4 hwf4 hn4 hfr4 => ?_)
  have hf4 : ∀ b, b ≠ M'.next → (b < M'.next ∨ M2.next ≤ b) → M4.val b = M3.val b := fun b h1 h2 =>
    hfr4 b h1 (fun d hd e => by
      have := hst2 d ((hby3.2 d).mp hd) b e; have := vectorData_blk_lt hby.1 ((hby3.2 d).mp hd) hwf2 b e; cxx_omega)
  -- `BigInt{converted}` in block `Y = M4.next`.
  rw [wp_alloc, wp_onThrow]
  obtain ⟨w0, w1, hw⟩ := alloc_bigint_read M4
  refine wp_consequence (fun _ M5 h5 => ?_) (fun _ _ h => h.elim)
    (ctor_int_correct M4.next [] (BitVec.ofInt 32 (digitOf cs[j])) _ (Mem.wf_allocate hwf4 _) w0 w1 hw)
  obtain ⟨vs, sv, hbv, hwv, htv, hwf5, hn5, hfr5, hst5, -⟩ := h5
  simp only [Mem.allocate_next] at hn5 hfr5 hst5
  rw [toInt_digitOf] at htv
  have hf5 : ∀ b, b < M4.next → M5.val b = M4.val b := fun b hb => by
    rw [hfr5 b (by cxx_omega) (by cxx_omega), alloc_val _ _ b hb]
  have hdj : 0 ≤ digitOf cs[j] ∧ digitOf cs[j] < base.toNat := by
    simpa [digitOk] using hokj
  have hlv : vs.length ≤ 1 := length_le_of_value_lt_pow16 hwv.1 (by
    rw [value_eq_of_toInt (v := (digitOf cs[j]).toNat) (by rw [htv]; cxx_omega)]; cxx_omega)
  have hbz5 := bigint_keep hbz (by rw [hf5 rb (by cxx_omega), hf4 rb (by cxx_omega) (.inl (by cxx_omega))])
    (fun d b hd hb => by
      have := hzst d b hd hb
      rw [hf5 b (by cxx_omega), hf4 b (by cxx_omega) (.inr this.1)])
  have hVz : value zs = digitsValue base.toNat (pre ++ (cs.drop 1).take (j - 1)) * base.toNat := by
    rw [htx, hty] at htz; exact value_eq_of_toInt (by rw [htz]; push_cast; rfl)
  have hlz : zs.length ≤ j + 1 := length_le_of_value_lt_pow16 hwz.1 (by
    rw [hVz, Nat.pow_succ]; exact Nat.mul_lt_mul_of_lt_of_le hV16 (by cxx_omega) (by cxx_omega))
  -- `result += BigInt{converted}`.
  rw [wp_onThrow]
  refine wp_consequence (fun _ M6 h6 => ?_) (fun _ _ h => h.elim)
    (add_assign_correct rb rp M4.next [] zs vs sz sv M5 hwf5 hbz5.1 hbv hwz hwv (by cxx_omega) (by cxx_omega) (by cxx_omega)
      (fun d hd e => by have := hzst d rb ((hbz5.2 d).mp hd) e; cxx_omega)
      (fun d hd e => by have := hzst d _ ((hbz5.2 d).mp hd) e; cxx_omega)
      (fun d hd e => by have := hst5 d hd rb e; cxx_omega)
      (fun dx dy hdx hdy b hb hb' => by
        have := hzst dx b ((hbz5.2 dx).mp hdx) hb; have := hst5 dy hdy b hb'; cxx_omega))
  obtain ⟨-, zs', sz', hbz', hwz', htz', hwf6, hn6, hfr6, hst6, hp6⟩ := h6
  have hzst5 : ∀ d b, vectorData M5 (.loc rb (rp ++ [0])) d → d.block = some b → M2.next ≤ b ∧ b < M3.next :=
    fun d b hd hb => hzst d b ((hbz5.2 d).mp hd) hb
  have hf6 : ∀ b, b < M5.next → b ≠ rb → (b < M2.next ∨ M3.next ≤ b) → M6.val b = M5.val b :=
    fun b hb hbr hbl => hfr6 b hb hbr (fun d hd e => by have := hzst5 d b hd e; cxx_omega)
  -- `~BigInt()` and the free of the second temporary.
  have hbv6 := bigint_keep hbv (hf6 _ (by cxx_omega) (by cxx_omega) (.inr (by cxx_omega)))
    (fun d b hd hb => hf6 b (vectorData_blk_lt hbv.1 hd hwf5 b hb) (by have := hst5 d hd b hb; cxx_omega)
      (.inr (by have := hst5 d hd b hb; cxx_omega)))
  simp only [wp_free_loc]
  refine dtor_free_temp hwf6 hbv6.1 (fun d hd e => by
      have := hst5 d ((hbv6.2 d).mp hd) _ e; cxx_omega) _ _ (fun M7 hwf7 hn7 hfr7 => ?_)
  have hf7 : ∀ b, b ≠ M4.next → (b < M4.next ∨ M5.next ≤ b) → M7.val b = M6.val b := fun b h1 h2 =>
    hfr7 b h1 (fun d hd e => by
      have := hst5 d ((hbv6.2 d).mp hd) b e; have := vectorData_blk_lt hbv.1 ((hbv6.2 d).mp hd) hwf5 b e; cxx_omega)
  -- Everything below `lo` but `result` is as at the start of the iteration.
  have hF : ∀ b, b < lo → b ≠ rb → M7.val b = M'.val b := fun b hb hbr => by
    rw [hf7 b (by cxx_omega) (.inl (by cxx_omega)), hf6 b (by cxx_omega) hbr (.inl (by cxx_omega)), hf5 b (by cxx_omega),
      hf4 b (by cxx_omega) (.inl (by cxx_omega)), hf3 b (by cxx_omega) hbr (.inl hb), hf2 b (by cxx_omega)]
  have hv7 := viewAt_move (M' := M7) (q := .loc sb sp) h
    (Mem.read_of_val_eq (by rw [hF sb hsb.1 hsb.2, hfr' sb hsb.1 hsb.2]))
    (fun d b hd' hb' => by
      rw [viewData_unique hd' hd] at hb'; simp only [Ptr.block, Option.some.injEq] at hb'
      rw [← hb', hF _ hcb.1 hcb.2]; exact hfr' _ hcb.1 hcb.2)
  have hA7 := viewAt_arrayAt hv7.1 (hv7.2 _ hd)
  rw [wp_ptrAdd_offset_arrayAt hA7 j 1 (by cxx_omega) (by cxx_omega), wp_pure]
  have hbz7 := bigint_keep hbz' (hf7 rb (by cxx_omega) (.inl (by cxx_omega))) (fun d b hd hb => by
    have hlt := vectorData_blk_lt hbz'.1 hd hwf6 b hb
    by_cases hb5 : b < M5.next
    · have := hzst5 d b (hst6 d b hd hb hb5) hb; exact hf7 b (by cxx_omega) (.inl (by cxx_omega))
    · exact hf7 b (by cxx_omega) (.inr (by cxx_omega)))
  have hsnoc : (cs.drop 1).take j = (cs.drop 1).take (j - 1) ++ [cs[j]] := by
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by cxx_omega⟩
    rw [List.take_add_one]; simp
  refine ⟨⟨j + 1, by cxx_omega, by cxx_omega, by rw [show ((j : Int) + 1) = ((j + 1 : Nat) : Int) by cxx_omega],
    fun i h1 h2 hi => ?_, ⟨zs', sz', hbz7.1, hwz', ?_, fun d b hd hb => ?_⟩, fun b hb hbr => ?_, hwf7, ?_,
    fun q hq => by
      rw [Mem.read_of_val_eq (hf7 rb (by cxx_omega) (.inl (by cxx_omega))), hp6 q hq, Mem.read_of_val_eq (hf5 rb (by cxx_omega)),
        Mem.read_of_val_eq (hf4 rb (by cxx_omega) (.inl (by cxx_omega))), hp3 q hq, Mem.read_of_val_eq (hf2 rb (by cxx_omega)),
        hpM' q hq]⟩, ?_⟩
  · by_cases hij : i = j
    · subst hij; exact hokj
    · exact hok i h1 (by cxx_omega) hi
  · rw [show j + 1 - 1 = j by cxx_omega, hsnoc, ← List.append_assoc, digitsValue_snoc, htz', htz, htx, hty, htv,
      Int.natCast_add, Int.natCast_mul, Int.toNat_of_nonneg hdj.1, ite_eq_right (by decide)]
  · have hd6 := (hbz7.2 d).mp hd
    have hlt := vectorData_blk_lt hbz'.1 hd6 hwf6 b hb
    by_cases hb5 : b < M5.next
    · have := hzst5 d b (hst6 d b hd6 hb hb5) hb; cxx_omega
    · cxx_omega
  · rw [hF b hb hbr, hfr' b hb hbr]
  · cxx_omega
  · rw [show ((j : Int) + 1) = ((j + 1 : Nat) : Int) by cxx_omega, arrayAt_lastIndex_offset hA7,
      arrayAt_lastIndex_offset hA7]
    cxx_omega

/-- A block that holds a value with no struct `fs` at any path is not the block of a struct `fs`. -/
theorem ne_of_read_struct {m : Mem} {b rb : Nat} {rp : List Nat} {v : Val} {fs : List Val}
    (hb : m.read (.loc b []) = some v) (hr : m.read (.loc rb rp) = some (.struct fs))
    (hv : ∀ p, v.get p ≠ some (.struct fs)) : b ≠ rb := by
  rintro rfl
  rw [Mem.read_loc] at hb hr
  cases e : m.val b with
  | none => simp [e] at hb
  | some v' =>
    simp only [e, Option.bind_some, Val.get, Option.some.injEq] at hb hr
    subst hb; exact hv rp hr

/-- Code `x` that calls a join point `k` of `do` code (a `have`-bound continuation), from what holds where it is
called. -/
theorem wp_of_jp {γ β : Type} (k : γ → CxxM β) (x : CxxM β) (Q : β → Mem → Prop) (E : Exn → Mem → Prop) (m : Mem)
    (I : γ → Mem → Prop) (hk : ∀ a m', I a m' → wp (k a) Q E m')
    (hx : ∀ Q' : β → Mem → Prop, (∀ a m', I a m' → wp (k a) Q' E m') → wp x Q' E m) : wp x Q E m := hx Q hk

/-- `~vector()` of `data` in block `D` and the free of `D`, for code that needs `P` of the memory after. -/
theorem data_fin' {M : Mem} {D : Nat} {l : List Val} (hwf : M.wf) (hv : vectorAt 64 M (.loc D []) l)
    (hsto : ∀ d, vectorData M (.loc D []) d → d.block ≠ some D) (P : Mem → Prop) (E : Exn → Mem → Prop)
    (hP : ∀ M', M'.wf → M'.next = M.next →
      (∀ b, b ≠ D → (∀ d, vectorData M (.loc D []) d → d.block ≠ some b) → M'.val b = M.val b) → P M') :
    wp (vector.dtor 64 (.loc D [])) (fun _ m' => (m'.val D).isSome = true ∧ P (m'.deallocate D)) E M := by
  have hD : (M.val D).isSome = true := by obtain ⟨_, _, hr, _⟩ := hv; exact Mem.val_isSome_of_read hr
  have hDn : D < M.next := by obtain ⟨_, _, he, h⟩ := vectorAt_blk_lt hv hwf; simp at he; cxx_omega
  refine wp_vector_dtor hwf hv _ _ (fun M1 hkM1 hn1 _ => ?_)
  have hf1 := hkM1.val_of_next_eq hwf hn1
  have hwf1 := hkM1.wf
  exact ⟨by rw [hf1 D hsto]; exact hD, hP _ (Mem.wf_deallocate hwf1 (b := D) (by cxx_omega)) (by simp [hn1])
    (fun b hb hs => by rw [Mem.val_deallocate_ne hb, hf1 b hs])⟩

/-- `data_fin'` with the free not yet stepped through. -/
theorem data_fin {M : Mem} {D : Nat} {l : List Val} (hwf : M.wf) (hv : vectorAt 64 M (.loc D []) l)
    (hsto : ∀ d, vectorData M (.loc D []) d → d.block ≠ some D) (P : Mem → Prop)
    (hP : ∀ M', M'.wf → M'.next = M.next →
      (∀ b, b ≠ D → (∀ d, vectorData M (.loc D []) d → d.block ≠ some b) → M'.val b = M.val b) → P M') :
    wp (vector.dtor 64 (.loc D []))
      (fun _ m' => wp (free (.loc D [])) (fun _ m'' => P m'') (fun _ _ => False) m') (fun _ _ => False) M := by
  simp only [wp_free_loc]; exact data_fin' hwf hv hsto P _ hP

/-- The catch of `from_string_any` and its finally: `~BigInt()` of the result (its storage above block `D`), then
`~vector()` of the moved-from `data` in block `D` and the free of `D`. -/
theorem catch_fin {Mx : Mem} {rb D : Nat} {rp : List Nat} {xs : List (BitVec W)} {s : BitVec 8} (hwf : Mx.wf)
    (hbx : bigIntAt Mx rb rp xs s) (hsx : ∀ d b, vectorData Mx (.loc rb (rp ++ [0])) d → d.block = some b → D < b)
    (hraw : Mx.read (.loc D []) = some (.struct [.ptr .null, .bv 64 0, .bv 64 0])) (P : Mem → Prop)
    (E : Exn → Mem → Prop) (hP : ∀ M', M'.wf → M'.next = Mx.next → (∀ b, b < D → M'.val b = Mx.val b) → P M') :
    wp (Cpp.yabil.bigint.BigInt.dtor (.loc rb rp))
      (fun _ m' => wp (vector.dtor 64 (.loc D [])) (fun _ m'' => (m''.val D).isSome = true ∧ P (m''.deallocate D))
        (fun _ _ => False) m') E Mx := by
  refine bigint_dtor hwf hbx _ _ (fun M1 hwf1 hn1 hf1 => ?_)
  have hr1 : M1.read (.loc D []) = some (.struct [.ptr .null, .bv 64 0, .bv 64 0]) := by
    rw [Mem.read_of_val_eq (hf1 D (fun d hd e => by have := hsx d D hd e; cxx_omega))]; exact hraw
  have hnul : ∀ d, vectorData M1 (.loc D []) d → ∀ b, d.block ≠ some b := fun d hd b => by
    unfold vectorData at hd; rw [Mem.read_field _ _ _ 0 hr1] at hd; simp at hd; subst hd; simp [Ptr.block]
  exact data_fin' hwf1 (vectorAt_empty_of_read hr1) (fun d hd => hnul d hd D) P _ (fun M' hwf' hn' hf' =>
    hP M' hwf' (by cxx_omega) (fun b hb => by
      rw [hf' b (by cxx_omega) (fun d hd => hnul d hd b), hf1 b (fun d hd e => by have := hsx d b hd e; cxx_omega)]))

/-- No number when a digit is not one of `base`. -/
theorem parseSpec_none_of_bad {base : Nat} {cs : List (BitVec 8)} (hne : cs ≠ []) {x : BitVec 8}
    (hx : x ∈ digitsOf cs) (hbad : digitOk base x = false) : parseSpec base cs = none := by
  have : (digitsOf cs).all (digitOk base) = false := by
    rw [Bool.eq_false_iff]; intro h; rw [List.all_eq_true] at h; rw [h x hx] at hbad; cases hbad
  rw [parseSpec_eq _ _ hne]; simp [validDigits, this]

/-- No number when there is no digit. -/
theorem parseSpec_none_of_empty {base : Nat} {cs : List (BitVec 8)} (hne : cs ≠ []) (h : digitsOf cs = []) :
    parseSpec base cs = none := by
  rw [parseSpec_eq _ _ hne]; simp [validDigits, h]

/-- The sign test of `from_string_any` for `-` on the first character. -/
theorem signExtend_45 (c : BitVec 8) : (BitVec.signExtend 32 c == 45#32) = (c == 45) := by revert c; decide

/-- The sign test of `from_string_any` for `+` on the first character. -/
theorem signExtend_43 (c : BitVec 8) : (BitVec.signExtend 32 c == 43#32) = (c == 43) := by revert c; decide

/-- No path into an array of bytes reaches a struct. -/
theorem get_bytes_ne_struct (l : List (BitVec 8)) (p : List Nat) (fs : List Val) :
    (Val.array (l.map Storable.toVal)).get p ≠ some (.struct fs) := by
  cases p with
  | nil => simp [Val.get]
  | cons i p =>
    simp only [Val.get, List.getElem?_map]
    cases l[i]? with
    | none => simp
    | some c => cases p <;> simp [Val.get, Storable.toVal]

/-- The code of `from_string_any` for both limb widths: `vind` is the indeterminate `std::vector` of limbs and `cvt`
the conversion of the first digit to a limb. -/
def fromStringAny (vind : Val) (cvt : BitVec 32 → BitVec W) (str : Ptr) (base : BitVec 32) (__ret : Ptr) :
    CxxM Unit := do
  let __t1 ← CxxStd.string_view.size 64 str
  let mut __t3 : Unit := ()
  if (BitVec.ult (0#64) __t1) then
    __t3 := ()
  else
    let __t4 : Unit ← ub "assertion failed (std::abort)"
    __t3 := __t4
  let __t5 ← CxxStd.string_view.front 64 str
  let __t6 : (BitVec 8) ← load __t5
  let first : (BitVec 8) := __t6
  let hasSign : Bool := (((BitVec.signExtend 32 first) == (45#32)) || ((BitVec.signExtend 32 first) == (43#32)))
  let data ← alloc vind
  CxxStd.vector.ctor 64 data
  try
    if (!hasSign) then
      let __t7 ← CxxStd.ctype.tolower (BitVec.setWidth 32 first)
      let __t8 ← Cpp.yabil.bigint.get_digit_value __t7
      let converted : (BitVec 32) := __t8
      Cpp.yabil.bigint.check_conversion first converted base
      let __t9 ← alloc (Storable.toVal ((cvt converted) : (BitVec W)))
      let __t10 : (BitVec W) ← load __t9
      CxxStd.vector.push_back 64 CxxTarget.stdImpl Val.indeterminate data
        (Storable.toVal (__t10 : (BitVec W)))
      free __t9
    let result : Ptr := __ret
    Cpp.yabil.bigint.BigInt.«ctor(std::vector<bigint_base_t> &&, Sign)» result data (0#8)
    try
      let __t11 ← CxxStd.string_view.begin_ 64 str
      let __t12 ← ptrAdd __t11 ((1#32)).toInt
      let mut it : Ptr := __t12
      for _ in forever do
        let __t14 ← CxxStd.string_view.end_ 64 str
        let __t15 ← ptrEq it __t14
        if !((!__t15)) then break
        let __t16 : (BitVec 8) ← load it
        let __t17 ← CxxStd.ctype.tolower (BitVec.setWidth 32 __t16)
        let __t18 ← Cpp.yabil.bigint.get_digit_value __t17
        let converted_1 : (BitVec 32) := __t18
        let __t19 : (BitVec 8) ← load it
        Cpp.yabil.bigint.check_conversion __t19 converted_1 base
        let __t20 ← alloc CppClass.yabil.bigint.BigInt.indeterminate
        let __t21 : CxxM Unit := do
          free __t20
        (onThrow (Cpp.yabil.bigint.BigInt.«ctor<unsigned int>» __t20 base (0#8)) __t21)
        let __t23 : CxxM Unit := do
          Cpp.yabil.bigint.BigInt.dtor __t20
          free __t20
        let __t22 ← (onThrow (Cpp.yabil.bigint.BigInt.«operator*=» result __t20) __t23)
        Cpp.yabil.bigint.BigInt.dtor __t20
        free __t20
        let __t24 ← alloc CppClass.yabil.bigint.BigInt.indeterminate
        let __t25 : CxxM Unit := do
          free __t24
        (onThrow (Cpp.yabil.bigint.BigInt.«ctor<int>» __t24 converted_1) __t25)
        let __t27 : CxxM Unit := do
          Cpp.yabil.bigint.BigInt.dtor __t24
          free __t24
        let __t26 ← (onThrow (Cpp.yabil.bigint.BigInt.«operator+=» result __t24) __t27)
        Cpp.yabil.bigint.BigInt.dtor __t24
        free __t24
        let __t28 ← ptrAdd it 1
        it := __t28
      let mut __t30 : Bool := false
      if hasSign then
        let __t29 ← CxxStd.string_view.size 64 str
        __t30 := (__t29 == (1#64))
      if __t30 then
        let __t31 ← alloc CppClass.std.invalid_argument.indeterminate
        CxxStd.stdexcept.ctor_literal __t31 (Ptr.field Cpp.string_literal_494275C80F517F59 0)
        throw (Exn.mk "std::invalid_argument" ["std::invalid_argument", "std::logic_error", "std::exception"] __t31)
      Cpp.yabil.bigint.BigInt.set_sign result
        (if hasSign then (if ((BitVec.signExtend 32 first) == (45#32)) then (1#8) else (0#8)) else (0#8))
      return ()
    catch __t32 =>
      Cpp.yabil.bigint.BigInt.dtor result
      throw __t32
    pure ()
  finally
    CxxStd.vector.dtor 64 data
    free data

/-- `from_string_any` is `fromStringAny`, whose `cvt` keeps the value of a digit. -/
theorem from_string_any_eq (str : Ptr) (base : BitVec 32) (ret : Ptr) : ∃ vind cvt,
    (∀ c : BitVec 8, 0 ≤ digitOf c → (cvt (BitVec.ofInt 32 (digitOf c))).toNat = (digitOf c).toNat) ∧
    Cpp.yabil.bigint.impl.anonymous.from_string_any str base ret = fromStringAny vind cvt str base ret :=
  ⟨_, _, by decide, rfl⟩

set_option maxHeartbeats 4000000 in
/-- **`fromStringAny`** (the code of `from_string_any`) for a `cvt` that keeps the value of a digit. -/
theorem fromStringAny_correct (vind : Val) (cvt : BitVec 32 → BitVec W)
    (hcvt : ∀ c : BitVec 8, 0 ≤ digitOf c → (cvt (BitVec.ofInt 32 (digitOf c))).toNat = (digitOf c).toNat)
    (str : Ptr) (cs : List (BitVec 8)) (hne : cs ≠ []) (hlen : cs.length < 2 ^ 50) (base : BitVec 32)
    (hb : 2 ≤ base.toNat ∧ base.toNat ≤ 16) (rb : Nat) (rp : List Nat)
    (m : Mem) (hwf : m.wf) (h : viewAt 64 m str cs) (hl : ConvLits m)
    (v0 v1 : Val)
    (hret : m.read (.loc rb rp) = some (.struct [v0, v1])) (hstr : ∀ sb sp, str = .loc sb sp → sb ≠ rb)
    (hsep : ∀ d, viewData m str d → d.block ≠ some rb) :
    wp (fromStringAny vind cvt str base (.loc rb rp)) (fun _ m' => Parsed base.toNat cs m rb rp m')
      (ParseFailsAny base.toNat cs m rb) m := by
  obtain ⟨sb, sp, rfl⟩ : ∃ sb sp, str = .loc sb sp := by
    obtain ⟨_, _, _, hr, _⟩ := h; cases str with | null => simp [Mem.read] at hr | loc b p => exact ⟨b, p, rfl⟩
  have hsbr := hstr sb sp rfl
  have hrb : rb < m.next := Mem.blk_lt_of_read hwf hret
  have hsbn : sb < m.next := by obtain ⟨_, _, _, hr, _⟩ := h; exact Mem.blk_lt_of_read hwf hr
  have hcc : Cpp.string_literal_82683723CC06759E.memoryBlock < m.next := Mem.blk_lt_of_read hwf hl.1
  have htn : Cpp.string_literal_C0D00CC892FF84B.memoryBlock < m.next := Mem.blk_lt_of_read hwf hl.2
  have hccr : Cpp.string_literal_82683723CC06759E.memoryBlock ≠ rb := ne_of_read_struct hl.1 hret (fun p => get_bytes_ne_struct _ p _)
  have htnr : Cpp.string_literal_C0D00CC892FF84B.memoryBlock ≠ rb := ne_of_read_struct hl.2 hret (fun p => get_bytes_ne_struct _ p _)
  obtain ⟨cb, ci, ces, hd, hcb, -⟩ := viewAt_data h
  have hcbn : cb < m.next := Mem.blk_lt_of_val hwf hcb
  have hcbr : cb ≠ rb := fun e => hsep _ hd (by simp [Ptr.block, e])
  have hn := viewAt_length_lt h
  obtain ⟨c, rest, rfl⟩ := List.exists_cons_of_ne_nil hne
  have hA := viewAt_arrayAt h hd
  have hult : (0#64).ult (BitVec.ofNat 64 (c :: rest).length) = true := by
    simp only [BitVec.ult, BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt hn]; simp
  unfold fromStringAny
  simp -zeta -failIfUnchanged only [Cxx.wp_bind]
  rw [wp_string_view_size h]
  extract_lets res t26 jp1 t3
  suffices hjp1 : wp (jp1 () ()) (fun _ m' => Parsed base.toNat (c :: rest) m rb rp m')
      (ParseFailsAny base.toNat (c :: rest) m rb) m by
    cxx_vcgen
    simp only [hult]
    exact ⟨fun _ => hjp1, fun h0 => by simp at h0⟩
  simp -zeta -failIfUnchanged only [jp1, Cxx.wp_bind]
  refine wp_string_view_front h (by simp) _ _ (fun d hd' => ?_)
  obtain rfl := viewData_unique hd' hd
  have hr0 : m.read (.loc cb [ci]) = some (Storable.toVal c) := by
    have := read_offset_arrayAt hA 0 (by simp); simpa using this
  rw [Cxx.wp_load]
  refine ⟨_, hr0, c, Storable.ofVal_toVal _, ?_⟩
  extract_lets first hs jpS jpT
  clear_value (hhs0 : hs = _) (hfst : first = _)
  subst first
  have hhs : hs = (c == 45 || c == 43) := by rw [hhs0, signExtend_45, signExtend_43]
  simp -zeta -failIfUnchanged only [Cxx.wp_bind, Cxx.wp_alloc, Cxx.wp_tryFinally]
  -- `data` in block `D = m.next`, an empty vector.
  rw [vector.ctor, wp_storeVal]
  obtain ⟨Mv, hwv⟩ := Mem.write_exists (m.allocate vind) m.next [] (.struct [.ptr .null, .bv 64 0, .bv 64 0]) vind
    (by simp [Mem.read_loc, Mem.val_allocate])
  refine ⟨Mv, hwv, ?_⟩
  have hrv := Mem.read_write_same _ _ _ _ _ hwv
  have hvv : vectorAt 64 Mv (.loc m.next []) [] := vectorAt_empty_of_read hrv
  have hwfv := Mem.wf_write (Mem.wf_allocate hwf vind) hwv
  have hnv : Mv.next = m.next + 1 := by rw [Mem.write_next _ _ _ _ hwv]; simp
  have hVv : ∀ b, b < m.next → Mv.val b = m.val b := fun b hb => by
    rw [Mem.val_write_other _ _ _ _ _ _ hwv (by cxx_omega), alloc_val _ _ b hb]
  extract_lets jpK
  refine wp_of_jp jpK _ _ _ _ (fun _ M => ∃ L : List (BitVec W), vectorAt 64 M (.loc m.next []) (L.map Storable.toVal) ∧
      value L = digitsValue base.toNat (if hasSign (c :: rest) then [] else [c]) ∧
      (∀ x ∈ (if hasSign (c :: rest) then [] else [c]), digitOk base.toNat x = true) ∧
      M.wf ∧ m.next + 1 ≤ M.next ∧ (∀ b, b < m.next → M.val b = m.val b) ∧
      (∀ d b, vectorData M (.loc m.next []) d → d.block = some b → m.next < b)) ?_ (fun Q' hK => ?_)
  rotate_left
  · -- The first character, unless it is a sign: its digit is the first limb.
    have hlitv : ConvLits Mv := convLits_of_val hl (hVv _ hcc) (hVv _ htn)
    have hnul : ∀ d b, vectorData Mv (.loc m.next []) d → d.block = some b → False := fun d b hd hb => by
      unfold vectorData at hd; rw [Mem.read_field _ _ _ 0 hrv] at hd; simp at hd; subst hd; simp [Ptr.block] at hb
    by_cases hsg : hs = true
    · simp only [hsg, Bool.not_true, Bool.false_eq_true, ite_false]
      have hS : hasSign (c :: rest) = true := by rw [← hsg, hhs]; simp [hasSign]
      exact hK () Mv ⟨[], by simpa using hvv, by simp [hS, value, digitsValue], by simp [hS], hwfv, by cxx_omega, hVv,
        fun d b hd hb => (hnul d b hd hb).elim⟩
    have hsf : hs = false := by simpa using hsg
    have hS : hasSign (c :: rest) = false := by rw [← hsf, hhs]; simp [hasSign]
    simp only [hsf, Bool.not_false, ite_true]
    simp -zeta -failIfUnchanged only [Cxx.wp_bind]
    rw [wp_ctype_tolower]
    refine wp_consequence (fun r M2 h => ?_) (fun _ _ h => h.elim) (get_digit_value_lower c Mv)
    obtain ⟨hM2, rfl⟩ := h
    subst M2
    by_cases hbad : digitOk base.toNat c = false
    · refine check_conversion_throws c base hbad Mv hwfv hlitv _ _ (fun e M'' ⟨hty, hwf'', hn'', hfr''⟩ => ?_)
      have hr'' : M''.read (.loc m.next []) = some (.struct [.ptr .null, .bv 64 0, .bv 64 0]) := by
        rw [Mem.read_of_val_eq (hfr'' _ (by cxx_omega))]; exact hrv
      refine data_fin hwf'' (vectorAt_empty_of_read hr'') (fun d hd e => ?_) _ (fun M' hwf' hn' hfr' => ?_)
      · unfold vectorData at hd; rw [Mem.read_field _ _ _ 0 hr''] at hd; simp at hd; subst hd; simp [Ptr.block] at e
      have hF : ∀ b, b < m.next → M'.val b = m.val b := fun b hb => by
        rw [hfr' b (by cxx_omega) (fun d hd e => by
          unfold vectorData at hd; rw [Mem.read_field _ _ _ 0 hr''] at hd; simp at hd; subst hd; simp [Ptr.block] at e),
          hfr'' b (by cxx_omega), hVv b hb]
      exact ⟨parseSpec_none_of_bad hne (x := c) (by simp [digitsOf, hS]) hbad, hty, hwf', by cxx_omega,
        fun b hb _ => hF b hb, by rw [hF rb hrb]; exact Mem.val_isSome_of_read hret⟩
    have hokc : digitOk base.toNat c = true := by simpa using hbad
    have hdc : 0 ≤ digitOf c ∧ digitOf c < base.toNat := by simpa [digitOk] using hokc
    refine check_conversion_ok c base hokc _ _ _ ?_
    have hx0 := hcvt c hdc.1
    generalize cvt (BitVec.ofInt 32 (digitOf c)) = x0 at hx0 ⊢
    simp only [Cxx.wp_alloc, Cxx.wp_load]
    refine ⟨Storable.toVal x0, by simp [Mem.read_loc, Mem.val_allocate], x0, Storable.ofVal_toVal _,
      ?_⟩
    have hwfa := Mem.wf_allocate hwfv (Storable.toVal x0)
    have hva : vectorAt 64 (Mv.allocate (Storable.toVal x0)) (.loc m.next []) [] :=
      vectorAt_empty_of_read (by rw [alloc_read_old _ _ _ (by cxx_omega)]; exact hrv)
    refine wp_vector_push_back CxxTarget.stdImpl Val.indeterminate hva hwfa
      (Nat.lt_of_le_of_lt (CxxTarget.stdImpl.grow_le _ _ _) (by simp)) _ _ _
      (fun Mj hvj hkMj hdj _ => ?_)
    have hwfj := hkMj.wf
    have hnj := hkMj.next_le
    have hfrj := hkMj.val₂
    simp only [Mem.allocate_next] at hnj hfrj hdj
    have hra : (Mv.allocate (Storable.toVal x0)).read (.loc m.next []) =
        some (.struct [.ptr .null, .bv 64 0, .bv 64 0]) := by rw [alloc_read_old _ _ _ (by cxx_omega)]; exact hrv
    have hnula : ∀ d, vectorData (Mv.allocate (Storable.toVal x0)) (.loc m.next []) d → d = .null :=
      fun d hd => by unfold vectorData at hd; rw [Mem.read_field _ _ _ 0 hra] at hd; simpa using hd.symm
    have hfj : ∀ b, b < Mv.next + 1 → b ≠ m.next → Mj.val b = (Mv.allocate (Storable.toVal x0)).val b :=
      fun b hb hbD => hfrj b hb (by simp [Ptr.block]; cxx_omega) (fun d hd => by rw [hnula d hd]; simp [Ptr.block])
    have hstoj : ∀ d b, vectorData Mj (.loc m.next []) d → d.block = some b → Mv.next + 1 ≤ b := fun d b hd hb => by
      by_cases hbl : b < Mv.next + 1
      · have := hnula d (hdj d b hd hb hbl); subst this; simp [Ptr.block] at hb
      · cxx_omega
    rw [wp_free_loc]
    refine ⟨by rw [hfj _ (by cxx_omega) (by cxx_omega)]; simp [Mem.val_allocate], hK () _ ⟨[x0],
      by simpa using (vec_keep hvj (fun b hb => Mem.val_deallocate_ne (by
        rcases hb with rfl | ⟨d, hd, hb⟩
        · cxx_omega
        · have := hstoj d b hd hb; cxx_omega))).1,
      ?_, by simp [hS, hokc], Mem.wf_deallocate hwfj (b := Mv.next) (by cxx_omega), by simp; cxx_omega,
      fun b hb => ?_, fun d b hd hb => ?_⟩⟩
    · rw [value_singleton, hx0]; simp [hS, digitsValue]
    · rw [Mem.val_deallocate_ne (by cxx_omega), hfj b (by cxx_omega) (by cxx_omega), alloc_val _ _ b (by cxx_omega),
        hVv b hb]
    · have := hstoj d b ((viewData_of_val (Mem.val_deallocate_ne (by cxx_omega))).mp hd) hb
      cxx_omega
  -- `BigInt result{std::move(data)}`: `result` holds the value of `pre`, the digit before the loop, if any.
  intro _ M0 ⟨L, hvL, hvalL, hpreok, hwf0, hn0, hfr0, hsto0⟩
  generalize hpre0 : (if hasSign (c :: rest) = true then [] else [c]) = pre at hvalL hpreok
  have hpre : pre.length ≤ 1 := by rw [← hpre0]; split <;> simp
  simp only [jpK, jpS, jpT, res, t26]
  cxx_vcgen
  have hret0 : M0.read (.loc rb rp) = some (.struct [v0, v1]) := by
    rw [Mem.read_of_val_eq (hfr0 rb hrb)]; exact hret
  obtain ⟨dM, hdM⟩ := vectorAt_data hvL
  refine wp_consequence (fun r M1 h => ?_) (fun _ _ h => h.elim)
    (ctor_vector_sign_paths rb rp m.next [] L 0#8 M0 hwf0 v0 v1 hret0 hvL (by cxx_omega)
      (fun d hd e => by have := hsto0 d rb hd e; cxx_omega))
  obtain ⟨ys, hvy, hsy, hvaly, hny, hraw, hk1, hvd1, -, hp1⟩ := h
  have hwf1 := hk1.wf
  have hn1 := hk1.next_le
  have hf1 := movedBlocks_val hk1
  have hF1 : ∀ b, b < m.next → b ≠ rb → M1.val b = m.val b := fun b hb hbr => by
    rw [hf1 b (by cxx_omega) hbr (by cxx_omega) (fun d hd e => by have := hsto0 d b hd e; cxx_omega), hfr0 b hb]
  have hv1 := viewAt_move (M' := M1) (q := .loc sb sp) h (Mem.read_of_val_eq (hF1 sb hsbn hsbr))
    (fun d b hd' hb' => by
      rw [viewData_unique hd' hd] at hb'; simp only [Ptr.block, Option.some.injEq] at hb'
      rw [← hb']; exact hF1 _ hcbn hcbr)
  refine wp_string_view_begin hv1.1 _ _ (fun d hd1 => ?_)
  obtain rfl := viewData_unique hd1 (hv1.2 _ hd)
  have hA1 := viewAt_arrayAt hv1.1 hd1
  rw [show (1#32).toInt = 1 from rfl, wp_ptrAdd_arrayAt hA1 1 (by cxx_omega) (by simp; cxx_omega)]
  have hacc1 : AccAt M1 rb rp (m.next + 1) (digitsValue base.toNat pre) := by
    refine ⟨ys, 0, ⟨hvy, by simpa using hsy⟩, ⟨hny, fun _ => rfl, .inl rfl⟩, by simp [toInt, hvaly, hvalL],
      fun d b hd hb => ?_⟩
    rw [vectorData_unique hd (hvd1 dM hdM)] at hb
    have := hsto0 dM b hdM hb; cxx_omega
  have hl1 : ConvLits M1 := convLits_of_val hl (hF1 _ hcc hccr) (hF1 _ htn htnr)
  have hdig : pre ++ rest = digitsOf (c :: rest) := by
    rw [← hpre0]; cases hS : hasSign (c :: rest) <;> simp [digitsOf, hS]
  have hrawD : ∀ M2 : Mem, (∀ b, b < m.next + 1 → b ≠ rb → M2.val b = M1.val b) →
      M2.read (.loc m.next []) = some (.struct [.ptr .null, .bv 64 0, .bv 64 0]) := fun M2 hfr2 => by
    rw [Mem.read_of_val_eq (hfr2 m.next (by cxx_omega) (by cxx_omega))]; exact hraw
  refine any_loop (Ptr.loc sb sp) (c :: rest) base hb rb rp (m.next + 1) pre hpre hpreok hlen hne cb ci M1
    hwf1 hv1.1 hd1 hl1 hacc1 (by cxx_omega) (by cxx_omega)
    (fun sb' sp' e => by simp only [Ptr.loc.injEq] at e; obtain ⟨rfl, rfl⟩ := e; exact ⟨by cxx_omega, hsbr⟩)
    ⟨by cxx_omega, hcbr⟩ ⟨by cxx_omega, hccr⟩ ⟨by cxx_omega, htnr⟩ _ _
    (fun hall M2 hwf2 hn2 hacc2 hfr2 hp2 => ?_) (fun hbad e M2 hty hwf2 hn2 hacc2 hfr2 => ?_)
  rotate_left
  · -- A character after the first that is not a digit: the catch destroys `result`.
    obtain ⟨x, hx, hbadx⟩ := hbad
    obtain ⟨v, xs, sx, hbx, hwx, htx, hsx⟩ := hacc2
    have hxd : x ∈ digitsOf (c :: rest) := by rw [← hdig]; exact List.mem_append_right _ (by simpa using hx)
    refine catch_fin hwf2 hbx (fun d b hd hb => by have := hsx d b hd hb; cxx_omega) (hrawD M2 hfr2) _ _
      (fun M' hwf' hn' hf' => ⟨parseSpec_none_of_bad hne hxd hbadx, hty, hwf', by cxx_omega, fun b hb hbr => ?_,
        by rw [hf' rb hrb]; exact Mem.val_isSome_of_read hbx.2⟩)
    rw [hf' b hb, hfr2 b (by cxx_omega) hbr, hF1 b hb hbr]
  -- The end of the characters: every one after the first was a digit.
  obtain ⟨xs, sx, hbx, hwx, htx, hsx⟩ := hacc2
  have hF2 : ∀ b, b < m.next → b ≠ rb → M2.val b = m.val b := fun b hb hbr => by
    rw [hfr2 b (by cxx_omega) hbr, hF1 b hb hbr]
  have hraw2 := hrawD M2 hfr2
  have hvx := value_eq_of_toInt htx
  have hv2 := viewAt_move (M' := M2) (q := .loc sb sp) h (Mem.read_of_val_eq (hF2 sb hsbn hsbr))
    (fun d b hd' hb' => by
      rw [viewData_unique hd' hd] at hb'; simp only [Ptr.block, Option.some.injEq] at hb'
      rw [← hb']; exact hF2 _ hcbn hcbr)
  -- `result.set_sign(sign)`, then `~vector()` of the moved-from `data`.
  have hfinish : ∀ (ns : BitVec 8) (E' : Exn → Mem → Prop), ns = signOf (c :: rest) → digitsOf (c :: rest) ≠ [] →
      wp (Cpp.yabil.bigint.BigInt.set_sign (.loc rb rp) ns) (fun _ m' => wp (vector.dtor 64 (.loc m.next []))
        (fun _ m' => (m'.val m.next).isSome = true ∧ Parsed base.toNat (c :: rest) m rb rp (m'.deallocate m.next))
        (ParseFailsAny base.toNat (c :: rest) m rb) m') E' M2 := by
    intro ns E' hns hdne
    refine set_sign_correct rb rp xs sx M2 hbx hwx hwf2 ns (by rw [hns]; unfold signOf; split <;> simp) _ _
      (fun m8 hb8 hw8 ht8 hwf8 hn8 hf8 hvd8 hp8 => ?_)
    have hr8 : m8.read (.loc m.next []) = some (.struct [.ptr .null, .bv 64 0, .bv 64 0]) := by
      rw [Mem.read_of_val_eq (hf8 _ (by cxx_omega))]; exact hraw2
    refine wp_vector_dtor hwf8 (vectorAt_empty_of_read hr8) _ _ (fun m10 hkm10 hn10 _ => ?_)
    have hfr10 := hkm10.val_of_next_eq hwf8 hn10
    have hwf10 := hkm10.wf
    have hm10 : ∀ b, m10.val b = m8.val b := fun b => hfr10 b (fun d hd => by
      unfold vectorData at hd; rw [Mem.read_field _ _ _ 0 hr8] at hd; simp at hd; subst hd; simp [Ptr.block])
    refine ⟨by rw [hm10, hf8 _ (by cxx_omega)]; exact Mem.val_isSome_of_read hraw2, ?_⟩
    have hval : validDigits base.toNat (c :: rest) = true := by
      simp only [validDigits, Bool.and_eq_true, List.all_eq_true]
      refine ⟨by simpa using hdne, fun x hx => ?_⟩
      rw [← hdig] at hx
      rcases List.mem_append.mp hx with hx | hx
      · exact hpreok x hx
      · exact hall x (by simpa using hx)
    obtain ⟨d2, hd2⟩ := vectorAt_data hbx.1
    have hsto8 : ∀ d b, vectorData m8 (.loc rb (rp ++ [0])) d → d.block = some b → m.next + 1 ≤ b :=
      fun d b hd hb => by rw [vectorData_unique hd (hvd8 d2 hd2)] at hb; exact hsx d2 b hd2 hb
    refine ⟨(if signOf (c :: rest) = 1 then -1 else 1) * (digitsValue base.toNat (digitsOf (c :: rest)) : Int),
      by rw [parseSpec_eq _ _ hne, hval]; rfl, xs, if xs = [] then 0 else ns,
      bigIntAt_congr hb8 (by rw [Mem.val_deallocate_ne (by cxx_omega), hm10])
        (fun d hd b hb => by
          have := hsto8 d b hd hb; rw [Mem.val_deallocate_ne (by cxx_omega), hm10]),
      hw8, ?_, Mem.wf_deallocate hwf10 (b := m.next) (by cxx_omega), by simp; cxx_omega, fun b hb hbr => ?_,
      fun d b hd hb => ?_, fun q hq => by
        rw [Mem.read_deallocate_other (by cxx_omega), Mem.read_of_val_eq (hm10 rb), hp8 q hq, hp2 q hq, hp1 q hq,
          Mem.read_of_val_eq (hfr0 rb hrb)]⟩
    · rw [ht8, hvx, show List.drop 1 (c :: rest) = rest from rfl, hdig, hns]; split <;> simp
    · rw [Mem.val_deallocate_ne (by cxx_omega), hm10, hf8 b hbr, hF2 b hb hbr]
    · have hd8 : vectorData m8 (.loc rb (rp ++ [0])) d :=
        (viewData_of_val (by rw [Mem.val_deallocate_ne (by cxx_omega), hm10])).mp hd
      have := hsto8 d b hd8 hb; cxx_omega
  have hc45 : hs = false → c ≠ 45 := fun hf e => by rw [hhs, e] at hf; simp at hf
  refine ⟨fun hsg => ?_, fun hsg => ?_⟩
  · -- A sign first: `str.size() == 1` is a lone sign.
    have hS : hasSign (c :: rest) = true := by rw [← hsg, hhs]; simp [hasSign]
    rw [wp_string_view_size hv2.1]
    by_cases hr0 : rest = []
    · subst hr0
      refine ⟨fun _ => ?_, fun h1 => absurd (by simp) h1⟩
      simp only [stdexcept.ctor_literal, wp_storeVal]
      obtain ⟨M3, hw⟩ := Mem.write_exists (M2.allocate CppClass.std.invalid_argument.indeterminate) M2.next []
        (.struct [.ptr (Cpp.string_literal_494275C80F517F59.field 0)]) _ (by simp [Mem.read_loc, Mem.val_allocate]; rfl)
      refine ⟨M3, hw, ?_⟩
      have hf3 : ∀ b, b < M2.next → M3.val b = M2.val b := fun b hb => by
        rw [Mem.val_write_other _ _ _ _ _ _ hw (by cxx_omega), alloc_val _ _ b hb]
      have hbx3 := bigint_keep hbx (hf3 rb (by cxx_omega)) (fun d b hd hb => hf3 b (vectorData_blk_lt hbx.1 hd hwf2 b hb))
      refine catch_fin (Mem.wf_write (Mem.wf_allocate hwf2 _) hw) hbx3.1
        (fun d b hd hb => by have := hsx d b ((hbx3.2 d).mp hd) hb; cxx_omega)
        (by rw [Mem.read_of_val_eq (hf3 _ (by cxx_omega))]; exact hraw2) _ _
        (fun M' hwf' hn' hf' => ⟨parseSpec_none_of_empty hne (by simp [digitsOf, hS]), rfl, hwf',
          by rw [hn', Mem.write_next _ _ _ _ hw]; simp; cxx_omega, fun b hb hbr => ?_,
          by rw [hf' rb hrb]; exact Mem.val_isSome_of_read hbx3.1.2⟩)
      rw [hf' b hb, hf3 b (by cxx_omega), hF2 b hb hbr]
    have hlen1 : (BitVec.ofNat 64 (c :: rest).length == 1#64) = false := by
      rw [beq_eq_false_iff_ne]; intro he
      have := congrArg BitVec.toNat he
      simp only [BitVec.toNat_ofNat, List.length_cons] at this
      rw [Nat.mod_eq_of_lt (by simp at hn; cxx_omega)] at this
      exact hr0 (by simpa using this)
    refine ⟨fun h => absurd h (by rw [hlen1]; simp), fun _ => ?_⟩
    exact hfinish _ _ (by simp [hsg, signExtend_45, signOf]) (by simp [digitsOf, hS]; exact hr0)
  · have hsf : hs = false := by simpa using hsg
    have hS : hasSign (c :: rest) = false := by rw [← hsf, hhs]; simp [hasSign]
    exact hfinish _ _ (by simp [hsf, signOf]; exact hc45 hsf) (by simp [digitsOf, hS])

/-- **`from_string_any(str, base)`** for `2 ≤ base ≤ 16`, of a view of `cs ≠ []` (fewer than `2^50` characters), into
the live `BigInt` object at `(rb, rp)` (outside the block of `str` and its characters),
and the literals of `check_conversion` as at the start: for a valid string in `base` the result is canonical with
`toInt = parseSpec base cs`, in storage of its own (`Parsed`); otherwise `std::invalid_argument`, no block below
`m.next` changed but `rb`, whose `BigInt` the catch destroyed and whose block is still there (`ParseFailsAny`). -/
theorem from_string_any_correct (str : Ptr) (cs : List (BitVec 8)) (hne : cs ≠ []) (hlen : cs.length < 2 ^ 50)
    (base : BitVec 32) (hb : 2 ≤ base.toNat ∧ base.toNat ≤ 16) (rb : Nat)
    (rp : List Nat) (m : Mem) (hwf : m.wf) (h : viewAt 64 m str cs) (hl : ConvLits m)
    (v0 v1 : Val)
    (hret : m.read (.loc rb rp) = some (.struct [v0, v1])) (hstr : ∀ sb sp, str = .loc sb sp → sb ≠ rb)
    (hsep : ∀ d, viewData m str d → d.block ≠ some rb) :
    wp (Cpp.yabil.bigint.impl.anonymous.from_string_any str base (.loc rb rp))
      (fun _ m' => Parsed base.toNat cs m rb rp m') (ParseFailsAny base.toNat cs m rb) m := by
  obtain ⟨vind, cvt, hcvt, heq⟩ := from_string_any_eq str base (.loc rb rp)
  rw [heq]
  exact fromStringAny_correct vind cvt hcvt str cs hne hlen base hb rb rp m hwf h hl v0 v1 hret hstr hsep

end FromStringProofs
