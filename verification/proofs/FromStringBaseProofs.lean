/-
Proofs about the remaining string parsers of libs/bigint/src/impl/StrConversion.cpp, for 64- and 32-bit limbs:
`from_string_8` (line 289), `from_string_10` (line 322), the dispatch `impl::from_string` (line 415) and the
constructor `BigInt(const std::string_view &, unsigned)` of libs/bigint/src/BigInt.cpp (line 48).

`from_string_8` adds each window of 21 octal digits, from the end, shifted by 63 bits more than the last
(`result += BigInt{chunk} << shift`); `from_string_10` adds each window of `conversion_decimal_places_count` digits
times `decimal_place`, which is multiplied by `conversion_base` after each window. Both give `Parsed` or
`ParseFails`, as `from_string_2_correct` (FromStringProofs). `fromString10` is the code of `from_string_10` with the
limb type's two constants as parameters, checked against it by `rfl`. `from_string_correct` puts the five parsers
together for every base from 2 to 16, and `ctor_string_correct` moves the result into `this`.
-/
import Gen.Bigint
import CxxTactic
import FromStringProofs

open Cxx CxxStd
namespace FromStringBaseProofs
open AddAssignProofs BigIntBasics CheckBaseProofs CtorProofs FromStringProofs Limbs OperatorMulProofs ShiftProofs
  SignParityProofs

/-! ## `from_string_8` -/

set_option maxHeartbeats 4000000 in
/-- **`from_string_8(str)`** of a view of `cs ≠ []` (fewer than `2^50` characters), into the live `BigInt` object at
`(rb, rp)` (outside the characters of `str`), the literals of `check_conversion` as at the
start: for a valid octal string the result is canonical with `toInt = parseSpec 8 cs`, in storage of its own
(`Parsed`); otherwise `std::invalid_argument` (`ParseFails`). -/
theorem from_string_8_correct (str : Ptr) (cs : List (BitVec 8)) (hne : cs ≠ []) (hlen : cs.length < 2 ^ 50)
    (rb : Nat) (rp : List Nat) (m : Mem) (hwf : m.wf) (h : viewAt 64 m str cs) (hl : ConvLits m) (v0 v1 : Val)
    (hret : m.read (.loc rb rp) = some (.struct [v0, v1]))
    (hsep : ∀ d, viewData m str d → d.block ≠ some rb) :
    wp (Cpp.yabil.bigint.impl.anonymous.from_string_8 str (.loc rb rp)) (fun _ m' => Parsed 8 cs m rb rp m')
      (ParseFails 8 cs m) m := by
  have hrb : rb < m.next := Mem.blk_lt_of_read hwf hret
  have hcc : Cpp.string_literal_82683723CC06759E.memoryBlock < m.next := Mem.blk_lt_of_read hwf hl.1
  have htn : Cpp.string_literal_C0D00CC892FF84B.memoryBlock < m.next := Mem.blk_lt_of_read hwf hl.2
  obtain ⟨cb, ci, ces, hd, hcb, -⟩ := viewAt_data h
  have hcbn : cb < m.next := Mem.blk_lt_of_val hwf hcb
  have hcbr : cb ≠ rb := fun e => hsep _ hd (by simp [Ptr.block, e])
  cxx_vcgen [Cpp.yabil.bigint.impl.anonymous.from_string_8]
  -- `arg` in block `A = m.next`; `extract_sign_and_check_digits` fills it.
  have hwfA := Mem.wf_allocate hwf (.struct [CppClass.std.string_view_i8.indeterminate, Val.indeterminate])
  refine extract_sign_and_check_digits_correct str cs hne 8#32 m.next [] _ hwfA (viewAt_allocate h hwf _)
    (convLits_of_val hl (alloc_val _ _ _ hcc) (alloc_val _ _ _ htn))
    ⟨_, by
      simp [Mem.read_loc, Mem.val_allocate, CppClass.std.string_view_i8.indeterminate]
      rfl⟩
    ⟨_, by
      simp [Mem.read_loc, Mem.val_allocate, CppClass.std.string_view_i8.indeterminate]
      rfl⟩
    (fun e he hb => by
      obtain rfl := viewData_unique he (viewData_allocate h hwf hd _)
      simp [Ptr.block] at hb; cxx_omega) _ _ (fun hval M1 hv1 hs1 hd1 hds1 hwf1 hn1 hfr1 => ?_)
    (fun hval e M' hT => ⟨by rw [hT.2.2.2 _ (by simp)]; simp [Mem.val_allocate],
      by rw [parseSpec_eq _ _ hne, show validDigits 8 cs = false from hval]; rfl, hT.1,
      Mem.wf_deallocate hT.2.1 (b := m.next) (by have := hT.2.2.1; simp at this; cxx_omega),
      by have := hT.2.2.1; simp at this ⊢; cxx_omega, fun b hb => by
        rw [Mem.val_deallocate_ne (by cxx_omega), hT.2.2.2 b (by simp; cxx_omega), alloc_val _ _ b hb]⟩)
  simp only [List.nil_append] at hv1 hs1 hd1 hds1
  simp only [Mem.allocate_next] at hn1 hfr1
  have hA1 : ∀ b, b < m.next → M1.val b = m.val b := fun b hb => by
    rw [hfr1 b (by cxx_omega) (by cxx_omega), alloc_val _ _ b hb]
  obtain ⟨cb1, ci1, -, hdv1, -, -⟩ := viewAt_data hv1
  have hcb1 : cb1 < m.next := by
    obtain ⟨b1, hb1e, hb1lt, hb1ne⟩ := hd1 _ hdv1
    simp only [Ptr.block, Option.some.injEq] at hb1e; simp only [Mem.allocate_next] at hb1lt; cxx_omega

  have hcb1r : cb1 ≠ rb := by
    have := hds1 _ hdv1 _ (viewData_allocate h hwf hd _)
    simp only [Ptr.block, Option.some.injEq] at this; cxx_omega
  -- `result` (the return slot): `BigInt()`.
  have hret1 : M1.read (.loc rb rp) = some (.struct [v0, v1]) := by
    rw [Mem.read_of_val_eq (hA1 rb hrb)]; exact hret
  refine wp_consequence (fun _ M2 h2 => ?_) (fun _ _ h => h.elim) (ctor_default_correct rb rp M1 hwf1 v0 v1 hret1)
  obtain ⟨hb2, hraw2, hwf2, hn2, hf2, hp2⟩ := h2
  -- The digits stay where they are while nothing below `M1.next` but `result` changes.
  have hview : ∀ M : Mem, (∀ b, b < M1.next → b ≠ rb → M.val b = M1.val b) →
      viewAt 64 M (.loc m.next [0]) (digitsOf cs) ∧ viewData M (.loc m.next [0]) (.loc cb1 [ci1]) := fun M hM => by
    have := viewAt_move (M' := M) (q := .loc m.next [0]) hv1 (Mem.read_of_val_eq (hM _ (by cxx_omega) (by cxx_omega)))
      (fun d b hd hb => by
        rw [viewData_unique hd hdv1] at hb; simp only [Ptr.block, Option.some.injEq] at hb
        subst hb; exact hM _ (by cxx_omega) hcb1r)
    exact ⟨this.1, this.2 _ hdv1⟩
  simp only [Ptr.field_loc, List.nil_append]
  rw [wp_string_view_size (hview _ (fun b hb hbr => by rw [alloc_val _ _ b (by cxx_omega), hf2 b hbr])).1]
  simp only [Mem.allocate_next, hn2]
  have hok : ∀ c ∈ digitsOf cs, digitOk 8 c = true := by
    have := hval; simp only [validDigits, Bool.and_eq_true, List.all_eq_true] at this; exact this.2
  have hn50 : (digitsOf cs).length < 2 ^ 50 := by
    have : (digitsOf cs).length ≤ cs.length := by unfold digitsOf; split <;> simp
    cxx_omega
  have hraw2' : ∀ d b, vectorData M2 (.loc rb (rp ++ [0])) d → d.block ≠ some b := fun d b hd => by
    unfold vectorData at hd; rw [Mem.read_field _ _ _ 0 hraw2] at hd; simp at hd; subst hd; simp [Ptr.block]
  generalize hds : digitsOf cs = ds at hview hok hn50
  -- The loop over the windows, from the end: `window_end` (block `M1.next + 1`) is `k`, `shift` is `63 * n`.
  apply wp_forever _ _ (fun sh M => ∃ (k n : Nat) (xs : List (BitVec W)) (sx : BitVec 8), k ≤ ds.length ∧
      (k = 0 ∨ 21 * n = ds.length - k) ∧ sh = BitVec.ofNat 64 (63 * n) ∧
      bigIntAt M rb rp xs sx ∧ WellFormed xs sx ∧ toInt xs sx = digitsValue 8 (ds.drop k) ∧
      (∀ d b, vectorData M (.loc rb (rp ++ [0])) d → d.block = some b → M1.next + 2 ≤ b ∧ b < M.next) ∧
      M.read (.loc (M1.next + 1) []) = some (Storable.toVal (BitVec.ofNat 64 k)) ∧
      (∃ x : BitVec 64, M.read (.loc M1.next []) = some (Storable.toVal x)) ∧
      (∀ b, b < M1.next → b ≠ rb → M.val b = M1.val b) ∧ M.wf ∧ M1.next + 2 ≤ M.next ∧
      (∀ q, PathDisjoint rp q → M.read (.loc rb q) = m.read (.loc rb q)))
    (fun _ M => match M.read (.loc (M1.next + 1) []) with | some (.bv _ x) => x.toNat | _ => 0)
  · have hfa : ∀ b, b < M1.next → ((M2.allocate (Storable.toVal (0#64))).allocate
        (Storable.toVal (BitVec.ofNat 64 ds.length))).val b = M2.val b := fun b hb => by
      rw [alloc_val _ _ b (by simp; cxx_omega), alloc_val _ _ b (by cxx_omega)]
    refine ⟨ds.length, 0, [], 0, Nat.le_refl _, .inr (by simp), rfl,
      (bigint_keep hb2 (hfa rb (by cxx_omega)) (fun d b hd hb => absurd hb (hraw2' d b hd))).1,
      ⟨by simp [Normalized], fun _ => rfl, .inl rfl⟩, by simp [toInt, value, digitsValue], ?_, ?_, ⟨0#64, ?_⟩, ?_,
      Mem.wf_allocate (Mem.wf_allocate hwf2 _) _, by simp; cxx_omega,
      fun q hq => by rw [Mem.read_of_val_eq (hfa rb (by cxx_omega)), hp2 q hq, Mem.read_of_val_eq (hA1 rb hrb)]⟩
    · intro d b hd hb
      exact absurd hb (hraw2' d b ((viewData_of_val (hfa rb (by cxx_omega))).mp hd))
    · simp [Mem.read_loc, Mem.val_allocate, hn2]
    · simp [Mem.read_loc, Mem.val_allocate, hn2]
    · intro b hb hbr; rw [hfa b hb, hf2 b hbr]
  rintro sh M ⟨k, n, xs, sx, hk, hkn, hsh, hbx, hwx, htx, hsx, hWE, ⟨x, hP⟩, hfrM, hwfM, hnM, hpM⟩
  cxx_vcgen
  have hkv : (BitVec.ofNat 64 k).toNat = k := Nat.mod_eq_of_lt (by cxx_omega)
  refine ⟨_, hWE, _, Storable.ofVal_toVal _, fun hk0 => ?_, fun hk0 => ?_⟩
  · -- The loop ends with `window_end = 0`: `result` holds the digits' value; then its sign.
    have hk00 : k = 0 := by simp [BitVec.ult, hkv] at hk0; cxx_omega
    subst hk00
    simp only [List.drop_zero] at htx
    have hsM : M.read (.loc m.next [1]) = some (Storable.toVal (signOf cs)) := by
      rw [Mem.read_of_val_eq (hfrM _ (by cxx_omega) (by cxx_omega))]; exact hs1
    refine ⟨_, hsM, signOf cs, Storable.ofVal_toVal _, ?_⟩
    refine set_sign_correct rb rp xs sx M hbx hwx hwfM (signOf cs) (by unfold signOf; split <;> simp) _ _
      (fun m8 hb8 hw8 ht8 hwf8 hn8 hf8 hvd8 hp8 => ?_)
    have hF : ∀ b, b ≠ M1.next + 1 → b ≠ M1.next → b ≠ m.next →
        (((m8.deallocate (M1.next + 1)).deallocate M1.next).deallocate m.next).val b = m8.val b :=
      fun b h1 h2 h3 => by rw [Mem.val_deallocate_ne h3, Mem.val_deallocate_ne h2, Mem.val_deallocate_ne h1]
    refine ⟨by rw [hf8 _ (by cxx_omega)]; exact Mem.val_isSome_of_read hWE,
      by rw [Mem.val_deallocate_ne (by cxx_omega), hf8 _ (by cxx_omega)]; exact Mem.val_isSome_of_read hP,
      by rw [Mem.val_deallocate_ne (by cxx_omega), Mem.val_deallocate_ne (by cxx_omega), hf8 _ (by cxx_omega)]
         exact Mem.val_isSome_of_read hsM, ?_⟩
    have hsto8 : ∀ d b, vectorData m8 (.loc rb (rp ++ [0])) d → d.block = some b →
        M1.next + 2 ≤ b ∧ b < M.next := by
      intro d b hd hb
      obtain ⟨d0, hd0⟩ := vectorAt_data hbx.1
      rw [vectorData_unique hd (hvd8 d0 hd0)] at hb
      exact hsx d0 b hd0 hb
    refine ⟨(if signOf cs = 1 then -1 else 1) * (digitsValue 8 ds : Int), ?_, xs, if xs = [] then 0 else signOf cs,
      bigIntAt_congr hb8 (hF rb (by cxx_omega) (by cxx_omega) (by cxx_omega)) (fun d hd b hb => by
        have := hsto8 d b hd hb; exact hF b (by cxx_omega) (by cxx_omega) (by cxx_omega)),
      hw8, ?_, Mem.wf_deallocate (Mem.wf_deallocate (Mem.wf_deallocate hwf8 (b := M1.next + 1) (by cxx_omega))
        (b := M1.next) (by simp; cxx_omega)) (b := m.next) (by simp; cxx_omega), by simp; cxx_omega,
      fun b hb hbr => ?_, fun d b hd hb => ?_, fun q hq => ?_⟩
    · rw [parseSpec_eq _ _ hne, show validDigits 8 cs = true from hval, hds]; rfl
    · rw [ht8, value_eq_of_toInt htx]; split <;> simp
    · rw [hF b (by cxx_omega) (by cxx_omega) (by cxx_omega), hf8 b hbr, hfrM b (by cxx_omega) hbr, hA1 b hb]
    · have := hsto8 d b ((viewData_of_val (hF rb (by cxx_omega) (by cxx_omega) (by cxx_omega))).mp hd) hb
      cxx_omega
    · rw [Mem.read_of_val_eq (hF rb (by cxx_omega) (by cxx_omega) (by cxx_omega)), hp8 q hq, hpM q hq]
  have hk0' : 0 < k := by simp [BitVec.ult, hkv] at hk0; cxx_omega
  have hkn' : 21 * n = ds.length - k := hkn.resolve_left (by cxx_omega)
  subst hsh
  refine ⟨_, hWE, _, Storable.ofVal_toVal _, ?_⟩
  have hWEa : (M.allocate (Storable.toVal (21#64))).read (.loc (M1.next + 1) []) =
      some (.bv 64 (BitVec.ofNat 64 k)) := by rw [alloc_read_old _ _ _ (by cxx_omega), hWE]; rfl
  rw [wp_min_lessU hWEa (by simp [Mem.read_loc, Mem.val_allocate]; rfl)]
  have hmin : ∃ v, (M.allocate (Storable.toVal (21#64))).read
      (if (21#64 : BitVec 64).toNat < (BitVec.ofNat 64 k).toNat then .loc M.next [] else .loc (M1.next + 1) []) =
        some v ∧ Storable.ofVal v = some (BitVec.ofNat 64 (min k 21)) := by
    rw [hkv]
    by_cases hlt : 21 < k
    · rw [ite_eq_left (by simp; cxx_omega)]
      refine ⟨_, by simp [Mem.read_loc, Mem.val_allocate]; rfl, ?_⟩
      rw [Nat.min_eq_right (by cxx_omega)]; rfl
    · rw [ite_eq_right (by simp; cxx_omega), Nat.min_eq_left (by cxx_omega), hWEa]; exact ⟨_, rfl, rfl⟩
  obtain ⟨vm, hvm, hofm⟩ := hmin
  refine ⟨vm, hvm, _, hofm, by simp [Mem.val_allocate], Storable.toVal (BitVec.ofNat 64 k),
    by rw [Mem.read_deallocate_other (by cxx_omega), hWEa]; rfl, _, Storable.ofVal_toVal _, ?_⟩
  simp only [Mem.deallocate_next, Mem.allocate_next]
  have hws : BitVec.ofNat 64 k - BitVec.ofNat 64 (min k 21) = BitVec.ofNat 64 (k - min k 21) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, hkv, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by cxx_omega : min k 21 < 2 ^ 64), Nat.mod_eq_of_lt (by cxx_omega : k - min k 21 < 2 ^ 64)]
    cxx_omega
  have hwl : BitVec.ofNat 64 k - BitVec.ofNat 64 (k - min k 21) = BitVec.ofNat 64 (min k 21) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, hkv, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by cxx_omega : min k 21 < 2 ^ 64), Nat.mod_eq_of_lt (by cxx_omega : k - min k 21 < 2 ^ 64)]
    cxx_omega
  rw [hws, hwl]
  -- The memory before `number_chunk` is made, and the view of the digits there.
  have hMc : ∀ b, b < M.next → (((M.allocate (Storable.toVal (21#64))).deallocate M.next).allocate
      CppClass.std.string_view_i8.indeterminate).val b = M.val b := fun b hb => by
    rw [alloc_val ((M.allocate (Storable.toVal (21#64))).deallocate M.next) _ b (by simp; cxx_omega),
      Mem.val_deallocate_ne (by cxx_omega), alloc_val _ _ b hb]
  obtain ⟨hvc, hdvc⟩ := hview _ (fun b hb hbr => by rw [hMc b (by cxx_omega), hfrM b hb hbr])
  have hwfc := Mem.wf_allocate (Mem.wf_deallocate (Mem.wf_allocate hwfM (Storable.toVal (21#64))) (b := M.next)
    (by simp)) CppClass.std.string_view_i8.indeterminate
  -- `number_chunk = number_str.substr(window_start, window_len)`, in block `M.next + 1`.
  cxx_step
  case hold => simp [Mem.read_loc, Mem.val_allocate]; rfl
  case hpos => rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by cxx_omega)]; cxx_omega
  case hob => intro pb pp ob op h1 h2; left; simp at h1 h2; cxx_omega
  case hsep =>
    intro e he hb
    rw [viewData_unique he hdvc] at hb; simp [Ptr.block] at hb; cxx_omega
  intro Md hvd hsd hdd hcMd
  have hwfd := hcMd.wf (by cxx_wf)
  have hnd := hcMd.next_eq
  have hfrd := hcMd.val_lt
  have hpathd := hcMd.paths
  simp only [Mem.allocate_next, Mem.deallocate_next] at hnd hfrd
  have hwsv : (BitVec.ofNat 64 (k - min k 21)).toNat = k - min k 21 := Nat.mod_eq_of_lt (by cxx_omega)
  have hlnv : (BitVec.ofNat 64 (min k 21)).toNat = min k 21 := Nat.mod_eq_of_lt (by cxx_omega)
  rw [hwsv, hlnv] at hvd
  rw [hwsv] at hdd
  have hMd : ∀ b, b < M.next → Md.val b = M.val b := fun b hb => by
    rw [hfrd b (by cxx_omega) (by simp [Ptr.block]; cxx_omega), hMc b hb]
  have hdc : viewData Md (.loc (M.next + 1) []) (.loc cb1 [ci1 + (k - min k 21)]) := by
    have := hdd _ hdvc
    rwa [show (Ptr.loc cb1 [ci1]).offset ((k - min k 21 : Nat) : Int) = .loc cb1 [ci1 + (k - min k 21)] by
      simp [Ptr.offset]; cxx_omega] at this
  generalize hch : (ds.drop (k - min k 21)).take (min k 21) = ch at hvd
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
  -- `std::stoull` reads the whole window: its digits, all valid, and their value, below `2^63`.
  have hchl : ch.length = min k 21 := by rw [← hch]; simp; cxx_omega
  have hchne : ch ≠ [] := fun e => by rw [e] at hchl; simp at hchl; cxx_omega
  have hchd : ∀ c ∈ ch, digitOk 8 c = true := fun c hc =>
    hok c (by rw [← hch] at hc; exact List.mem_of_mem_drop (List.mem_of_mem_take hc))
  obtain ⟨hri, hrlt⟩ := readInteger_window (B := 8) (by decide) ch hchne hchd
  have hfit63 : digitsValue 8 ch < 2 ^ 63 := Nat.lt_of_lt_of_le hrlt
    (by rw [hchl, show (2 : Nat) ^ 63 = 8 ^ 21 by decide]; exact Nat.pow_le_pow_right (by cxx_omega) (by cxx_omega))
  have hfit64 : digitsValue 8 ch < 2 ^ 64 := Nat.lt_of_lt_of_le hfit63 (by decide)
  have hri8 : string.readInteger ch (8#32).toNat = (ch.length, (digitsValue 8 ch : Int)) := hri
  rw [wp_string_to_unsigned hsf (.loc M1.next []) 8#32 (by unfold ValidBase; decide) (by rw [hri8]; simp; cxx_omega)
    (by rw [hri8]; simpa using hfit64)]
  rw [ite_eq_right (by simp), hri8]
  have hPf : Mf.read (.loc M1.next []) = some (Storable.toVal x) := by
    rw [Mem.read_of_val_eq (hMf _ (by cxx_omega)), hP]
  obtain ⟨Mg, hwg⟩ := Mem.write_exists Mf M1.next [] (Storable.toVal (BitVec.ofNat 64 ch.length)) _ hPf
  refine ⟨Mg, hwg, ?_⟩
  -- `~string()` of the copy.
  obtain ⟨sc, hdsc, hscl, hsch⟩ := string_store hsf hwff hfreshf
  have hkg := string_keep' (M' := Mg) hsf hdsc (Mem.val_write_other _ _ _ _ _ _ hwg (by cxx_omega))
    (Mem.val_write_other _ _ _ _ _ _ hwg (by cxx_omega))
  have hwfg := Mem.wf_write hwff hwg
  refine string_dtor_then hkg.1 hwfg hkg.2 _ _ (fun Mh hwfh hnh hfrh => ?_)
  have hnf' : Mf.next = Mg.next := (Mem.write_next _ _ _ _ hwg).symm
  -- `processed` is the window's length.
  have hPh : (Mh.deallocate Md.next).read (.loc M1.next []) =
      some (Storable.toVal (BitVec.ofNat 64 ch.length)) := by
    rw [Mem.read_deallocate_other (by cxx_omega), Mem.read_of_val_eq (hfrh _ (by cxx_omega)),
      Mem.read_write_same _ _ _ _ _ hwg]
  refine ⟨_, hPh, _, Storable.ofVal_toVal _, fun hne => absurd hne (by rw [hchl]; simp), fun _ => ?_⟩
  -- The memory after the window is read: `M3`.
  have hwf3 : (Mh.deallocate Md.next).wf := Mem.wf_deallocate hwfh (b := Md.next) (by cxx_omega)
  have hM3 : ∀ b, b < M.next → b ≠ M1.next → (Mh.deallocate Md.next).val b = M.val b := fun b hb hbp => by
    rw [Mem.val_deallocate_ne (by cxx_omega), hfrh b (by cxx_omega), Mem.val_write_other _ _ _ _ _ _ hwg (Ne.symm hbp),
      hMf b hb]
  have hN1 : ((Mh.deallocate Md.next).val (M.next + 1)).isSome = true := by
    rw [Mem.val_deallocate_ne (by cxx_omega), hfrh _ (by cxx_omega), Mem.val_write_other _ _ _ _ _ _ hwg (by cxx_omega)]
    obtain ⟨_, _, _, hr, _⟩ := hvf; exact Mem.val_isSome_of_read hr
  have hnM3 : (Mh.deallocate Md.next).next = Mh.next := by simp
  have hY : M.next + 3 ≤ Mh.next := by cxx_omega
  generalize Mh.deallocate Md.next = M3 at hwf3 hM3 hN1 hnM3 hPh ⊢
  rw [← hnM3]
  have hbx3 := bigint_keep hbx (hM3 rb (by cxx_omega) (by cxx_omega))
    (fun d b hd hb => by have := hsx d b hd hb; exact hM3 b this.2 (by cxx_omega))
  have hsx3 : ∀ d b, vectorData M3 (.loc rb (rp ++ [0])) d → d.block = some b → M1.next + 2 ≤ b ∧ b < M.next :=
    fun d b hd hb => hsx d b ((hbx3.2 d).mp hd) hb
  -- `BigInt{chunk_value}` in block `M3.next + 1` (`__t16`, for the shifted value, is block `M3.next`).
  obtain ⟨t0, t1, ht⟩ := alloc_bigint_read M3
  obtain ⟨u0, u1, hu⟩ := alloc_bigint_read (M3.allocate CppClass.yabil.bigint.BigInt.indeterminate)
  have hwfu := Mem.wf_allocate (Mem.wf_allocate hwf3 CppClass.yabil.bigint.BigInt.indeterminate)
    CppClass.yabil.bigint.BigInt.indeterminate
  have hcv : (BitVec.ofInt 64 ((digitsValue 8 ch : Nat) : Int)).toNat = digitsValue 8 ch := by
    rw [BitVec.ofInt_natCast, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfit64]
  refine wp_consequence (fun _ M4 h4 => ?_) (fun _ _ h => h.elim)
    (ctor_uint64_correct _ [] _ 0#8 (.inl rfl) _ hwfu u0 u1 (by simpa only [Mem.allocate_next] using hu))
  obtain ⟨ys, sy, hby, hwy, hty, hwf4, hn4, hfr4, hst4, -⟩ := h4
  simp only [Mem.allocate_next] at hn4 hfr4 hst4
  rw [hcv] at hty
  simp only [signed] at hty
  have hT4 : M4.read (.loc M3.next []) = some (.struct [t0, t1]) := by
    rw [Mem.read_of_val_eq (hfr4 _ (by cxx_omega) (by cxx_omega)), alloc_read_old _ _ _ (by simp)]; exact ht
  have hly : ys.length ≤ 16 := length_le_of_value_lt_pow16 hwy.1
    (by rw [value_eq_of_toInt (v := digitsValue 8 ch) (by rw [hty]; simp)]; exact Nat.lt_of_lt_of_le hfit63 (by decide))
  have hn63 : 63 * n < 2 ^ 64 := by cxx_omega
  have hsh63 : (BitVec.ofNat 64 (63 * n)).toNat = 63 * n := Nat.mod_eq_of_lt hn63
  -- `BigInt{chunk_value} << shift`, into `__t16`.
  refine wp_consequence (fun _ M5 h5 => ?_) (fun _ _ h => h.elim)
    (shl_correct (M3.next + 1) [] M3.next [] ys sy (BitVec.ofNat 64 (63 * n)) M4 hwf4 hby hwy.2.2
      (by rw [hsh63]; have := Nat.div_le_self (63 * n) W; cxx_omega) t0 t1 hT4 (by cxx_omega)
      (fun d hd e => by have := hst4 d hd _ e; cxx_omega))
  obtain ⟨zs, sz, hbz, hwz, htz, hby5, hk5, hst5, -⟩ := h5
  have hwf5 := hk5.wf
  have hn5 := hk5.next_le
  have hfr5 := hk5.val
  have hf35 : ∀ b, b < M3.next → M5.val b = M3.val b := fun b hb => by
    rw [hfr5 b (by cxx_omega) (by cxx_omega), hfr4 b (by cxx_omega) (by cxx_omega), alloc_val _ _ b (by simp; cxx_omega),
      alloc_val _ _ b (by cxx_omega)]
  have hbx5 := bigint_keep hbx3.1 (hf35 rb (by cxx_omega)) (fun d b hd hb => hf35 b (by have := hsx3 d b hd hb; cxx_omega))
  have hsx5 : ∀ d b, vectorData M5 (.loc rb (rp ++ [0])) d → d.block = some b → M1.next + 2 ≤ b ∧ b < M.next :=
    fun d b hd hb => hsx3 d b ((hbx5.2 d).mp hd) hb
  have hzst : ∀ d b, vectorData M5 (.loc M3.next ([] ++ [0])) d → d.block = some b → M4.next ≤ b ∧ b < M5.next :=
    fun d b hd hb => ⟨hst5 d hd b hb, vectorData_blk_lt hbz.1 hd hwf5 b hb⟩
  have hlx : xs.length ≤ (ds.drop k).length :=
    length_le_digits (by decide) hwx (fun c hc => hok c (List.mem_of_mem_drop hc)) htx
  have hVz : value zs = digitsValue 8 ch * 2 ^ (63 * n) :=
    value_eq_of_toInt (by rw [htz, hty, hsh63]; push_cast; rfl)
  have hlz : zs.length ≤ 16 * n + 16 := length_le_of_value_lt_pow16 hwz.1 (by
    have h1 : digitsValue 8 ch * 2 ^ (63 * n) < 2 ^ 63 * 2 ^ (63 * n) :=
      Nat.mul_lt_mul_of_pos_right hfit63 (Nat.two_pow_pos _)
    have h2 : 2 ^ 63 * 2 ^ (63 * n) ≤ 16 ^ (16 * n + 16) := by
      rw [← Nat.pow_add, show (16 : Nat) = 2 ^ 4 from rfl, ← Nat.pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by cxx_omega)
    rw [hVz]; cxx_omega)
  -- `result += BigInt{chunk_value} << shift`.
  refine wp_consequence (fun _ M6 h6 => ?_) (fun _ _ h => h.elim)
    (add_assign_correct rb rp M3.next [] xs zs sx sz M5 hwf5 hbx5.1 hbz hwx hwz (by simp at hlx; cxx_omega)
      (by cxx_omega) (by cxx_omega)
      (fun d hd e => by have := hsx5 d rb hd e; cxx_omega)
      (fun d hd e => by have := hsx5 d _ hd e; cxx_omega)
      (fun d hd e => by have := hzst d rb hd e; cxx_omega)
      (fun dx dy hdx hdy b hb hb' => by have := hsx5 dx b hdx hb; have := hzst dy b hdy hb'; cxx_omega))
  obtain ⟨-, xs', sx', hbx', hwx', htx', hwf6, hn6, hfr6, hst6, hp6⟩ := h6
  have hf6 : ∀ b, b < M5.next → b ≠ rb → (b < M1.next + 2 ∨ M.next ≤ b) → M6.val b = M5.val b :=
    fun b hb hbr hbl => hfr6 b hb hbr (fun d hd e => by have := hsx5 d b hd e; cxx_omega)
  -- `~BigInt()` of `__t16` and its free, then of `__t17`.
  have hbz6 := bigint_keep hbz (hf6 _ (by cxx_omega) (by cxx_omega) (.inr (by cxx_omega)))
    (fun d b hd hb => by
      have := hzst d b hd hb; exact hf6 b this.2 (by cxx_omega) (.inr (by cxx_omega)))
  refine dtor_free_temp hwf6 hbz6.1 (fun d hd e => by have := hzst d _ ((hbz6.2 d).mp hd) e; cxx_omega) _ _
    (fun M7 hwf7 hn7 hfr7 => ?_)
  have hf7 : ∀ b, b ≠ M3.next → (b < M4.next ∨ M5.next ≤ b) → M7.val b = M6.val b := fun b h1 h2 =>
    hfr7 b h1 (fun d hd e => by have := hzst d b ((hbz6.2 d).mp hd) e; cxx_omega)
  have hys4 : ∀ d b, vectorData M5 (.loc (M3.next + 1) ([] ++ [0])) d → d.block = some b →
      M3.next + 2 ≤ b ∧ b < M4.next := fun d b hd hb => by
    have hd4 : vectorData M4 (.loc (M3.next + 1) ([] ++ [0])) d :=
      (viewData_of_val (hfr5 _ (by cxx_omega) (by cxx_omega))).mp hd
    exact ⟨hst4 d hd4 b hb, vectorData_blk_lt hby.1 hd4 hwf4 b hb⟩
  have hby7 := bigint_keep hby5
    (by rw [hf7 _ (by cxx_omega) (.inl (by cxx_omega)), hf6 _ (by cxx_omega) (by cxx_omega) (.inr (by cxx_omega))])
    (fun d b hd hb => by
      have := hys4 d b hd hb
      rw [hf7 b (by cxx_omega) (.inl (by cxx_omega)), hf6 b (by cxx_omega) (by cxx_omega) (.inr (by cxx_omega))])
  refine bigint_dtor hwf7 hby7.1 _ _ (fun M8' hwf8' hn8' hfr8' => ?_)
  refine ⟨by
    rw [hfr8' _ (fun d hd e => by have := hys4 d _ ((hby7.2 d).mp hd) e; cxx_omega)]
    exact Mem.val_isSome_of_read hby7.1.2, ?_⟩
  have hwf8 : (M8'.deallocate (M3.next + 1)).wf := Mem.wf_deallocate hwf8' (b := M3.next + 1) (by cxx_omega)
  have hn8 : (M8'.deallocate (M3.next + 1)).next = M7.next := by simp; cxx_omega
  have hfr8 : ∀ b, b ≠ M3.next + 1 →
      (∀ d, vectorData M7 (.loc (M3.next + 1) ([] ++ [0])) d → d.block ≠ some b) →
      (M8'.deallocate (M3.next + 1)).val b = M7.val b := fun b h1 h2 => by
    rw [Mem.val_deallocate_ne h1, hfr8' b h2]
  generalize M8'.deallocate (M3.next + 1) = M8 at hwf8 hn8 hfr8 ⊢
  have hf8 : ∀ b, b ≠ M3.next + 1 → (b < M3.next + 2 ∨ M4.next ≤ b) → M8.val b = M7.val b := fun b h1 h2 =>
    hfr8 b h1 (fun d hd e => by have := hys4 d b ((hby7.2 d).mp hd) e; cxx_omega)
  -- `window_end = window_start`, and the free of `number_chunk`.
  have hrWE : M8.read (.loc (M1.next + 1) []) = some (Storable.toVal (BitVec.ofNat 64 k)) := by
    rw [Mem.read_of_val_eq (hf8 _ (by cxx_omega) (.inl (by cxx_omega))), Mem.read_of_val_eq (hf7 _ (by cxx_omega) (.inl (by cxx_omega))),
      Mem.read_of_val_eq (hf6 _ (by cxx_omega) (by cxx_omega) (.inl (by cxx_omega))), Mem.read_of_val_eq (hf35 _ (by cxx_omega)),
      Mem.read_of_val_eq (hM3 _ (by cxx_omega) (by cxx_omega)), hWE]
  obtain ⟨Ml, hwl⟩ := Mem.write_exists M8 (M1.next + 1) [] (Storable.toVal (BitVec.ofNat 64 (k - min k 21))) _ hrWE
  have hfin : ∀ b, b ≠ M1.next + 1 → b ≠ M.next + 1 → (b < M3.next ∨ M5.next ≤ b) →
      (Ml.deallocate (M.next + 1)).val b = M6.val b := fun b h1 h2 h3 => by
    rw [Mem.val_deallocate_ne h2, Mem.val_write_other _ _ _ _ _ _ hwl (Ne.symm h1), hf8 b (by cxx_omega) (by cxx_omega),
      hf7 b (by cxx_omega) (by cxx_omega)]
  have hnl : Ml.next = M8.next := by rw [Mem.write_next _ _ _ _ hwl]
  refine ⟨Ml, hwl, by
    rw [Mem.val_write_other _ _ _ _ _ _ hwl (by cxx_omega), hf8 _ (by cxx_omega) (.inl (by cxx_omega)),
      hf7 _ (by cxx_omega) (.inl (by cxx_omega)), hf6 _ (by cxx_omega) (by cxx_omega) (.inr (by cxx_omega)), hf35 _ (by cxx_omega)]
    exact hN1, ?_, ?_⟩
  · -- The invariant, for `window_start` and one more window.
    have hsto6 : ∀ d b, vectorData M6 (.loc rb (rp ++ [0])) d → d.block = some b →
        (M1.next + 2 ≤ b ∧ b < M.next) ∨ (M5.next ≤ b ∧ b < M6.next) := by
      intro d b hd hb
      have hlt := vectorData_blk_lt hbx'.1 hd hwf6 b hb
      by_cases hb5 : b < M5.next
      · left; exact hsx5 d b (hst6 d b hd hb hb5) hb
      · right; cxx_omega
    have hbxf := bigint_keep hbx' (hfin rb (by cxx_omega) (by cxx_omega) (.inl (by cxx_omega))) (fun d b hd hb => by
      rcases hsto6 d b hd hb with h | h
      · exact hfin b (by cxx_omega) (by cxx_omega) (.inl (by cxx_omega))
      · exact hfin b (by cxx_omega) (by cxx_omega) (.inr h.1))
    have hsplit : ds.drop (k - min k 21) = ch ++ ds.drop k := by
      rw [← hch]
      have : ds.drop k = (ds.drop (k - min k 21)).drop (min k 21) := by rw [List.drop_drop]; congr 1; cxx_omega
      rw [this, List.take_append_drop]
    have hpow : 8 ^ (ds.drop k).length = 2 ^ (63 * n) := by
      rw [List.length_drop, ← hkn', Nat.pow_mul, show (8 : Nat) ^ 21 = 2 ^ 63 by decide, ← Nat.pow_mul]
    refine ⟨k - min k 21, n + 1, xs', sx', by cxx_omega, ?_, ?_, hbxf.1, hwx', ?_, fun d b hd hb => ?_, ?_,
      ⟨BitVec.ofNat 64 ch.length, ?_⟩, fun b hb hbr => ?_,
      Mem.wf_deallocate (Mem.wf_write hwf8 hwl) (by cxx_omega), by first | cxx_omega | (simp; cxx_omega), fun q hq => ?_⟩
    · by_cases hlt : 21 < k
      · right; cxx_omega
      · left; cxx_omega
    · apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, hsh63, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      cxx_omega
    · rw [htx', htx, htz, hty, hsh63, hsplit, digitsValue_append, hpow]
      push_cast
      cxx_omega
    · rcases hsto6 d b ((hbxf.2 d).mp hd) hb with h | h
      · first | cxx_omega | (simp; cxx_omega)
      · first | cxx_omega | (simp; cxx_omega)
    · rw [Mem.read_deallocate_other (by cxx_omega), Mem.read_write_same _ _ _ _ _ hwl]
    · rw [Mem.read_deallocate_other (by cxx_omega), Mem.read_write_other _ _ _ _ _ _ _ hwl (.inl (by cxx_omega)),
        Mem.read_of_val_eq (hf8 _ (by cxx_omega) (.inl (by cxx_omega))), Mem.read_of_val_eq (hf7 _ (by cxx_omega) (.inl (by cxx_omega))),
        Mem.read_of_val_eq (hf6 _ (by cxx_omega) (by cxx_omega) (.inl (by cxx_omega))), Mem.read_of_val_eq (hf35 _ (by cxx_omega)), hPh]
    · rw [hfin b (by cxx_omega) (by cxx_omega) (.inl (by cxx_omega)), hf6 b (by cxx_omega) hbr (.inl (by cxx_omega)), hf35 b (by cxx_omega),
        hM3 b (by cxx_omega) (by cxx_omega), hfrM b hb hbr]
    · rw [Mem.read_of_val_eq (hfin rb (by cxx_omega) (by cxx_omega) (.inl (by cxx_omega))), hp6 q hq,
        Mem.read_of_val_eq (hf35 rb (by cxx_omega)), Mem.read_of_val_eq (hM3 rb (by cxx_omega) (by cxx_omega)), hpM q hq]
  · -- The measure: `window_end` decreases.
    rw [Mem.read_deallocate_other (by cxx_omega), Mem.read_write_same _ _ _ _ _ hwl, hWE]
    show (BitVec.ofNat 64 (k - min k 21)).toNat < (BitVec.ofNat 64 k).toNat
    rw [hkv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by cxx_omega)]
    cxx_omega

/-! ## `from_string_10` -/

/-- The code of `from_string_10` with the limb type's parameters: `wsz`, the digits of a window
(`conversion_decimal_places_count`), and `cbv`, the value of a window's place (`conversion_base`);
`from_string_10_eq` checks, by `rfl`, that it is `from_string_10`. -/
def fromString10 (wsz cbv : BitVec 64) (str : Ptr) (__ret : Ptr) : CxxM Unit := do
  let arg ← alloc (.struct [CppClass.std.string_view_i8.indeterminate, Val.indeterminate])
  let __t1 : CxxM Unit := do
    free arg
  (onThrow (Cpp.yabil.bigint.impl.anonymous.extract_sign_and_check_digits str (10#32) arg) __t1)
  try
    let result : Ptr := __ret
    Cpp.yabil.bigint.BigInt.«ctor()» result
    try
      let decimal_place ← alloc CppClass.yabil.bigint.BigInt.indeterminate
      let __t2 : CxxM Unit := do
        free decimal_place
      (onThrow (Cpp.yabil.bigint.BigInt.«ctor<int>» decimal_place (1#32)) __t2)
      try
        let processed ← alloc (Storable.toVal ((0#64) : (BitVec 64)))
        try
          let __t3 ← CxxStd.string_view.size 64 (Ptr.field arg 0)
          let window_end ← alloc (Storable.toVal (__t3 : (BitVec 64)))
          try
            for _ in forever do
              let __t5 : (BitVec 64) ← load window_end
              if !((BitVec.ult (0#64) __t5)) then break
              let __t6 : (BitVec 64) ← load window_end
              let __t7 ← alloc (Storable.toVal (wsz : (BitVec 64)))
              let __t8 ← CxxStd.algorithm.min_ (CxxStd.algorithm.lessU (w := 64)) window_end __t7
              let __t9 : (BitVec 64) ← load __t8
              let window_start : (BitVec 64) := (__t6 - __t9)
              free __t7
              let __t10 : (BitVec 64) ← load window_end
              let window_len : (BitVec 64) := (__t10 - window_start)
              let number_chunk ← alloc CppClass.std.string_view_i8.indeterminate
              let __t11 : CxxM Unit := do
                free number_chunk
              (onThrow (CxxStd.string_view.substr 64 number_chunk (Ptr.field arg 0) window_start window_len) __t11)
              try
                let __t12 ← alloc CppClass.std.string_i8.indeterminate
                CxxStd.string.ctor_view 64 __t12 number_chunk
                let __t14 : CxxM Unit := do
                  CxxStd.string.dtor 64 __t12
                  free __t12
                let __t13 ← (onThrow (CxxStd.string.to_unsigned 64 64 __t12 processed (10#32)) __t14)
                let chunk_value : (BitVec 64) := __t13
                CxxStd.string.dtor 64 __t12
                free __t12
                let __t15 : (BitVec 64) ← load processed
                if (__t15 != window_len) then
                  let __t16 ← alloc CppClass.std.invalid_argument.indeterminate
                  CxxStd.stdexcept.ctor_literal __t16 (Ptr.field Cpp.string_literal_494275C80F517F59 0)
                  throw (Exn.mk "std::invalid_argument" ["std::invalid_argument", "std::logic_error", "std::exception"] __t16)
                let __t17 ← alloc CppClass.yabil.bigint.BigInt.indeterminate
                let __t18 ← alloc CppClass.yabil.bigint.BigInt.indeterminate
                let __t19 : CxxM Unit := do
                  free __t18
                  free __t17
                (onThrow (Cpp.yabil.bigint.BigInt.«ctor<unsigned long long>» __t18 chunk_value (0#8)) __t19)
                let __t20 : CxxM Unit := do
                  Cpp.yabil.bigint.BigInt.dtor __t18
                  free __t18
                  free __t17
                (onThrow (Cpp.yabil.bigint.BigInt.«operator*» __t18 decimal_place __t17) __t20)
                let __t22 : CxxM Unit := do
                  Cpp.yabil.bigint.BigInt.dtor __t17
                  free __t17
                  Cpp.yabil.bigint.BigInt.dtor __t18
                  free __t18
                let __t21 ← (onThrow (Cpp.yabil.bigint.BigInt.«operator+=» result __t17) __t22)
                Cpp.yabil.bigint.BigInt.dtor __t17
                free __t17
                Cpp.yabil.bigint.BigInt.dtor __t18
                free __t18
                let __t23 ← alloc CppClass.yabil.bigint.BigInt.indeterminate
                let __t24 : CxxM Unit := do
                  free __t23
                -- `BigInt{conversion_base}` is `BigInt(uint64_t)`: `ctor<unsigned long>` with libstdc++, whose body
                -- is that of `ctor<unsigned long long>`, so `from_string_10_eq` holds by `rfl` with both libraries.
                (onThrow (Cpp.yabil.bigint.BigInt.«ctor<unsigned long long>» __t23 cbv (0#8)) __t24)
                let __t26 : CxxM Unit := do
                  Cpp.yabil.bigint.BigInt.dtor __t23
                  free __t23
                let __t25 ← (onThrow (Cpp.yabil.bigint.BigInt.«operator*=» decimal_place __t23) __t26)
                Cpp.yabil.bigint.BigInt.dtor __t23
                free __t23
                store window_end (window_start : (BitVec 64))
                pure ()
              finally
                free number_chunk
            let __t27 : (BitVec 8) ← load (Ptr.field arg 1)
            Cpp.yabil.bigint.BigInt.set_sign result __t27
            return ()
          finally
            free window_end
        finally
          free processed
      finally
        Cpp.yabil.bigint.BigInt.dtor decimal_place
        free decimal_place
    catch __t28 =>
      Cpp.yabil.bigint.BigInt.dtor result
      throw __t28
    pure ()
  finally
    free arg

/-- A power of ten is below a power of sixteen with one more digit. -/
theorem pow10_lt (j : Nat) : 10 ^ j < 16 ^ (j + 1) :=
  Nat.lt_of_le_of_lt (Nat.pow_le_pow_left (by decide) j) (Nat.pow_lt_pow_right (by decide) (by cxx_omega))

set_option maxHeartbeats 4000000 in
/-- **`fromString10`** (the code of `from_string_10`) for a window of `S ≤ 18` digits whose place is `10 ^ S`. -/
theorem fromString10_correct (wsz cbv : BitVec 64) (S : Nat) (hS : wsz.toNat = S)
    (hS1 : 1 ≤ S) (hS18 : S ≤ 18) (hcbv : cbv.toNat = 10 ^ S)
    (str : Ptr) (cs : List (BitVec 8)) (hne : cs ≠ []) (hlen : cs.length < 2 ^ 50)
    (rb : Nat) (rp : List Nat) (m : Mem) (hwf : m.wf) (h : viewAt 64 m str cs) (hl : ConvLits m) (v0 v1 : Val)
    (hret : m.read (.loc rb rp) = some (.struct [v0, v1]))
    (hsep : ∀ d, viewData m str d → d.block ≠ some rb) :
    wp (fromString10 wsz cbv str (.loc rb rp)) (fun _ m' => Parsed 10 cs m rb rp m')
      (ParseFails 10 cs m) m := by
  have hrb : rb < m.next := Mem.blk_lt_of_read hwf hret
  have hcc : Cpp.string_literal_82683723CC06759E.memoryBlock < m.next := Mem.blk_lt_of_read hwf hl.1
  have htn : Cpp.string_literal_C0D00CC892FF84B.memoryBlock < m.next := Mem.blk_lt_of_read hwf hl.2
  obtain ⟨cb, ci, ces, hd, hcb, -⟩ := viewAt_data h
  have hcbn : cb < m.next := Mem.blk_lt_of_val hwf hcb
  have hcbr : cb ≠ rb := fun e => hsep _ hd (by simp [Ptr.block, e])
  cxx_vcgen [fromString10]
  -- `arg` in block `A = m.next`; `extract_sign_and_check_digits` fills it.
  have hwfA := Mem.wf_allocate hwf (.struct [CppClass.std.string_view_i8.indeterminate, Val.indeterminate])
  refine extract_sign_and_check_digits_correct str cs hne 10#32 m.next [] _ hwfA (viewAt_allocate h hwf _)
    (convLits_of_val hl (alloc_val _ _ _ hcc) (alloc_val _ _ _ htn))
    ⟨_, by
      simp [Mem.read_loc, Mem.val_allocate, CppClass.std.string_view_i8.indeterminate]
      rfl⟩
    ⟨_, by
      simp [Mem.read_loc, Mem.val_allocate, CppClass.std.string_view_i8.indeterminate]
      rfl⟩
    (fun e he hb => by
      obtain rfl := viewData_unique he (viewData_allocate h hwf hd _)
      simp [Ptr.block] at hb; cxx_omega) _ _ (fun hval M1 hv1 hs1 hd1 hds1 hwf1 hn1 hfr1 => ?_)
    (fun hval e M' hT => ⟨by rw [hT.2.2.2 _ (by simp)]; simp [Mem.val_allocate],
      by rw [parseSpec_eq _ _ hne, show validDigits 10 cs = false from hval]; rfl, hT.1,
      Mem.wf_deallocate hT.2.1 (b := m.next) (by have := hT.2.2.1; simp at this; cxx_omega),
      by have := hT.2.2.1; simp at this ⊢; cxx_omega, fun b hb => by
        rw [Mem.val_deallocate_ne (by cxx_omega), hT.2.2.2 b (by simp; cxx_omega), alloc_val _ _ b hb]⟩)
  simp only [List.nil_append] at hv1 hs1 hd1 hds1
  simp only [Mem.allocate_next] at hn1 hfr1
  have hA1 : ∀ b, b < m.next → M1.val b = m.val b := fun b hb => by
    rw [hfr1 b (by cxx_omega) (by cxx_omega), alloc_val _ _ b hb]
  obtain ⟨cb1, ci1, -, hdv1, -, -⟩ := viewAt_data hv1
  have hcb1 : cb1 < m.next := by
    obtain ⟨b1, hb1e, hb1lt, hb1ne⟩ := hd1 _ hdv1
    simp only [Ptr.block, Option.some.injEq] at hb1e; simp only [Mem.allocate_next] at hb1lt; cxx_omega

  have hcb1r : cb1 ≠ rb := by
    have := hds1 _ hdv1 _ (viewData_allocate h hwf hd _)
    simp only [Ptr.block, Option.some.injEq] at this; cxx_omega
  -- `result` (the return slot): `BigInt()`.
  have hret1 : M1.read (.loc rb rp) = some (.struct [v0, v1]) := by
    rw [Mem.read_of_val_eq (hA1 rb hrb)]; exact hret
  refine wp_consequence (fun _ M2 h2 => ?_) (fun _ _ h => h.elim) (ctor_default_correct rb rp M1 hwf1 v0 v1 hret1)
  obtain ⟨hb2, hraw2, hwf2, hn2, hf2, hp2⟩ := h2
  -- `decimal_place` in block `M2.next`: `BigInt{1}`.
  obtain ⟨d0, d1, hdp⟩ := alloc_bigint_read M2
  refine wp_consequence (fun _ M3 h3 => ?_) (fun _ _ h => h.elim)
    (ctor_int_correct M2.next [] 1#32 _ (Mem.wf_allocate hwf2 _) d0 d1 hdp)
  obtain ⟨ps0, sp0, hbp0, hwp0, htp0, hwf3, hn3, hfr3, hst3, -⟩ := h3
  simp only [Mem.allocate_next] at hn3 hfr3 hst3
  have hf23 : ∀ b, b < M2.next → M3.val b = M2.val b := fun b hb => by
    rw [hfr3 b (by cxx_omega) (by cxx_omega), alloc_val _ _ b hb]
  -- The digits stay where they are while nothing below `M1.next` but `result` changes.
  have hview : ∀ M : Mem, (∀ b, b < M1.next → b ≠ rb → M.val b = M1.val b) →
      viewAt 64 M (.loc m.next [0]) (digitsOf cs) ∧ viewData M (.loc m.next [0]) (.loc cb1 [ci1]) := fun M hM => by
    have := viewAt_move (M' := M) (q := .loc m.next [0]) hv1 (Mem.read_of_val_eq (hM _ (by cxx_omega) (by cxx_omega)))
      (fun d b hd hb => by
        rw [viewData_unique hd hdv1] at hb; simp only [Ptr.block, Option.some.injEq] at hb
        subst hb; exact hM _ (by cxx_omega) hcb1r)
    exact ⟨this.1, this.2 _ hdv1⟩
  have hfr13 : ∀ b, b < M1.next → b ≠ rb → M3.val b = M1.val b := fun b hb hbr => by
    rw [hf23 b (by cxx_omega), hf2 b hbr]
  simp only [Ptr.field_loc, List.nil_append]
  rw [wp_string_view_size (hview _ (fun b hb hbr => by rw [alloc_val _ _ b (by cxx_omega), hfr13 b hb hbr])).1]
  simp only [Mem.allocate_next]
  have hok : ∀ c ∈ digitsOf cs, digitOk 10 c = true := by
    have := hval; simp only [validDigits, Bool.and_eq_true, List.all_eq_true] at this; exact this.2
  have hn50 : (digitsOf cs).length < 2 ^ 50 := by
    have : (digitsOf cs).length ≤ cs.length := by unfold digitsOf; split <;> simp
    cxx_omega
  have hraw2' : ∀ d b, vectorData M2 (.loc rb (rp ++ [0])) d → d.block ≠ some b := fun d b hd => by
    unfold vectorData at hd; rw [Mem.read_field _ _ _ 0 hraw2] at hd; simp at hd; subst hd; simp [Ptr.block]
  have hS64 : 10 ^ S < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by cxx_omega) hS18) (by decide)
  generalize hds : digitsOf cs = ds at hview hok hn50
  -- The loop over the windows, from the end: `window_end` (block `M3.next + 1`) is `k`, `decimal_place` is
  -- `(10 ^ S) ^ n`.
  apply wp_forever _ _ (fun _ M => ∃ (k n : Nat) (xs ps : List (BitVec W)) (sx sp : BitVec 8), k ≤ ds.length ∧
      (k = 0 ∨ S * n = ds.length - k) ∧
      bigIntAt M rb rp xs sx ∧ WellFormed xs sx ∧ toInt xs sx = digitsValue 10 (ds.drop k) ∧
      (∀ d b, vectorData M (.loc rb (rp ++ [0])) d → d.block = some b → M3.next + 2 ≤ b ∧ b < M.next) ∧
      bigIntAt M M2.next [] ps sp ∧ WellFormed ps sp ∧ toInt ps sp = (((10 ^ S) ^ n : Nat) : Int) ∧
      (∀ d b, vectorData M (.loc M2.next ([] ++ [0])) d → d.block = some b →
        M2.next < b ∧ b ≠ M3.next ∧ b ≠ M3.next + 1 ∧ b < M.next) ∧
      (∀ d e b, vectorData M (.loc rb (rp ++ [0])) d → vectorData M (.loc M2.next ([] ++ [0])) e →
        d.block = some b → e.block ≠ some b) ∧
      M.read (.loc (M3.next + 1) []) = some (Storable.toVal (BitVec.ofNat 64 k)) ∧
      (∃ x : BitVec 64, M.read (.loc M3.next []) = some (Storable.toVal x)) ∧
      (∀ b, b < M1.next → b ≠ rb → M.val b = M1.val b) ∧ M.wf ∧ M3.next + 2 ≤ M.next ∧
      (∀ q, PathDisjoint rp q → M.read (.loc rb q) = m.read (.loc rb q)))
    (fun _ M => match M.read (.loc (M3.next + 1) []) with | some (.bv _ x) => x.toNat | _ => 0)
  · have hfa : ∀ b, b < M3.next → ((M3.allocate (Storable.toVal (0#64))).allocate
        (Storable.toVal (BitVec.ofNat 64 ds.length))).val b = M3.val b := fun b hb => by
      rw [alloc_val _ _ b (by simp; cxx_omega), alloc_val _ _ b hb]
    have hrb3 : M3.val rb = M2.val rb := hf23 rb (by cxx_omega)
    have hp3 : ∀ d b, vectorData M3 (.loc M2.next ([] ++ [0])) d → d.block = some b → M2.next < b ∧ b < M3.next :=
      fun d b hd hb => ⟨by have := hst3 d hd b hb; cxx_omega, vectorData_blk_lt hbp0.1 hd hwf3 b hb⟩
    have hbp := bigint_keep hbp0 (hfa _ (by cxx_omega)) (fun d b hd hb => hfa b (hp3 d b hd hb).2)
    have hbr := bigint_keep (bigint_keep hb2 hrb3 (fun d b hd hb => absurd hb (hraw2' d b hd))).1
      (hfa rb (by cxx_omega)) (fun d b hd hb => absurd hb (hraw2' d b ((viewData_of_val hrb3).mp hd)))
    refine ⟨ds.length, 0, [], ps0, 0, sp0, Nat.le_refl _, .inr (by simp), hbr.1,
      ⟨by simp [Normalized], fun _ => rfl, .inl rfl⟩, by simp [toInt, value, digitsValue], ?_, hbp.1, hwp0,
      by rw [htp0]; rfl, ?_, ?_, ?_, ⟨0#64, ?_⟩, ?_, Mem.wf_allocate (Mem.wf_allocate hwf3 _) _, by simp,
      fun q hq => by
        rw [Mem.read_of_val_eq (hfa rb (by cxx_omega)), Mem.read_of_val_eq hrb3, hp2 q hq, Mem.read_of_val_eq (hA1 rb hrb)]⟩
    · intro d b hd hb
      exact absurd hb (hraw2' d b ((viewData_of_val hrb3).mp ((hbr.2 d).mp hd)))
    · intro d b hd hb
      have := hp3 d b ((hbp.2 d).mp hd) hb
      exact ⟨this.1, by cxx_omega, by cxx_omega, by simp; cxx_omega⟩
    · intro d e b hd he hb
      exact absurd hb (hraw2' d b ((viewData_of_val hrb3).mp ((hbr.2 d).mp hd)))
    · simp [Mem.read_loc, Mem.val_allocate]
    · simp [Mem.read_loc, Mem.val_allocate]
    · intro b hb hbr; rw [hfa b (by cxx_omega), hfr13 b hb hbr]
  rintro ⟨⟩ M ⟨k, n, xs, ps, sx, sp, hk, hkn, hbx, hwx, htx, hsx, hbp, hwp, htp, hsp, hap, hWE, ⟨x, hP⟩, hfrM,
    hwfM, hnM, hpM⟩
  cxx_vcgen
  have hkv : (BitVec.ofNat 64 k).toNat = k := Nat.mod_eq_of_lt (by cxx_omega)
  refine ⟨_, hWE, _, Storable.ofVal_toVal _, fun hk0 => ?_, fun hk0 => ?_⟩
  · -- The loop ends with `window_end = 0`: `result` holds the digits' value; then its sign.
    have hk00 : k = 0 := by simp [BitVec.ult, hkv] at hk0; cxx_omega
    subst hk00
    simp only [List.drop_zero] at htx
    have hsM : M.read (.loc m.next [1]) = some (Storable.toVal (signOf cs)) := by
      rw [Mem.read_of_val_eq (hfrM _ (by cxx_omega) (by cxx_omega))]; exact hs1
    refine ⟨_, hsM, signOf cs, Storable.ofVal_toVal _, ?_⟩
    refine set_sign_correct rb rp xs sx M hbx hwx hwfM (signOf cs) (by unfold signOf; split <;> simp) _ _
      (fun m8 hb8 hw8 ht8 hwf8 hn8 hf8 hvd8 hp8 => ?_)
    refine ⟨by rw [hf8 _ (by cxx_omega)]; exact Mem.val_isSome_of_read hWE,
      by rw [Mem.val_deallocate_ne (by cxx_omega), hf8 _ (by cxx_omega)]; exact Mem.val_isSome_of_read hP, ?_⟩
    -- `~BigInt()` of `decimal_place`, and the frees.
    have hF2 : ∀ b, b ≠ M3.next + 1 → b ≠ M3.next →
        ((m8.deallocate (M3.next + 1)).deallocate M3.next).val b = m8.val b := fun b h1 h2 => by
      rw [Mem.val_deallocate_ne h2, Mem.val_deallocate_ne h1]
    have hwf9 : ((m8.deallocate (M3.next + 1)).deallocate M3.next).wf :=
      Mem.wf_deallocate (Mem.wf_deallocate hwf8 (b := M3.next + 1) (by cxx_omega)) (b := M3.next) (by simp; cxx_omega)
    have hbp9 := bigint_keep hbp (by rw [hF2 _ (by cxx_omega) (by cxx_omega), hf8 _ (by cxx_omega)]) (fun d b hd hb => by
      have := hsp d b hd hb; rw [hF2 b (by cxx_omega) (by cxx_omega), hf8 b (by cxx_omega)])
    refine bigint_dtor hwf9 hbp9.1 _ _ (fun M9' hwf9'' hn9' hfr9' => ⟨by
      rw [hfr9' _ (fun d hd e => by have := hsp d _ ((hbp9.2 d).mp hd) e; cxx_omega)]
      exact Mem.val_isSome_of_read hbp9.1.2, ?_⟩)
    have hwf9' : (M9'.deallocate M2.next).wf := Mem.wf_deallocate hwf9'' (b := M2.next) (by simp at hn9' ⊢; cxx_omega)
    have hn9 : (M9'.deallocate M2.next).next = ((m8.deallocate (M3.next + 1)).deallocate M3.next).next := by
      simp at hn9' ⊢; cxx_omega
    have hfr9 : ∀ b, b ≠ M2.next → (∀ d, vectorData ((m8.deallocate (M3.next + 1)).deallocate M3.next)
        (.loc M2.next ([] ++ [0])) d → d.block ≠ some b) → (M9'.deallocate M2.next).val b =
        ((m8.deallocate (M3.next + 1)).deallocate M3.next).val b := fun b h1 h2 => by
      rw [Mem.val_deallocate_ne h1, hfr9' b h2]
    generalize M9'.deallocate M2.next = M9 at hwf9' hn9 hfr9 ⊢
    have hfin : ∀ b, b ≠ m.next → b ≠ M2.next → b ≠ M3.next → b ≠ M3.next + 1 →
        (∀ e, vectorData M (.loc M2.next ([] ++ [0])) e → e.block ≠ some b) →
        (M9.deallocate m.next).val b = m8.val b := fun b h1 h2 h3 h4 h5 => by
      rw [Mem.val_deallocate_ne h1, hfr9 b h2 (fun e he => h5 e ((hbp9.2 e).mp he)), hF2 b h4 h3]
    have hnps : ∀ b, b ≤ M2.next → ∀ e, vectorData M (.loc M2.next ([] ++ [0])) e → e.block ≠ some b :=
      fun b hb e he hb' => by have := hsp e b he hb'; cxx_omega
    refine ⟨by
      rw [hfr9 _ (by cxx_omega) (fun e he => hnps _ (by cxx_omega) e ((hbp9.2 e).mp he)), hF2 _ (by cxx_omega) (by cxx_omega),
        hf8 _ (by cxx_omega)]
      exact Mem.val_isSome_of_read hsM, ?_⟩
    have hsto8 : ∀ d b, vectorData m8 (.loc rb (rp ++ [0])) d → d.block = some b →
        M3.next + 2 ≤ b ∧ b < M.next ∧ ∀ e, vectorData M (.loc M2.next ([] ++ [0])) e → e.block ≠ some b := by
      intro d b hd hb
      obtain ⟨d0, hd0⟩ := vectorAt_data hbx.1
      rw [vectorData_unique hd (hvd8 d0 hd0)] at hb
      exact ⟨(hsx d0 b hd0 hb).1, (hsx d0 b hd0 hb).2, fun e he => hap d0 e b hd0 he hb⟩
    have hrbf := hfin rb (by cxx_omega) (by cxx_omega) (by cxx_omega) (by cxx_omega) (hnps rb (by cxx_omega))
    refine ⟨(if signOf cs = 1 then -1 else 1) * (digitsValue 10 ds : Int), ?_, xs, if xs = [] then 0 else signOf cs,
      bigIntAt_congr hb8 hrbf (fun d hd b hb => by
        have := hsto8 d b hd hb; exact hfin b (by cxx_omega) (by cxx_omega) (by cxx_omega) (by cxx_omega) this.2.2),
      hw8, ?_, Mem.wf_deallocate hwf9' (b := m.next) (by simp at hn9 ⊢; cxx_omega), by simp at hn9 ⊢; cxx_omega,
      fun b hb hbr => ?_, fun d b hd hb => ?_, fun q hq => ?_⟩
    · rw [parseSpec_eq _ _ hne, show validDigits 10 cs = true from hval, hds]; rfl
    · rw [ht8, value_eq_of_toInt htx]; split <;> simp
    · rw [hfin b (by cxx_omega) (by cxx_omega) (by cxx_omega) (by cxx_omega) (hnps b (by cxx_omega)), hf8 b hbr, hfrM b (by cxx_omega) hbr,
        hA1 b hb]
    · have := hsto8 d b ((viewData_of_val hrbf).mp hd) hb
      cxx_omega
    · rw [Mem.read_of_val_eq hrbf, hp8 q hq, hpM q hq]
  have hk0' : 0 < k := by simp [BitVec.ult, hkv] at hk0; cxx_omega
  have hkn' : S * n = ds.length - k := hkn.resolve_left (by cxx_omega)
  refine ⟨_, hWE, _, Storable.ofVal_toVal _, ?_⟩
  have hWEa : (M.allocate (Storable.toVal wsz)).read (.loc (M3.next + 1) []) =
      some (.bv 64 (BitVec.ofNat 64 k)) := by rw [alloc_read_old _ _ _ (by cxx_omega), hWE]; rfl
  rw [wp_min_lessU hWEa (by simp [Mem.read_loc, Mem.val_allocate]; rfl)]
  have hmin : ∃ v, (M.allocate (Storable.toVal wsz)).read
      (if wsz.toNat < (BitVec.ofNat 64 k).toNat then .loc M.next [] else .loc (M3.next + 1) []) =
        some v ∧ Storable.ofVal v = some (BitVec.ofNat 64 (min k S)) := by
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
    rw [BitVec.toNat_sub, hkv, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by cxx_omega : min k S < 2 ^ 64), Nat.mod_eq_of_lt (by cxx_omega : k - min k S < 2 ^ 64)]
    cxx_omega
  have hwl : BitVec.ofNat 64 k - BitVec.ofNat 64 (k - min k S) = BitVec.ofNat 64 (min k S) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, hkv, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by cxx_omega : min k S < 2 ^ 64), Nat.mod_eq_of_lt (by cxx_omega : k - min k S < 2 ^ 64)]
    cxx_omega
  rw [hws, hwl]
  -- The memory before `number_chunk` is made, and the view of the digits there.
  have hMc : ∀ b, b < M.next → (((M.allocate (Storable.toVal wsz)).deallocate M.next).allocate
      CppClass.std.string_view_i8.indeterminate).val b = M.val b := fun b hb => by
    rw [alloc_val ((M.allocate (Storable.toVal wsz)).deallocate M.next) _ b (by simp; cxx_omega),
      Mem.val_deallocate_ne (by cxx_omega), alloc_val _ _ b hb]
  obtain ⟨hvc, hdvc⟩ := hview _ (fun b hb hbr => by rw [hMc b (by cxx_omega), hfrM b hb hbr])
  have hwfc := Mem.wf_allocate (Mem.wf_deallocate (Mem.wf_allocate hwfM (Storable.toVal wsz)) (b := M.next)
    (by simp)) CppClass.std.string_view_i8.indeterminate
  -- `number_chunk = number_str.substr(window_start, window_len)`, in block `M.next + 1`.
  cxx_step
  case hold => simp [Mem.read_loc, Mem.val_allocate]; rfl
  case hpos => rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by cxx_omega)]; cxx_omega
  case hob => intro pb pp ob op h1 h2; left; simp at h1 h2; cxx_omega
  case hsep =>
    intro e he hb
    rw [viewData_unique he hdvc] at hb; simp [Ptr.block] at hb; cxx_omega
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
    have := hdd _ hdvc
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
  -- `std::stoull` reads the whole window: its digits, all valid, and their value, below `10 ^ S`.
  have hchl : ch.length = min k S := by rw [← hch]; simp; cxx_omega
  have hchne : ch ≠ [] := fun e => by rw [e] at hchl; simp at hchl; cxx_omega
  have hchd : ∀ c ∈ ch, digitOk 10 c = true := fun c hc =>
    hok c (by rw [← hch] at hc; exact List.mem_of_mem_drop (List.mem_of_mem_take hc))
  obtain ⟨hri, hrlt⟩ := readInteger_window (B := 10) (by decide) ch hchne hchd
  have hfitS : digitsValue 10 ch < 10 ^ S := Nat.lt_of_lt_of_le hrlt
    (by rw [hchl]; exact Nat.pow_le_pow_right (by cxx_omega) (by cxx_omega))
  have hfit64 : digitsValue 10 ch < 2 ^ 64 := Nat.lt_trans hfitS hS64
  have hri8 : string.readInteger ch (10#32).toNat = (ch.length, (digitsValue 10 ch : Int)) := hri
  rw [wp_string_to_unsigned hsf (.loc M3.next []) 10#32 (by unfold ValidBase; decide) (by rw [hri8]; simp; cxx_omega)
    (by rw [hri8]; simpa using hfit64)]
  rw [ite_eq_right (by simp), hri8]
  have hPf : Mf.read (.loc M3.next []) = some (Storable.toVal x) := by
    rw [Mem.read_of_val_eq (hMf _ (by cxx_omega)), hP]
  obtain ⟨Mg, hwg⟩ := Mem.write_exists Mf M3.next [] (Storable.toVal (BitVec.ofNat 64 ch.length)) _ hPf
  refine ⟨Mg, hwg, ?_⟩
  -- `~string()` of the copy.
  obtain ⟨sc, hdsc, hscl, hsch⟩ := string_store hsf hwff hfreshf
  have hkg := string_keep' (M' := Mg) hsf hdsc (Mem.val_write_other _ _ _ _ _ _ hwg (by cxx_omega))
    (Mem.val_write_other _ _ _ _ _ _ hwg (by cxx_omega))
  have hwfg := Mem.wf_write hwff hwg
  refine string_dtor_then hkg.1 hwfg hkg.2 _ _ (fun Mh hwfh hnh hfrh => ?_)
  have hnf' : Mf.next = Mg.next := (Mem.write_next _ _ _ _ hwg).symm
  -- `processed` is the window's length.
  have hPh : (Mh.deallocate Md.next).read (.loc M3.next []) =
      some (Storable.toVal (BitVec.ofNat 64 ch.length)) := by
    rw [Mem.read_deallocate_other (by cxx_omega), Mem.read_of_val_eq (hfrh _ (by cxx_omega)),
      Mem.read_write_same _ _ _ _ _ hwg]
  refine ⟨_, hPh, _, Storable.ofVal_toVal _, fun hne => absurd hne (by rw [hchl]; simp), fun _ => ?_⟩
  -- The memory after the window is read: `Mw`.
  have hwfw : (Mh.deallocate Md.next).wf := Mem.wf_deallocate hwfh (b := Md.next) (by cxx_omega)
  have hMw : ∀ b, b < M.next → b ≠ M3.next → (Mh.deallocate Md.next).val b = M.val b := fun b hb hbp => by
    rw [Mem.val_deallocate_ne (by cxx_omega), hfrh b (by cxx_omega), Mem.val_write_other _ _ _ _ _ _ hwg (Ne.symm hbp),
      hMf b hb]
  have hN1 : ((Mh.deallocate Md.next).val (M.next + 1)).isSome = true := by
    rw [Mem.val_deallocate_ne (by cxx_omega), hfrh _ (by cxx_omega), Mem.val_write_other _ _ _ _ _ _ hwg (by cxx_omega)]
    obtain ⟨_, _, _, hr, _⟩ := hvf; exact Mem.val_isSome_of_read hr
  have hnMw : (Mh.deallocate Md.next).next = Mh.next := by simp
  have hY : M.next + 3 ≤ Mh.next := by cxx_omega
  generalize Mh.deallocate Md.next = Mw at hwfw hMw hN1 hnMw hPh ⊢
  rw [← hnMw]
  have hbxw := bigint_keep hbx (hMw rb (by cxx_omega) (by cxx_omega))
    (fun d b hd hb => by have := hsx d b hd hb; exact hMw b this.2 (by cxx_omega))
  have hbpw := bigint_keep hbp (hMw _ (by cxx_omega) (by cxx_omega))
    (fun d b hd hb => by have := hsp d b hd hb; exact hMw b this.2.2.2 this.2.1)
  -- `BigInt{chunk_value}` in block `Mw.next + 1` (`__t16`, for the product, is block `Mw.next`).
  obtain ⟨t0, t1, ht⟩ := alloc_bigint_read Mw
  obtain ⟨u0, u1, hu⟩ := alloc_bigint_read (Mw.allocate CppClass.yabil.bigint.BigInt.indeterminate)
  have hwfu := Mem.wf_allocate (Mem.wf_allocate hwfw CppClass.yabil.bigint.BigInt.indeterminate)
    CppClass.yabil.bigint.BigInt.indeterminate
  have hcv : (BitVec.ofInt 64 ((digitsValue 10 ch : Nat) : Int)).toNat = digitsValue 10 ch := by
    rw [BitVec.ofInt_natCast, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfit64]
  refine wp_consequence (fun _ M4 h4 => ?_) (fun _ _ h => h.elim)
    (ctor_uint64_correct _ [] _ 0#8 (.inl rfl) _ hwfu u0 u1 (by simpa only [Mem.allocate_next] using hu))
  obtain ⟨ys, sy, hby, hwy, hty, hwf4, hn4, hfr4, hst4, -⟩ := h4
  simp only [Mem.allocate_next] at hn4 hfr4 hst4
  rw [hcv] at hty
  simp only [signed] at hty
  have hf4 : ∀ b, b < Mw.next → M4.val b = Mw.val b := fun b hb => by
    rw [hfr4 b (by cxx_omega) (by cxx_omega), alloc_val _ _ b (by simp; cxx_omega), alloc_val _ _ b hb]
  have hT4 : M4.read (.loc Mw.next []) = some (.struct [t0, t1]) := by
    rw [Mem.read_of_val_eq (hfr4 _ (by cxx_omega) (by cxx_omega)), alloc_read_old _ _ _ (by simp)]; exact ht
  have hly : ys.length ≤ 16 := length_le_of_value_lt_pow16 hwy.1
    (by rw [value_eq_of_toInt (v := digitsValue 10 ch) (by rw [hty]; simp)]; exact Nat.lt_of_lt_of_le hfit64 (by decide))
  have hbp4 := bigint_keep hbpw.1 (hf4 _ (by cxx_omega)) (fun d b hd hb => hf4 b (by
    have := hsp d b ((hbpw.2 d).mp hd) hb; cxx_omega))
  have hlp : ps.length ≤ S * n + 1 := length_le_of_value_lt_pow16 hwp.1
    (by rw [value_eq_of_toInt htp, ← Nat.pow_mul]; exact pow10_lt _)
  -- `BigInt{chunk_value} * decimal_place`, into `__t16`.
  refine wp_consequence (fun _ M5 h5 => ?_) (fun _ _ h => h.elim)
    (operator_mul_correct (Mw.next + 1) [] M2.next [] Mw.next [] ys ps sy sp M4 hwf4 hby hbp4.1 hwy.2.2 hwp.2.2
      (by cxx_omega) (by cxx_omega) t0 t1 hT4 (by cxx_omega) (by cxx_omega) (fun d hd e => by have := hst4 d hd _ e; cxx_omega)
      (fun d hd e => by have := hsp d _ ((hbpw.2 d).mp ((hbp4.2 d).mp hd)) e; cxx_omega))
  obtain ⟨zs, sz, hbz, hwz, htz, hby5, hbp5, hwf5, hn5, hfr5, hst5, -⟩ := h5
  have hf45 : ∀ b, b < Mw.next → M5.val b = Mw.val b := fun b hb => by
    rw [hfr5 b (by cxx_omega) (by cxx_omega), hf4 b hb]
  -- The objects of the loop, in `M5`: `result`, `decimal_place` (whose storage is that of `M`).
  have hbx5 := bigint_keep hbxw.1 (hf45 rb (by cxx_omega)) (fun d b hd hb => hf45 b (by
    have := hsx d b ((hbxw.2 d).mp hd) hb; cxx_omega))
  have hdp5 : ∀ d, vectorData M5 (.loc M2.next ([] ++ [0])) d ↔ vectorData M (.loc M2.next ([] ++ [0])) d :=
    fun d => (viewData_of_val (hf45 _ (by cxx_omega))).trans ((viewData_of_val (hMw _ (by cxx_omega) (by cxx_omega))))
  have hrb5 : ∀ d, vectorData M5 (.loc rb (rp ++ [0])) d ↔ vectorData M (.loc rb (rp ++ [0])) d :=
    fun d => (hbx5.2 d).trans (hbxw.2 d)
  have hzst : ∀ d b, vectorData M5 (.loc Mw.next ([] ++ [0])) d → d.block = some b → M4.next ≤ b ∧ b < M5.next :=
    fun d b hd hb => ⟨hst5 d hd b hb, vectorData_blk_lt hbz.1 hd hwf5 b hb⟩
  have hlx : xs.length ≤ (ds.drop k).length :=
    length_le_digits (by decide) hwx (fun c hc => hok c (List.mem_of_mem_drop hc)) htx
  have hVz : value zs = digitsValue 10 ch * (10 ^ S) ^ n :=
    value_eq_of_toInt (by rw [htz, hty, htp]; push_cast; rfl)
  have hlz : zs.length ≤ S * n + S + 1 := length_le_of_value_lt_pow16 hwz.1 (by
    have h1 : digitsValue 10 ch * (10 ^ S) ^ n < 10 ^ S * (10 ^ S) ^ n :=
      Nat.mul_lt_mul_of_pos_right hfitS (Nat.pow_pos (by cxx_omega))
    have h2 : 10 ^ S * (10 ^ S) ^ n = 10 ^ (S * n + S) := by rw [← Nat.pow_mul, ← Nat.pow_add, Nat.add_comm]
    have h3 := pow10_lt (S * n + S)
    rw [hVz]; cxx_omega)
  -- `result += BigInt{chunk_value} * decimal_place`.
  refine wp_consequence (fun _ M6 h6 => ?_) (fun _ _ h => h.elim)
    (add_assign_correct rb rp Mw.next [] xs zs sx sz M5 hwf5 hbx5.1 hbz hwx hwz (by simp at hlx; cxx_omega)
      (by cxx_omega) (by cxx_omega)
      (fun d hd e => by have := hsx d rb ((hrb5 d).mp hd) e; cxx_omega)
      (fun d hd e => by have := hsx d _ ((hrb5 d).mp hd) e; cxx_omega)
      (fun d hd e => by have := hzst d rb hd e; cxx_omega)
      (fun dx dy hdx hdy b hb hb' => by have := hsx dx b ((hrb5 dx).mp hdx) hb; have := hzst dy b hdy hb'; cxx_omega))
  obtain ⟨-, xs', sx', hbx', hwx', htx', hwf6, hn6, hfr6, hst6, hp6⟩ := h6
  have hf6 : ∀ b, b < M5.next → b ≠ rb → (∀ d, vectorData M (.loc rb (rp ++ [0])) d → d.block ≠ some b) →
      M6.val b = M5.val b := fun b hb hbr hbl => hfr6 b hb hbr (fun d hd => hbl d ((hrb5 d).mp hd))
  have hnr : ∀ b, (b < M3.next + 2 ∨ M.next ≤ b) →
      ∀ d, vectorData M (.loc rb (rp ++ [0])) d → d.block ≠ some b :=
    fun b hb d hd e => by have := hsx d b hd e; cxx_omega
  have hnrp : ∀ e b, vectorData M (.loc M2.next ([] ++ [0])) e → e.block = some b →
      ∀ d, vectorData M (.loc rb (rp ++ [0])) d → d.block ≠ some b := fun e b he hb d hd hd' => hap d e b hd he hd' hb
  -- `~BigInt()` of `__t16` and its free, then of `__t17`.
  have hbz6 := bigint_keep hbz (hf6 _ (by cxx_omega) (by cxx_omega) (hnr _ (.inr (by cxx_omega))))
    (fun d b hd hb => by
      have := hzst d b hd hb; exact hf6 b this.2 (by cxx_omega) (hnr _ (.inr (by cxx_omega))))
  refine dtor_free_temp hwf6 hbz6.1 (fun d hd e => by have := hzst d _ ((hbz6.2 d).mp hd) e; cxx_omega) _ _
    (fun M7 hwf7 hn7 hfr7 => ?_)
  have hf7 : ∀ b, b ≠ Mw.next → (b < M4.next ∨ M5.next ≤ b) → M7.val b = M6.val b := fun b h1 h2 =>
    hfr7 b h1 (fun d hd e => by have := hzst d b ((hbz6.2 d).mp hd) e; cxx_omega)
  have hys4 : ∀ d b, vectorData M5 (.loc (Mw.next + 1) ([] ++ [0])) d → d.block = some b →
      Mw.next + 2 ≤ b ∧ b < M4.next := fun d b hd hb => by
    have hd4 : vectorData M4 (.loc (Mw.next + 1) ([] ++ [0])) d :=
      (viewData_of_val (hfr5 _ (by cxx_omega) (by cxx_omega))).mp hd
    exact ⟨hst4 d hd4 b hb, vectorData_blk_lt hby.1 hd4 hwf4 b hb⟩
  have hby7 := bigint_keep hby5
    (by rw [hf7 _ (by cxx_omega) (.inl (by cxx_omega)), hf6 _ (by cxx_omega) (by cxx_omega) (hnr _ (.inr (by cxx_omega)))])
    (fun d b hd hb => by
      have := hys4 d b hd hb
      rw [hf7 b (by cxx_omega) (.inl (by cxx_omega)), hf6 b (by cxx_omega) (by cxx_omega) (hnr _ (.inr (by cxx_omega)))])
  refine bigint_dtor hwf7 hby7.1 _ _ (fun M8' hwf8' hn8' hfr8' => ?_)
  refine ⟨by
    rw [hfr8' _ (fun d hd e => by have := hys4 d _ ((hby7.2 d).mp hd) e; cxx_omega)]
    exact Mem.val_isSome_of_read hby7.1.2, ?_⟩
  have hwf8 : (M8'.deallocate (Mw.next + 1)).wf := Mem.wf_deallocate hwf8' (b := Mw.next + 1) (by cxx_omega)
  have hn8 : (M8'.deallocate (Mw.next + 1)).next = M8'.next := by simp
  have hfr8 : ∀ b, b ≠ Mw.next + 1 →
      (∀ d, vectorData M7 (.loc (Mw.next + 1) ([] ++ [0])) d → d.block ≠ some b) →
      (M8'.deallocate (Mw.next + 1)).val b = M7.val b := fun b h1 h2 => by
    rw [Mem.val_deallocate_ne h1, hfr8' b h2]
  generalize M8'.deallocate (Mw.next + 1) = M8 at hwf8 hn8 hfr8 ⊢
  rw [← hn8]
  have hf8 : ∀ b, b ≠ Mw.next + 1 → (b < Mw.next + 2 ∨ M4.next ≤ b) → M8.val b = M7.val b := fun b h1 h2 =>
    hfr8 b h1 (fun d hd e => by have := hys4 d b ((hby7.2 d).mp hd) e; cxx_omega)
  -- `decimal_place` in `M8`.
  have hF58 : ∀ b, b < Mw.next → b ≠ rb →
      (∀ d, vectorData M (.loc rb (rp ++ [0])) d → d.block ≠ some b) → M8.val b = M5.val b :=
    fun b h1 h2 h6 => by
      rw [hf8 b (by cxx_omega) (by cxx_omega), hf7 b (by cxx_omega) (by cxx_omega), hf6 b (by cxx_omega) h2 h6]
  have hdp8 : M8.val M2.next = M5.val M2.next := hF58 _ (by cxx_omega) (by cxx_omega) (hnr _ (.inl (by cxx_omega)))
  have hbp8 := bigint_keep hbp5 hdp8 (fun d b hd hb => by
    have := hsp d b ((hdp5 d).mp hd) hb
    exact hF58 b (by cxx_omega) (by cxx_omega) (hnrp d b ((hdp5 d).mp hd) hb))
  -- `BigInt{conversion_base}` in block `M8.next`, then `decimal_place *= BigInt{conversion_base}`.
  obtain ⟨w0, w1, hw⟩ := alloc_bigint_read M8
  refine wp_consequence (fun _ M9 h9 => ?_) (fun _ _ h => h.elim)
    (ctor_uint64_correct M8.next [] cbv 0#8 (.inl rfl) _ (Mem.wf_allocate hwf8 _) w0 w1 hw)
  obtain ⟨ws, sw, hbw, hww, htw, hwf9, hn9, hfr9, hst9, -⟩ := h9
  simp only [Mem.allocate_next] at hn9 hfr9 hst9
  have htw' : toInt ws sw = ((10 ^ S : Nat) : Int) := by rw [htw, signed, hcbv]; simp
  have hf9 : ∀ b, b < M8.next → M9.val b = M8.val b := fun b hb => by
    rw [hfr9 b (by cxx_omega) (by cxx_omega), alloc_val _ _ b hb]
  have hbp9 := bigint_keep hbp8.1 (hf9 _ (by cxx_omega)) (fun d b hd hb => hf9 b (by
    have := hsp d b ((hdp5 d).mp ((hbp8.2 d).mp hd)) hb; cxx_omega))
  have hlw : ws.length ≤ 16 := length_le_of_value_lt_pow16 hww.1
    (by rw [value_eq_of_toInt (v := 10 ^ S) htw']; exact Nat.lt_of_lt_of_le hS64 (by decide))
  refine wp_consequence (fun _ M10 h10 => ?_) (fun _ _ h => h.elim)
    (mulAssign_correct M2.next [] M8.next [] ps ws sp sw M9 hwf9 hbp9.1 hbw hwp.2.2 hww.2.2 (by cxx_omega) (by cxx_omega))
  obtain ⟨-, ps', sp', hbp', hwp', htp', hwf10, hn10, hfr10, hst10, -⟩ := h10
  have hps9 : ∀ d, vectorData M9 (.loc M2.next ([] ++ [0])) d ↔ vectorData M (.loc M2.next ([] ++ [0])) d :=
    fun d => (hbp9.2 d).trans ((hbp8.2 d).trans (hdp5 d))
  have hf10 : ∀ b, b < M9.next → b ≠ M2.next →
      (∀ e, vectorData M (.loc M2.next ([] ++ [0])) e → e.block ≠ some b) →
      M10.val b = M9.val b := fun b h1 h2 h3 => hfr10 b h1 h2 (fun e he => h3 e ((hps9 e).mp he))
  -- `~BigInt()` of `BigInt{conversion_base}` and its free.
  have hws9 : ∀ d b, vectorData M9 (.loc M8.next ([] ++ [0])) d → d.block = some b →
      M8.next + 1 ≤ b ∧ b < M9.next :=
    fun d b hd hb => ⟨hst9 d hd b hb, vectorData_blk_lt hbw.1 hd hwf9 b hb⟩
  have hnps : ∀ b, (b ≤ M2.next ∨ M.next ≤ b) →
      ∀ e, vectorData M (.loc M2.next ([] ++ [0])) e → e.block ≠ some b :=
    fun b hb e he e' => by have := hsp e b he e'; cxx_omega
  have hbw10 := bigint_keep hbw (hf10 _ (by cxx_omega) (by cxx_omega) (hnps _ (.inr (by cxx_omega))))
    (fun d b hd hb => by have := hws9 d b hd hb; exact hf10 b (by cxx_omega) (by cxx_omega) (hnps _ (.inr (by cxx_omega))))
  refine bigint_dtor hwf10 hbw10.1 _ _ (fun M11' hwf11' hn11' hfr11' => ?_)
  refine ⟨by
    rw [hfr11' _ (fun d hd e => by have := hws9 d _ ((hbw10.2 d).mp hd) e; cxx_omega)]
    exact Mem.val_isSome_of_read hbw10.1.2, ?_⟩
  have hwf11 : (M11'.deallocate M8.next).wf := Mem.wf_deallocate hwf11' (b := M8.next) (by cxx_omega)
  have hn11 : (M11'.deallocate M8.next).next = M11'.next := by simp
  have hfr11 : ∀ b, b ≠ M8.next → (b < M8.next + 1 ∨ M9.next ≤ b) →
      (M11'.deallocate M8.next).val b = M10.val b :=
    fun b h1 h2 => by
      rw [Mem.val_deallocate_ne h1, hfr11' b (fun d hd e => by have := hws9 d b ((hbw10.2 d).mp hd) e; cxx_omega)]
  generalize M11'.deallocate M8.next = M11 at hwf11 hn11 hfr11 ⊢
  -- `window_end = window_start`, and the free of `number_chunk`.
  have hF611 : ∀ b, (b < Mw.next ∨ (M5.next ≤ b ∧ b < M6.next)) → b ≠ M2.next →
      (∀ e, vectorData M (.loc M2.next ([] ++ [0])) e → e.block ≠ some b) → M11.val b = M6.val b :=
    fun b h1 h2 h3 => by
      rw [hfr11 b (by cxx_omega) (.inl (by cxx_omega)), hf10 b (by cxx_omega) h2 h3, hf9 b (by cxx_omega),
        hf8 b (by cxx_omega) (by cxx_omega), hf7 b (by cxx_omega) (by cxx_omega)]
  have hM6 : ∀ b, b < Mw.next → b ≠ rb → (b < M3.next + 2 ∨ M.next ≤ b) → M6.val b = Mw.val b :=
    fun b h1 h2 h3 => by rw [hf6 b (by cxx_omega) h2 (hnr b h3), hf45 b h1]
  have hrWE : M11.read (.loc (M3.next + 1) []) = some (Storable.toVal (BitVec.ofNat 64 k)) := by
    rw [Mem.read_of_val_eq (hF611 _ (.inl (by cxx_omega)) (by cxx_omega) (fun e he hb => (hsp e _ he hb).2.2.1 rfl)),
      Mem.read_of_val_eq (hM6 _ (by cxx_omega) (by cxx_omega) (.inl (by cxx_omega))),
      Mem.read_of_val_eq (hMw _ (by cxx_omega) (by cxx_omega)), hWE]
  obtain ⟨Ml, hwl⟩ := Mem.write_exists M11 (M3.next + 1) [] (Storable.toVal (BitVec.ofNat 64 (k - min k S))) _ hrWE
  have hnl : Ml.next = M11.next := by rw [Mem.write_next _ _ _ _ hwl]
  have hfl : ∀ b, b ≠ M3.next + 1 → b ≠ M.next + 1 → (Ml.deallocate (M.next + 1)).val b = M11.val b :=
    fun b h1 h2 => by rw [Mem.val_deallocate_ne h2, Mem.val_write_other _ _ _ _ _ _ hwl (Ne.symm h1)]
  refine ⟨Ml, hwl, by
    rw [Mem.val_write_other _ _ _ _ _ _ hwl (by cxx_omega), hF611 _ (.inl (by cxx_omega)) (by cxx_omega) (hnps _ (.inr (by cxx_omega))),
      hM6 _ (by cxx_omega) (by cxx_omega) (.inr (by cxx_omega))]
    exact hN1, ?_, ?_⟩
  · -- The invariant, for `window_start` and one more window.
    have hsto6 : ∀ d b, vectorData M6 (.loc rb (rp ++ [0])) d → d.block = some b →
        (M3.next + 2 ≤ b ∧ b < M.next ∧ ∀ e, vectorData M (.loc M2.next ([] ++ [0])) e → e.block ≠ some b) ∨
          (M5.next ≤ b ∧ b < M6.next) := by
      intro d b hd hb
      have hlt := vectorData_blk_lt hbx'.1 hd hwf6 b hb
      by_cases hb5 : b < M5.next
      · left
        have hd0 := (hrb5 d).mp (hst6 d b hd hb hb5)
        exact ⟨(hsx d b hd0 hb).1, (hsx d b hd0 hb).2, fun e he => hap d e b hd0 he hb⟩
      · right; cxx_omega
    have hbxf := bigint_keep hbx'
      (by rw [hfl rb (by cxx_omega) (by cxx_omega), hF611 rb (.inl (by cxx_omega)) (by cxx_omega) (hnps rb (.inl (by cxx_omega)))])
      (fun d b hd hb => by
        rcases hsto6 d b hd hb with h | h
        · rw [hfl b (by cxx_omega) (by cxx_omega), hF611 b (.inl (by cxx_omega)) (by cxx_omega) h.2.2]
        · rw [hfl b (by cxx_omega) (by cxx_omega), hF611 b (.inr h) (by cxx_omega) (hnps b (.inr (by cxx_omega)))])
    have hpsf : ∀ b, b ≠ M8.next → (b < M8.next + 1 ∨ M9.next ≤ b) → b ≠ M3.next + 1 → b ≠ M.next + 1 →
        (Ml.deallocate (M.next + 1)).val b = M10.val b := fun b h1 h2 h3 h4 => by
      rw [hfl b h3 h4, hfr11 b h1 h2]
    have hbpf := bigint_keep hbp' (hpsf _ (by cxx_omega) (.inl (by cxx_omega)) (by cxx_omega) (by cxx_omega)) (fun d b hd hb => by
      have := hst10 d hd b hb; exact hpsf b (by cxx_omega) (.inr this) (by cxx_omega) (by cxx_omega))
    have hsplit : ds.drop (k - min k S) = ch ++ ds.drop k := by
      rw [← hch]
      have : ds.drop k = (ds.drop (k - min k S)).drop (min k S) := by rw [List.drop_drop]; congr 1; cxx_omega
      rw [this, List.take_append_drop]
    have hpow : 10 ^ (ds.drop k).length = (10 ^ S) ^ n := by
      rw [List.length_drop, ← hkn', Nat.pow_mul]
    refine ⟨k - min k S, n + 1, xs', ps', sx', sp', by cxx_omega, ?_, hbxf.1, hwx', ?_, fun d b hd hb => ?_, hbpf.1, hwp',
      ?_, fun d b hd hb => ?_, fun d e b hd he hb => ?_, ?_, ⟨BitVec.ofNat 64 ch.length, ?_⟩, fun b hb hbr => ?_,
      Mem.wf_deallocate (Mem.wf_write hwf11 hwl) (by cxx_omega), by first | cxx_omega | (simp; cxx_omega),
      fun q hq => ?_⟩
    · by_cases hlt : S < k
      · right; rw [Nat.mul_succ]; cxx_omega
      · left; cxx_omega
    · rw [htx', htx, htz, hty, htp, hsplit, digitsValue_append, hpow]
      push_cast
      cxx_omega
    · rcases hsto6 d b ((hbxf.2 d).mp hd) hb with h | h
      · first | cxx_omega | (simp; cxx_omega)
      · first | cxx_omega | (simp; cxx_omega)
    · rw [htp', htp, htw', Nat.pow_succ]; push_cast; rfl
    · have hd10 := (hbpf.2 d).mp hd
      have h1 := hst10 d hd10 b hb
      have h2 := vectorData_blk_lt hbp'.1 hd10 hwf10 b hb
      first | cxx_omega | (simp; cxx_omega)
    · have he10 := (hbpf.2 e).mp he
      intro he'
      have h1 := hst10 e he10 b he'
      rcases hsto6 d b ((hbxf.2 d).mp hd) hb with h | h <;> cxx_omega
    · rw [Mem.read_deallocate_other (by cxx_omega), Mem.read_write_same _ _ _ _ _ hwl]
    · rw [Mem.read_deallocate_other (by cxx_omega), Mem.read_write_other _ _ _ _ _ _ _ hwl (.inl (by cxx_omega)),
        Mem.read_of_val_eq (hF611 _ (.inl (by cxx_omega)) (by cxx_omega) (fun e he hb => (hsp e _ he hb).2.1 rfl)),
        Mem.read_of_val_eq (hM6 _ (by cxx_omega) (by cxx_omega) (.inl (by cxx_omega))), hPh]
    · rw [hfl b (by cxx_omega) (by cxx_omega), hF611 b (.inl (by cxx_omega)) (by cxx_omega) (hnps b (.inl (by cxx_omega))),
        hM6 b (by cxx_omega) hbr (.inl (by cxx_omega)), hMw b (by cxx_omega) (by cxx_omega), hfrM b hb hbr]
    · rw [Mem.read_of_val_eq (hfl rb (by cxx_omega) (by cxx_omega)),
        Mem.read_of_val_eq (hF611 rb (.inl (by cxx_omega)) (by cxx_omega) (hnps rb (.inl (by cxx_omega)))), hp6 q hq,
        Mem.read_of_val_eq (hf45 rb (by cxx_omega)), Mem.read_of_val_eq (hMw rb (by cxx_omega) (by cxx_omega)), hpM q hq]
  · -- The measure: `window_end` decreases.
    rw [Mem.read_deallocate_other (by cxx_omega), Mem.read_write_same _ _ _ _ _ hwl, hWE]
    show (BitVec.ofNat 64 (k - min k S)).toNat < (BitVec.ofNat 64 k).toNat
    rw [hkv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by cxx_omega)]
    cxx_omega

/-- `from_string_10` is `fromString10` for the limb type's `conversion_decimal_places_count` and `conversion_base`. -/
theorem from_string_10_eq (str ret : Ptr) : Cpp.yabil.bigint.impl.anonymous.from_string_10 str ret =
    fromString10 (BitVec.setWidth 64 CppConst.yabil.bigint.impl.anonymous.conversion_decimal_places_count)
      CppConst.yabil.bigint.impl.anonymous.conversion_base str ret := rfl

/-- **`from_string_10(str)`**: as `from_string_8_correct`, for decimal digits. -/
theorem from_string_10_correct (str : Ptr) (cs : List (BitVec 8)) (hne : cs ≠ []) (hlen : cs.length < 2 ^ 50)
    (rb : Nat) (rp : List Nat) (m : Mem) (hwf : m.wf) (h : viewAt 64 m str cs) (hl : ConvLits m) (v0 v1 : Val)
    (hret : m.read (.loc rb rp) = some (.struct [v0, v1]))
    (hsep : ∀ d, viewData m str d → d.block ≠ some rb) :
    wp (Cpp.yabil.bigint.impl.anonymous.from_string_10 str (.loc rb rp)) (fun _ m' => Parsed 10 cs m rb rp m')
      (ParseFails 10 cs m) m := by
  rw [from_string_10_eq]
  exact fromString10_correct _ _ CppConst.yabil.bigint.impl.anonymous.conversion_decimal_places_count.toNat
    (by decide) (by decide) (by decide) (by decide) str cs hne hlen rb rp m hwf h hl v0 v1 hret hsep

/-! ## `from_string` and `BigInt(str, base)` -/

/-- The throw of one of the parsers is one of `from_string_any`'s, for a result block `rb` below `m.next` that is
there. -/
theorem parseFailsAny_of {base : Nat} {cs : List (BitVec 8)} {m : Mem} {rb : Nat} {e : Exn} {m' : Mem}
    (hrb : rb < m.next) (hv : (m.val rb).isSome = true) (h : ParseFails base cs m e m') :
    ParseFailsAny base cs m rb e m' :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun b hb _ => h.2.2.2.2 b hb, by rw [h.2.2.2.2 rb hrb]; exact hv⟩

/-- **`impl::from_string(str, base)`** for `2 ≤ base ≤ 16`, of a view of `cs` (fewer than `2^50` characters), into
the live `BigInt` object at `(rb, rp)` (outside the block of `str` and its characters), the literals of
`check_conversion` as at the start: the empty string gives zero; otherwise `from_string_2`, `_8`, `_10`, `_16` or
`from_string_any` parses `cs`. Either way the result is canonical with `toInt = parseSpec base cs`, in storage of its
own (`Parsed`), or `std::invalid_argument` is thrown with `parseSpec base cs = none` (`ParseFailsAny`). -/
theorem from_string_correct (str : Ptr) (cs : List (BitVec 8)) (hlen : cs.length < 2 ^ 50) (base : BitVec 32)
    (hb : 2 ≤ base.toNat ∧ base.toNat ≤ 16) (rb : Nat) (rp : List Nat) (m : Mem) (hwf : m.wf)
    (h : viewAt 64 m str cs) (hl : ConvLits m) (v0 v1 : Val) (hret : m.read (.loc rb rp) = some (.struct [v0, v1]))
    (hstr : ∀ sb sp, str = .loc sb sp → sb ≠ rb)
    (hsep : ∀ d, viewData m str d → d.block ≠ some rb) :
    wp (Cpp.yabil.bigint.impl.from_string str base (.loc rb rp)) (fun _ m' => Parsed base.toNat cs m rb rp m')
      (ParseFailsAny base.toNat cs m rb) m := by
  have hn := viewAt_length_lt h
  have hrb : rb < m.next := Mem.blk_lt_of_read hwf hret
  have hlive : (m.val rb).isSome = true := Mem.val_isSome_of_read hret
  cxx_vcgen [Cpp.yabil.bigint.impl.from_string, Cpp.yabil.bigint.impl.anonymous.check_base]
  refine ⟨fun h => absurd h (by simp [BitVec.ult]; cxx_omega), fun _ => ?_⟩
  rw [wp_string_view_size h]
  refine ⟨fun h0 => ?_, fun h0 => ?_⟩
  · -- The empty string: `BigInt{}`.
    have hcs : cs = [] := by
      have := congrArg BitVec.toNat (beq_iff_eq.mp h0)
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn] at this
      exact List.length_eq_zero_iff.mp (by simpa using this)
    subst hcs
    obtain ⟨m1, hw⟩ := Mem.write_exists m rb rp CppClass.yabil.bigint.BigInt.zero _ hret
    refine ⟨m1, hw, wp_consequence (fun _ m2 h2 => ?_) (fun _ _ h => h.elim)
      (ctor_default_correct rb rp m1 (Mem.wf_write hwf hw) _ _ (by rw [Mem.read_write_same _ _ _ _ _ hw]; rfl))⟩
    obtain ⟨hb2, hraw, hwf2, hn2, hf2, hp2⟩ := h2
    refine ⟨0, rfl, [], 0, hb2, ⟨by simp [Normalized], fun _ => rfl, .inl rfl⟩, by simp [toInt, value], hwf2,
      by rw [hn2, Mem.write_next _ _ _ _ hw]; exact Nat.le_refl _, fun b _ hbr => by
        rw [hf2 b hbr, Mem.val_write_other _ _ _ _ _ _ hw (Ne.symm hbr)], fun d b hd hb => ?_,
      fun q hq => by rw [hp2 q hq, Mem.read_write_other _ _ _ _ _ _ _ hw (Or.inr hq)]⟩
    unfold vectorData at hd; rw [Mem.read_field _ _ _ 0 hraw] at hd; simp at hd; subst hd; simp [Ptr.block] at hb
  have hne : cs ≠ [] := fun e => h0 (by subst e; rfl)
  refine ⟨fun h2 => ?_, fun h2 => ⟨fun h8 => ?_, fun h8 => ⟨fun h10 => ?_, fun h10 => ⟨fun h16 => ?_,
    fun _ => ?_⟩⟩⟩⟩
  · obtain rfl : base = 2#32 := beq_iff_eq.mp h2
    exact wp_consequence (fun _ _ h => h) (fun _ _ h => parseFailsAny_of hrb hlive h)
      (from_string_2_correct str cs hne (by cxx_omega) rb rp m hwf h hl v0 v1 hret hsep)
  · obtain rfl : base = 8#32 := beq_iff_eq.mp h8
    exact wp_consequence (fun _ _ h => h) (fun _ _ h => parseFailsAny_of hrb hlive h)
      (from_string_8_correct str cs hne hlen rb rp m hwf h hl v0 v1 hret hsep)
  · obtain rfl : base = 10#32 := beq_iff_eq.mp h10
    exact wp_consequence (fun _ _ h => h) (fun _ _ h => parseFailsAny_of hrb hlive h)
      (from_string_10_correct str cs hne hlen rb rp m hwf h hl v0 v1 hret hsep)
  · obtain rfl : base = 16#32 := beq_iff_eq.mp h16
    exact wp_consequence (fun _ _ h => h) (fun _ _ h => parseFailsAny_of hrb hlive h)
      (from_string_16_correct str cs hne (by cxx_omega) rb rp m hwf h hl v0 v1 hret hsep)
  · exact from_string_any_correct str cs hne hlen base hb rb rp m hwf h hl v0 v1 hret hstr hsep

/-- **`impl::from_string(str, base)`** for every base: `from_string_correct` for `2 ≤ base ≤ 16`, else the throw of
`check_base` (`from_string_throws_base`, the literals of its message as at the start). -/
theorem from_string_spec (str : Ptr) (cs : List (BitVec 8)) (hlen : cs.length < 2 ^ 50) (base : BitVec 32)
    (rb : Nat) (rp : List Nat) (m : Mem) (hwf : m.wf) (h : viewAt 64 m str cs) (hl : ConvLits m) (hbl : BaseLits m)
    (v0 v1 : Val) (hret : m.read (.loc rb rp) = some (.struct [v0, v1]))
    (hstr : ∀ sb sp, str = .loc sb sp → sb ≠ rb) (hsep : ∀ d, viewData m str d → d.block ≠ some rb) :
    wp (Cpp.yabil.bigint.impl.from_string str base (.loc rb rp)) (fun _ m' => Parsed base.toNat cs m rb rp m')
      (fun e m' => if 2 ≤ base.toNat ∧ base.toNat ≤ 16 then ParseFailsAny base.toNat cs m rb e m'
        else ThrowsBase m e m') m := by
  by_cases hb : 2 ≤ base.toNat ∧ base.toNat ≤ 16
  · exact wp_consequence (fun _ _ h => h) (fun _ _ h => by rw [ite_cond_eq_true _ _ (eq_true hb)]; exact h)
      (from_string_correct str cs hlen base hb rb rp m hwf h hl v0 v1 hret hstr hsep)
  · exact wp_consequence (fun _ _ h => h) (fun _ _ h => by rw [ite_cond_eq_false _ _ (eq_false hb)]; exact h)
      (from_string_throws_base str base (by cxx_omega) rb rp m hwf hbl _)

/-- **`BigInt(str, base)`** (`*this = impl::from_string(str, base)`) for `2 ≤ base ≤ 16`, of a view of `cs` (fewer
than `2^50` characters) outside the object `this`, the literals of `check_conversion` as at the start: `this` is
canonical with `toInt = parseSpec base cs`, in storage of its own (`Parsed`); or, for characters that are not a
number in `base`, `std::invalid_argument` is thrown and no block below `m.next` but `this` changed. -/
theorem ctor_string_correct (tb : Nat) (tp : List Nat) (str : Ptr) (cs : List (BitVec 8)) (hlen : cs.length < 2 ^ 50)
    (base : BitVec 32) (hb : 2 ≤ base.toNat ∧ base.toNat ≤ 16)
    (m : Mem) (hwf : m.wf) (h : viewAt 64 m str cs) (hl : ConvLits m) (v0 v1 : Val)
    (hthis : m.read (.loc tb tp) = some (.struct [v0, v1])) (hstr : ∀ sb sp, str = .loc sb sp → sb ≠ tb)
    (hsep : ∀ d, viewData m str d → d.block ≠ some tb) :
    wp (Cpp.yabil.bigint.BigInt.«ctor(const std::string_view &, unsigned int)» (.loc tb tp) str base)
      (fun _ m' => Parsed base.toNat cs m tb tp m')
      (fun e m' => parseSpec base.toNat cs = none ∧ e.type = "std::invalid_argument" ∧ m'.wf ∧ m.next ≤ m'.next ∧
        ∀ b, b < m.next → b ≠ tb → m'.val b = m.val b) m := by
  cxx_vcgen [Cpp.yabil.bigint.BigInt.«ctor(const std::string_view &, unsigned int)», vector.ctor]
  simp only [Ptr.field_loc]
  obtain ⟨m1, m2, hw1, hw2⟩ := ctor_writes 0#8 hthis
  obtain ⟨hwf2, hn2, htb, he, hs2, hf2⟩ := ctor_init hwf hthis hw1 hw2
  refine ⟨m1, hw1, m2, hw2, ?_⟩
  have hA : ∀ b, b < m2.next → (m2.allocate CppClass.yabil.bigint.BigInt.indeterminate).val b = m2.val b :=
    alloc_val _ _
  have hccr : Cpp.string_literal_82683723CC06759E.memoryBlock ≠ tb := ne_of_read_struct hl.1 hthis (fun p => get_bytes_ne_struct _ p _)
  have htnr : Cpp.string_literal_C0D00CC892FF84B.memoryBlock ≠ tb := ne_of_read_struct hl.2 hthis (fun p => get_bytes_ne_struct _ p _)
  have hcc : Cpp.string_literal_82683723CC06759E.memoryBlock < m.next := Mem.blk_lt_of_read hwf hl.1
  have htn : Cpp.string_literal_C0D00CC892FF84B.memoryBlock < m.next := Mem.blk_lt_of_read hwf hl.2
  have hl2 : ConvLits (m2.allocate CppClass.yabil.bigint.BigInt.indeterminate) :=
    convLits_of_val hl (by rw [hA _ (by cxx_omega), hf2 _ hccr]) (by rw [hA _ (by cxx_omega), hf2 _ htnr])
  obtain ⟨sb, sp, rfl⟩ : ∃ sb sp, str = .loc sb sp := by
    obtain ⟨_, _, _, hr, _⟩ := h; cases str with | null => simp [Mem.read] at hr | loc b p => exact ⟨b, p, rfl⟩
  have hsbn : sb < m.next := by obtain ⟨_, _, _, hr, _⟩ := h; exact Mem.blk_lt_of_read hwf hr
  obtain ⟨cb, ci, ces, hd, hcb, -⟩ := viewAt_data h
  have hcbn : cb < m.next := Mem.blk_lt_of_val hwf hcb
  have hcbt : cb ≠ tb := fun e => hsep _ hd (by simp [Ptr.block, e])
  have hv2 := viewAt_move (M' := m2.allocate CppClass.yabil.bigint.BigInt.indeterminate) (q := .loc sb sp) h
    (Mem.read_of_val_eq (by rw [hA _ (by cxx_omega), hf2 _ (hstr sb sp rfl)]))
    (fun d b hd' hb' => by
      rw [viewData_unique hd' hd] at hb'; simp only [Ptr.block, Option.some.injEq] at hb'; subst hb'
      rw [hA _ (by cxx_omega), hf2 _ hcbt])
  obtain ⟨t0, t1, ht⟩ := alloc_bigint_read m2
  refine wp_consequence (fun _ M3 h3 => ?_) (fun e M3 h3 => ?_)
    (from_string_correct (.loc sb sp) cs hlen base hb m2.next [] _ (Mem.wf_allocate hwf2 _) hv2.1 hl2 t0 t1 ht
      (fun sb' sp' e => by cases e; cxx_omega)
      (fun d hd' e => by
        rw [viewData_unique hd' (hv2.2 _ hd)] at e; simp [Ptr.block] at e; cxx_omega))
  · -- `*this = std::move(tmp)`, then `~BigInt()` of the emptied temporary and its free.
    obtain ⟨n, hpn, ys, sy, hby, hwy, hty, hwf3, hn3, hfr3, hst3, -⟩ := h3
    simp only [Mem.allocate_next] at hn3 hfr3 hst3
    have hf3 : ∀ b, b < m2.next → M3.val b = m2.val b := fun b hb => by rw [hfr3 b (by cxx_omega) (by cxx_omega), hA b hb]
    have hraw3 : M3.read (.loc tb (tp ++ [0])) = some (.struct [.ptr .null, .bv 64 0, .bv 64 0]) := by
      rw [Mem.read_of_val_eq (hf3 tb (by cxx_omega))]; exact he
    have hx3 : bigIntAt M3 tb tp [] 0 :=
      ⟨by simpa using vectorAt_empty_of_read hraw3, by rw [Mem.read_of_val_eq (hf3 tb (by cxx_omega))]; exact hs2⟩
    have hnull : ∀ d, vectorData M3 (.loc tb (tp ++ [0])) d → ∀ b, d.block ≠ some b := fun d hd b => by
      unfold vectorData at hd; rw [Mem.read_field _ _ _ 0 hraw3] at hd; simp at hd; subst hd; simp [Ptr.block]
    refine wp_consequence (fun _ M4 h4 => ?_) (fun _ _ h => h.elim)
      (move_assign_correct tb tp m2.next [] [] ys 0 sy M3 hwf3 hx3 hby (by cxx_omega)
        (fun d hd e => by have := hst3 d tb hd e; cxx_omega) (fun d₀ hd₀ b hb => absurd hb (hnull d₀ hd₀ b)))
    obtain ⟨-, hbt4, hr4, ⟨⟨-, hs4⟩, -⟩, hvd4, hfr4, hwf4, hn4, hp4, -⟩ := h4
    have hnull4 : ∀ d, vectorData M4 (.loc m2.next ([] ++ [0])) d → ∀ b, d.block ≠ some b := fun d hd b => by
      unfold vectorData at hd; rw [Mem.read_field _ _ _ 0 hr4] at hd; simp at hd; subst hd; simp [Ptr.block]
    refine bigint_dtor (zs := []) hwf4 ⟨by simpa using vectorAt_empty_of_read hr4, hs4⟩ _ _
      (fun M5 hwf5 hn5 hfr5 => ?_)
    have hf5 : ∀ b, M5.val b = M4.val b := fun b => hfr5 b (fun d hd => hnull4 d hd b)
    refine ⟨by rw [hf5]; exact Mem.val_isSome_of_read hs4, ?_⟩
    obtain ⟨d3, hd3⟩ := vectorAt_data hby.1
    have hsto : ∀ d b, vectorData M4 (.loc tb (tp ++ [0])) d →
        d.block = some b → m2.next + 1 ≤ b := fun d b hd hb => by
      rw [vectorData_unique hd (hvd4 d3 hd3)] at hb; exact hst3 d3 b hd3 hb
    have hF : ∀ b, b ≠ m2.next → (M5.deallocate m2.next).val b = M4.val b := fun b hb => by
      rw [Mem.val_deallocate_ne hb, hf5]
    refine ⟨n, hpn, ys, sy, bigIntAt_congr hbt4 (hF tb (by cxx_omega)) (fun d hd b hb => hF b (by
        have := hsto d b hd hb; cxx_omega)), hwy, hty, Mem.wf_deallocate hwf5 (b := m2.next) (by cxx_omega),
      by simp; cxx_omega, fun b hb hbt => ?_, fun d b hd hb => ?_, fun q hq => ?_⟩
    · rw [hF b (by cxx_omega), hfr4 b hbt (by cxx_omega) (fun d₀ hd₀ => hnull d₀ hd₀ b), hf3 b (by cxx_omega), hf2 b hbt]
    · have := hsto d b ((viewData_of_val (hF tb (by cxx_omega))).mp hd) hb; cxx_omega
    · rw [Mem.read_of_val_eq (hF tb (by cxx_omega)), hp4 q hq, Mem.read_of_val_eq (hf3 tb (by cxx_omega)),
        ctor_init_paths hw1 hw2 q hq]
  · -- The free of the temporary, then `~vector()` of `this`'s still empty vector.
    obtain ⟨hpn, hty, hwf3, hn3, hfr3, hlive3⟩ := h3
    simp only [Mem.allocate_next] at hn3 hfr3
    have hr : (M3.deallocate m2.next).read (.loc tb (tp ++ [0])) =
        some (.struct [.ptr .null, .bv 64 0, .bv 64 0]) := by
      rw [Mem.read_deallocate_other (by cxx_omega), Mem.read_of_val_eq (hfr3 tb (by cxx_omega) (by cxx_omega)),
        Mem.read_of_val_eq (hA tb (by cxx_omega))]; exact he
    refine ⟨hlive3, ?_⟩
    refine wp_vector_dtor (Mem.wf_deallocate hwf3 (b := m2.next) (by cxx_omega)) (vectorAt_empty_of_read hr) _ _
      (fun m4 hkm4 hn4 _ => ?_)
    have hfr4 := hkm4.val_of_next_eq (Mem.wf_deallocate hwf3 (b := m2.next) (by cxx_omega)) hn4
    have hwf4 := hkm4.wf
    have hm4 : ∀ b, m4.val b = (M3.deallocate m2.next).val b := fun b => hfr4 b (fun d hd e' => by
      unfold vectorData at hd; rw [Mem.read_field _ _ _ 0 hr] at hd
      simp at hd; subst hd; simp [Ptr.block] at e')
    exact ⟨hpn, hty, hwf4, by simp at hn4; cxx_omega, fun b hb hbt => by
      rw [hm4, Mem.val_deallocate_ne (by cxx_omega), hfr3 b (by cxx_omega) (by cxx_omega), hA b (by cxx_omega), hf2 b hbt]⟩

end FromStringBaseProofs
