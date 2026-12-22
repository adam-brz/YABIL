/-
Proofs about every integer instance of the templates of BigInt (libs/bigint/include/<lib>/bigint/impl/BigIntImpl.h):
`BigInt(UnsignedInteger, Sign)`, `BigInt(SignedInteger)`, `to<T>()` and `is<T>()` for the standard integer types
(`signed char` to `long long`, `unsigned char` to `unsigned long long`) and `bool` (instances.cpp instantiates them),
for 64- and 32-bit limbs. The 64-bit theorems cover both 64-bit types of a signedness (`long` and `long long`, one
of which is `int64_t`; BigIntBasics, `CtorI64`).

Each template body is stated once, generic in the width of `T`, and proved once; an instance is that lemma at
its width (the instance's definition is the generic body by unfolding). The 32- and 64-bit instances the library
uses are proved in CtorProofs (`ctor_unsigned_correct`, `ctor_uint64_correct`, `ctor_int_correct`,
`ctor_int64_correct`), ConversionProofs (`to_uint32_correct`, `to_int32_correct`, `to_uint64_correct`,
`to_int64_correct`) and DivideProofs (`is_int64_correct`).
-/
import Gen.Bigint
import CxxTactic
import DivideProofs

open Cxx CxxStd

namespace IntegerInstancesProofs

open BigIntBasics BigIntMembers ConversionProofs CtorProofs DivideProofs Limbs

/-! ### Integers narrower than `int` -/

/-- A `k`-bit integer widened to `int` and narrowed back, negated or not on the way (the integer promotion of `-x`
for `x` narrower than `int`); the negation does not overflow. -/
theorem narrow_int {k : Nat} (hk : k < 32) (r : BitVec k) :
    BitVec.signExtend k (BitVec.setWidth 32 r) = r ∧ BitVec.signExtend k (-BitVec.setWidth 32 r) = -r ∧
      BitVec.setWidth 32 r ≠ BitVec.intMin 32 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [BitVec.signExtend_eq_setWidth_of_le _ (by cxx_omega), BitVec.setWidth_setWidth_of_le _ (by cxx_omega),
      BitVec.setWidth_eq]
  · rw [BitVec.signExtend_eq_setWidth_of_le _ (by cxx_omega), BitVec.setWidth_neg_of_le (by cxx_omega),
      BitVec.setWidth_setWidth_of_le _ (by cxx_omega), BitVec.setWidth_eq]
  · intro h
    have h1 := congrArg BitVec.toNat h
    rw [BitVec.toNat_setWidth_of_le (by cxx_omega), BitVec.toNat_intMin] at h1
    have := r.isLt
    have : 2 ^ k ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) (by cxx_omega)
    simp at h1
    cxx_omega

/-- The sign test `x < 0` of a `k`-bit integer, done in `int`. -/
theorem slt_signExtend_zero {k : Nat} (hk : k ≤ 32) (x : BitVec k) :
    (BitVec.signExtend 32 x).slt 0#32 = x.slt 0#k := by
  simp only [BitVec.slt_eq_decide, BitVec.toInt_signExtend_of_le hk, BitVec.toInt_zero]

/-- The zero test of a `k`-bit integer, done in a wider type. -/
theorem setWidth_beq_zero {k v : Nat} (hk : k ≤ v) (x : BitVec k) :
    (BitVec.setWidth v x == 0#v) = decide (x.toNat = 0) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj, BitVec.toNat_setWidth_of_le hk]
  simp

/-! ### `BigInt(UnsignedInteger number, Sign sign)` -/

/-- The body of `BigInt(UnsignedInteger, Sign)` for an integer that fits in one limb (`a`, of value `n`; `z` is the
test `number == 0`): the canonical `BigInt` of `sign` applied to `n`. -/
theorem ctor_one_limb (tb : Nat) (tp : List Nat) (z : Bool) (a : BitVec W) (n : Nat)
    (hz : z = decide (n = 0)) (ha : a.toNat = n) (s : BitVec 8) (hs : s = 0 ∨ s = 1)
    (m : Mem) (hwf : m.wf) (v0 v1 : Val) (hthis : m.read (.loc tb tp) = some (.struct [v0, v1])) :
    wpOk (do
      CxxStd.vector.ctor 64 (Ptr.field (.loc tb tp) 0)
      try
        store (Ptr.field (.loc tb tp) 1) (s : (BitVec 8))
        if z then
          store (Ptr.field (.loc tb tp) 1) ((0#8) : (BitVec 8))
          return ()
        let _data_item_count : (BitVec 32) := 0#32
        let __t1 ← alloc (Storable.toVal (a : BitVec W))
        let __t2 : BitVec W ← load __t1
        CxxStd.vector.push_back 64 CxxTarget.stdImpl Val.indeterminate (Ptr.field (.loc tb tp) 0)
          (Storable.toVal (__t2 : BitVec W))
        free __t1
        Cpp.yabil.bigint.BigInt.normalize (.loc tb tp)
        pure ()
      catch __t3 =>
        CxxStd.vector.dtor 64 (Ptr.field (.loc tb tp) 0)
        throw __t3
      pure ()) (fun _ m' => CtorPost m tb tp (signed s n) m') m := by
  subst hz
  cxx_vcgen [vector.ctor]
  simp only [Ptr.field_loc]
  obtain ⟨m1, m2, hw1, hw2⟩ := ctor_writes s hthis
  obtain ⟨hwf2, hn2, htb, he, hs2, hf2⟩ := ctor_init hwf hthis hw1 hw2
  have hp2 := ctor_init_paths hw1 hw2
  refine ⟨m1, hw1, m2, hw2, fun hz' => ?_, fun hz' => ?_⟩
  · have hn0 : n = 0 := by simpa using hz'
    have h0 : signed s n = 0 := by simp [hn0, signed]
    rw [h0]
    exact ctor_zero hwf2 hn2 he hs2 hf2 hp2
  · exact ⟨_, by simp [Mem.read_loc, Mem.val_allocate], _, Storable.ofVal_toVal _,
      ctor_push_one hs hwf2 hn2 htb he hs2 hf2 hp2 _ _ ha⟩

/-- **`BigInt(uint8_t number, Sign sign)`**, constructing in the live object `this`: the canonical `BigInt` of
`sign` applied to `number`. -/
theorem ctor_uint8_correct (tb : Nat) (tp : List Nat) (number : BitVec 8) (s : BitVec 8) (hs : s = 0 ∨ s = 1)
    (m : Mem) (hwf : m.wf) (v0 v1 : Val) (hthis : m.read (.loc tb tp) = some (.struct [v0, v1])) :
    wpOk (Cpp.yabil.bigint.BigInt.«ctor<unsigned char>» (.loc tb tp) number s)
      (fun _ m' => CtorPost m tb tp (signed s number.toNat) m') m :=
  ctor_one_limb tb tp _ _ _ (setWidth_beq_zero (by decide) number) (BitVec.toNat_setWidth_of_le (by decide))
    s hs m hwf v0 v1 hthis

/-- **`BigInt(uint16_t number, Sign sign)`**, constructing in the live object `this`: the canonical `BigInt` of
`sign` applied to `number`. -/
theorem ctor_uint16_correct (tb : Nat) (tp : List Nat) (number : BitVec 16) (s : BitVec 8) (hs : s = 0 ∨ s = 1)
    (m : Mem) (hwf : m.wf) (v0 v1 : Val) (hthis : m.read (.loc tb tp) = some (.struct [v0, v1])) :
    wpOk (Cpp.yabil.bigint.BigInt.«ctor<unsigned short>» (.loc tb tp) number s)
      (fun _ m' => CtorPost m tb tp (signed s number.toNat) m') m :=
  ctor_one_limb tb tp _ _ _ (setWidth_beq_zero (by decide) number) (BitVec.toNat_setWidth_of_le (by decide))
    s hs m hwf v0 v1 hthis

/-- **`BigInt(bool number, Sign sign)`**, constructing in the live object `this`: the canonical `BigInt` of `sign`
applied to 0 or 1 (`false` and `true` are 0 whatever the sign). -/
theorem ctor_bool_correct (tb : Nat) (tp : List Nat) (number : Bool) (s : BitVec 8) (hs : s = 0 ∨ s = 1)
    (m : Mem) (hwf : m.wf) (v0 v1 : Val) (hthis : m.read (.loc tb tp) = some (.struct [v0, v1])) :
    wpOk (Cpp.yabil.bigint.BigInt.«ctor<bool>» (.loc tb tp) number s)
      (fun _ m' => CtorPost m tb tp (signed s number.toNat) m') m :=
  ctor_one_limb tb tp _ _ _ (by cases number <;> rfl) (by cases number <;> rfl) s hs m hwf v0 v1 hthis

/-! ### `BigInt(SignedInteger number)` -/

/-- The lambda of `BigInt(SignedInteger)` for an integer narrower than `int` (a struct at `lb` holding a pointer
to the argument's cell `nb`): the magnitude of `number`, negated in `int` and narrowed back when negative. -/
theorem magnitude_narrow (k : Nat) (hk : k < 32) (lb nb : Nat) (number : BitVec k) (M : Mem)
    (hl : M.read (.loc lb [0]) = some (Storable.toVal (Ptr.loc nb [])))
    (hn : M.read (.loc nb []) = some (Storable.toVal number)) (Q : BitVec k → Mem → Prop) (E : Exn → Mem → Prop)
    (hq : Q (if number.slt 0#k then -number else number) M) :
    wp (do
      let __t1 : Ptr ← load (Ptr.field (.loc lb []) 0)
      let __t2 : (BitVec k) ← load __t1
      let mut __t13 : (BitVec 32) := (0#32)
      if (BitVec.slt (BitVec.signExtend 32 __t2) (0#32)) then
        let __t14 : Ptr ← load (Ptr.field (.loc lb []) 0)
        let __t15 : (BitVec k) ← load __t14
        let __t16 ← Arith.sneg (BitVec.setWidth 32 __t15)
        __t13 := __t16
      else
        let __t17 : Ptr ← load (Ptr.field (.loc lb []) 0)
        let __t18 : (BitVec k) ← load __t17
        __t13 := (BitVec.setWidth 32 __t18)
      return (BitVec.signExtend k __t13)) Q E M := by
  cxx_vcgen
  simp only [Ptr.field_loc, List.nil_append]
  obtain ⟨h1, h2, h3⟩ := narrow_int hk number
  refine ⟨_, hl, _, Storable.ofVal_toVal _, _, hn, _, Storable.ofVal_toVal _, fun hneg => ?_, fun hpos => ?_⟩
  · rw [slt_signExtend_zero (by cxx_omega)] at hneg
    simp only [hneg, ite_true] at hq
    exact ⟨_, hl, _, Storable.ofVal_toVal _, _, hn, _, Storable.ofVal_toVal _, h3, by rw [h2]; exact hq⟩
  · rw [slt_signExtend_zero (by cxx_omega)] at hpos
    simp only [hpos, Bool.false_eq_true, ite_false] at hq
    exact ⟨_, hl, _, Storable.ofVal_toVal _, _, hn, _, Storable.ofVal_toVal _, by rw [h1]; exact hq⟩

/-- The body of `BigInt(SignedInteger)` for an integer narrower than `int`: the argument lives in a cell
(`m.next`) that the lambda `lam` (a struct `L` holding a pointer to it, `m.next + 1`) reads; the unsigned
constructor `f` gets the magnitude and the sign. The canonical `BigInt` of `number`. -/
theorem ctor_signed_narrow (k : Nat) (hk : 0 < k ∧ k < 32) (tb : Nat) (tp : List Nat) (L : Val)
    (hL : L = .struct [Val.indeterminate]) (number : BitVec k) (lam : Ptr → CxxM (BitVec k))
    (hlam : ∀ lb nb M Q E, M.read (.loc lb [0]) = some (Storable.toVal (Ptr.loc nb [])) →
      M.read (.loc nb []) = some (Storable.toVal number) → Q (if number.slt 0#k then -number else number) M →
      wp (lam (.loc lb [])) Q E M)
    (f : Ptr → BitVec k → BitVec 8 → CxxM Unit)
    (hf : ∀ u s M v0 v1, s = 0 ∨ s = 1 → M.wf → M.read (.loc tb tp) = some (.struct [v0, v1]) →
      wpOk (f (.loc tb tp) u s) (fun _ m' => CtorPost M tb tp (signed s u.toNat) m') M)
    (m : Mem) (hwf : m.wf) (v0 v1 : Val) (hthis : m.read (.loc tb tp) = some (.struct [v0, v1])) :
    wpOk (do
      let number ← alloc (Storable.toVal number)
      try
        let __t1 ← alloc L
        store (Ptr.field __t1 0) number
        let __t2 ← lam __t1
        let __t3 : (BitVec k) ← load number
        onThrow (f (.loc tb tp) __t2 (if (BitVec.slt (BitVec.signExtend 32 __t3) (0#32)) then (1#8) else (0#8)))
          (free __t1)
        free __t1
        try
          pure ()
        catch __t5 =>
          Cpp.yabil.bigint.BigInt.dtor (.loc tb tp)
          throw __t5
        pure ()
      finally
        free number) (fun _ m' => CtorPost m tb tp number.toInt m') m := by
  subst hL
  cxx_vcgen
  simp only [Ptr.field_loc, Mem.allocate_next, List.nil_append]
  have htb : tb < m.next := Mem.blk_lt_of_read hwf hthis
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
  have hthis' : m'.read (.loc tb tp) = some (.struct [v0, v1]) := by
    rw [Mem.read_of_val_eq (hA tb htb)]; exact hthis
  refine ⟨m', hw, hlam _ _ _ _ _ hrf hrn ⟨_, hrn, _, Storable.ofVal_toVal _, ?_⟩⟩
  rw [slt_signExtend_zero (by cxx_omega)]
  have hsgn : (if number.slt 0#k = true then 1#8 else 0#8) = 0 ∨
      (if number.slt 0#k = true then 1#8 else 0#8) = 1 := by
    split <;> simp
  refine wp_consequence (fun _ m'' h => ?_) (fun _ _ h => h.elim) (hf _ _ m' v0 v1 hsgn hwf' hthis')
  obtain ⟨xs, sx, hbi, hwfx, hval, hwf'', hn'', hfr'', hfresh'', hp''⟩ := h
  have hD : ∀ b, b < m.next → ((m''.deallocate (m.next + 1)).deallocate m.next).val b = m''.val b :=
    fun b hb => by simp [Mem.val_deallocate, show b ≠ m.next by cxx_omega, show b ≠ m.next + 1 by cxx_omega]
  refine ⟨by rw [hfr'' _ (by cxx_omega) (by cxx_omega)]; exact Mem.val_isSome_of_read hrf,
    by simp only [Mem.val_deallocate, show m.next ≠ m.next + 1 by cxx_omega, ite_false]
       rw [hfr'' _ (by cxx_omega) (by cxx_omega)]; exact Mem.val_isSome_of_read hrn,
    xs, sx, bigIntAt_congr hbi (hD tb htb) (fun d hd b hb => ?_), hwfx, by rw [hval, signed_int hk.1 number],
    Mem.wf_deallocate (Mem.wf_deallocate hwf'' (by cxx_omega)) (by simp; cxx_omega), by simp; cxx_omega,
    fun b hb hne => by rw [hD b hb, hfr'' b (by cxx_omega) hne, hA b hb], fun d hd b' hb' => ?_,
    fun q hq => by rw [Mem.read_of_val_eq (hD tb htb), hp'' q hq, Mem.read_of_val_eq (hA tb htb)]⟩
  · have := hfresh'' d hd b hb
    simp [Mem.val_deallocate, show b ≠ m.next by cxx_omega, show b ≠ m.next + 1 by cxx_omega]
  · have hd'' : vectorData m'' (.loc tb (tp ++ [0])) d :=
      vectorData_frame hd (fun b hb => by simp [Ptr.block] at hb; subst hb; exact (hD _ htb).symm)
    have := hfresh'' d hd'' b' hb'; cxx_omega

/-- **`BigInt(int8_t number)`**, constructing in the live object `this`: the canonical `BigInt` of `number`. -/
theorem ctor_int8_correct (tb : Nat) (tp : List Nat) (number : BitVec 8)
    (m : Mem) (hwf : m.wf) (v0 v1 : Val) (hthis : m.read (.loc tb tp) = some (.struct [v0, v1])) :
    wpOk (Cpp.yabil.bigint.BigInt.«ctor<signed char>» (.loc tb tp) number)
      (fun _ m' => CtorPost m tb tp number.toInt m') m :=
  ctor_signed_narrow 8 (by decide) tb tp _ rfl number _
    (fun lb nb M Q E hl hn hq => magnitude_narrow 8 (by decide) lb nb number M hl hn Q E hq) _
    (fun u s M v0 v1 hs hwf hthis => ctor_uint8_correct tb tp u s hs M hwf v0 v1 hthis) m hwf v0 v1 hthis

/-- **`BigInt(int16_t number)`**, constructing in the live object `this`: the canonical `BigInt` of `number`. -/
theorem ctor_int16_correct (tb : Nat) (tp : List Nat) (number : BitVec 16)
    (m : Mem) (hwf : m.wf) (v0 v1 : Val) (hthis : m.read (.loc tb tp) = some (.struct [v0, v1])) :
    wpOk (Cpp.yabil.bigint.BigInt.«ctor<short>» (.loc tb tp) number)
      (fun _ m' => CtorPost m tb tp number.toInt m') m :=
  ctor_signed_narrow 16 (by decide) tb tp _ rfl number _
    (fun lb nb M Q E hl hn hq => magnitude_narrow 16 (by decide) lb nb number M hl hn Q E hq) _
    (fun u s M v0 v1 hs hwf hthis => ctor_uint16_correct tb tp u s hs M hwf v0 v1 hthis) m hwf v0 v1 hthis

/-! ### `to<OutType>()` -/

/-- The body of `to<T>()` for an unsigned `T` of `k` bits, no wider than a limb: the magnitude modulo `2^k` (the
low limb, truncated). -/
theorem to_unsigned_narrow (k : Nat) (hk : k ≤ W) (tb : Nat) (tp : List Nat) (xs : List (BitVec W)) (s : BitVec 8)
    (m : Mem) (h : bigIntAt m tb tp xs s) (Q : BitVec k → Mem → Prop) (E : Exn → Mem → Prop)
    (hq : Q (BitVec.ofNat k (value xs)) m) :
    wp (do
      let __t1 ← Cpp.yabil.bigint.BigInt.is_zero (.loc tb tp)
      if __t1 then
        return (0#k)
      let __t2 ← CxxStd.vector.index 64 (Ptr.field (.loc tb tp) 0) (0#64)
      let __t3 : BitVec W ← load __t2
      return (BitVec.setWidth k __t3)) Q E m := by
  rw [wp_bind]
  refine is_zero_correct tb tp xs m h.1 _ _ ?_
  by_cases h0 : xs = []
  · subst h0; simpa [wp_pure, value] using hq
  · simp only [h0, decide_false, Bool.false_eq_true, ite_false]
    have hn : 0 < xs.length := List.length_pos_iff.mpr h0
    simp only [wp_bind, Ptr.field_loc]
    obtain ⟨x, rest, rfl⟩ := List.exists_cons_of_ne_nil h0
    refine wp_vector_index h.1 (0#64) (by simp) _ _ (fun d hd => ?_)
    rw [wp_load]
    refine ⟨_, by simpa using read_offset_arrayAt (vectorAt_arrayAt h.1 hd hn) 0 hn, x, Storable.ofVal_toVal _, ?_⟩
    rw [wp_pure]
    have hv : BitVec.ofNat k (value (x :: rest)) = BitVec.setWidth k x := by
      apply BitVec.eq_of_toNat_eq
      simp only [value, BitVec.toNat_ofNat, BitVec.toNat_setWidth]
      obtain ⟨c, hc⟩ : 2 ^ k ∣ 2 ^ W * value rest :=
        Nat.dvd_trans (Nat.pow_dvd_pow 2 hk) (Nat.dvd_mul_right _ _)
      rw [hc, Nat.add_mul_mod_self_left]
    rw [← hv]; exact hq

/-- The body of `to<T>()` for a signed `T` of `k` bits, narrower than `int`, with the instance `U` of
`to<make_unsigned_t<T>>`: the value modulo `2^k`, as a two's complement `T` (the magnitude negated in `int` when
the number is negative). -/
theorem to_signed_narrow (k : Nat) (hk : k < 32) (tb : Nat) (tp : List Nat) (xs : List (BitVec W)) (s : BitVec 8)
    (m : Mem) (h : bigIntAt m tb tp xs s) (hwf : WellFormed xs s) (U : Ptr → CxxM (BitVec k))
    (hU : ∀ (Q : BitVec k → Mem → Prop) (E : Exn → Mem → Prop), Q (BitVec.ofNat k (value xs)) m →
      wp (U (.loc tb tp)) Q E m)
    (Q : BitVec k → Mem → Prop) (E : Exn → Mem → Prop) (hq : Q (BitVec.ofInt k (toInt xs s)) m) :
    wp (do
      let __t1 ← U (.loc tb tp)
      let result : (BitVec k) := __t1
      let __t2 ← Cpp.yabil.bigint.BigInt.is_negative (.loc tb tp)
      let mut __t5 : (BitVec 32) := (0#32)
      if __t2 then
        let __t6 ← Arith.sneg (BitVec.setWidth 32 result)
        __t5 := __t6
      else
        __t5 := (BitVec.setWidth 32 result)
      return (BitVec.signExtend k __t5)) Q E m := by
  rw [wp_bind]
  refine hU _ _ ?_
  rw [wp_bind]
  refine is_negative_correct tb tp xs s m h hwf _ _ ?_
  obtain ⟨h1, h2, h3⟩ := narrow_int hk (BitVec.ofNat k (value xs))
  rw [← signed_result xs s hwf.2.2] at hq
  by_cases hneg : toInt xs s < 0
  · simp only [hneg, decide_true, ite_true] at hq ⊢
    simp only [wp_bind, wp_sneg, wp_pure]
    exact ⟨h3, by rw [h2]; exact hq⟩
  · simp only [hneg, decide_false, Bool.false_eq_true, ite_false] at hq ⊢
    simp only [wp_pure]
    rw [h1]; exact hq

/-- **`x.to<uint8_t>()`**: the magnitude modulo `2^8` (also for a negative `x`). -/
theorem to_uint8_correct (tb : Nat) (tp : List Nat) (xs : List (BitVec W)) (s : BitVec 8) (m : Mem)
    (h : bigIntAt m tb tp xs s) (Q : BitVec 8 → Mem → Prop) (E : Exn → Mem → Prop)
    (hq : Q (BitVec.ofNat 8 (value xs)) m) :
    wp (Cpp.yabil.bigint.BigInt.«to<unsigned char>» (.loc tb tp)) Q E m :=
  to_unsigned_narrow 8 (by decide) tb tp xs s m h Q E hq

/-- **`x.to<uint16_t>()`**: the magnitude modulo `2^16` (also for a negative `x`). -/
theorem to_uint16_correct (tb : Nat) (tp : List Nat) (xs : List (BitVec W)) (s : BitVec 8) (m : Mem)
    (h : bigIntAt m tb tp xs s) (Q : BitVec 16 → Mem → Prop) (E : Exn → Mem → Prop)
    (hq : Q (BitVec.ofNat 16 (value xs)) m) :
    wp (Cpp.yabil.bigint.BigInt.«to<unsigned short>» (.loc tb tp)) Q E m :=
  to_unsigned_narrow 16 (by decide) tb tp xs s m h Q E hq

/-- **`x.to<int8_t>()`**: `x` modulo `2^8`, as a two's complement `int8_t`. -/
theorem to_int8_correct (tb : Nat) (tp : List Nat) (xs : List (BitVec W)) (s : BitVec 8) (m : Mem)
    (h : bigIntAt m tb tp xs s) (hwf : WellFormed xs s) (Q : BitVec 8 → Mem → Prop) (E : Exn → Mem → Prop)
    (hq : Q (BitVec.ofInt 8 (toInt xs s)) m) :
    wp (Cpp.yabil.bigint.BigInt.«to<signed char>» (.loc tb tp)) Q E m :=
  to_signed_narrow 8 (by decide) tb tp xs s m h hwf _ (fun Q E => to_uint8_correct tb tp xs s m h Q E) Q E hq

/-- **`x.to<int16_t>()`**: `x` modulo `2^16`, as a two's complement `int16_t`. -/
theorem to_int16_correct (tb : Nat) (tp : List Nat) (xs : List (BitVec W)) (s : BitVec 8) (m : Mem)
    (h : bigIntAt m tb tp xs s) (hwf : WellFormed xs s) (Q : BitVec 16 → Mem → Prop) (E : Exn → Mem → Prop)
    (hq : Q (BitVec.ofInt 16 (toInt xs s)) m) :
    wp (Cpp.yabil.bigint.BigInt.«to<short>» (.loc tb tp)) Q E m :=
  to_signed_narrow 16 (by decide) tb tp xs s m h hwf _ (fun Q E => to_uint16_correct tb tp xs s m h Q E) Q E hq

/-- **`x.to<bool>()`**: whether the canonical `x` is non-zero. -/
theorem to_bool_instance_correct (tb : Nat) (tp : List Nat) (xs : List (BitVec W)) (s : BitVec 8) (m : Mem)
    (h : bigIntAt m tb tp xs s) (hwf : WellFormed xs s) (Q : Bool → Mem → Prop) (E : Exn → Mem → Prop)
    (hq : Q (decide (toInt xs s ≠ 0)) m) :
    wp (Cpp.yabil.bigint.BigInt.«to<bool>» (.loc tb tp)) Q E m := by
  unfold Cpp.yabil.bigint.BigInt.«to<bool>»
  rw [wp_bind]
  refine is_zero_iff_correct tb tp xs s m h hwf _ _ ?_
  rw [wp_pure]
  simpa using hq

/-! ### `is<OutType>()` -/

/-- `x` is a value of the `k`-bit two's complement integers. -/
abbrev InSigned (k : Nat) (x : Int) : Prop := -2 ^ (k - 1) ≤ x ∧ x < 2 ^ (k - 1)

/-- `x` is a value of the `k`-bit unsigned integers. -/
abbrev InUnsigned (k : Nat) (x : Int) : Prop := 0 ≤ x ∧ x < 2 ^ k

/-- The body of `is<T>()` for a signed `T` of `k` bits: whether the value of the canonical `x` is a value of `T`.
`is_power_of_2` allocates (and frees) two iterator cells. -/
theorem is_signed_body (k : Nat) (hk0 : 0 < k) (hk : k ≤ 64) (tb : Nat) (tp : List Nat) (xs : List (BitVec W))
    (s : BitVec 8) (m : Mem) (h : bigIntAt m tb tp xs s) (hwf : WellFormed xs s) (hmwf : m.wf)
    (hlen : W * xs.length < 2 ^ 64) (Q : Bool → Mem → Prop) (E : Exn → Mem → Prop)
    (hq : ∀ m' r, m'.wf → (∀ b, b < m.next → m'.val b = m.val b) → m.next ≤ m'.next →
      (r = true ↔ InSigned k (toInt xs s)) → Q r m') :
    wp (do
      let __t1 ← Cpp.yabil.bigint.BigInt.is_zero (.loc tb tp)
      if __t1 then
        return true
      let __t2 ← Cpp.yabil.bigint.BigInt.byte_size (.loc tb tp)
      let __t3 ← CxxStd.vector.back 64 (Ptr.field (.loc tb tp) 0)
      let __t4 : BitVec W ← load __t3
      let value_bits : (BitVec 64) := ((__t2 * (8#64)) - (BitVec.signExtend 64 (CxxStd.bit.countl_zero __t4)))
      let _type_bits : (BitVec 64) := (BitVec.ofNat 64 k)
      let mut __t8 : Bool := true
      if !(BitVec.ult value_bits (BitVec.ofNat 64 k)) then
        let __t5 ← Cpp.yabil.bigint.BigInt.is_negative (.loc tb tp)
        let mut __t7 : Bool := false
        if (__t5 && (value_bits == (BitVec.ofNat 64 k))) then
          let __t6 ← Cpp.yabil.bigint.BigInt.is_power_of_2 (.loc tb tp)
          __t7 := __t6
        __t8 := __t7
      return __t8) Q E m := by
  rw [wp_bind]
  refine is_zero_correct tb tp xs m h.1 _ _ ?_
  have hp : (2 : Int) ^ (k - 1) = ((2 ^ (k - 1) : Nat) : Int) := by simp
  have hk2 : 2 ^ k = 2 * 2 ^ (k - 1) := by rw [← Nat.pow_succ']; congr 1; cxx_omega
  have hkp := Nat.two_pow_pos (k - 1)
  by_cases h0 : xs = []
  · simp only [h0, decide_true, ite_true, wp_pure]
    refine hq m true hmwf (fun _ _ => rfl) (Nat.le_refl _) ⟨fun _ => ?_, fun _ => rfl⟩
    subst h0; simp only [toInt, value, InSigned, hp]; split <;> cxx_omega
  simp only [h0, decide_false, Bool.false_eq_true, ite_false]
  have hn : 0 < xs.length := List.length_pos_iff.mpr h0
  rw [wp_bind]
  refine byte_size_correct tb tp xs m h.1 _ _ ?_
  simp only [wp_bind, Ptr.field_loc]
  refine wp_vector_back h.1 (by simpa using hn) _ _ (fun d hd => ?_)
  rw [wp_load]
  have hA := vectorAt_arrayAt h.1 hd (by simpa using hn)
  have hi : xs.length - 1 < xs.length := by cxx_omega
  refine ⟨_, by simpa using read_offset_arrayAt hA _ hi, _, Storable.ofVal_toVal _, ?_⟩
  have hlast : xs[xs.length - 1] = xs.getLast h0 := (List.getLast_eq_getElem h0).symm
  simp only [hlast]
  have hb := bits_eq_log2 xs hwf.1 h0 hlen
  generalize BitVec.ofNat 64 (xs.length * (W / 8)) * 8#64 - BitVec.signExtend 64 (bit.countl_zero (xs.getLast h0)) =
    vb at hb ⊢
  have hv0 : value xs ≠ 0 := fun e => h0 ((eq_nil_iff_val_eq_zero xs hwf.1).mpr e)
  have hlo := Nat.log2_self_le hv0
  have hkn : (BitVec.ofNat 64 k).toNat = k := toNat_ofNat_lt (by cxx_omega)
  have hlt_iff : value xs < 2 ^ (k - 1) ↔ (value xs).log2 + 1 < k := by rw [← Nat.log2_lt hv0]; cxx_omega
  by_cases hs : (value xs).log2 + 1 < k
  · have hu : vb.ult (BitVec.ofNat 64 k) = true := by simp [BitVec.ult, hb, hkn]; cxx_omega
    simp only [hu, Bool.not_true, Bool.false_eq_true, ite_false, wp_pure]
    have hlt : value xs < 2 ^ (k - 1) := hlt_iff.mpr hs
    refine hq m true hmwf (fun _ _ => rfl) (Nat.le_refl _) ⟨fun _ => ?_, fun _ => rfl⟩
    simp only [toInt, InSigned, hp]; split <;> cxx_omega
  have hu : vb.ult (BitVec.ofNat 64 k) = false := by simp [BitVec.ult, hb, hkn]; cxx_omega
  have hge : 2 ^ (k - 1) ≤ value xs := Nat.le_of_not_lt (fun h => hs (hlt_iff.mp h))
  simp only [hu, Bool.not_false, ite_true, wp_bind]
  refine is_negative_correct tb tp xs s m h hwf _ _ ?_
  have he : (vb == BitVec.ofNat 64 k) = decide ((value xs).log2 = k - 1) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj, hb, hkn]; cxx_omega
  rw [he]
  have hpow : (value xs).log2 = k - 1 → (value xs = 2 ^ (k - 1) ↔ ∃ j, value xs = 2 ^ j) := fun hl =>
    ⟨fun e => ⟨k - 1, e⟩, fun ⟨j, hj⟩ => by rw [hj, Nat.log2_two_pow] at hl; rw [hj, hl]⟩
  have hbig : (value xs).log2 ≠ k - 1 → 2 ^ k ≤ value xs := fun hl =>
    Nat.le_trans (Nat.pow_le_pow_right (by decide) (by cxx_omega)) hlo
  rcases hwf.2.2 with rfl | rfl
  · have hn0 : ¬ toInt xs 0 < 0 := by simp [toInt]
    simp only [hn0, decide_false, Bool.false_and, Bool.false_eq_true, ite_false, wp_pure]
    refine hq m false hmwf (fun _ _ => rfl) (Nat.le_refl _) ⟨fun h => absurd h (by simp), fun hi => ?_⟩
    simp only [InSigned, toInt, hp] at hi; simp at hi; cxx_omega
  · have hn1 : toInt xs 1 < 0 := by simp [toInt]; cxx_omega
    simp only [hn1, decide_true, Bool.true_and]
    by_cases hl : (value xs).log2 = k - 1
    · simp only [hl, decide_true, ite_true, wp_bind]
      refine is_power_of_2_correct tb tp xs 1 m h hmwf _ _ (fun m' r hwf' hfr hnx hr => ?_)
      rw [wp_pure]
      refine hq m' r hwf' hfr hnx (hr.trans ((hpow hl).symm.trans ?_))
      simp only [InSigned, toInt, hp]; simp; cxx_omega
    · simp only [hl, decide_false, Bool.false_eq_true, ite_false, wp_pure]
      refine hq m false hmwf (fun _ _ => rfl) (Nat.le_refl _) ⟨fun h => absurd h (by simp), fun hi => ?_⟩
      have := hbig hl
      simp only [InSigned, toInt, hp] at hi; simp at hi; cxx_omega

/-- The body of `is<T>()` for an unsigned `T` of `k` value bits (`numeric_limits<T>::digits`) after its test for
zero, for a non-zero `x`: whether the value of the canonical `x` is a value of `T`. -/
theorem is_unsigned_tail (k : Nat) (hk : k ≤ 64) (tb : Nat) (tp : List Nat) (xs : List (BitVec W))
    (s : BitVec 8) (m : Mem) (h : bigIntAt m tb tp xs s) (hwf : WellFormed xs s)
    (hlen : W * xs.length < 2 ^ 64) (h0 : ¬xs = []) (Q : Bool → Mem → Prop) (E : Exn → Mem → Prop)
    (hq : ∀ r, (r = true ↔ InUnsigned k (toInt xs s)) → Q r m) :
    wp (do
      let __t2 ← Cpp.yabil.bigint.BigInt.is_negative (.loc tb tp)
      if __t2 then
        return false
      let __t3 ← Cpp.yabil.bigint.BigInt.byte_size (.loc tb tp)
      let __t4 ← CxxStd.vector.back 64 (Ptr.field (.loc tb tp) 0)
      let __t5 : BitVec W ← load __t4
      let value_bits : (BitVec 64) := ((__t3 * (8#64)) - (BitVec.signExtend 64 (CxxStd.bit.countl_zero __t5)))
      return (BitVec.ule value_bits (BitVec.ofNat 64 k))) Q E m := by
  have hp : (2 : Int) ^ k = ((2 ^ k : Nat) : Int) := by simp
  have hkp := Nat.two_pow_pos k
  rw [wp_bind]
  refine is_negative_correct tb tp xs s m h hwf _ _ ?_
  by_cases hneg : toInt xs s < 0
  · simp only [hneg, decide_true, ite_true, wp_pure]
    exact hq false ⟨fun h => absurd h (by simp), fun hi => absurd hi.1 (by cxx_omega)⟩
  simp only [hneg, decide_false, Bool.false_eq_true, ite_false]
  have hn : 0 < xs.length := List.length_pos_iff.mpr h0
  rw [wp_bind]
  refine byte_size_correct tb tp xs m h.1 _ _ ?_
  simp only [wp_bind, Ptr.field_loc]
  refine wp_vector_back h.1 (by simpa using hn) _ _ (fun d hd => ?_)
  rw [wp_load]
  have hA := vectorAt_arrayAt h.1 hd (by simpa using hn)
  have hi : xs.length - 1 < xs.length := by cxx_omega
  refine ⟨_, by simpa using read_offset_arrayAt hA _ hi, _, Storable.ofVal_toVal _, ?_⟩
  have hlast : xs[xs.length - 1] = xs.getLast h0 := (List.getLast_eq_getElem h0).symm
  simp only [hlast, wp_pure]
  have hb := bits_eq_log2 xs hwf.1 h0 hlen
  have hv0 : value xs ≠ 0 := fun e => h0 ((eq_nil_iff_val_eq_zero xs hwf.1).mpr e)
  have hkn : (BitVec.ofNat 64 k).toNat = k := toNat_ofNat_lt (by cxx_omega)
  have hlt_iff : value xs < 2 ^ k ↔ (value xs).log2 + 1 ≤ k := by rw [← Nat.log2_lt hv0]; cxx_omega
  have hval : toInt xs s = value xs := by
    have := toInt_ofSign xs s hwf.2.2
    split at this <;> cxx_omega
  refine hq _ ?_
  rw [BitVec.ule, hb, hkn, decide_eq_true_iff, InUnsigned, hval, ← hlt_iff, hp]
  cxx_omega

/-- The body of `is<T>()` for an unsigned `T` of `k` value bits (`numeric_limits<T>::digits`): whether the value of
the canonical `x` is a value of `T`. -/
theorem is_unsigned_body (k : Nat) (hk : k ≤ 64) (tb : Nat) (tp : List Nat) (xs : List (BitVec W))
    (s : BitVec 8) (m : Mem) (h : bigIntAt m tb tp xs s) (hwf : WellFormed xs s)
    (hlen : W * xs.length < 2 ^ 64) (Q : Bool → Mem → Prop) (E : Exn → Mem → Prop)
    (hq : ∀ r, (r = true ↔ InUnsigned k (toInt xs s)) → Q r m) :
    wp (do
      let __t1 ← Cpp.yabil.bigint.BigInt.is_zero (.loc tb tp)
      if __t1 then
        return true
      let __t2 ← Cpp.yabil.bigint.BigInt.is_negative (.loc tb tp)
      if __t2 then
        return false
      let __t3 ← Cpp.yabil.bigint.BigInt.byte_size (.loc tb tp)
      let __t4 ← CxxStd.vector.back 64 (Ptr.field (.loc tb tp) 0)
      let __t5 : BitVec W ← load __t4
      let value_bits : (BitVec 64) := ((__t3 * (8#64)) - (BitVec.signExtend 64 (CxxStd.bit.countl_zero __t5)))
      return (BitVec.ule value_bits (BitVec.ofNat 64 k))) Q E m := by
  rw [wp_bind]
  refine is_zero_correct tb tp xs m h.1 _ _ ?_
  have hp : (2 : Int) ^ k = ((2 ^ k : Nat) : Int) := by simp
  have hkp := Nat.two_pow_pos k
  by_cases h0 : xs = []
  · simp only [h0, decide_true, ite_true, wp_pure]
    refine hq true ⟨fun _ => ?_, fun _ => rfl⟩
    subst h0; simp only [toInt, value, InUnsigned, hp]; split <;> cxx_omega
  simp only [h0, decide_false, Bool.false_eq_true, ite_false]
  exact is_unsigned_tail k hk tb tp xs s m h hwf hlen h0 Q E hq

/-- **`x.is<int8_t>()`**: whether the value of the canonical `x` is an `int8_t`. -/
theorem is_int8_correct (tb : Nat) (tp : List Nat) (xs : List (BitVec W)) (s : BitVec 8) (m : Mem)
    (h : bigIntAt m tb tp xs s) (hwf : WellFormed xs s) (hmwf : m.wf) (hlen : W * xs.length < 2 ^ 64)
    (Q : Bool → Mem → Prop) (E : Exn → Mem → Prop)
    (hq : ∀ m' r, m'.wf → (∀ b, b < m.next → m'.val b = m.val b) → m.next ≤ m'.next →
      (r = true ↔ InSigned 8 (toInt xs s)) → Q r m') :
    wp (Cpp.yabil.bigint.BigInt.«is<signed char>» (.loc tb tp)) Q E m :=
  is_signed_body 8 (by decide) (by decide) tb tp xs s m h hwf hmwf hlen Q E hq

/-- **`x.is<int16_t>()`**: whether the value of the canonical `x` is an `int16_t`. -/
theorem is_int16_correct (tb : Nat) (tp : List Nat) (xs : List (BitVec W)) (s : BitVec 8) (m : Mem)
    (h : bigIntAt m tb tp xs s) (hwf : WellFormed xs s) (hmwf : m.wf) (hlen : W * xs.length < 2 ^ 64)
    (Q : Bool → Mem → Prop) (E : Exn → Mem → Prop)
    (hq : ∀ m' r, m'.wf → (∀ b, b < m.next → m'.val b = m.val b) → m.next ≤ m'.next →
      (r = true ↔ InSigned 16 (toInt xs s)) → Q r m') :
    wp (Cpp.yabil.bigint.BigInt.«is<short>» (.loc tb tp)) Q E m :=
  is_signed_body 16 (by decide) (by decide) tb tp xs s m h hwf hmwf hlen Q E hq

/-- **`x.is<int32_t>()`**: whether the value of the canonical `x` is an `int32_t`. -/
theorem is_int32_correct (tb : Nat) (tp : List Nat) (xs : List (BitVec W)) (s : BitVec 8) (m : Mem)
    (h : bigIntAt m tb tp xs s) (hwf : WellFormed xs s) (hmwf : m.wf) (hlen : W * xs.length < 2 ^ 64)
    (Q : Bool → Mem → Prop) (E : Exn → Mem → Prop)
    (hq : ∀ m' r, m'.wf → (∀ b, b < m.next → m'.val b = m.val b) → m.next ≤ m'.next →
      (r = true ↔ InSigned 32 (toInt xs s)) → Q r m') :
    wp (Cpp.yabil.bigint.BigInt.«is<int>» (.loc tb tp)) Q E m :=
  is_signed_body 32 (by decide) (by decide) tb tp xs s m h hwf hmwf hlen Q E hq

/-- **`x.is<uint8_t>()`**: whether the value of the canonical `x` is a `uint8_t`. -/
theorem is_uint8_correct (tb : Nat) (tp : List Nat) (xs : List (BitVec W)) (s : BitVec 8) (m : Mem)
    (h : bigIntAt m tb tp xs s) (hwf : WellFormed xs s) (hlen : W * xs.length < 2 ^ 64)
    (Q : Bool → Mem → Prop) (E : Exn → Mem → Prop)
    (hq : ∀ r, (r = true ↔ InUnsigned 8 (toInt xs s)) → Q r m) :
    wp (Cpp.yabil.bigint.BigInt.«is<unsigned char>» (.loc tb tp)) Q E m :=
  is_unsigned_body 8 (by decide) tb tp xs s m h hwf hlen Q E hq

/-- **`x.is<uint16_t>()`**: whether the value of the canonical `x` is a `uint16_t`. -/
theorem is_uint16_correct (tb : Nat) (tp : List Nat) (xs : List (BitVec W)) (s : BitVec 8) (m : Mem)
    (h : bigIntAt m tb tp xs s) (hwf : WellFormed xs s) (hlen : W * xs.length < 2 ^ 64)
    (Q : Bool → Mem → Prop) (E : Exn → Mem → Prop)
    (hq : ∀ r, (r = true ↔ InUnsigned 16 (toInt xs s)) → Q r m) :
    wp (Cpp.yabil.bigint.BigInt.«is<unsigned short>» (.loc tb tp)) Q E m :=
  is_unsigned_body 16 (by decide) tb tp xs s m h hwf hlen Q E hq

/-- **`x.is<uint32_t>()`**: whether the value of the canonical `x` is a `uint32_t`. -/
theorem is_uint32_correct (tb : Nat) (tp : List Nat) (xs : List (BitVec W)) (s : BitVec 8) (m : Mem)
    (h : bigIntAt m tb tp xs s) (hwf : WellFormed xs s) (hlen : W * xs.length < 2 ^ 64)
    (Q : Bool → Mem → Prop) (E : Exn → Mem → Prop)
    (hq : ∀ r, (r = true ↔ InUnsigned 32 (toInt xs s)) → Q r m) :
    wp (Cpp.yabil.bigint.BigInt.«is<unsigned int>» (.loc tb tp)) Q E m :=
  is_unsigned_body 32 (by decide) tb tp xs s m h hwf hlen Q E hq

/-- **`x.is<T>()`** for a 64-bit unsigned `T` (`unsigned long` and `unsigned long long`, one of which is
`uint64_t`): whether the value of the canonical `x` is a `uint64_t`. -/
theorem is_uint64_correct {f : Ptr → CxxM Bool} (tb : Nat) (tp : List Nat) (xs : List (BitVec W)) (s : BitVec 8) (m : Mem)
    (h : bigIntAt m tb tp xs s) (hwf : WellFormed xs s) (hlen : W * xs.length < 2 ^ 64)
    (Q : Bool → Mem → Prop) (E : Exn → Mem → Prop)
    (hq : ∀ r, (r = true ↔ InUnsigned 64 (toInt xs s)) → Q r m)
    (hf : IsU64 f := by first | with_reducible exact .inl rfl | with_reducible exact .inr rfl) :
    wp (f (.loc tb tp)) Q E m := by
  rcases hf with rfl | rfl
  all_goals
    cxx_unfold
    rw [wp_bind]
    refine is_zero_correct tb tp xs m h.1 _ _ ?_
    by_cases h0 : xs = []
    · simp only [h0, decide_true, ite_true, wp_pure]
      refine hq true ⟨fun _ => ?_, fun _ => rfl⟩
      have hp : (2 : Int) ^ 64 = ((2 ^ 64 : Nat) : Int) := by simp
      subst h0; simp only [toInt, value, InUnsigned, hp]; split <;> cxx_omega
    simp only [h0, decide_false, Bool.false_eq_true, ite_false]
    -- The rest of the body is a part that the instances for `unsigned long` and `unsigned long long` share.
    try cxx_unfold
    exact is_unsigned_tail 64 (by decide) tb tp xs s m h hwf hlen h0 Q E hq

/-- **`x.is<bool>()`**: whether the value of the canonical `x` is 0 or 1 (`numeric_limits<bool>::digits` is 1). -/
theorem is_bool_correct (tb : Nat) (tp : List Nat) (xs : List (BitVec W)) (s : BitVec 8) (m : Mem)
    (h : bigIntAt m tb tp xs s) (hwf : WellFormed xs s) (hlen : W * xs.length < 2 ^ 64)
    (Q : Bool → Mem → Prop) (E : Exn → Mem → Prop)
    (hq : ∀ r, (r = true ↔ toInt xs s = 0 ∨ toInt xs s = 1) → Q r m) :
    wp (Cpp.yabil.bigint.BigInt.«is<bool>» (.loc tb tp)) Q E m :=
  is_unsigned_body 1 (by decide) tb tp xs s m h hwf hlen Q E (fun r hr => hq r (hr.trans (by cxx_omega)))

end IntegerInstancesProofs
