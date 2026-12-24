/-
Proofs about `math::log2` and `math::log` (libs/math/src/Math.cpp:100-137), for 64- and 32-bit limbs.

`log2` adds `std::log2` of a `double` in `[1, 2)` to `⌊log₂ number⌋`. The `double` is built from bits: the limbs from
the top one are shifted so that the bits after the leading one bit start at bit 63 of `raw_fraction` (one limb, then
the bits of the next, for 64-bit limbs; two limbs, then the bits of the third, for 32-bit limbs); `>> 12` keeps 52 of
them and the exponent of 1.0 is put above. The floating-point operations are those of the model: the conversion of
`uint64_t` to `double`, `+` and `/` are IEEE 754 rounded to nearest, `bit_cast` decodes the bits exactly, and
`std::log2` is the math library's (`Mem.math`): the computation theorems assume nothing about it, the accuracy
theorems at the end (`log2_bounds`, `log_bigint_bounds`) assume `Log2Bounded`.
-/
import Gen.Bigint
import CxxTactic
import MathProofs

open Cxx CxxStd

namespace Log2Proofs

open BigIntBasics Limbs MathProofs

/-- The bits of `remaining_part` that `math::log2` computes for the magnitude `v`: the exponent of 1.0 and the 52
bits after the leading one bit of `v`. -/
def log2Fraction (v : Nat) : Nat := 0x3ff0000000000000 + v * 2 ^ 64 / 2 ^ v.log2 % 2 ^ 64 / 2 ^ 12

/-- A product `x · 2^(64-p)` cut to 64 bits is a multiple of `2^(64-p)`. -/
theorem shift_mod (x p : Nat) (hp : p ≤ 64) : x * 2 ^ (64 - p) % 2 ^ 64 = 2 ^ (64 - p) * (x % 2 ^ p) := by
  have h64 : 2 ^ 64 = 2 ^ (64 - p) * 2 ^ p := by rw [← Nat.pow_add]; congr 1; cxx_omega
  rw [h64, Nat.mul_comm x, Nat.mul_mod_mul_left]

/-- A product `x · 2^(64-p)` cut to 64 bits, with a number `R` below `2^(64-p)` added: the low bits of the sum. -/
theorem window_mod (x p R : Nat) (hp : p < 64) (hR : R < 2 ^ (64 - p)) :
    (x * 2 ^ (64 - p) + R) % 2 ^ 64 = x * 2 ^ (64 - p) % 2 ^ 64 + R ∧
      x * 2 ^ (64 - p) % 2 ^ 64 ||| R = x * 2 ^ (64 - p) % 2 ^ 64 + R := by
  have h64 : 2 ^ 64 = 2 ^ (64 - p) * 2 ^ p := by rw [← Nat.pow_add]; congr 1; cxx_omega
  have hm := shift_mod x p (by cxx_omega)
  have hlt : x % 2 ^ p < 2 ^ p := Nat.mod_lt _ (Nat.two_pow_pos p)
  have hb : 2 ^ (64 - p) * (x % 2 ^ p) + R < 2 ^ 64 := by
    rw [h64]
    have := Nat.mul_le_mul_left (2 ^ (64 - p)) (Nat.succ_le_of_lt hlt)
    rw [Nat.mul_succ] at this
    cxx_omega
  refine ⟨?_, ?_⟩
  · have hR64 : R < 2 ^ 64 := Nat.lt_of_lt_of_le hR (Nat.pow_le_pow_right (by decide) (by cxx_omega))
    rw [Nat.add_mod, Nat.mod_eq_of_lt hR64, hm, Nat.mod_eq_of_lt hb]
  · rw [hm, ← Nat.two_pow_add_eq_or_of_lt hR]

/-- `(raw >> 12) | 0x3ff0000000000000`: the exponent of 1.0 and the 52 high bits of `raw`. -/
theorem fraction_bits (raw : BitVec 64) :
    (raw >>> 12 ||| 4607182418800017408#64).toNat = 0x3ff0000000000000 + raw.toNat / 2 ^ 12 := by
  have hlt : raw.toNat / 2 ^ 12 < 2 ^ 52 := by have := raw.isLt; cxx_omega
  rw [BitVec.toNat_or, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    show (4607182418800017408#64).toNat = 2 ^ 52 * 1023 from rfl, Nat.or_comm,
    ← Nat.two_pow_add_eq_or_of_lt hlt]

/-- The window of `math::log2` when every limb fits in it: `v · 2^64 / 2^L` for `v = x · 2^E + a`, `L = E + p`
the bit length less one, is `x · 2^(64-p) + a · 2^(64-p-E)`. -/
theorem target_fit (x a E p : Nat) (hE : E + p ≤ 64) :
    (x * 2 ^ E + a) * 2 ^ 64 / 2 ^ (E + p) = x * 2 ^ (64 - p) + a * 2 ^ (64 - p - E) := by
  have h1 : 2 ^ 64 = 2 ^ (E + p) * 2 ^ (64 - p - E) := by rw [← Nat.pow_add]; congr 1; cxx_omega
  have h2 : 2 ^ E * 2 ^ (64 - p - E) = 2 ^ (64 - p) := by rw [← Nat.pow_add]; congr 1; cxx_omega
  rw [h1, ← Nat.mul_assoc, Nat.mul_comm _ (2 ^ (E + p)), Nat.mul_assoc, Nat.mul_div_cancel_left _ (Nat.two_pow_pos _),
    Nat.add_mul, Nat.mul_assoc, h2]

/-- The window of `math::log2` when limbs are left out: for `v = (x · 2^64 + a) · 2^S + low`, `L = S + 64 + p`,
`v · 2^64 / 2^L` is `x · 2^(64-p) + a / 2^p`. -/
theorem target_cut (x a low S p : Nat) (hlow : low < 2 ^ S) (hp : p ≤ 64) :
    (low + 2 ^ S * (a + 2 ^ 64 * x)) * 2 ^ 64 / 2 ^ (S + 64 + p) = x * 2 ^ (64 - p) + a / 2 ^ p := by
  have h1 : 2 ^ (S + 64 + p) = 2 ^ S * 2 ^ p * 2 ^ 64 := by rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; cxx_omega
  rw [h1, Nat.mul_div_mul_right _ _ (Nat.two_pow_pos _), ← Nat.div_div_eq_div_mul,
    Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hlow, Nat.zero_add]
  have h2 : 2 ^ 64 * x = 2 ^ p * (x * 2 ^ (64 - p)) := by
    rw [Nat.mul_comm x, ← Nat.mul_assoc, ← Nat.pow_add]; congr 2; cxx_omega
  rw [h2, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.add_comm]

/-- Two left shifts of a 64-bit integer, as a number: the bits shifted out are lost. -/
theorem shl_shl_toNat (x : BitVec 64) (a b : Nat) : ((x <<< a) <<< b).toNat = x.toNat * 2 ^ (a + b) % 2 ^ 64 := by
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.mod_mul_mod,
    Nat.mul_assoc, ← Nat.pow_add]

/-- The cell `raw_fraction` of `math::log2` (the block `m.next`) holds `r`; the memory is `m` with the cell. -/
def CellAt (m M : Mem) (r : BitVec 64) : Prop :=
  M.read (.loc m.next []) = some (Storable.toVal r) ∧ M.next = m.next + 1 ∧ Keeps m M

/-- `uint64_t raw_fraction = 0`. -/
theorem cellAt_alloc {m : Mem} (hwf : m.wf) : CellAt m (m.allocate (Storable.toVal (0#64))) 0#64 :=
  ⟨by simp [Mem.read_loc, Mem.val_allocate], by simp, by cxx_kept⟩

/-- A store into `raw_fraction`. -/
theorem cellAt_write {m M : Mem} {r : BitVec 64} (h : CellAt m M r) (v : BitVec 64) :
    ∃ M', M.write (.loc m.next []) (Storable.toVal v) = some M' ∧ CellAt m M' v := by
  obtain ⟨hr, hn, hk⟩ := h
  obtain ⟨M', hw⟩ := Mem.write_exists M m.next [] (Storable.toVal v) _ hr
  exact ⟨M', hw, Mem.read_write_same _ _ _ _ _ hw, by rw [Mem.write_next _ _ _ _ hw, hn], hk.write hw (Nat.le_refl _)⟩

/-- What `math::log2` returns for a positive number of magnitude `v`, with the math library `lib`: `⌊log₂ v⌋`
converted to `double`, plus `std::log2` of the `double` whose bits are `log2Fraction v`. -/
def log2Result (lib : MathLibrary) (v : Nat) : CFloat FloatFormat.binary64 :=
  CFloat.add (CFloat.ofInt (v.log2 : Int))
    ⟨lib.unary .log2 FloatFormat.binary64 (FloatValue.decode FloatFormat.binary64 (log2Fraction v))⟩

/-- The end of `math::log2`, once `raw_fraction` holds `r`: `(r >> 12) | 0x3ff0000000000000`, its `bit_cast` to
`double`, `std::log2` of it plus the integer part; the cell is freed (its block number stays used: one more than in
`m`). -/
theorem log2_finish {m M : Mem} {r : BitVec 64} (v : Nat) (hC : CellAt m M r) (hv : v.log2 < 2 ^ 64)
    (hr : (r >>> 12 ||| 4607182418800017408#64).toNat = log2Fraction v) (Q : CFloat FloatFormat.binary64 → Mem → Prop)
    (hq : ∀ m', Keeps m m' → m'.next = m.next + 1 → Q (log2Result m.math v) m') :
    ∃ w, M.read (Ptr.loc m.next []) = some w ∧ ∃ a : BitVec 64, Storable.ofVal w = some a ∧ ¬(12#32).msb = true ∧
      (12#32).toNat < 64 ∧
      ∃ m3, M.write (Ptr.loc m.next []) (Storable.toVal (a >>> (12#32).toNat ||| 4607182418800017408#64)) = some m3 ∧
      ∃ w, m3.read (Ptr.loc m.next []) = some w ∧ ∃ a : BitVec 64, Storable.ofVal w = some a ∧
        FloatValue.isEncoding FloatFormat.binary64 a.toNat = true ∧ (m3.val m.next).isSome = true ∧
        Q ((CFloat.ofInt ↑(BitVec.ofNat 64 v.log2).toNat).add
          ⟨m3.math.unary MathFunction.log2 FloatFormat.binary64 (FloatValue.decode FloatFormat.binary64 a.toNat)⟩)
          (m3.deallocate m.next) := by
  obtain ⟨M3, hw, hC3⟩ := cellAt_write hC (r >>> 12 ||| 4607182418800017408#64)
  obtain ⟨hr3, hn3, hk3⟩ := hC3
  refine ⟨_, hC.1, _, Storable.ofVal_toVal _, by decide, by decide, M3, hw, _, hr3, _, Storable.ofVal_toVal _,
    by simp [FloatValue.isEncoding, FloatFormat.binary64], Mem.val_isSome_of_read hr3, ?_⟩
  rw [toNat_ofNat_lt hv, hr, hk3.math]
  exact hq _ (hk3.deallocate (Nat.le_refl _) (by cxx_omega)) (by rw [Mem.deallocate_next, hn3])

/-- The number in limbs, with its two top limbs apart. -/
theorem value_top2 (xs : List (BitVec W)) (h : 2 ≤ xs.length) :
    value xs = value (xs.take (xs.length - 2)) +
      2 ^ (W * (xs.length - 2)) * (xs[xs.length - 2].toNat + 2 ^ W * xs[xs.length - 1].toNat) ∧
    value (xs.take (xs.length - 2)) < 2 ^ (W * (xs.length - 2)) := by
  have hd : xs.drop (xs.length - 2) = [xs[xs.length - 2], xs[xs.length - 1]] := by
    rw [List.drop_eq_getElem_cons (by cxx_omega), List.drop_eq_getElem_cons (by cxx_omega), List.drop_of_length_le (by cxx_omega)]
    have e : xs.length - 2 + 1 = xs.length - 1 := by cxx_omega
    simp only [e]
  have hk : (xs.take (xs.length - 2)).length = xs.length - 2 := List.length_take_of_le (by cxx_omega)
  have := congrArg value (List.take_append_drop (xs.length - 2) xs)
  rw [value_append, hd, hk] at this
  refine ⟨?_, by have := value_lt (xs.take (xs.length - 2)); rwa [hk] at this⟩
  rw [← this]
  simp [value]

/-- The number in limbs, with its three top limbs apart. -/
theorem value_top3 (xs : List (BitVec W)) (h : 3 ≤ xs.length) :
    value xs = value (xs.take (xs.length - 3)) + 2 ^ (W * (xs.length - 3)) *
      (xs[xs.length - 3].toNat + 2 ^ W * (xs[xs.length - 2].toNat + 2 ^ W * xs[xs.length - 1].toNat)) ∧
    value (xs.take (xs.length - 3)) < 2 ^ (W * (xs.length - 3)) := by
  have hd : xs.drop (xs.length - 3) = [xs[xs.length - 3], xs[xs.length - 2], xs[xs.length - 1]] := by
    rw [List.drop_eq_getElem_cons (by cxx_omega), List.drop_eq_getElem_cons (by cxx_omega),
      List.drop_eq_getElem_cons (by cxx_omega), List.drop_of_length_le (by cxx_omega)]
    have e1 : xs.length - 3 + 1 = xs.length - 2 := by cxx_omega
    have e2 : xs.length - 2 + 1 = xs.length - 1 := by cxx_omega
    simp only [e1, e2]
  have hk : (xs.take (xs.length - 3)).length = xs.length - 3 := List.length_take_of_le (by cxx_omega)
  have := congrArg value (List.take_append_drop (xs.length - 3) xs)
  rw [value_append, hd, hk] at this
  refine ⟨?_, by have := value_lt (xs.take (xs.length - 3)); rwa [hk] at this⟩
  rw [← this]
  simp [value]

/-- Three left shifts of a 64-bit integer, as a number. -/
theorem shl3_toNat (x : BitVec 64) (a b c : Nat) :
    (((x <<< a) <<< b) <<< c).toNat = x.toNat * 2 ^ (a + b + c) % 2 ^ 64 := by
  rw [shl_shl_toNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_mul_mod, Nat.mul_assoc, ← Nat.pow_add,
    Nat.add_assoc]

/-- **`double math::log2(const BigInt &number)`** for a canonical `number`: for `number > 0`, `⌊log₂ |number|⌋`
converted to `double` (rounded), plus `std::log2` (from the math library) of the `double` whose bits are
`log2Fraction |number|` (the exponent of 1.0 and the 52 bits after the leading one), the sum rounded; the cell
`raw_fraction` is freed (the memory keeps `m`, with one more block number), no other block changes. Otherwise
`log2_int` throws `std::invalid_argument`: the exception object is the only new block and no existing block
changes. -/
theorem log2_correct (tb : Nat) (tp : List Nat) (xs : List (BitVec W)) (s : BitVec 8) (m : Mem)
    (h : bigIntAt m tb tp xs s) (hwf : WellFormed xs s) (hmwf : m.wf) (hlen : W * xs.length < 2 ^ 64)
    (Q : CFloat FloatFormat.binary64 → Mem → Prop) (E : Exn → Mem → Prop)
    (hq : 0 < toInt xs s → ∀ m', Keeps m m' → m'.next = m.next + 1 → Q (log2Result m.math (value xs)) m')
    (he : toInt xs s ≤ 0 → ∀ e m', e.type = "std::invalid_argument" → m'.wf → m'.next = m.next + 1 →
      (∀ b, b < m.next → m'.val b = m.val b) → E e m') :
    wp (Cpp.yabil.math.log2 (.loc tb tp)) Q E m := by
  unfold Cpp.yabil.math.log2
  rw [wp_bind]
  refine log2_int_correct tb tp xs s m h hwf hmwf hlen _ _ (fun hpos => ?_) he
  have hQ := hq hpos
  have h0 : xs ≠ [] := by intro h0; subst h0; simp [toInt, value] at hpos
  have hn : 0 < xs.length := List.length_pos_iff.mpr h0
  cxx_vcgen [Cpp.yabil.bigint.BigInt.raw_data]
  simp only [Ptr.field_loc]
  refine wp_vector_back h.1 (by simpa using hn) _ _ (fun d hd => ?_)
  have hA := vectorAt_arrayAt h.1 hd (by simpa using hn)
  have hi : xs.length - 1 < xs.length := by cxx_omega
  refine ⟨_, by simpa using read_offset_arrayAt hA _ hi, _, Storable.ofVal_toVal _, ?_⟩
  have hlast : xs[xs.length - 1] = xs.getLast h0 := (List.getLast_eq_getElem h0).symm
  simp only [hlast]
  have hx : xs.getLast h0 ≠ 0 := by
    intro e; apply hwf.1; rw [List.getLast?_eq_some_getLast h0, e]
  have hL := log2_val xs hwf.1 h0
  have hlogv : (value xs).log2 < 2 ^ 64 := by
    have := (xs.getLast h0).isLt
    have : (xs.getLast h0).toNat.log2 < W :=
      (Nat.log2_lt (fun h => hx (BitVec.eq_of_toNat_eq (by simpa using h)))).mpr (xs.getLast h0).isLt
    have : W * (xs.length - 1) + W = W * xs.length := by rw [← Nat.mul_succ]; congr 1; cxx_omega
    cxx_omega
  generalize xs.getLast h0 = x at hx hlast hL ⊢
  have hc := bit.countl_zero_eq x hx (by simp [W, CppType.yabil.bigint.bigint_base_t.width])
  have hpW : x.toNat.log2 < W := (Nat.log2_lt (fun h => hx (BitVec.eq_of_toNat_eq (by simpa using h)))).mpr x.isLt
  have hW : W ≤ 64 := by simp [W, CppType.yabil.bigint.bigint_base_t.width]
  generalize x.toNat.log2 = p at hc hpW hL
  generalize bit.countl_zero x = c at hc
  have hsadd : c.saddOverflow 1#32 = false := by
    simp [BitVec.saddOverflow, BitVec.toInt_eq_toNat_of_lt (show 2 * c.toNat < 2 ^ 32 by cxx_omega)]; cxx_omega
  have hssub : (c + 1#32).ssubOverflow 1#32 = false := by
    simp [BitVec.ssubOverflow, BitVec.toInt_eq_toNat_of_lt (show 2 * (c + 1#32).toNat < 2 ^ 32 by
      rw [BitVec.toNat_add]; simp; cxx_omega)]
    cxx_omega
  have hc64 : (BitVec.signExtend 64 c).toNat = W - 1 - p := by
    rw [BitVec.signExtend_eq_setWidth_of_msb_false (BitVec.msb_eq_false_iff_two_mul_lt.mpr (by cxx_omega)),
      BitVec.toNat_setWidth, hc]
    exact Nat.mod_eq_of_lt (by cxx_omega)
  have hc64' : (BitVec.signExtend 64 (c + 1#32)).toNat = W - p := by
    have hc1 : (c + 1#32).toNat = W - p := by
      rw [BitVec.toNat_add, hc, show (1#32).toNat = 1 from rfl]; cxx_omega
    rw [BitVec.signExtend_eq_setWidth_of_msb_false (BitVec.msb_eq_false_iff_two_mul_lt.mpr (by cxx_omega)),
      BitVec.toNat_setWidth, hc1]
    exact Nat.mod_eq_of_lt (by cxx_omega)
  refine ⟨hsadd, ?_⟩
  have hC0 := cellAt_alloc hmwf (m := m)
  have hv0 := vectorAt_frame h.1 hmwf hC0.2.2.val
  have hl := vectorAt_length_lt h.1
  simp only [List.length_map] at hl
  have hnb : (BitVec.ofNat 64 xs.length).toNat = xs.length := toNat_ofNat_lt hl
  have hu0 : (0#64).ult (BitVec.ofNat 64 xs.length) = true := by simp [BitVec.ult, hnb]; cxx_omega
  rw [wp_forever_step]
  rw [ite_eq_left (by decide), wp_bind]
  rw [wp_vector_size hv0]
  rw [ite_eq_right (by simp [hu0]), wp_bind, wp_vector_size hv0]
  have hi0 : (BitVec.ofNat 64 (xs.map Storable.toVal).length - 1#64 - 0#64).toNat = xs.length - 1 := by
    rw [List.length_map, BitVec.sub_zero, BitVec.toNat_sub, hnb, show (1#64).toNat = 1 from rfl]; cxx_omega
  rw [wp_bind]
  refine wp_vector_index hv0 _ (by rw [hi0, List.length_map]; cxx_omega) _ _ (fun d0 hd0 => ?_)
  have hA0 := vectorAt_arrayAt hv0 hd0 (by simpa using hn)
  rw [hi0, wp_bind, wp_load]
  refine ⟨_, read_offset_arrayAt hA0 _ hi, _, Storable.ofVal_toVal _, ?_⟩
  rw [hlast]
  simp only [wp_bind, Cxx.wp_site, wp_ssub, wp_shiftAmount, wp_load, wp_store, wp_pure, BitVec.add_sub_cancel, hc64]
  first
  | -- 64-bit limbs: one limb in the loop, then the bits of the next limb.
    have hW64 : W = 64 := rfl
    obtain ⟨M1, hw1, hC1⟩ := cellAt_write hC0 (0#64 ||| x <<< (W - 1 - p) <<< (1#64).toNat <<<
      (64#64 - (0#64 + 1#64) * 64#64).toNat)
    refine ⟨hssub, by simp, by cxx_omega, by simp, by decide, by simp, by decide, _, hC0.1, _, Storable.ofVal_toVal _,
      M1, hw1, ?_⟩
    rw [wp_forever_step, ite_eq_right (by decide), wp_pure]
    dsimp only
    have hv1 := vectorAt_frame h.1 hmwf hC1.2.2.val
    rw [wp_vector_size hv1]
    have hr1 : (0#64 ||| x <<< (W - 1 - p) <<< (1#64).toNat <<< (64#64 - (0#64 + 1#64) * 64#64).toNat).toNat =
        x.toNat * 2 ^ (64 - p) % 2 ^ 64 := by
      rw [BitVec.zero_or, show (1#64).toNat = 1 from rfl, show (64#64 - (0#64 + 1#64) * 64#64).toNat = 0 from rfl,
        BitVec.shiftLeft_zero, shl_shl_toNat]
      congr 3; cxx_omega
    generalize (0#64 ||| x <<< (W - 1 - p) <<< (1#64).toNat <<< (64#64 - (0#64 + 1#64) * 64#64).toNat) = r1
      at hC1 hr1 ⊢
    have hn1 : (BitVec.ofNat 64 (xs.map Storable.toVal).length).toNat = xs.length := by
      rw [List.length_map]; exact hnb
    have hp64 : (64#64 - BitVec.signExtend 64 (c + 1#32)).toNat = p := by
      rw [BitVec.toNat_sub, hc64', show (64#64).toNat = 64 from rfl]; cxx_omega
    have hRp : ∀ y : BitVec W, y.toNat / 2 ^ p < 2 ^ (64 - p) := fun y => by
      have := y.isLt
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, show 64 - p + p = W by cxx_omega]
      exact this
    refine ⟨fun h2 => ?_, fun h1 => ?_⟩
    · have h2' : 1 < xs.length := by
        simp only [BitVec.ult, hn1, show (0#64 + 1#64).toNat = 1 from rfl, decide_eq_true_eq] at h2; exact h2
      rw [wp_vector_size hv1]
      have hi1 : (BitVec.ofNat 64 (xs.map Storable.toVal).length - 1#64 - (0#64 + 1#64)).toNat = xs.length - 2 := by
        rw [List.length_map, BitVec.toNat_sub, BitVec.toNat_sub, hnb, show (1#64).toNat = 1 from rfl,
          show (0#64 + 1#64).toNat = 1 from rfl]; cxx_omega
      refine wp_vector_index hv1 _ (by rw [hi1, List.length_map]; cxx_omega) _ _ (fun d1 hd1 => ?_)
      have hA1 := vectorAt_arrayAt hv1 hd1 (by simpa using hn)
      rw [hi1, hp64]
      obtain ⟨M2, hw2, hC2⟩ := cellAt_write hC1 (r1 ||| xs[xs.length - 2] >>> p)
      refine ⟨_, read_offset_arrayAt hA1 _ (by cxx_omega), _, Storable.ofVal_toVal _, by simp, by cxx_omega, _, hC1.1, _,
        Storable.ofVal_toVal _, M2, hw2, log2_finish (value xs) hC2 hlogv ?_ Q hQ⟩
      obtain ⟨hv2, hlow⟩ := value_top2 xs (by cxx_omega)
      rw [fraction_bits, log2Fraction, BitVec.toNat_or, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hr1,
        (window_mod x.toNat p _ (by cxx_omega) (hRp _)).2]
      rw [hL, hv2, hlast, show W * (xs.length - 1) = W * (xs.length - 2) + 64 from
        (show W * (xs.length - 1) = W * (xs.length - 2) + W by rw [← Nat.mul_succ]; congr 1; cxx_omega)]
      have ht : (value (xs.take (xs.length - 2)) + 2 ^ (W * (xs.length - 2)) * (xs[xs.length - 2].toNat +
          2 ^ W * x.toNat)) * 2 ^ 64 / 2 ^ (W * (xs.length - 2) + 64 + p) =
          x.toNat * 2 ^ (64 - p) + xs[xs.length - 2].toNat / 2 ^ p :=
        target_cut x.toNat (xs[xs.length - 2]).toNat (value (xs.take (xs.length - 2))) (W * (xs.length - 2)) p
          hlow (by cxx_omega)
      rw [ht, (window_mod x.toNat p _ (by cxx_omega) (hRp _)).1]
    · have h1' : xs.length = 1 := by
        simp only [BitVec.ult, hn1, show (0#64 + 1#64).toNat = 1 from rfl, decide_eq_true_eq] at h1; cxx_omega
      refine log2_finish (value xs) hC1 hlogv ?_ Q hQ
      have hxs : xs = [x] := by
        rw [← hlast]; apply List.ext_getElem (by simp [h1']); intro i hi1 hi2; simp at hi2; subst hi2; simp [h1']
      rw [fraction_bits, log2Fraction, hr1, hL, h1', hxs, value_singleton]
      have := target_fit x.toNat 0 0 p (by cxx_omega)
      simp only [Nat.pow_zero, Nat.mul_one, Nat.add_zero, Nat.zero_add, Nat.zero_mul] at this
      rw [Nat.mul_zero, Nat.zero_add, this]
  | -- 32-bit limbs: two limbs in the loop, then the bits of the third.
    have hW32 : W = 32 := rfl
    obtain ⟨M1, hw1, hC1⟩ := cellAt_write hC0 (0#64 ||| BitVec.setWidth 64 x <<< (W - 1 - p) <<< (1#64).toNat <<<
      (64#64 - (0#64 + 1#64) * 32#64).toNat)
    refine ⟨hssub, by simp, by cxx_omega, by simp, by decide, by simp, by decide, _, hC0.1, _, Storable.ofVal_toVal _,
      M1, hw1, ?_⟩
    have hr1 : (0#64 ||| BitVec.setWidth 64 x <<< (W - 1 - p) <<< (1#64).toNat <<<
        (64#64 - (0#64 + 1#64) * 32#64).toNat).toNat = x.toNat * 2 ^ (64 - p) % 2 ^ 64 := by
      rw [BitVec.zero_or, show (1#64).toNat = 1 from rfl, show (64#64 - (0#64 + 1#64) * 32#64).toNat = 32 from rfl,
        shl3_toNat, BitVec.toNat_setWidth_of_le (by decide)]
      congr 3; cxx_omega
    generalize (0#64 ||| BitVec.setWidth 64 x <<< (W - 1 - p) <<< (1#64).toNat <<<
      (64#64 - (0#64 + 1#64) * 32#64).toNat) = r1 at hC1 hr1 ⊢
    have hv1 := vectorAt_frame h.1 hmwf hC1.2.2.val
    have hn1 : (BitVec.ofNat 64 (xs.map Storable.toVal).length).toNat = xs.length := by
      rw [List.length_map]; exact hnb
    have hp32 : (32#64 - BitVec.signExtend 64 (c + 1#32)).toNat = p := by
      rw [BitVec.toNat_sub, hc64', show (32#64).toNat = 32 from rfl]; cxx_omega
    have hlt : ∀ y : BitVec W, y.toNat * 2 ^ (64 - p - W) < 2 ^ (64 - p) := fun y => by
      have := y.isLt
      have e : 2 ^ (64 - p) = 2 ^ W * 2 ^ (64 - p - W) := by rw [← Nat.pow_add]; congr 1; cxx_omega
      rw [e]; exact Nat.mul_lt_mul_of_pos_right this (Nat.two_pow_pos _)
    -- The second iteration: a second limb, or the end.
    rw [wp_forever_step, ite_eq_left (by decide), wp_bind, wp_vector_size hv1]
    by_cases h1 : xs.length = 1
    · have hu : (0#64 + 1#64).ult (BitVec.ofNat 64 (xs.map Storable.toVal).length) = false := by
        rw [BitVec.ult, hn1, show (0#64 + 1#64).toNat = 1 from rfl]; exact decide_eq_false (by cxx_omega)
      rw [ite_eq_left hu, wp_pure]
      dsimp only
      rw [wp_vector_size hv1]
      refine ⟨fun h => absurd h (by rw [hu]; decide), fun _ => log2_finish (value xs) hC1 hlogv ?_ Q hQ⟩
      have hxs : xs = [x] := by
        rw [← hlast]; apply List.ext_getElem (by simp [h1]); intro i hi1 hi2; simp at hi2; subst hi2; simp [h1]
      rw [fraction_bits, log2Fraction, hr1, hL, h1, hxs, value_singleton]
      have := target_fit x.toNat 0 0 p (by cxx_omega)
      simp only [Nat.pow_zero, Nat.mul_one, Nat.add_zero, Nat.zero_add, Nat.zero_mul] at this
      rw [Nat.mul_zero, Nat.zero_add, this]
    have hu : (0#64 + 1#64).ult (BitVec.ofNat 64 (xs.map Storable.toVal).length) = true := by
      rw [BitVec.ult, hn1, show (0#64 + 1#64).toNat = 1 from rfl]; exact decide_eq_true (by cxx_omega)
    rw [ite_eq_right (by rw [hu]; decide), wp_bind, wp_vector_size hv1, wp_bind]
    have hi1 : (BitVec.ofNat 64 (xs.map Storable.toVal).length - 1#64 - (0#64 + 1#64)).toNat = xs.length - 2 := by
      rw [List.length_map, BitVec.toNat_sub, BitVec.toNat_sub, hnb, show (1#64).toNat = 1 from rfl,
        show (0#64 + 1#64).toNat = 1 from rfl]; cxx_omega
    refine wp_vector_index hv1 _ (by rw [hi1, List.length_map]; cxx_omega) _ _ (fun d1 hd1 => ?_)
    have hA1 := vectorAt_arrayAt hv1 hd1 (by simpa using hn)
    rw [hi1, wp_bind, wp_load]
    refine ⟨_, read_offset_arrayAt hA1 _ (by cxx_omega), _, Storable.ofVal_toVal _, ?_⟩
    simp only [wp_bind, Cxx.wp_site, wp_ssub, wp_shiftAmount, wp_load, wp_store, wp_pure, BitVec.add_sub_cancel, hc64]
    obtain ⟨M2, hw2, hC2⟩ := cellAt_write hC1 (r1 ||| BitVec.setWidth 64 xs[xs.length - 2] <<< (W - 1 - p) <<<
      (1#64).toNat <<< (64#64 - (0#64 + 1#64 + 1#64) * 32#64).toNat)
    refine ⟨hssub, by simp, by cxx_omega, by simp, by decide, by simp, by decide, _, hC1.1, _, Storable.ofVal_toVal _,
      M2, hw2, ?_⟩
    have hr2 : (r1 ||| BitVec.setWidth 64 xs[xs.length - 2] <<< (W - 1 - p) <<< (1#64).toNat <<<
        (64#64 - (0#64 + 1#64 + 1#64) * 32#64).toNat).toNat =
        x.toNat * 2 ^ (64 - p) % 2 ^ 64 + xs[xs.length - 2].toNat * 2 ^ (64 - p - W) := by
      rw [BitVec.toNat_or, hr1, show (1#64).toNat = 1 from rfl,
        show (64#64 - (0#64 + 1#64 + 1#64) * 32#64).toNat = 0 from rfl, shl3_toNat,
        BitVec.toNat_setWidth_of_le (by decide), show W - 1 - p + 1 + 0 = 64 - p - W by cxx_omega,
        Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (hlt _) (Nat.pow_le_pow_right (by decide) (by cxx_omega))),
        (window_mod x.toNat p _ (by cxx_omega) (hlt _)).2]
    generalize (r1 ||| BitVec.setWidth 64 xs[xs.length - 2] <<< (W - 1 - p) <<< (1#64).toNat <<<
      (64#64 - (0#64 + 1#64 + 1#64) * 32#64).toNat) = r2 at hC2 hr2 ⊢
    have hv2 := vectorAt_frame h.1 hmwf hC2.2.2.val
    -- The third iteration ends the loop.
    rw [wp_forever_step, ite_eq_right (by decide), wp_pure]
    dsimp only
    rw [wp_vector_size hv2]
    by_cases h2 : xs.length = 2
    · have hu2 : (0#64 + 1#64 + 1#64).ult (BitVec.ofNat 64 (xs.map Storable.toVal).length) = false := by
        rw [BitVec.ult, hn1, show (0#64 + 1#64 + 1#64).toNat = 2 from rfl]; exact decide_eq_false (by cxx_omega)
      refine ⟨fun h => absurd h (by rw [hu2]; decide), fun _ => log2_finish (value xs) hC2 hlogv ?_ Q hQ⟩
      obtain ⟨hv, hlow⟩ := value_top2 xs (by cxx_omega)
      have h0' : W * (xs.length - 2) = 0 := by rw [h2, Nat.sub_self, Nat.mul_zero]
      rw [h0', Nat.pow_zero, Nat.one_mul] at hv
      rw [h0', Nat.pow_zero] at hlow
      have hv' : value xs = x.toNat * 2 ^ W + xs[xs.length - 2].toNat := by
        rw [hv, hlast, Nat.mul_comm x.toNat]; cxx_omega
      have hL' : (value xs).log2 = W + p := by rw [hL, h2, show 2 - 1 = 1 from rfl, Nat.mul_one]
      rw [fraction_bits, log2Fraction, hr2, hL', hv', target_fit _ _ W p (by cxx_omega),
        (window_mod x.toNat p _ (by cxx_omega) (hlt _)).1]
    have hu2 : (0#64 + 1#64 + 1#64).ult (BitVec.ofNat 64 (xs.map Storable.toVal).length) = true := by
      rw [BitVec.ult, hn1, show (0#64 + 1#64 + 1#64).toNat = 2 from rfl]; exact decide_eq_true (by cxx_omega)
    refine ⟨fun _ => ?_, fun h => absurd hu2 h⟩
    rw [wp_vector_size hv2]
    have hi2 : (BitVec.ofNat 64 (xs.map Storable.toVal).length - 1#64 - (0#64 + 1#64 + 1#64)).toNat =
        xs.length - 3 := by
      rw [List.length_map, BitVec.toNat_sub, BitVec.toNat_sub, hnb, show (1#64).toNat = 1 from rfl,
        show (0#64 + 1#64 + 1#64).toNat = 2 from rfl]; cxx_omega
    refine wp_vector_index hv2 _ (by rw [hi2, List.length_map]; cxx_omega) _ _ (fun d2 hd2 => ?_)
    have hA2 := vectorAt_arrayAt hv2 hd2 (by simpa using hn)
    rw [hi2, hp32]
    obtain ⟨M3, hw3, hC3⟩ := cellAt_write hC2 (r2 ||| BitVec.setWidth 64 xs[xs.length - 3] >>> p)
    refine ⟨_, read_offset_arrayAt hA2 _ (by cxx_omega), _, Storable.ofVal_toVal _, by simp, by cxx_omega, _, hC2.1, _,
      Storable.ofVal_toVal _, M3, hw3, log2_finish (value xs) hC3 hlogv ?_ Q hQ⟩
    obtain ⟨hv, hlow⟩ := value_top3 xs (by cxx_omega)
    have hz := (xs[xs.length - 3]).isLt
    have hy := (xs[xs.length - 2]).isLt
    have hzp : xs[xs.length - 3].toNat / 2 ^ p < 2 ^ (64 - p - W) := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, show 64 - p - W + p = W by cxx_omega]; exact hz
    -- The bits of `raw_fraction`: `x`'s below its top bit, then `y`'s, then the top of `z`'s.
    have hr3 : (r2 ||| BitVec.setWidth 64 xs[xs.length - 3] >>> p).toNat = x.toNat * 2 ^ (64 - p) % 2 ^ 64 +
        (xs[xs.length - 2].toNat * 2 ^ (64 - p - W) + xs[xs.length - 3].toNat / 2 ^ p) := by
      have e : 2 ^ (64 - p) = 2 ^ (64 - p - W) * 2 ^ W := by rw [← Nat.pow_add]; congr 1; cxx_omega
      have hA : x.toNat * 2 ^ (64 - p) % 2 ^ 64 + xs[xs.length - 2].toNat * 2 ^ (64 - p - W) =
          2 ^ (64 - p - W) * (2 ^ W * (x.toNat % 2 ^ p) + xs[xs.length - 2].toNat) := by
        rw [shift_mod _ _ (by cxx_omega), e, Nat.mul_add, Nat.mul_assoc, Nat.mul_comm (xs[xs.length - 2].toNat)]
      rw [BitVec.toNat_or, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_setWidth_of_le (by decide),
        hr2, hA, ← Nat.two_pow_add_eq_or_of_lt hzp, ← Nat.add_assoc, hA]
    have hR : (xs[xs.length - 2].toNat * 2 ^ W + xs[xs.length - 3].toNat) / 2 ^ p =
        xs[xs.length - 2].toNat * 2 ^ (64 - p - W) + xs[xs.length - 3].toNat / 2 ^ p := by
      have e : xs[xs.length - 2].toNat * 2 ^ W = 2 ^ p * (xs[xs.length - 2].toNat * 2 ^ (64 - p - W)) := by
        rw [Nat.mul_comm (2 ^ p), Nat.mul_assoc, ← Nat.pow_add]; congr 2; cxx_omega
      rw [e, Nat.mul_add_div (Nat.two_pow_pos _)]
    have hRlt : (xs[xs.length - 2].toNat * 2 ^ W + xs[xs.length - 3].toNat) / 2 ^ p < 2 ^ (64 - p) := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, show 64 - p + p = W + W by cxx_omega, Nat.pow_add]
      have := Nat.mul_le_mul_right (2 ^ W) (Nat.succ_le_of_lt hy)
      rw [Nat.succ_mul] at this
      cxx_omega
    have hv' : value xs = value (xs.take (xs.length - 3)) + 2 ^ (W * (xs.length - 3)) *
        ((xs[xs.length - 2].toNat * 2 ^ W + xs[xs.length - 3].toNat) + 2 ^ 64 * x.toNat) := by
      rw [hv, hlast, show (2 : Nat) ^ 64 = 2 ^ W * 2 ^ W from (by rw [← Nat.pow_add]; congr 1),
        Nat.mul_add (2 ^ W), ← Nat.mul_assoc]
      congr 2
      rw [Nat.mul_comm (xs[xs.length - 2]).toNat]; cxx_omega
    rw [fraction_bits, log2Fraction, hr3, hL, hv', show W * (xs.length - 1) = W * (xs.length - 3) + 64 from
      (show W * (xs.length - 1) = W * (xs.length - 3) + (W + W) by
        rw [← Nat.mul_two, ← Nat.mul_add]; congr 1; cxx_omega),
      target_cut _ _ _ _ p hlow (by cxx_omega), hR, (window_mod x.toNat p _ (by cxx_omega) (hR ▸ hRlt)).1]

/-- **`double math::log(const BigInt &number, const BigInt &base)`** for canonical `number` and `base`: for both
positive, `log2(number) / log2(base)` (the quotient rounded; the memory keeps `m`, with two more block numbers, the
freed cells of the two `log2`); otherwise `log2_int` throws `std::invalid_argument`, for `number` first: the exception
object is the one new block after `m` (for `number`) or after the freed cell of `log2(number)` (for `base`), and the
blocks below `m.next` keep their values. -/
theorem log_bigint_correct (tb : Nat) (tp : List Nat) (xs : List (BitVec W)) (s : BitVec 8) (ob : Nat)
    (op : List Nat) (ys : List (BitVec W)) (t : BitVec 8) (m : Mem) (hx : bigIntAt m tb tp xs s)
    (hwx : WellFormed xs s) (hy : bigIntAt m ob op ys t) (hwy : WellFormed ys t) (hmwf : m.wf)
    (hlx : W * xs.length < 2 ^ 64) (hly : W * ys.length < 2 ^ 64)
    (Q : CFloat FloatFormat.binary64 → Mem → Prop) (E : Exn → Mem → Prop)
    (hq : 0 < toInt xs s → 0 < toInt ys t → ∀ m', Keeps m m' → m'.next = m.next + 2 →
      Q (CFloat.div (log2Result m.math (value xs)) (log2Result m.math (value ys))) m')
    (he : ¬(0 < toInt xs s ∧ 0 < toInt ys t) → ∀ e m', e.type = "std::invalid_argument" → m'.wf →
      m'.next = (if 0 < toInt xs s then m.next + 2 else m.next + 1) → (∀ b, b < m.next → m'.val b = m.val b) →
      E e m') :
    wp (Cpp.yabil.math.«log(const yabil::bigint::BigInt &, const yabil::bigint::BigInt &)» (.loc tb tp) (.loc ob op))
      Q E m := by
  unfold Cpp.yabil.math.«log(const yabil::bigint::BigInt &, const yabil::bigint::BigInt &)»
  rw [wp_bind]
  refine log2_correct tb tp xs s m hx hwx hmwf hlx _ _ (fun hpx m1 hk1 hn1 => ?_)
    (fun hnx e m' ht hw' hn' hv' => he (fun h => by cxx_omega) e m' ht hw'
      (by rw [if_neg (by cxx_omega)]; exact hn') hv')
  have hy1 : bigIntAt m1 ob op ys t := bigIntAt_keeps hy hmwf hk1
  rw [wp_bind]
  refine log2_correct ob op ys t m1 hy1 hwy hk1.wf hly _ _ (fun hpy m2 hk2 hn2 => ?_)
    (fun hny e m' ht hw' hn' hv' => he (fun h => by cxx_omega) e m' ht hw' (by rw [if_pos hpx, hn', hn1])
      (fun b hb => by rw [hv' b (by cxx_omega), hk1.val b hb]))
  rw [wp_pure, hk1.math]
  exact hq hpx hpy m2 (hk1.trans hk2) (by rw [hn2, hn1])

/-- **`double math::log(const BigInt &number, double base)`** for a canonical `number`: for `number > 0`,
`log2(number) / std::log2(base)` (the quotient rounded; `std::log2` from the math library; the memory keeps `m`,
with one more block number, the freed cell of `log2`); otherwise `log2_int` throws `std::invalid_argument`: the
exception object is the only new block and no existing block changes. -/
theorem log_double_correct (tb : Nat) (tp : List Nat) (xs : List (BitVec W)) (s : BitVec 8)
    (base : CFloat FloatFormat.binary64) (m : Mem) (hx : bigIntAt m tb tp xs s) (hwx : WellFormed xs s)
    (hmwf : m.wf) (hlx : W * xs.length < 2 ^ 64) (Q : CFloat FloatFormat.binary64 → Mem → Prop)
    (E : Exn → Mem → Prop)
    (hq : 0 < toInt xs s → ∀ m', Keeps m m' → m'.next = m.next + 1 →
      Q (CFloat.div (log2Result m.math (value xs)) ⟨m.math.unary .log2 FloatFormat.binary64 base.val⟩) m')
    (he : toInt xs s ≤ 0 → ∀ e m', e.type = "std::invalid_argument" → m'.wf → m'.next = m.next + 1 →
      (∀ b, b < m.next → m'.val b = m.val b) → E e m') :
    wp (Cpp.yabil.math.«log(const yabil::bigint::BigInt &, double)» (.loc tb tp) base) Q E m := by
  unfold Cpp.yabil.math.«log(const yabil::bigint::BigInt &, double)»
  rw [wp_bind]
  refine log2_correct tb tp xs s m hx hwx hmwf hlx _ _ (fun hpx m1 hk1 hn1 => ?_) he
  rw [wp_bind, wp_libm, wp_pure, hk1.math]
  exact hq hpx m1 hk1 hn1

/-! ## Accuracy

What the `double`s of `math::log2` are, beyond the computation: the argument of `std::log2` (`log2Fraction_value`), and,
for a math library meeting `Log2Bounded`, bounds on the results of `math::log2` and `math::log`. -/

/-- The significand of the `double` that `math::log2` passes to `std::log2` for the magnitude `v`: the 53 high bits
of `v`, `⌊v · 2^52 / 2^L⌋` for `L = ⌊log₂ v⌋`. -/
def log2Significand (v : Nat) : Nat := v * 2 ^ 52 / 2 ^ v.log2

/-- For `v > 0` and `L = ⌊log₂ v⌋`: the significand `S` has 53 bits (`2^52 ≤ S < 2^53`) and is `v · 2^52 / 2^L`
rounded down (`S · 2^L ≤ v · 2^52 < (S + 1) · 2^L`). -/
theorem log2Significand_bounds (v : Nat) (hv : 0 < v) :
    2 ^ 52 ≤ log2Significand v ∧ log2Significand v < 2 ^ 53 ∧
      log2Significand v * 2 ^ v.log2 ≤ v * 2 ^ 52 ∧ v * 2 ^ 52 < (log2Significand v + 1) * 2 ^ v.log2 := by
  have hlo := Nat.log2_self_le (Nat.pos_iff_ne_zero.mp hv)
  have hhi := Nat.lt_log2_self (n := v)
  have hP := Nat.two_pow_pos v.log2
  unfold log2Significand
  generalize v.log2 = L at hlo hhi hP
  have hdm := Nat.div_add_mod (v * 2 ^ 52) (2 ^ L)
  have hml := Nat.mod_lt (v * 2 ^ 52) hP
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Nat.le_div_iff_mul_le hP, Nat.mul_comm]; exact Nat.mul_le_mul_right _ hlo
  · rw [Nat.div_lt_iff_lt_mul hP, show 2 ^ 53 * 2 ^ L = 2 ^ (L + 1) * 2 ^ 52 by
      rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; cxx_omega]
    exact Nat.mul_lt_mul_of_pos_right hhi (Nat.two_pow_pos _)
  · exact Nat.div_mul_le_self _ _
  · rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (_ / _)]; cxx_omega

/-- For `v > 0`, the bits `log2Fraction v` are the exponent of 1.0 and the 52 bits of the significand below its
leading one. -/
theorem log2Fraction_eq (v : Nat) (hv : 0 < v) :
    log2Fraction v = 0x3ff0000000000000 + (log2Significand v - 2 ^ 52) := by
  have ⟨h1, h2, _, _⟩ := log2Significand_bounds v hv
  have ht : v * 2 ^ 64 / 2 ^ v.log2 / 2 ^ 12 = log2Significand v := by
    rw [Nat.div_div_eq_div_mul, show v * 2 ^ 64 = v * 2 ^ 52 * 2 ^ 12 by
      rw [Nat.mul_assoc, ← Nat.pow_add], Nat.mul_div_mul_right _ _ (Nat.two_pow_pos _)]; rfl
  unfold log2Fraction
  generalize v * 2 ^ 64 / 2 ^ v.log2 = t at ht
  generalize log2Significand v = S at h1 h2 ht
  cxx_omega

/-- When `v` has at most 53 significant bits (`2^(L-52)` divides `v`, `L = ⌊log₂ v⌋`; always for `L ≤ 52`), the
significand is exactly `v · 2^52 / 2^L`. -/
theorem log2Significand_exact (v : Nat) (h : v % 2 ^ (v.log2 - 52) = 0) :
    log2Significand v * 2 ^ v.log2 = v * 2 ^ 52 := by
  unfold log2Significand
  apply Nat.div_mul_cancel
  generalize v.log2 = L at h
  obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero h
  have : v * 2 ^ 52 = q * 2 ^ (L - 52 + 52) := by rw [hq, Nat.pow_add]; ac_rfl
  rw [this]
  exact Nat.dvd_mul_left_of_dvd (Nat.pow_dvd_pow 2 (by cxx_omega)) q

/-- The `double` with the exponent of 1.0 and the fraction bits `F < 2^52`: `(2^52 + F) / 2^52`. -/
theorem decode_one_bits (F : Nat) (hF : F < 2 ^ 52) :
    FloatValue.decode FloatFormat.binary64 (0x3ff0000000000000 + F) =
      .finite false (((F + 2 ^ 52 : Nat) : Rat) / 2 ^ 52) := by
  have h1 : (0x3ff0000000000000 + F) % 2 ^ 52 = F := by cxx_omega
  have h2 : (0x3ff0000000000000 + F) / 2 ^ 52 % 2 ^ 11 = 1023 := by cxx_omega
  have h3 : (0x3ff0000000000000 + F) / 2 ^ 63 % 2 = 0 := by cxx_omega
  simp [FloatValue.decode, FloatFormat.binary64, FloatFormat.fractionBits, FloatFormat.emax, h1, h2, h3]
  rw [show (-52 : Int) = -((51 + 1 : Nat) : Int) from rfl, pow2_negSucc, Rat.div_def]
  push_cast
  rfl

/-- **The argument of `std::log2` in `math::log2`**, for `v > 0` and `L = ⌊log₂ v⌋`: the bits `log2Fraction v` decode
to a finite positive `double` `r` with `1 ≤ r < 2` and `r · 2^L ≤ v < (r + 2^-52) · 2^L` (`v / 2^L` truncated to 52
fraction bits), and `r · 2^L = v` when `2^(L-52)` divides `v` (`v` has at most 53 significant bits). -/
theorem log2Fraction_value (v : Nat) (hv : 0 < v) :
    ∃ r : Rat, FloatValue.decode FloatFormat.binary64 (log2Fraction v) = .finite false r ∧ 1 ≤ r ∧ r < 2 ∧
      r * 2 ^ v.log2 ≤ v ∧ (v : Rat) < (r + 1 / 2 ^ 52) * 2 ^ v.log2 ∧
      (v % 2 ^ (v.log2 - 52) = 0 → r * 2 ^ v.log2 = v) := by
  have ⟨h1, h2, h3, h4⟩ := log2Significand_bounds v hv
  refine ⟨(log2Significand v : Rat) / 2 ^ 52, ?_, ?_, ?_, ?_, ?_, fun h => ?_⟩
  · rw [log2Fraction_eq v hv, decode_one_bits _ (by cxx_omega), Nat.sub_add_cancel h1]
  · have : ((2 ^ 52 : Nat) : Rat) ≤ log2Significand v := by exact_mod_cast h1
    push_cast at this; grind
  · have : (log2Significand v : Rat) < ((2 ^ 53 : Nat) : Rat) := by exact_mod_cast h2
    push_cast at this; grind
  · have : ((log2Significand v * 2 ^ v.log2 : Nat) : Rat) ≤ ((v * 2 ^ 52 : Nat) : Rat) := by exact_mod_cast h3
    push_cast at this; grind
  · have : ((v * 2 ^ 52 : Nat) : Rat) < (((log2Significand v + 1) * 2 ^ v.log2 : Nat) : Rat) := by exact_mod_cast h4
    push_cast at this; grind
  · have := congrArg (fun n : Nat => (n : Rat)) (log2Significand_exact v h)
    push_cast at this; grind

/-- For a power of two, the argument of `std::log2` is `+1.0`. -/
theorem log2Fraction_two_pow (k : Nat) :
    FloatValue.decode FloatFormat.binary64 (log2Fraction (2 ^ k)) = .finite false 1 := by
  have hS : log2Significand (2 ^ k) = 2 ^ 52 := by
    unfold log2Significand
    rw [Nat.log2_two_pow, Nat.mul_comm, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
  rw [log2Fraction_eq _ (Nat.two_pow_pos _), hS, Nat.sub_self, decode_one_bits 0 (by decide)]
  congr 1
  push_cast
  grind

/-- Hypotheses on the math library's `std::log2` for `double`, the ones the accuracy theorems below assume: `log2(+1)`
is `+0` (C Annex F, F.10.3.10), and for every `double` `x` in `[1, 2)` (`M / 2^52`, `2^52 ≤ M < 2^53`) `log2(x)` is
finite, not negative and at most 1 (positive sign, any rational value; a correctly rounded or faithful `log2` meets it,
since `log2` is in `[0, 1)` there and 0 and 1 are `double`s). `chordLibrary_log2Bounded` shows a library that meets
them. -/
structure Log2Bounded (lib : MathLibrary) : Prop where
  /-- `log2(+1) = +0`. -/
  one : lib.unary .log2 FloatFormat.binary64 (.finite false 1) = .finite false 0
  /-- `log2(x)` is a finite `+y`, `0 ≤ y ≤ 1`, for every `double` `x = M / 2^52` in `[1, 2)`. -/
  unit : ∀ M : Nat, 2 ^ 52 ≤ M → M < 2 ^ 53 → ∃ y : Rat,
    lib.unary .log2 FloatFormat.binary64 (.finite false ((M : Rat) / 2 ^ 52)) = .finite false y ∧ 0 ≤ y ∧ y ≤ 1

/-- A math library that meets `Log2Bounded`: `log2(x) = x - 1` for a positive finite `x` (the chord of `log2` on
`[1, 2]`), NaN otherwise and for the other functions. -/
def chordLibrary : MathLibrary where
  unary fn _ x := match fn, x with
    | .log2, .finite false r => .finite false (r - 1)
    | _, _ => .nan
  binary _ _ _ _ := .nan

/-- The hypotheses `Log2Bounded` are not contradictory: `chordLibrary` meets them. -/
theorem chordLibrary_log2Bounded : Log2Bounded chordLibrary where
  one := by simp only [chordLibrary, Rat.sub_self]
  unit M h1 h2 := by
    refine ⟨(M : Rat) / 2 ^ 52 - 1, rfl, ?_, ?_⟩
    · have : ((2 ^ 52 : Nat) : Rat) ≤ M := by exact_mod_cast h1
      push_cast at this; grind
    · have : (M : Rat) < ((2 ^ 53 : Nat) : Rat) := by exact_mod_cast h2
      push_cast at this; grind

/-- `2^66` is below the largest finite `double`. -/
theorem maxFinite_binary64_ge : pow2 66 ≤ FloatFormat.binary64.maxFinite := by
  have e : FloatFormat.binary64.maxFinite = ((2 ^ 53 - 1 : Nat) : Rat) * pow2 971 := by
    simp [FloatFormat.maxFinite, FloatFormat.binary64, FloatFormat.emax]
  have h1 : (1 : Rat) ≤ ((2 ^ 53 - 1 : Nat) : Rat) := by exact_mod_cast (show 1 ≤ 2 ^ 53 - 1 by decide)
  have h2 := pow2_le_pow2 (show (66 : Int) ≤ 971 by decide)
  have h3 := pow2_pos 971
  rw [e]
  have := Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt h3)
  grind

/-- Rounding a magnitude `0 ≤ r ≤ 2^k` (`0 ≤ k ≤ 66`) to a positive `double`: a finite `w` with `0 ≤ w ≤ 2^k`, zero
for `r = 0`. -/
theorem roundTo_binary64 {r : Rat} (k : Int) (hk : 0 ≤ k) (hk66 : k ≤ 66) (hr : 0 ≤ r) (h : r ≤ pow2 k) :
    ∃ w, roundTo FloatFormat.binary64 false r = .finite false w ∧ 0 ≤ w ∧ w ≤ pow2 k ∧ (r = 0 → w = 0) := by
  have hemin : ∀ i : Int, 0 ≤ i → FloatFormat.binary64.emin ≤ i := fun i hi => by
    simp [FloatFormat.emin, FloatFormat.emax, FloatFormat.binary64]; omega
  have hp : 0 < FloatFormat.binary64.p := by decide
  have hle := roundedMagnitude_le_pow2 hp (hemin k hk) hr h
  have hmax : roundedMagnitude FloatFormat.binary64 r ≤ FloatFormat.binary64.maxFinite := by
    have := pow2_le_pow2 hk66; have := maxFinite_binary64_ge; grind
  refine ⟨_, roundTo_of_le_maxFinite false hmax, roundedMagnitude_nonneg _ hr, hle, fun h0 => ?_⟩
  subst h0; exact roundedMagnitude_zero _

/-- `log2Result` as the sum of `⌊log₂ v⌋` converted to `double` and `y`, the library's `log2` of the `double` whose
bits are `log2Fraction v`. -/
theorem log2Result_eq (lib : MathLibrary) (v : Nat) (y : FloatValue)
    (hy : lib.unary .log2 FloatFormat.binary64 (FloatValue.decode FloatFormat.binary64 (log2Fraction v)) = y) :
    log2Result lib v = ⟨(FloatValue.ofInt FloatFormat.binary64 (v.log2 : Int)).add FloatFormat.binary64 y⟩ := by
  rw [log2Result, ← hy]; rfl

/-- The result of `math::log2` for `v > 0` and `L = ⌊log₂ v⌋` with `L + 1 < 2^53`, with a library meeting
`Log2Bounded`: a finite `double` `z` with a positive sign, `L ≤ z ≤ L + 1`, and `z = k` for `v = 2^k`. -/
theorem log2Result_bounds (lib : MathLibrary) (hlib : Log2Bounded lib) (v : Nat) (hv : 0 < v)
    (hL : v.log2 + 1 < 2 ^ 53) :
    ∃ z : Rat, log2Result lib v = ⟨.finite false z⟩ ∧ (v.log2 : Rat) ≤ z ∧ z ≤ v.log2 + 1 ∧
      ∀ k : Nat, v = 2 ^ k → z = k := by
  have hS := log2Significand_bounds v hv
  obtain ⟨y, hy, hy0, hy1⟩ := hlib.unit _ hS.1 hS.2.1
  have hdec := decode_one_bits (log2Significand v - 2 ^ 52) (by cxx_omega)
  rw [Nat.sub_add_cancel hS.1, ← log2Fraction_eq v hv] at hdec
  have hp : 2 ≤ FloatFormat.binary64.p := by decide
  have he : (FloatFormat.binary64.p : Int) - 1 ≤ FloatFormat.binary64.emax := by decide
  have hrm : ∀ n : Nat, n < 2 ^ 53 → roundedMagnitude FloatFormat.binary64 (n : Rat) = n :=
    fun n h => roundedMagnitude_natCast hp he h
  have hL0 : (0 : Rat) ≤ v.log2 := by exact_mod_cast Nat.zero_le _
  have hL1 : ((v.log2 + 1 : Nat) : Rat) = (v.log2 : Rat) + 1 := by push_cast; rfl
  have hofInt : FloatValue.ofInt FloatFormat.binary64 (v.log2 : Int) = .finite false (v.log2 : Rat) := by
    rw [FloatValue.ofInt_of_natAbs_lt hp he (by rw [Int.natAbs_natCast]; exact (show v.log2 < 2 ^ 53 by cxx_omega))]
    simp
  have hlo : (v.log2 : Rat) ≤ roundedMagnitude FloatFormat.binary64 ((v.log2 : Rat) + y) := by
    have := roundedMagnitude_mono (f := FloatFormat.binary64) (by decide) hL0
      (show (v.log2 : Rat) ≤ v.log2 + y by grind)
    rwa [hrm _ (by cxx_omega)] at this
  have hhi : roundedMagnitude FloatFormat.binary64 ((v.log2 : Rat) + y) ≤ (v.log2 : Rat) + 1 := by
    have := roundedMagnitude_mono (f := FloatFormat.binary64) (by decide) (by grind)
      (show (v.log2 : Rat) + y ≤ ((v.log2 + 1 : Nat) : Rat) by rw [hL1]; grind)
    rwa [hrm _ hL, hL1] at this
  have hmax : roundedMagnitude FloatFormat.binary64 ((v.log2 : Rat) + y) ≤ FloatFormat.binary64.maxFinite := by
    have := natCast_le_maxFinite he (show v.log2 + 1 < 2 ^ FloatFormat.binary64.p from hL)
    rw [hL1] at this; grind
  refine ⟨roundedMagnitude FloatFormat.binary64 ((v.log2 : Rat) + y), ?_, hlo, hhi, fun k hk => ?_⟩
  · rw [log2Result_eq lib v _ (by rw [hdec, hy]), hofInt, FloatValue.add_finite_nonneg _ hL0 hy0,
      roundTo_of_le_maxFinite false hmax]
  · subst hk
    have hy' : y = 0 := by
      have h1 := log2Fraction_two_pow k
      rw [hdec] at h1
      rw [h1, hlib.one] at hy
      injection hy with _ e; exact e.symm
    rw [Nat.log2_two_pow] at hL ⊢
    rw [hy', Rat.add_zero, hrm k (by cxx_omega)]

/-- The result of `math::log(number, base)` for `number = a ≥ 1` and `base = b ≥ 2` (`⌊log₂ a⌋ + 1` and
`⌊log₂ b⌋ + 1` below `2^53`), with a library meeting `Log2Bounded`: a finite `double` `q ≥ 0` with a positive sign, `+0`
for `a = 1`. -/
theorem logQuotient_bounds (lib : MathLibrary) (hlib : Log2Bounded lib) (a b : Nat) (ha : 0 < a) (hb : 2 ≤ b)
    (hLa : a.log2 + 1 < 2 ^ 53) (hLb : b.log2 + 1 < 2 ^ 53) :
    ∃ q : Rat, CFloat.div (log2Result lib a) (log2Result lib b) = ⟨.finite false q⟩ ∧ 0 ≤ q ∧ (a = 1 → q = 0) := by
  obtain ⟨r, hr, hra, hrb', hr1⟩ := log2Result_bounds lib hlib a ha hLa
  obtain ⟨s, hs, hsb, -, -⟩ := log2Result_bounds lib hlib b (by cxx_omega) hLb
  have hs1 : 1 ≤ s := by
    have : ((1 : Nat) : Rat) ≤ (b.log2 : Rat) := by exact_mod_cast (Nat.le_log2 (by cxx_omega)).mpr (by cxx_omega)
    push_cast at this; grind
  have hrb : 0 ≤ r ∧ r ≤ pow2 66 := by
    have h0 : (0 : Rat) ≤ a.log2 := by exact_mod_cast Nat.zero_le _
    have h66 : ((a.log2 + 1 : Nat) : Rat) ≤ ((2 ^ 66 : Nat) : Rat) := by
      exact_mod_cast (show a.log2 + 1 ≤ 2 ^ 66 by cxx_omega)
    have e66 : pow2 66 = ((2 ^ 66 : Nat) : Rat) := pow2_natCast 66
    push_cast at h66
    rw [e66]; push_cast
    exact ⟨by grind, by grind⟩
  have hs0 : s ≠ 0 := by grind
  have hspos : 0 < s := by grind
  have hdiv : CFloat.div (⟨.finite false r⟩ : CFloat FloatFormat.binary64) ⟨.finite false s⟩ =
      ⟨roundTo FloatFormat.binary64 false (r / s)⟩ := by
    simp [CFloat.div, FloatValue.div, hs0]
  have hq0 : 0 ≤ r / s := by
    rw [Rat.div_def]; exact Rat.mul_nonneg hrb.1 (Rat.le_of_lt (Rat.inv_pos.mpr hspos))
  have hq1 : r / s ≤ r := by
    have := Rat.mul_le_mul_of_nonneg_left hs1 hq0
    rw [Rat.div_mul_cancel hs0] at this
    grind
  obtain ⟨q, hq, hq0', -, hqz⟩ := roundTo_binary64 66 (by decide) (by decide) hq0 (by grind)
  refine ⟨q, by rw [hr, hs, hdiv, hq], hq0', fun h1 => hqz (by
    rw [hr1 0 (by simp [h1]), show ((0 : Nat) : Rat) = 0 from rfl, Rat.div_def, Rat.zero_mul])⟩

/-- A positive number is its magnitude. -/
theorem toInt_eq_value_of_pos {xs : List (BitVec W)} {s : BitVec 8} (h : 0 < toInt xs s) :
    toInt xs s = value xs := by
  unfold toInt at h ⊢; split at h <;> simp_all; cxx_omega

/-- `⌊log₂ |number|⌋` is below the bit length of the limbs of a nonzero number. -/
theorem log2_value_lt {xs : List (BitVec W)} (hv : 0 < value xs) : (value xs).log2 < W * xs.length :=
  (Nat.log2_lt (by cxx_omega)).mpr (value_lt xs)

/-- **Accuracy of `double math::log2(const BigInt &number)`** for a canonical `number > 0` of fewer than `2^53` bits,
with a math library meeting `Log2Bounded`: it returns (no exception) a finite `double` `z` with a positive sign and, for
`L = ⌊log₂ number⌋`, `L ≤ z ≤ L + 1`; for `number = 2^k` it is exactly `k`. -/
theorem log2_bounds (tb : Nat) (tp : List Nat) (xs : List (BitVec W)) (s : BitVec 8) (m : Mem)
    (h : bigIntAt m tb tp xs s) (hwf : WellFormed xs s) (hmwf : m.wf) (hlen : W * xs.length < 2 ^ 53)
    (hlib : Log2Bounded m.math) (hpos : 0 < toInt xs s) :
    wp (Cpp.yabil.math.log2 (.loc tb tp))
      (fun d _ => ∃ z : Rat, d = ⟨.finite false z⟩ ∧ ((value xs).log2 : Rat) ≤ z ∧ z ≤ (value xs).log2 + 1 ∧
        ∀ k : Nat, value xs = 2 ^ k → z = k)
      (fun _ _ => False) m := by
  have hv : 0 < value xs := by have := toInt_eq_value_of_pos hpos; cxx_omega
  refine log2_correct tb tp xs s m h hwf hmwf (by cxx_omega) _ _ (fun _ _ _ _ => ?_)
    (fun hle => absurd hpos (by cxx_omega))
  exact log2Result_bounds m.math hlib (value xs) hv (by have := log2_value_lt hv; cxx_omega)

/-- **Accuracy of `double math::log(const BigInt &number, const BigInt &base)`** for canonical `number > 0` and
`base > 1` of fewer than `2^53` bits, with a math library meeting `Log2Bounded`: it returns (no exception) a finite
`double` `q ≥ 0` with a positive sign, `+0` for `number = 1`. -/
theorem log_bigint_bounds (tb : Nat) (tp : List Nat) (xs : List (BitVec W)) (s : BitVec 8) (ob : Nat)
    (op : List Nat) (ys : List (BitVec W)) (t : BitVec 8) (m : Mem) (hx : bigIntAt m tb tp xs s)
    (hwx : WellFormed xs s) (hy : bigIntAt m ob op ys t) (hwy : WellFormed ys t) (hmwf : m.wf)
    (hlx : W * xs.length < 2 ^ 53) (hly : W * ys.length < 2 ^ 53) (hlib : Log2Bounded m.math)
    (hpx : 0 < toInt xs s) (hpy : 1 < toInt ys t) :
    wp (Cpp.yabil.math.«log(const yabil::bigint::BigInt &, const yabil::bigint::BigInt &)» (.loc tb tp) (.loc ob op))
      (fun d _ => ∃ q : Rat, d = ⟨.finite false q⟩ ∧ 0 ≤ q ∧ (value xs = 1 → q = 0)) (fun _ _ => False) m := by
  have hvx : 0 < value xs := by have := toInt_eq_value_of_pos hpx; cxx_omega
  have hvy : 2 ≤ value ys := by have := toInt_eq_value_of_pos (show 0 < toInt ys t by cxx_omega); cxx_omega
  refine log_bigint_correct tb tp xs s ob op ys t m hx hwx hy hwy hmwf (by cxx_omega) (by cxx_omega) _ _
    (fun _ _ _ _ _ => ?_) (fun hn => absurd ⟨hpx, by cxx_omega⟩ hn)
  exact logQuotient_bounds m.math hlib _ _ hvx hvy (by have := log2_value_lt hvx; cxx_omega)
    (by have := log2_value_lt (xs := ys) (by cxx_omega); cxx_omega)

end Log2Proofs
