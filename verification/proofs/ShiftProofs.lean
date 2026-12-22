/-
Proofs about the shifts of `BigInt` (libs/bigint/src/BigIntBinaryOperators.cpp), for 64- and 32-bit
limbs.
-/
import Gen.Bigint
import CxxTactic
import OperatorPlusProofs

open Cxx CxxStd

namespace ShiftProofs

open BigIntBasics Limbs OperatorPlusProofs

/-- One limb shifted left by `s` (`0 < s < W`): the low part `(v << s) mod 2^W` and the part
shifted out, `v >> (W - s)`, make up `v * 2^s`. -/
theorem shl_split (W s v : Nat) (hs : s ≤ W) :
    v * 2 ^ s = (v * 2 ^ s) % 2 ^ W + v / 2 ^ (W - s) * 2 ^ W := by
  have hW : 2 ^ W = 2 ^ (W - s) * 2 ^ s := by rw [← Nat.pow_add]; congr 1; cxx_omega
  have hd : v * 2 ^ s / 2 ^ W = v / 2 ^ (W - s) := by
    rw [hW, Nat.mul_div_mul_right _ _ (Nat.two_pow_pos s)]
  have := Nat.mod_add_div (v * 2 ^ s) (2 ^ W)
  rw [hd] at this
  rw [Nat.mul_comm (v / 2 ^ (W - s))]
  cxx_omega

/-- The low part has its low `s` bits zero, so or-ing in a value below `2^s` adds it. -/
theorem shl_or (W s v c : Nat) (hs : s ≤ W) (hc : c < 2 ^ s) :
    (v * 2 ^ s) % 2 ^ W ||| c = (v * 2 ^ s) % 2 ^ W + c := by
  have hW : 2 ^ W = 2 ^ s * 2 ^ (W - s) := by rw [← Nat.pow_add]; congr 1; cxx_omega
  have : (v * 2 ^ s) % 2 ^ W = 2 ^ s * (v % 2 ^ (W - s)) := by
    rw [hW, Nat.mul_comm v, Nat.mul_mod_mul_left]
  rw [this, Nat.two_pow_add_eq_or_of_lt hc]

theorem shr_lt (W s v : Nat) (hs : s ≤ W) (hv : v < 2 ^ W) : v / 2 ^ (W - s) < 2 ^ s := by
  have hW : 2 ^ W = 2 ^ s * 2 ^ (W - s) := by rw [← Nat.pow_add]; congr 1; cxx_omega
  exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr (by rw [← hW]; exact hv)

/-- The value bookkeeping of one step of the shift loop. -/
theorem shl_step_val (VZ VZ' A G P Q Pi s2 x lo sv sv' : Nat) (hset : VZ' = VZ + G * (lo + sv))
    (hval : VZ + sv * G = Q * s2 * A) (hsplit : x * s2 = lo + sv' * P) (hG : G = Q * Pi) :
    VZ' + sv' * (G * P) = Q * s2 * (A + Pi * x) := by
  have h1 : G * (x * s2) = G * lo + sv' * (G * P) := by
    rw [hsplit, Nat.mul_add]; congr 1; simp only [Nat.mul_comm, Nat.mul_left_comm]
  have h2 : G * (x * s2) = Q * s2 * (Pi * x) := by
    rw [hG]; simp only [Nat.mul_comm, Nat.mul_left_comm]
  have h3 : G * (lo + sv) = G * lo + sv * G := by rw [Nat.mul_add, Nat.mul_comm G sv]
  rw [Nat.mul_add]
  cxx_omega

/-- One limb shifted right by `s` (`0 < s < W`) and or-ed with the bits `sv` shifted out of the
limb above (a multiple of `2^(W-s)`): the two parts add up. -/
theorem shr_or {W : Nat} (x sv : BitVec W) (s : Nat) (hs : s ≤ W) (hsv : sv.toNat % 2 ^ (W - s) = 0) :
    (x >>> s ||| sv).toNat = x.toNat / 2 ^ s + sv.toNat := by
  have hW : 2 ^ W = 2 ^ (W - s) * 2 ^ s := by rw [← Nat.pow_add]; congr 1; cxx_omega
  have hlt : x.toNat / 2 ^ s < 2 ^ (W - s) :=
    (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr (by rw [← hW]; exact x.isLt)
  have hc : sv.toNat = 2 ^ (W - s) * (sv.toNat / 2 ^ (W - s)) := (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hsv)).symm
  rw [BitVec.toNat_or, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.or_comm, hc,
    ← Nat.two_pow_add_eq_or_of_lt hlt, Nat.add_comm]

/-- The bits of a limb shifted left by `W - s`: its low `s` bits, times `2^(W-s)`. -/
theorem shl_low {W : Nat} (x : BitVec W) (s : Nat) (hs : s ≤ W) :
    (x <<< (W - s)).toNat = 2 ^ (W - s) * (x.toNat % 2 ^ s) := by
  have hW : 2 ^ W = 2 ^ (W - s) * 2 ^ s := by rw [← Nat.pow_add]; congr 1; cxx_omega
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hW, Nat.mul_comm x.toNat, Nat.mul_mod_mul_left]

/-- The value bookkeeping of one step of the right-shift loop, which goes from the top limb down. -/
theorem shr_step_val (W s x c VT : Nat) (hs : s ≤ W) :
    (x / 2 ^ s + 2 ^ (W - s) * c + 2 ^ W * VT) * 2 ^ s + x % 2 ^ s = x + 2 ^ W * (VT * 2 ^ s + c) := by
  have hW : 2 ^ W = 2 ^ (W - s) * 2 ^ s := by rw [← Nat.pow_add]; congr 1; cxx_omega
  have e1 := Nat.div_add_mod' x (2 ^ s)
  rw [hW]
  generalize 2 ^ s = P at *
  generalize 2 ^ (W - s) = Q at *
  generalize x / P = A at *
  generalize x % P = B at *
  subst e1
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc]
  simp only [Nat.mul_comm, Nat.mul_left_comm]
  cxx_omega

/-- The top bits of a limb shifted right by `W - s`, or-ed into a limb whose low `s` bits are zero. -/
theorem or_shr_high {W : Nat} (t x : BitVec W) (s : Nat) (hs : s ≤ W) (ht : t.toNat % 2 ^ s = 0) :
    (t ||| x >>> (W - s)).toNat = t.toNat + x.toNat / 2 ^ (W - s) := by
  have hlt : x.toNat / 2 ^ (W - s) < 2 ^ s := by
    have := shr_lt W s x.toNat hs x.isLt; exact this
  have hc : t.toNat = 2 ^ s * (t.toNat / 2 ^ s) := (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero ht)).symm
  rw [BitVec.toNat_or, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hc,
    ← Nat.two_pow_add_eq_or_of_lt hlt, ← hc]

/-- The value bookkeeping of one step of the `<<=` loop, which goes from the top limb down. -/
theorem shlAssign_step_val (W s x t0 VR V : Nat) (hs : s ≤ W) (hval : t0 + 2 ^ W * VR = V * 2 ^ s) :
    (x * 2 ^ s) % 2 ^ W + 2 ^ W * ((t0 + x / 2 ^ (W - s)) + 2 ^ W * VR) = (x + 2 ^ W * V) * 2 ^ s := by
  have hsp := shl_split W s x hs
  have e : 2 ^ W * ((t0 + x / 2 ^ (W - s)) + 2 ^ W * VR) = x / 2 ^ (W - s) * 2 ^ W + 2 ^ W * (t0 + 2 ^ W * VR) := by
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_comm (2 ^ W) (x / 2 ^ (W - s))]; cxx_omega
  rw [e, hval, Nat.add_mul, ← Nat.mul_assoc]
  cxx_omega

theorem set_two {α : Type} (A : List α) (c t u v : α) (R : List α) :
    ((A ++ c :: t :: R).set (A.length + 1) u).set A.length v = A ++ v :: u :: R := by
  induction A with
  | nil => rfl
  | cons a A ih => simp only [List.cons_append, List.length_cons, List.set_cons_succ, ih]

theorem value_cons {w : Nat} (x : BitVec w) (l : List (BitVec w)) : value (x :: l) = x.toNat + 2 ^ w * value l := rfl

/-- Dropping limbs one at a time, with 0 past the end. -/
theorem value_drop_getD {w : Nat} (D : List (BitVec w)) (k : Nat) :
    value (D.drop k) = (D.getD k 0#w).toNat + 2 ^ w * value (D.drop (k + 1)) := by
  by_cases hk : k < D.length
  · rw [List.drop_eq_getElem_cons hk, value_cons, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk,
      Option.getD_some]
  · rw [List.drop_of_length_le (by cxx_omega), List.drop_of_length_le (by cxx_omega), List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (by cxx_omega)]
    simp [value]

/-- One limb of `>>=`: the low limb shifted right by `s`, or-ed with the next one shifted left by `W - s`. -/
theorem shr_or_next {W : Nat} (u v : BitVec W) (s : Nat) (hs : s ≤ W) :
    (u >>> s ||| v <<< (W - s)).toNat = u.toNat / 2 ^ s + 2 ^ (W - s) * (v.toNat % 2 ^ s) := by
  have hW : 2 ^ W = 2 ^ (W - s) * 2 ^ s := by rw [← Nat.pow_add]; congr 1; cxx_omega
  have hlt : u.toNat / 2 ^ s < 2 ^ (W - s) :=
    (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr (by rw [← hW]; exact u.isLt)
  rw [BitVec.toNat_or, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, shl_low v s hs, Nat.or_comm,
    ← Nat.two_pow_add_eq_or_of_lt hlt, Nat.add_comm]

/-- The value bookkeeping of one step of the `>>=` loop. -/
theorem shrAssign_step_val (W s u v T : Nat) (hs : s ≤ W) :
    (u + 2 ^ W * (v + 2 ^ W * T)) / 2 ^ s =
      u / 2 ^ s + 2 ^ (W - s) * (v % 2 ^ s) + 2 ^ W * ((v + 2 ^ W * T) / 2 ^ s) := by
  have hW : 2 ^ W = 2 ^ (W - s) * 2 ^ s := by rw [← Nat.pow_add]; congr 1; cxx_omega
  have hP := Nat.two_pow_pos s
  have hvm : (v + 2 ^ W * T) % 2 ^ s = v % 2 ^ s := by
    rw [hW, Nat.mul_comm (2 ^ (W - s)) (2 ^ s), Nat.mul_assoc, Nat.add_mul_mod_self_left]
  rw [← hvm]
  generalize v + 2 ^ W * T = V
  have hm : V % 2 ^ s + 2 ^ s * (V / 2 ^ s) = V := Nat.mod_add_div V (2 ^ s)
  have e1 : u + 2 ^ W * V = u + 2 ^ s * (2 ^ (W - s) * V) := by
    rw [hW, Nat.mul_comm (2 ^ (W - s)) (2 ^ s), Nat.mul_assoc]
  rw [e1, Nat.add_mul_div_left _ _ hP]
  calc u / 2 ^ s + 2 ^ (W - s) * V = u / 2 ^ s + 2 ^ (W - s) * (V % 2 ^ s + 2 ^ s * (V / 2 ^ s)) := by rw [hm]
    _ = _ := by rw [Nat.mul_add, ← Nat.mul_assoc, ← hW, Nat.add_assoc]

theorem getD_append_drop {α : Type} (R xs : List α) (k j : Nat) (d : α) (hR : R.length = k) (hj : k ≤ j) :
    (R ++ xs.drop k).getD j d = xs.getD j d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right (by cxx_omega),
    List.getElem?_drop, hR, Nat.add_sub_cancel' hj]

theorem getD_set_ne {α : Type} (L : List α) (k j : Nat) (v d : α) (h : k ≠ j) :
    (L.set k v).getD j d = L.getD j d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set_ne h]

theorem getD_drop {α : Type} (l : List α) (q k : Nat) (d : α) : (l.drop q).getD k d = l.getD (q + k) d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop]

theorem set_set_append_drop {α : Type} (R xs : List α) (k : Nat) (hR : R.length = k) (hk : k < xs.length) (u r : α) :
    ((R ++ xs.drop k).set k u).set k r = (R ++ [r]) ++ xs.drop (k + 1) := by
  subst hR
  rw [List.set_set, List.drop_eq_getElem_cons hk, List.set_append_right _ _ (Nat.le_refl _), Nat.sub_self,
    List.set_cons_zero, List.append_assoc, List.singleton_append]

/-- A value below `2^(w*k)` keeps only its first `k` limbs. -/
theorem value_take_of_lt {w : Nat} (l : List (BitVec w)) (k : Nat) (hk : k ≤ l.length) (h : value l < 2 ^ (w * k)) :
    value (l.take k) = value l := by
  have e := value_append (l.take k) (l.drop k)
  rw [List.take_append_drop, List.length_take_of_le hk] at e
  have hP := Nat.two_pow_pos (w * k)
  have : value (l.drop k) = 0 := by
    rcases Nat.eq_zero_or_pos (value (l.drop k)) with h0 | h0
    · exact h0
    · have := Nat.le_mul_of_pos_right (2 ^ (w * k)) h0; cxx_omega
  rw [e, this]; simp

theorem set_replicate_append {α : Type} (a : Nat) (z t : α) (T : List α) :
    (List.replicate (a + 1) z ++ T).set a t = List.replicate a z ++ t :: T := by
  induction a with
  | zero => simp
  | succ a ih => rw [List.replicate_succ, List.cons_append, List.set_cons_succ, ih]; rfl

/-- A block that holds a value can be read whole. -/
theorem exists_read_nil {m : Mem} {b : Nat} (h : (m.val b).isSome = true) : ∃ v, m.read (.loc b []) = some v := by
  rw [Mem.read_loc]
  cases hv : m.val b with
  | none => simp [hv] at h
  | some v => exact ⟨v, by simp [Val.get]⟩

/-- Dropping the `k` low limbs divides the value by `2^(w*k)`. -/
theorem value_drop {w : Nat} (l : List (BitVec w)) (k : Nat) (hk : k ≤ l.length) :
    value l / 2 ^ (w * k) = value (l.drop k) := by
  have h := value_append (l.take k) (l.drop k)
  rw [List.take_append_drop, List.length_take_of_le hk] at h
  have hlt : value (l.take k) < 2 ^ (w * k) := by
    have := value_lt (l.take k); rwa [List.length_take_of_le hk] at this
  rw [h, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hlt, Nat.zero_add]

theorem toNat_of_toInt_eq {x : BitVec 64} {k : Nat} (h : x.toInt = k) : x.toNat = k := by
  have h1 := BitVec.toInt_eq_toNat_cond x
  have := x.isLt
  split at h1 <;> cxx_omega

theorem toInt_of_toNat_lt {x : BitVec 64} (h : x.toNat < 2 ^ 63) : x.toInt = x.toNat :=
  BitVec.toInt_eq_toNat_of_lt (by cxx_omega)

theorem shl_mod_zero (W s x : Nat) (hs : s ≤ W) : (x * 2 ^ s) % 2 ^ W % 2 ^ s = 0 := by
  have hW : 2 ^ W = 2 ^ s * 2 ^ (W - s) := by rw [← Nat.pow_add]; congr 1; cxx_omega
  rw [hW, Nat.mul_comm x, Nat.mul_mod_mul_left, Nat.mul_mod_right]

theorem toNat_pred_lt (i : Nat) (h : 1 ≤ i) : (((i - 1 : Nat) : Int) - 1 + 1).toNat < ((i : Int) - 1 + 1).toNat := by
  cxx_omega

theorem sub_add_one_eq {n i : Nat} (h1 : 1 ≤ i) (h2 : i ≤ n) : n - i + 1 = n - (i - 1) := by cxx_omega

/-- **`BigInt::operator<<(uint64_t shift) const`** on a `BigInt` object `x` with a sign of `Plus` or `Minus`, built in the
live return slot `ret` (outside `x` and its storage): the canonical `BigInt` of `x * 2^shift`, in fresh storage; `x` is
unchanged, the memory is kept but for `ret`'s block (`KeepsExcept`), and the rest of `ret`'s block (the paths disjoint
from `rp`) reads the same. -/
theorem shl_correct (tb : Nat) (tp : List Nat) (rb : Nat) (rp : List Nat) (xs : List (BitVec W)) (sx : BitVec 8)
    (shift : BitVec 64) (m : Mem) (hwf : m.wf) (hx : bigIntAt m tb tp xs sx) (hsx : sx = 0 ∨ sx = 1)
    (hlen : shift.toNat / W + xs.length + 1 < 2 ^ 60)
    (v0 v1 : Val) (hret : m.read (.loc rb rp) = some (.struct [v0, v1])) (hrt : rb ≠ tb)
    (hrsx : ∀ d, vectorData m (.loc tb (tp ++ [0])) d → d.block ≠ some rb) :
    wpOk (Cpp.yabil.bigint.BigInt.«operator<<» (.loc tb tp) shift (.loc rb rp)) (fun _ m' =>
      ∃ zs : List (BitVec W), ∃ sz : BitVec 8, bigIntAt m' rb rp zs sz ∧ WellFormed zs sz ∧
        toInt zs sz = toInt xs sx * 2 ^ shift.toNat ∧ bigIntAt m' tb tp xs sx ∧ KeepsExcept (· = rb) m m' ∧
        (∀ d, vectorData m' (.loc rb (rp ++ [0])) d → ∀ b', d.block = some b' → m.next ≤ b') ∧
        (∀ q, PathDisjoint rp q → m'.read (.loc rb q) = m.read (.loc rb q))) m := by
  obtain ⟨hvx, hsx'⟩ := hx
  cxx_vcgen [Cpp.yabil.bigint.BigInt.«operator<<»]
  refine ⟨by decide, by decide, ?_⟩
  simp only [Ptr.field_loc]
  have htb : tb < m.next := by obtain ⟨_, _, he, h⟩ := vectorAt_blk_lt hvx hwf; simp at he; cxx_omega
  have hrb : rb < m.next := Mem.blk_lt_of_read hwf hret
  obtain ⟨dx, hdx⟩ := vectorAt_data hvx
  have hdxl := vectorData_blk_lt hvx hdx hwf
  have hA : ∀ (v : Val) (M : Mem) b, b < M.next → (M.allocate v).val b = M.val b := by
    intro v M b hb; simp [Mem.val_allocate, show b ≠ M.next by cxx_omega]
  rw [wp_vector_size (vectorAt_allocate hvx hwf _)]
  have hxl := vectorAt_length_lt hvx
  simp only [List.length_map] at hxl
  -- The divisor `digit_size_bits` is a literal (`64#64` or `32#64`): stated for any `K` with
  -- `K.toNat = W`, discharged by `decide`.
  have hnic : ∀ K : BitVec 64, K.toNat = W → (shift / K).toNat = shift.toNat / W := by
    intro K hK; rw [BitVec.toNat_udiv, hK]
  have hrs : ∀ K : BitVec 64, K.toNat = W → (shift % K).toNat = shift.toNat % W := by
    intro K hK; rw [BitVec.toNat_umod, hK]
  have hN : ∀ K : BitVec 64, K.toNat = W →
      (shift / K + BitVec.ofNat 64 (List.map Storable.toVal xs).length + 1#64).toNat =
        shift.toNat / W + xs.length + 1 := by
    intro K hK
    rw [BitVec.toNat_add, BitVec.toNat_add, hnic K hK, List.length_map, toNat_ofNat_lt hxl]
    have h1 : shift.toNat / W + xs.length < 2 ^ 64 := by cxx_omega
    rw [Nat.mod_eq_of_lt h1]
    have h2 : shift.toNat / W + xs.length + 1 < 2 ^ 64 := by cxx_omega
    simpa using Nat.mod_eq_of_lt h2
  cxx_step
  · exact max_size_ok (Nat.lt_of_le_of_lt (Nat.le_of_eq (hN _ (by decide))) hlen)
  refine ⟨_, by simp [Mem.read_loc], 0#W, Storable.ofVal_toVal _, ?_⟩
  refine wp_vector_ctor_n 64 _ m.next [] _ _ (by cxx_wf) _ (by simp [Mem.read_loc, Mem.val_allocate]; rfl)
    _ _ ?_
  intro m2 hv2 hkm2 hfresh2 _
  have hwf2 := hkm2.wf
  have hn2 := hkm2.next_le
  have hf2 := hkm2.val
  have hu2 := hkm2.untouched
  have key : ∀ K : BitVec 64, vectorAt 64 m2 (.loc m.next [])
      (List.replicate (shift / K + BitVec.ofNat 64 (List.map Storable.toVal xs).length + 1#64).toNat
        (Storable.toVal (0#W))) → K.toNat = W →
      vectorAt 64 m2 (.loc m.next []) ((List.replicate (shift.toNat / W + xs.length + 1) (0#W)).map Storable.toVal) :=
    fun K h hK => by rw [hN K hK] at h; rw [List.map_replicate]; exact h
  replace hv2 := key _ hv2 (by decide)
  simp only [Mem.allocate_next] at hn2 hf2 hfresh2
  obtain ⟨d, hd⟩ := vectorAt_data hv2
  have hdfresh := hfresh2 d hd
  have hdlt := vectorData_blk_lt hv2 hd hwf2
  have hk2 : ∀ b, b < m.next → m2.val b = m.val b := fun b hb => by
    rw [hf2 b (by cxx_omega) (by cxx_omega)]; simp [Mem.val_allocate, show b ≠ m.next by cxx_omega, show b ≠ m.next + 1 by cxx_omega]
  -- `M`: after the temporary `0` is freed.
  have hMv : ∀ b, b ≠ m.next + 1 → (m2.deallocate (m.next + 1)).val b = m2.val b := fun b hne => by
    simp [Mem.val_deallocate, hne]
  have hMwf : (m2.deallocate (m.next + 1)).wf := Mem.wf_deallocate hwf2 (by cxx_omega)
  have hdne : ∀ b, b < m.next + 2 → d.block ≠ some b := fun b hb e => by have := hdfresh b e; cxx_omega
  have hkM : Keeps m (m2.deallocate (m.next + 1)) := by cxx_kept
  -- The result's storage is in the blocks the vector's constructor made: `(fun b => m.next + 2 ≤ b ∧ b < m2.next)`.
  -- What any memory `mc` that keeps `M` but for them still has: `this`, its sign, the return slot.
  have hops : ∀ mc, KeepsExcept (fun b => m.next + 2 ≤ b ∧ b < m2.next) (m2.deallocate (m.next + 1)) mc →
      bigIntAt mc tb tp xs sx ∧ vectorData mc (.loc tb (tp ++ [0])) dx ∧
      mc.read (.loc rb rp) = some (.struct [v0, v1]) := by
    intro mc hK
    have hf : ∀ b, b < m.next → mc.val b = m.val b := fun b hb => by
      rw [hK.val b (by simp; cxx_omega) (by cxx_omega), hMv b (by cxx_omega), hk2 b hb]
    have hvb : ∀ b, (Ptr.loc tb (tp ++ [0])).block = some b → mc.val b = m.val b := fun b hb => by
      simp [Ptr.block] at hb; subst hb; exact hf _ htb
    exact ⟨⟨vectorAt_congr hvx hdx hvb (fun b hb => hf b (hdxl b hb)), by rw [Mem.read_of_val_eq (hf _ htb)]; exact hsx'⟩,
      vectorData_frame hdx hvb, by rw [Mem.read_of_val_eq (hf _ hrb)]; exact hret⟩
  -- The end shared by both branches: the constructor from `shifted`, its destructor, the frees.
  have hTail : ∀ (mc : Mem) (Z : List (BitVec W)), KeepsExcept (fun b => m.next + 2 ≤ b ∧ b < m2.next) (m2.deallocate (m.next + 1)) mc →
      vectorAt 64 mc (.loc m.next []) (Z.map Storable.toVal) → vectorData mc (.loc m.next []) d →
      value Z = 2 ^ shift.toNat * value xs →
      ∃ v, mc.read (Ptr.loc tb (tp ++ [1])) = some v ∧ ∃ a, Storable.ofVal v = some a ∧
        wp (Cpp.yabil.bigint.BigInt.«ctor(std::vector<bigint_base_t> &&, Sign)» (Ptr.loc rb rp) (Ptr.loc m.next []) a)
          (fun _ m' => wp (vector.dtor 64 (Ptr.loc m.next []))
            (fun _ m' => (m'.val m.next).isSome = true ∧ ∃ zs sz, bigIntAt (m'.deallocate m.next) rb rp zs sz ∧
              WellFormed zs sz ∧ toInt zs sz = toInt xs sx * 2 ^ shift.toNat ∧
              bigIntAt (m'.deallocate m.next) tb tp xs sx ∧ KeepsExcept (· = rb) m (m'.deallocate m.next) ∧
              (∀ d, vectorData (m'.deallocate m.next) (.loc rb (rp ++ [0])) d → ∀ b', d.block = some b' → m.next ≤ b') ∧
              (∀ q, PathDisjoint rp q → (m'.deallocate m.next).read (.loc rb q) = m.read (.loc rb q)))
            (fun _ _ => False) m')
          (fun _ m' => wp (vector.dtor 64 (Ptr.loc m.next [])) (fun _ m' => (m'.val m.next).isSome = true ∧ False)
            (fun _ _ => False) m') mc := by
    intro mc Z hK hvZ hdZ hval
    obtain ⟨⟨hvxc, hsxc⟩, hdxc, hretc⟩ := hops mc hK
    refine ⟨_, hsxc, sx, by simp, ?_⟩
    refine wp_consequence (fun _ m5 h => ?_) (fun _ _ h => h.elim)
      (ctor_vector_sign_paths rb rp m.next [] Z sx mc hK.wf v0 v1 hretc hvZ (by cxx_omega)
        (fun d' hd' e => by rw [vectorData_unique hd' hdZ] at e; have := hdfresh rb e; cxx_omega))
    obtain ⟨zs', hvz5, hsz5, hzv', hnz', hraw5, hk5, hvd5, -, hp5⟩ := h
    have hwf5 := hk5.wf
    have hn5 := hk5.next_le
    have hf5 := movedBlocks_val hk5
    apply wp_vector_dtor hwf5 (vectorAt_empty_of_read hraw5)
    intro m6 hkm6 hn6 _
    have hf6 := hkm6.val_of_next_eq hwf5 hn6
    have hwf6 := hkm6.wf
    have hu6 := hkm6.untouched
    have hm6 : ∀ b, m6.val b = m5.val b := fun b => hf6 b (fun d hd => by
      unfold vectorData at hd; rw [Mem.read_field m5 _ _ 0 hraw5] at hd
      simp at hd; subst hd; simp [Ptr.block])
    have hv0 : m6.val m.next = some (.struct [.ptr .null, .bv 64 0, .bv 64 0]) := by
      rw [hm6]; exact val_of_read_nil hraw5
    have hmcn : m2.next ≤ mc.next := by have := hK.next_le; simpa using this
    have hkm : ∀ b, b < m.next → b ≠ rb → (m6.deallocate m.next).val b = mc.val b := fun b hb hne => by
      simp only [Mem.val_deallocate, show b ≠ m.next by cxx_omega, ite_false]
      rw [hm6, hf5 b (by cxx_omega) hne (by cxx_omega) (fun d' hd' e => by
        rw [vectorData_unique hd' hdZ] at e; have := hdfresh b e; cxx_omega)]
    have hmc : ∀ b, b < m.next → mc.val b = m.val b := fun b hb => by
      rw [hK.val b (by simp; cxx_omega) (by cxx_omega), hMv b (by cxx_omega), hk2 b hb]
    refine ⟨by rw [hv0]; rfl, zs', _, ⟨vectorAt_deallocate_struct (vectorAt_frame hvz5 hwf5 (fun b _ => hm6 b)) hv0
        (by simp [Ptr.block]; cxx_omega), by
          rw [Mem.read_deallocate_other (by cxx_omega), Mem.read_of_val_eq (hm6 rb), hsz5]⟩, ⟨hnz', ?_, ?_⟩, ?_,
      ⟨vectorAt_congr hvx hdx (fun b hb => by
          obtain rfl : tb = b := by simpa [Ptr.block] using hb
          rw [hkm _ htb (Ne.symm hrt), hmc _ htb])
        (fun b hb => by rw [hkm _ (hdxl b hb) (fun e => hrsx dx hdx (e ▸ hb)), hmc _ (hdxl b hb)]),
       by rw [Mem.read_of_val_eq (hkm _ htb (Ne.symm hrt)), Mem.read_of_val_eq (hmc _ htb)]; exact hsx'⟩,
      by
        have hkc : Keeps m mc := by cxx_kept
        have hk6 : KeepsExcept (· = rb) m m6 := KeepsExcept.library ((hkc.except _).trans hk5 fun b hb h => by
            rcases h with e | e | ⟨d', hd', e⟩
            · exact e
            · simp [Ptr.block] at e; cxx_omega
            · rw [vectorData_unique hd' hdZ] at e; have := hdfresh b e; cxx_omega)
          (fun _ => True) (fun _ _ _ => trivial) (fun b _ => hm6 b) hwf6 (by cxx_omega) hu6
        cxx_kept,
      fun d' hd' b' hb' => by
        have hdm : vectorData m5 (.loc rb (rp ++ [0])) d' := vectorData_frame hd' (fun b hb => by
          simp [Ptr.block] at hb; subst hb
          simp [Mem.val_deallocate, show rb ≠ m.next by cxx_omega, hm6])
        rw [vectorData_unique hdm (hvd5 d hdZ)] at hb'
        have := hdfresh b' hb'; cxx_omega,
      fun q hq => by
        rw [Mem.read_deallocate_other (by cxx_omega), Mem.read_of_val_eq (hm6 rb), hp5 q hq,
          Mem.read_of_val_eq (hmc _ hrb)]⟩
    · intro h; simp [h]
    · by_cases hz : zs' = [] <;> rcases hsx with h | h <;> simp [hz, h]
    · have hz := eq_nil_iff_val_eq_zero zs' hnz'
      have hp := Nat.two_pow_pos shift.toNat
      rw [hzv', hval] at hz
      by_cases h0 : zs' = []
      · have h1 := hz.1 h0
        have : value xs = 0 := by
          rcases Nat.mul_eq_zero.mp h1 with h | h
          · cxx_omega
          · exact h
        simp [h0, toInt, value, this]
      · simp only [h0, ite_false]
        rw [toInt_ofSign _ _ hsx, toInt_ofSign _ _ hsx, hzv', hval]
        split <;> simp [Int.mul_comm, Int.neg_mul, Int.mul_neg]
  have hW0 : 0 < W := by decide
  have hK : (BitVec.ofNat 64 W).toNat = W := by decide
  have hsW : shift.toNat % W < W := Nat.mod_lt _ hW0
  have hvM : vectorAt 64 (m2.deallocate (m.next + 1)) (.loc m.next [])
      ((List.replicate (shift.toNat / W + xs.length + 1) (0#W)).map Storable.toVal) ∧
      vectorData (m2.deallocate (m.next + 1)) (.loc m.next []) d := by
    have hvb : ∀ b, (Ptr.loc m.next []).block = some b → (m2.deallocate (m.next + 1)).val b = m2.val b :=
      fun b hb => by simp [Ptr.block] at hb; subst hb; exact hMv _ (by cxx_omega)
    exact ⟨vectorAt_congr hv2 hd hvb (fun b hb => hMv b (fun e => hdne b (by cxx_omega) (e ▸ hb))),
      vectorData_frame hd hvb⟩
  refine ⟨by rw [hf2 _ (by simp) (by simp)]; simp [Mem.val_allocate], fun h0 => ?_, fun h0 => ?_⟩
  · -- A whole number of limbs: copy the limbs into the zeros from limb `q` on.
    have hs0 : shift.toNat % W = 0 := by
      have h1 : shift % BitVec.ofNat 64 W = 0#64 := by simpa using h0
      have h2 := congrArg BitVec.toNat h1
      rwa [hrs _ hK] at h2
    simp only [Mem.allocate_next]
    have hK0 := KeepsExcept.refl (fun b => m.next + 2 ≤ b ∧ b < m2.next) hMwf
    refine wp_vector_begin (hops _ hK0).1.1 _ _ (fun d1 hd1 => ?_)
    rw [vectorData_unique hd1 (hops _ hK0).2.1]
    refine wp_vector_end (hops _ hK0).1.1 _ _ (fun d1 hd1 => ?_)
    rw [vectorData_unique hd1 (hops _ hK0).2.1]
    refine wp_vector_begin hvM.1 _ _ (fun d1 hd1 => ?_)
    rw [vectorData_unique hd1 hvM.2]
    refine ⟨_, by simp [Mem.read_loc, Mem.val_allocate], d, Storable.ofVal_toVal _, ?_⟩
    have hKA := hK0.allocate (Storable.toVal d)
    have hm2 : m.next + 2 ≤ m2.next := by simpa using hn2
    have hvbA : ∀ b, (Ptr.loc m.next []).block = some b →
        ((m2.deallocate (m.next + 1)).allocate (Storable.toVal d)).val b = (m2.deallocate (m.next + 1)).val b :=
      fun b hb => by simp [Ptr.block] at hb; subst hb; exact Mem.val_allocate_ne (by simp; cxx_omega)
    have hvMA := vectorAt_congr hvM.1 hvM.2 hvbA (fun b hb => Mem.val_allocate_ne (by have := hdlt b hb; simp; cxx_omega))
    have hdMA := vectorData_frame hvM.2 hvbA
    have hAd := vectorAt_arrayAt hvMA hdMA (by simp)
    have hq := hnic _ hK
    have hti : (shift / BitVec.ofNat 64 W).toInt = ((shift.toNat / W : Nat) : Int) := by
      have : 2 * (shift.toNat / W) ≤ shift.toNat := by
        have h1 := Nat.div_mul_le_self shift.toNat W
        have h2 : 2 ≤ W := by decide
        have h3 := Nat.mul_le_mul_left (shift.toNat / W) h2
        cxx_omega
      rw [BitVec.toInt_eq_toNat_of_lt (by rw [hq]; have := shift.isLt; cxx_omega), hq]
    rw [hti, wp_ptrAdd_nat_arrayAt hAd _ (by simp; cxx_omega)]
    simp only [List.length_map]
    refine wp_copy_ptr_into (shift.toNat / W) (fun _ => by simp [Storable.toVal])
      (fun h => vectorAt_arrayAt (hops _ hKA).1.1 (hops _ hKA).2.1 h) (fun _ => hAd) (by simp <;> cxx_omega)
      (fun hpos e => ?_) _ _ (fun m' hA' hcm' hm' => ?_)
    · obtain ⟨bx, px, ix, _, hdx', _⟩ := vectorAt_arrayAt (hops _ hKA).1.1 (hops _ hKA).2.1 hpos
      have h1 := hdxl bx (by rw [hdx']; rfl)
      have h2 := hdfresh bx (by rw [← e, hdx']; rfl)
      cxx_omega
    obtain ⟨hfr', hlen', _, _, _, _⟩ := hcm'
    have hMn : (m2.deallocate (m.next + 1)).next = m2.next := by simp
    have hdM : ∀ b, d.block = some b → b < m2.next := fun b hb => by have := hdlt b hb; cxx_omega
    refine ⟨by rw [hfr' _ (fun e => by have := hdM _ e; cxx_omega)]; simp [Mem.val_allocate], ?_⟩
    have hvbm : ∀ b, (Ptr.loc m.next []).block = some b →
        m'.val b = ((m2.deallocate (m.next + 1)).allocate (Storable.toVal d)).val b :=
      fun b hb => by simp [Ptr.block] at hb; subst hb; exact hfr' _ (fun e => by have := hdfresh _ e; cxx_omega)
    have hvS' := vectorAt_of_storage (xs := (List.replicate (shift.toNat / W + xs.length + 1) (0#W)).take
        (shift.toNat / W) ++ xs ++ (List.replicate (shift.toNat / W + xs.length + 1) (0#W)).drop
        (shift.toNat / W + xs.length)) hvMA hvbm (by simp; cxx_omega) (fun d' hd' => by
          rw [vectorData_unique hd' hdMA]
          refine ⟨fun _ => ?_, hlen'⟩
          by_cases hpos : 0 < xs.length
          · exact hA' hpos
          · -- Nothing is copied: the zeros stay.
            rw [hm' (by cxx_omega)]
            have hx0 : xs = [] := List.eq_nil_of_length_eq_zero (by cxx_omega)
            simpa [hx0, ← List.replicate_succ'] using hAd)
    have hdS' := vectorData_frame hdMA hvbm
    have hvbD : ∀ b, (Ptr.loc m.next []).block = some b →
        (m'.deallocate (m2.deallocate (m.next + 1)).next).val b = m'.val b :=
      fun b hb => by simp [Ptr.block] at hb; subst hb; simp [Mem.val_deallocate]; cxx_omega
    refine hTail _ _ (by cxx_kept) (vectorAt_congr hvS' hdS' hvbD (fun b hb => by
      simp [Mem.val_deallocate]; have := hdM b hb; cxx_omega)) (vectorData_frame hdS' hvbD) ?_
    rw [value_append, value_append, List.take_replicate, List.drop_replicate,
      value_eq_zero_of_all_zero (List.replicate _ (0#W)) (fun x hx => (List.mem_replicate.mp hx).2),
      value_eq_zero_of_all_zero (List.replicate _ (0#W)) (fun x hx => (List.mem_replicate.mp hx).2)]
    have hsh : 2 ^ shift.toNat = 2 ^ (W * (shift.toNat / W)) := by
      congr 1; have := Nat.div_add_mod shift.toNat W; cxx_omega
    simp [hsh, Nat.min_eq_left (show shift.toNat / W ≤ shift.toNat / W + xs.length + 1 by cxx_omega)]
  · -- A partial limb shift `s`: limb `i` goes to `i + q`, shifted by `s`, with the bits shifted
    -- out of limb `i - 1` or-ed in; the last bits shifted out go to the top limb.
    have hs0 : shift.toNat % W ≠ 0 := fun h => h0 (by
      have : shift % BitVec.ofNat 64 W = 0#64 := BitVec.eq_of_toNat_eq (by rw [hrs _ hK, h]; rfl)
      simp [this])
    simp only [Mem.allocate_next]
    apply wp_forever_rel (KeepsExcept (fun b => m.next + 2 ≤ b ∧ b < m2.next)) (fun h₁ h₂ => h₁.trans h₂ fun _ _ h => h) _ _
      (fun (st : BitVec W × BitVec 64) mc => ∃ Z : List (BitVec W),
        vectorAt 64 mc (.loc m.next []) (Z.map Storable.toVal) ∧
        Z.length = shift.toNat / W + xs.length + 1 ∧ st.2.toNat ≤ xs.length ∧
        st.1.toNat < 2 ^ (shift.toNat % W) ∧
        (∀ k (hk : k < Z.length), shift.toNat / W + st.2.toNat ≤ k → Z[k] = 0) ∧
        value Z + st.1.toNat * 2 ^ (W * (shift.toNat / W + st.2.toNat)) =
          2 ^ (W * (shift.toNat / W)) * 2 ^ (shift.toNat % W) * value (xs.take st.2.toNat))
      (fun st _ => xs.length - st.2.toNat) _ _ _ (KeepsExcept.refl _ hMwf)
    · refine ⟨_, hvM.1, by simp, by simp, by simpa using Nat.two_pow_pos _, fun k hk _ => by simp, ?_⟩
      rw [value_eq_zero_of_all_zero (List.replicate _ (0#W)) (fun x hx => (List.mem_replicate.mp hx).2)]
      simp [value]
    rintro ⟨sv, i⟩ mc ⟨Z, hvZ, hZl, hil, hsv, hz, hval⟩ hR
    dsimp only at hil hsv hz hval
    obtain ⟨⟨hvxc, hsxc⟩, hdxc, hretc⟩ := hops mc hR
    -- The shifted vector's object, in block `m.next`, is not written.
    have hdZ : vectorData mc (.loc m.next []) d := vectorData_frame hvM.2 (fun b hb => by
      simp [Ptr.block] at hb; subst hb; exact hR.val _ (by simp; cxx_omega) (by cxx_omega))
    cxx_vcgen
    have hdrb : d.block ≠ some m.next := fun e => by have := hdfresh _ e; cxx_omega
    rw [wp_vector_size hvxc]
    have hult : i.ult (BitVec.ofNat 64 (List.map Storable.toVal xs).length) = decide (i.toNat < xs.length) := by
      simp [BitVec.ult, toNat_ofNat_lt hxl]
    rw [hult]
    have hq : (shift / BitVec.ofNat 64 W).toNat = shift.toNat / W := hnic _ hK
    have hsr : (shift % BitVec.ofNat 64 W).toNat = shift.toNat % W := hrs _ hK
    refine ⟨fun hge => ?_, fun hlt => ?_⟩
    · -- The last limb: the bits shifted out of the top limb of `this`.
      have hin : i.toNat = xs.length := by simp at hge; cxx_omega
      have hkN : shift.toNat / W + xs.length < Z.length := by cxx_omega
      refine ⟨KeepsExcept.refl _ hR.wf, fun hR1 => ?_⟩
      apply wp_vector_back hvZ (by simp; cxx_omega)
      intro d1 hd1
      rw [vectorData_unique hd1 hdZ]
      have hlast : (List.map Storable.toVal Z).length - 1 = shift.toNat / W + xs.length := by simp; cxx_omega
      rw [hlast]
      obtain ⟨m7, hw7⟩ := arrayAt_write_exists (vectorAt_arrayAt hvZ hdZ (by cxx_omega)) _ hkN (Storable.toVal sv)
      obtain ⟨hv7, hd7, b7, q7, hq7, hb7⟩ := store_result hvZ hdZ hdrb hkN hw7
      have hw7' := hw7
      rw [hq7] at hw7'
      have := hdfresh _ hb7
      have := hdlt _ hb7
      refine ⟨m7, hw7, hTail m7 _ (by cxx_kept) hv7 hd7 ?_⟩
      have hset := value_set Z _ sv hkN
      rw [hz _ hkN (by cxx_omega)] at hset
      rw [hin, List.take_of_length_le (Nat.le_refl _)] at hval
      have hsh : 2 ^ shift.toNat = 2 ^ (W * (shift.toNat / W)) * 2 ^ (shift.toNat % W) := by
        rw [← Nat.pow_add, Nat.div_add_mod]
      rw [hsh, ← hval]
      simp only [show (0 : BitVec W).toNat = 0 from rfl, Nat.mul_zero, Nat.add_zero] at hset
      rw [Nat.mul_comm sv.toNat]
      cxx_omega
    · -- Limb `i`.
      have hi : i.toNat < xs.length := by simpa using hlt
      have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
        rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by simp; cxx_omega)]; simp
      have hk : shift.toNat / W + i.toNat < Z.length := by cxx_omega
      apply wp_vector_index hvxc i (by simpa using hi)
      intro d1 hd1
      rw [vectorData_unique hd1 hdxc]
      have hAx := vectorAt_arrayAt hvxc hdxc (by cxx_omega)
      have hWs : (BitVec.ofNat 64 W - shift % BitVec.ofNat 64 W).toNat = W - shift.toNat % W := by
        rw [BitVec.toNat_sub, hK, hsr]
        have hW64 : W ≤ 64 := by decide
        generalize shift.toNat % W = r at hsW ⊢
        cxx_omega
      refine ⟨_, read_offset_arrayAt hAx _ hi, _, Storable.ofVal_toVal _, by simp, by rw [hsr]; exact hsW, by simp,
        by rw [hWs]; exact Nat.lt_of_lt_of_le (Nat.sub_lt hW0 (Nat.pos_of_ne_zero hs0)) (by decide), ?_⟩
      have hidx : (i + shift / BitVec.ofNat 64 W).toNat = shift.toNat / W + i.toNat := by
        rw [BitVec.toNat_add, hq, Nat.mod_eq_of_lt (by cxx_omega)]; cxx_omega
      apply wp_vector_index hvZ _ (by rw [hidx]; simpa using hk)
      intro d2 hd2
      rw [vectorData_unique hd2 hdZ, hidx]
      obtain ⟨m5, hw5⟩ := arrayAt_write_exists (vectorAt_arrayAt hvZ hdZ (by cxx_omega)) _ hk
        (Storable.toVal (xs[i.toNat] <<< (shift % BitVec.ofNat 64 W).toNat ||| sv))
      obtain ⟨hv5, -, b5, q5, hq5, hb5⟩ := store_result hvZ hdZ hdrb hk hw5
      have hxi := xs[i.toNat].isLt
      have hlo : (xs[i.toNat] <<< (shift % BitVec.ofNat 64 W).toNat ||| sv).toNat =
          (xs[i.toNat].toNat * 2 ^ (shift.toNat % W)) % 2 ^ W + sv.toNat := by
        rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, hsr, Nat.shiftLeft_eq]
        exact shl_or W _ _ _ (by cxx_omega) hsv
      have hhi : (xs[i.toNat] >>> (BitVec.ofNat 64 W - shift % BitVec.ofNat 64 W).toNat).toNat =
          xs[i.toNat].toNat / 2 ^ (W - shift.toNat % W) := by
        rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hWs]
      have hw5' := hw5
      rw [hq5] at hw5'
      have := hdfresh _ hb5
      have := hdlt _ hb5
      refine ⟨m5, hw5, by cxx_kept, ⟨_, hv5, by simp [hZl], by cxx_omega, ?_, fun k hk' hle => ?_, ?_⟩,
        by rw [hi1]; cxx_omega⟩
      · rw [hhi]; exact shr_lt W _ _ (by cxx_omega) hxi
      · rw [hi1] at hle
        rw [List.getElem_set_ne (by cxx_omega)]
        exact hz k (by simpa using hk') (by cxx_omega)
      · rw [hhi, hi1, value_take_succ xs _ hi]
        have hset := value_set Z _ (xs[i.toNat] <<< (shift % BitVec.ofNat 64 W).toNat ||| sv) hk
        rw [hz _ hk (by cxx_omega), hlo] at hset
        simp only [show (0 : BitVec W).toNat = 0 from rfl, Nat.mul_zero, Nat.add_zero] at hset
        have e1 : 2 ^ (W * (shift.toNat / W + (i.toNat + 1))) =
            2 ^ (W * (shift.toNat / W + i.toNat)) * 2 ^ W := by
          rw [← Nat.add_assoc, Nat.mul_succ, Nat.pow_add]
        rw [e1]
        exact shl_step_val _ _ _ _ _ _ _ _ _ _ _ _ hset hval (shl_split W _ _ (by cxx_omega))
          (by rw [Nat.mul_add, Nat.pow_add])

/-- **`operator>>`**: the magnitude is shifted, the sign kept (zero is made `Plus` by
the constructor), in the return slot `ret` (outside `x` and its storage), in fresh storage; `x` is unchanged, only
`ret`'s block changes below `m.next`, and the rest of `ret`'s block (the paths disjoint from `rp`) reads the same. The
limb count is below `2^63`: `crend() - removed_items_count` converts the count to a signed difference. -/
theorem shr_correct (tb : Nat) (tp : List Nat) (rb : Nat) (rp : List Nat) (xs : List (BitVec W)) (sx : BitVec 8)
    (shift : BitVec 64) (m : Mem) (hwf : m.wf) (hx : bigIntAt m tb tp xs sx) (hsx : sx = 0 ∨ sx = 1)
    (hlen : xs.length < 2 ^ 60)
    (v0 v1 : Val) (hret : m.read (.loc rb rp) = some (.struct [v0, v1])) (hrt : rb ≠ tb)
    (hrsx : ∀ d, vectorData m (.loc tb (tp ++ [0])) d → d.block ≠ some rb) :
    wpOk (Cpp.yabil.bigint.BigInt.«operator>>» (.loc tb tp) shift (.loc rb rp)) (fun _ m' =>
      ∃ zs : List (BitVec W), ∃ sz : BitVec 8, bigIntAt m' rb rp zs sz ∧ WellFormed zs sz ∧
        toInt zs sz = (if sx = 1 then -((value xs / 2 ^ shift.toNat : Nat) : Int) else (value xs / 2 ^ shift.toNat : Nat)) ∧
        bigIntAt m' tb tp xs sx ∧ m'.wf ∧ m.next ≤ m'.next ∧ (∀ b', b' < m.next → b' ≠ rb → m'.val b' = m.val b') ∧
        (∀ d, vectorData m' (.loc rb (rp ++ [0])) d → ∀ b', d.block = some b' → m.next ≤ b') ∧
        (∀ q, PathDisjoint rp q → m'.read (.loc rb q) = m.read (.loc rb q))) m := by
  obtain ⟨hvx, hsx'⟩ := hx
  cxx_vcgen [Cpp.yabil.bigint.BigInt.«operator>>»]
  refine ⟨by decide, by decide, ?_⟩
  simp only [Ptr.field_loc]
  have htb : tb < m.next := by obtain ⟨_, _, he, h⟩ := vectorAt_blk_lt hvx hwf; simp at he; cxx_omega
  have hrb : rb < m.next := Mem.blk_lt_of_read hwf hret
  obtain ⟨dx, hdx⟩ := vectorAt_data hvx
  have hdxl := vectorData_blk_lt hvx hdx hwf
  have hW0 : 0 < W := by decide
  have hK : (BitVec.ofNat 64 W).toNat = W := by decide
  have hnic : ∀ K : BitVec 64, K.toNat = W → (shift / K).toNat = shift.toNat / W := by
    intro K hK; rw [BitVec.toNat_udiv, hK]
  have hrs : ∀ K : BitVec 64, K.toNat = W → (shift % K).toNat = shift.toNat % W := by
    intro K hK; rw [BitVec.toNat_umod, hK]
  have hq := hnic _ hK
  have hsr := hrs _ hK
  have hsplit : 2 ^ shift.toNat = 2 ^ (W * (shift.toNat / W)) * 2 ^ (shift.toNat % W) := by
    rw [← Nat.pow_add, Nat.div_add_mod]
  rw [wp_vector_size hvx]
  have hule : (BitVec.ofNat 64 (List.map Storable.toVal xs).length).ule (shift / BitVec.ofNat 64 W) =
      decide (xs.length ≤ shift.toNat / W) := by
    simp [BitVec.ule, toNat_ofNat_lt (show xs.length < 2 ^ 64 by cxx_omega), hq]
  rw [hule]
  refine ⟨fun hge => ?_, fun hlt => ?_⟩
  · -- All limbs are shifted out: `BigInt()`.
    have hge' : xs.length ≤ shift.toNat / W := by simpa using hge
    obtain ⟨m1, hw1⟩ := Mem.write_exists m rb rp CppClass.yabil.bigint.BigInt.zero _ hret
    refine ⟨m1, hw1, ?_⟩
    cxx_vcgen [Cpp.yabil.bigint.BigInt.«ctor()», vector.ctor]
    simp only [Ptr.field_loc]
    have hr1 := Mem.read_write_same _ _ _ _ _ hw1
    repeat cxx_unfold_classes at hr1
    have hr10 := Mem.read_field _ _ _ 0 hr1
    simp only [Ptr.field_loc] at hr10
    obtain ⟨m2, hw2⟩ := Mem.write_exists m1 rb (rp ++ [0]) (.struct [.ptr .null, .bv 64 0, .bv 64 0]) _ hr10
    have hr21 : m2.read (.loc rb (rp ++ [1])) = some (.bv 8 0) := by
      rw [Mem.read_write_other _ _ _ _ _ _ _ hw2 (Or.inr (PathDisjoint.append_singleton (by decide)))]
      have := Mem.read_field _ _ _ 1 hr1
      simpa [Ptr.field_loc] using this
    obtain ⟨m3, hw3⟩ := Mem.write_exists m2 rb (rp ++ [1]) (Storable.toVal (0#8)) _ hr21
    have hfr : ∀ b, b ≠ rb → m3.val b = m.val b := fun b hb => by
      rw [Mem.val_write_other _ _ _ _ _ _ hw3 (Ne.symm hb), Mem.val_write_other _ _ _ _ _ _ hw2 (Ne.symm hb),
        Mem.val_write_other _ _ _ _ _ _ hw1 (Ne.symm hb)]
    refine ⟨m2, hw2, m3, hw3, [], 0, ⟨vectorAt_empty_of_read ?_, Mem.read_write_same _ _ _ _ _ hw3⟩,
      ⟨by simp [Normalized], fun _ => rfl, Or.inl rfl⟩, ?_, ⟨vectorAt_congr hvx hdx (fun b hb => ?_)
        (fun b hb => hfr b (fun e => hrsx dx hdx (e ▸ hb))), ?_⟩,
      Mem.wf_write (Mem.wf_write (Mem.wf_write hwf hw1) hw2) hw3,
      by rw [Mem.write_next _ _ _ _ hw3, Mem.write_next _ _ _ _ hw2, Mem.write_next _ _ _ _ hw1]; exact Nat.le_refl _,
      fun b _ hne => hfr b hne, fun d hd b hb => ?_, fun q hq => by
        rw [Mem.read_write_other _ _ _ _ _ _ _ hw3 (Or.inr (hq.append_left 1)),
          Mem.read_write_other _ _ _ _ _ _ _ hw2 (Or.inr (hq.append_left 0)),
          Mem.read_write_other _ _ _ _ _ _ _ hw1 (Or.inr hq)]⟩
    · rw [Mem.read_write_other _ _ _ _ _ _ _ hw3 (Or.inr (PathDisjoint.append_singleton (by decide)))]
      exact Mem.read_write_same _ _ _ _ _ hw2
    · have h0 : value xs / 2 ^ shift.toNat = 0 := by
        apply Nat.div_eq_of_lt
        calc value xs < 2 ^ (W * xs.length) := value_lt xs
          _ ≤ 2 ^ (W * (shift.toNat / W)) := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left W hge')
          _ ≤ 2 ^ shift.toNat := Nat.pow_le_pow_right (by decide) (Nat.mul_div_le shift.toNat W)
      rw [h0]; simp [toInt, value]
    · simp [Ptr.block] at hb; subst hb; exact hfr _ (Ne.symm hrt)
    · rw [Mem.read_of_val_eq (hfr _ (Ne.symm hrt))]; exact hsx'
    · have he3 : m3.read (.loc rb (rp ++ [0])) = some (.struct [.ptr .null, .bv 64 0, .bv 64 0]) := by
        rw [Mem.read_write_other _ _ _ _ _ _ _ hw3 (Or.inr (PathDisjoint.append_singleton (by decide)))]
        exact Mem.read_write_same _ _ _ _ _ hw2
      unfold vectorData at hd; rw [Mem.read_field _ _ _ 0 he3] at hd
      simp at hd; subst hd; simp [Ptr.block] at hb
  · have hlt' : shift.toNat / W < xs.length := by simpa using hlt
    rw [wp_vector_size (vectorAt_allocate hvx hwf _)]
    have hxl := vectorAt_length_lt hvx
    simp only [List.length_map] at hxl
    have hN : ∀ K : BitVec 64, K.toNat = W →
        (BitVec.ofNat 64 (List.map Storable.toVal xs).length - shift / K).toNat = xs.length - shift.toNat / W := by
      intro K hK
      rw [BitVec.toNat_sub, hnic K hK, List.length_map, toNat_ofNat_lt hxl]
      cxx_omega
    cxx_step
    · exact max_size_ok (Nat.lt_of_le_of_lt (Nat.le_of_eq (hN _ (by decide))) (by cxx_omega))
    refine ⟨_, by simp [Mem.read_loc], 0#W, Storable.ofVal_toVal _, ?_⟩
    refine wp_vector_ctor_n 64 _ m.next [] _ _ (by cxx_wf) _ (by simp [Mem.read_loc, Mem.val_allocate]; rfl)
      _ _ ?_
    intro m2 hv2 hkm2 hfresh2 _
    have hwf2 := hkm2.wf
    have hn2 := hkm2.next_le
    have hf2 := hkm2.val
    have key : ∀ K : BitVec 64, vectorAt 64 m2 (.loc m.next [])
        (List.replicate (BitVec.ofNat 64 (List.map Storable.toVal xs).length - shift / K).toNat
          (Storable.toVal (0#W))) → K.toNat = W →
        vectorAt 64 m2 (.loc m.next []) ((List.replicate (xs.length - shift.toNat / W) (0#W)).map Storable.toVal) :=
      fun K h hK => by rw [hN K hK] at h; rw [List.map_replicate]; exact h
    replace hv2 := key _ hv2 (by decide)
    simp only [Mem.allocate_next] at hn2 hf2 hfresh2
    obtain ⟨d, hd⟩ := vectorAt_data hv2
    have hdfresh := hfresh2 d hd
    have hdlt := vectorData_blk_lt hv2 hd hwf2
    have hk2 : ∀ b, b < m.next → m2.val b = m.val b := fun b hb => by
      rw [hf2 b (by cxx_omega) (by cxx_omega)]; simp [Mem.val_allocate, show b ≠ m.next by cxx_omega, show b ≠ m.next + 1 by cxx_omega]
    -- `M`: after the temporary `0` is freed.
    have hMv : ∀ b, b ≠ m.next + 1 → (m2.deallocate (m.next + 1)).val b = m2.val b := fun b hne => by
      simp [Mem.val_deallocate, hne]
    have hMwf : (m2.deallocate (m.next + 1)).wf := Mem.wf_deallocate hwf2 (by cxx_omega)
    have hdne : ∀ b, b < m.next + 2 → d.block ≠ some b := fun b hb e => by have := hdfresh b e; cxx_omega
    -- The result's storage is in the blocks the vector's constructor made: `(fun b => m.next + 2 ≤ b ∧ b < m2.next)`.
    -- What any memory `mc` that keeps `M` but for them still has: `this`, its sign, the return slot.
    have hops : ∀ mc, KeepsExcept (fun b => m.next + 2 ≤ b ∧ b < m2.next) (m2.deallocate (m.next + 1)) mc →
        bigIntAt mc tb tp xs sx ∧ vectorData mc (.loc tb (tp ++ [0])) dx ∧
        mc.read (.loc rb rp) = some (.struct [v0, v1]) := by
      intro mc hK
      have hf : ∀ b, b < m.next → mc.val b = m.val b := fun b hb => by
        rw [hK.val b (by simp; cxx_omega) (by cxx_omega), hMv b (by cxx_omega), hk2 b hb]
      have hvb : ∀ b, (Ptr.loc tb (tp ++ [0])).block = some b → mc.val b = m.val b := fun b hb => by
        simp [Ptr.block] at hb; subst hb; exact hf _ htb
      exact ⟨⟨vectorAt_congr hvx hdx hvb (fun b hb => hf b (hdxl b hb)), by rw [Mem.read_of_val_eq (hf _ htb)]; exact hsx'⟩,
        vectorData_frame hdx hvb, by rw [Mem.read_of_val_eq (hf _ hrb)]; exact hret⟩
    -- The end shared by both branches: the constructor from `shifted`, its destructor, the frees.
    have hTail : ∀ (mc : Mem) (Z : List (BitVec W)), KeepsExcept (fun b => m.next + 2 ≤ b ∧ b < m2.next) (m2.deallocate (m.next + 1)) mc →
        vectorAt 64 mc (.loc m.next []) (Z.map Storable.toVal) → vectorData mc (.loc m.next []) d →
        value Z = value xs / 2 ^ shift.toNat →
        ∃ v, mc.read (Ptr.loc tb (tp ++ [1])) = some v ∧ ∃ a, Storable.ofVal v = some a ∧
          wp (Cpp.yabil.bigint.BigInt.«ctor(std::vector<bigint_base_t> &&, Sign)» (Ptr.loc rb rp) (Ptr.loc m.next []) a)
            (fun _ m' => wp (vector.dtor 64 (Ptr.loc m.next []))
              (fun _ m' => (m'.val m.next).isSome = true ∧ ∃ zs sz, bigIntAt (m'.deallocate m.next) rb rp zs sz ∧
                WellFormed zs sz ∧ toInt zs sz = (if sx = 1 then -((value xs / 2 ^ shift.toNat : Nat) : Int) else (value xs / 2 ^ shift.toNat : Nat)) ∧
                bigIntAt (m'.deallocate m.next) tb tp xs sx ∧ (m'.deallocate m.next).wf ∧
                m.next ≤ (m'.deallocate m.next).next ∧
                (∀ b', b' < m.next → b' ≠ rb → (m'.deallocate m.next).val b' = m.val b') ∧
                (∀ d, vectorData (m'.deallocate m.next) (.loc rb (rp ++ [0])) d → ∀ b', d.block = some b' → m.next ≤ b') ∧
                (∀ q, PathDisjoint rp q → (m'.deallocate m.next).read (.loc rb q) = m.read (.loc rb q)))
              (fun _ _ => False) m')
            (fun _ m' => wp (vector.dtor 64 (Ptr.loc m.next [])) (fun _ m' => (m'.val m.next).isSome = true ∧ False)
              (fun _ _ => False) m') mc := by
      intro mc Z hK hvZ hdZ hval
      obtain ⟨⟨hvxc, hsxc⟩, hdxc, hretc⟩ := hops mc hK
      refine ⟨_, hsxc, sx, by simp, ?_⟩
      refine wp_consequence (fun _ m5 h => ?_) (fun _ _ h => h.elim)
        (ctor_vector_sign_paths rb rp m.next [] Z sx mc hK.wf v0 v1 hretc hvZ (by cxx_omega)
          (fun d' hd' e => by rw [vectorData_unique hd' hdZ] at e; have := hdfresh rb e; cxx_omega))
      obtain ⟨zs', hvz5, hsz5, hzv', hnz', hraw5, hk5, hvd5, -, hp5⟩ := h
      have hwf5 := hk5.wf
      have hn5 := hk5.next_le
      have hf5 := movedBlocks_val hk5
      apply wp_vector_dtor hwf5 (vectorAt_empty_of_read hraw5)
      intro m6 hkm6 hn6 _
      have hf6 := hkm6.val_of_next_eq hwf5 hn6
      have hwf6 := hkm6.wf
      have hm6 : ∀ b, m6.val b = m5.val b := fun b => hf6 b (fun d hd => by
        unfold vectorData at hd; rw [Mem.read_field m5 _ _ 0 hraw5] at hd
        simp at hd; subst hd; simp [Ptr.block])
      have hv0 : m6.val m.next = some (.struct [.ptr .null, .bv 64 0, .bv 64 0]) := by
        rw [hm6]; exact val_of_read_nil hraw5
      have hmcn : m2.next ≤ mc.next := by have := hK.next_le; simpa using this
      have hkm : ∀ b, b < m.next → b ≠ rb → (m6.deallocate m.next).val b = mc.val b := fun b hb hne => by
        simp only [Mem.val_deallocate, show b ≠ m.next by cxx_omega, ite_false]
        rw [hm6, hf5 b (by cxx_omega) hne (by cxx_omega) (fun d' hd' e => by
          rw [vectorData_unique hd' hdZ] at e; have := hdfresh b e; cxx_omega)]
      have hmc : ∀ b, b < m.next → mc.val b = m.val b := fun b hb => by
        rw [hK.val b (by simp; cxx_omega) (by cxx_omega), hMv b (by cxx_omega), hk2 b hb]
      refine ⟨by rw [hv0]; rfl, zs', _, ⟨vectorAt_deallocate_struct (vectorAt_frame hvz5 hwf5 (fun b _ => hm6 b)) hv0
          (by simp [Ptr.block]; cxx_omega), by
            rw [Mem.read_deallocate_other (by cxx_omega), Mem.read_of_val_eq (hm6 rb), hsz5]⟩, ⟨hnz', ?_, ?_⟩, ?_,
        ⟨vectorAt_congr hvx hdx (fun b hb => by
            obtain rfl : tb = b := by simpa [Ptr.block] using hb
            rw [hkm _ htb (Ne.symm hrt), hmc _ htb])
          (fun b hb => by rw [hkm _ (hdxl b hb) (fun e => hrsx dx hdx (e ▸ hb)), hmc _ (hdxl b hb)]),
         by rw [Mem.read_of_val_eq (hkm _ htb (Ne.symm hrt)), Mem.read_of_val_eq (hmc _ htb)]; exact hsx'⟩,
        Mem.wf_deallocate hwf6 (by cxx_omega), by simp; cxx_omega, fun b hb hne => by rw [hkm b hb hne, hmc b hb],
        fun d' hd' b' hb' => ?_, fun q hq => by
          rw [Mem.read_deallocate_other (by cxx_omega), Mem.read_of_val_eq (hm6 rb), hp5 q hq,
            Mem.read_of_val_eq (hmc _ hrb)]⟩
      · intro h; simp [h]
      · by_cases hz : zs' = [] <;> rcases hsx with h | h <;> simp [hz, h]
      · have hz := eq_nil_iff_val_eq_zero zs' hnz'
        rw [hzv', hval] at hz
        by_cases h0 : zs' = []
        · rw [hz.1 h0]; simp [h0, toInt, value]
        · simp only [h0, ite_false]
          rw [toInt_ofSign _ _ hsx, hzv', hval]
          rcases hsx with h | h <;> simp [h]
      · have hd5 : vectorData m5 (.loc rb (rp ++ [0])) d' := vectorData_frame hd' (fun b hb => by
          simp [Ptr.block] at hb; subst hb; simp [Mem.val_deallocate, show rb ≠ m.next by cxx_omega, hm6])
        rw [vectorData_unique hd5 (hvd5 d hdZ)] at hb'
        have := hdfresh b' hb'; cxx_omega
    have hsW : shift.toNat % W < W := Nat.mod_lt _ hW0
    have hvM : vectorAt 64 (m2.deallocate (m.next + 1)) (.loc m.next [])
        ((List.replicate (xs.length - shift.toNat / W) (0#W)).map Storable.toVal) ∧
        vectorData (m2.deallocate (m.next + 1)) (.loc m.next []) d := by
      have hvb : ∀ b, (Ptr.loc m.next []).block = some b → (m2.deallocate (m.next + 1)).val b = m2.val b :=
        fun b hb => by simp [Ptr.block] at hb; subst hb; exact hMv _ (by cxx_omega)
      exact ⟨vectorAt_congr hv2 hd hvb (fun b hb => hMv b (fun e => hdne b (by cxx_omega) (e ▸ hb))),
        vectorData_frame hd hvb⟩
    have hti : (shift / BitVec.ofNat 64 W).toInt = ((shift.toNat / W : Nat) : Int) := by
      rw [BitVec.toInt_eq_toNat_of_lt (by rw [hq]; cxx_omega), hq]
    have hm2 : m.next + 2 ≤ m2.next := by simpa using hn2
    refine ⟨by rw [hf2 _ (by simp) (by simp)]; simp [Mem.val_allocate], fun h0 => ?_, fun h0 => ?_⟩
    · -- A whole number of limbs: copy the limbs from `removed_items_count` on.
      have hs0 : shift.toNat % W = 0 := by
        have h1 : shift % BitVec.ofNat 64 W = 0#64 := by simpa using h0
        have h2 := congrArg BitVec.toNat h1
        rwa [hsr] at h2
      simp only [Mem.allocate_next]
      have hK0 := KeepsExcept.refl (fun b => m.next + 2 ≤ b ∧ b < m2.next) hMwf
      refine wp_vector_begin (hops _ hK0).1.1 _ _ (fun d1 hd1 => ?_)
      rw [vectorData_unique hd1 (hops _ hK0).2.1]
      refine ⟨_, by simp [Mem.read_loc, Mem.val_allocate], dx, Storable.ofVal_toVal _, ?_⟩
      have hKA := hK0.allocate (Storable.toVal dx)
      have hAx := vectorAt_arrayAt (hops _ hKA).1.1 (hops _ hKA).2.1 (by cxx_omega)
      rw [hti, wp_ptrAdd_nat_arrayAt hAx _ (by cxx_omega)]
      refine wp_vector_end (hops _ hKA).1.1 _ _ (fun d1 hd1 => ?_)
      rw [vectorData_unique hd1 (hops _ hKA).2.1]
      have hvbA : ∀ b, (Ptr.loc m.next []).block = some b →
          ((m2.deallocate (m.next + 1)).allocate (Storable.toVal dx)).val b = (m2.deallocate (m.next + 1)).val b :=
        fun b hb => by simp [Ptr.block] at hb; subst hb; exact Mem.val_allocate_ne (by simp; cxx_omega)
      have hvMA := vectorAt_congr hvM.1 hvM.2 hvbA (fun b hb => Mem.val_allocate_ne (by have := hdlt b hb; simp; cxx_omega))
      have hdMA := vectorData_frame hvM.2 hvbA
      have hAd := vectorAt_arrayAt hvMA hdMA (by simp; cxx_omega)
      refine wp_vector_begin hvMA _ _ (fun d1 hd1 => ?_)
      rw [vectorData_unique hd1 hdMA]
      simp only [List.length_map]
      rw [show dx.offset ↑xs.length = (dx.offset ↑(shift.toNat / W)).offset ↑(xs.drop (shift.toNat / W)).length by
        rw [Ptr.offset_offset, List.length_drop]; congr 1; cxx_omega]
      refine wp_copy_ptr (fun _ => by simp [Storable.toVal]) (fun _ => arrayAt_drop hAx _ (by cxx_omega))
        (fun _ => hAd) (by simp <;> cxx_omega) (fun _ e => ?_) _ _ (fun m' hA' hcm' _ => ?_)
      · obtain ⟨bx, px, ix, _, hdx', _⟩ := hAx
        have h1 := hdxl bx (by rw [hdx']; rfl)
        have h2 := hdfresh bx (by rw [← e, hdx']; simp [Ptr.offset_elem, Ptr.block])
        cxx_omega
      obtain ⟨hfr', hlen', _, _, _, _⟩ := hcm'
      have hdM : ∀ b, d.block = some b → b < m2.next := fun b hb => by have := hdlt b hb; cxx_omega
      refine ⟨by rw [hfr' _ (fun e => by have := hdM _ e; simp at this)]; simp [Mem.val_allocate], ?_⟩
      have hvbm : ∀ b, (Ptr.loc m.next []).block = some b →
          m'.val b = ((m2.deallocate (m.next + 1)).allocate (Storable.toVal dx)).val b :=
        fun b hb => by simp [Ptr.block] at hb; subst hb; exact hfr' _ (fun e => by have := hdfresh _ e; cxx_omega)
      have hvS' := vectorAt_of_storage (xs := xs.drop (shift.toNat / W) ++
          (List.replicate (xs.length - shift.toNat / W) (0#W)).drop (xs.drop (shift.toNat / W)).length)
        hvMA hvbm (by simp <;> cxx_omega) (fun d' hd' => by
          rw [vectorData_unique hd' hdMA]; exact ⟨fun _ => hA' (by simp; cxx_omega), hlen'⟩)
      have hdS' := vectorData_frame hdMA hvbm
      have hvbD : ∀ b, (Ptr.loc m.next []).block = some b →
          (m'.deallocate (m2.deallocate (m.next + 1)).next).val b = m'.val b :=
        fun b hb => by simp [Ptr.block] at hb; subst hb; simp [Mem.val_deallocate]; cxx_omega
      refine hTail _ _ (by cxx_kept) (vectorAt_congr hvS' hdS' hvbD (fun b hb => by
        simp [Mem.val_deallocate]; have := hdM b hb; cxx_omega)) (vectorData_frame hdS' hvbD) ?_
      rw [List.length_drop, List.drop_replicate, Nat.sub_self, List.replicate_zero, List.append_nil,
        ← value_drop xs _ (by cxx_omega), hsplit, hs0]
      simp
    · have hs0 : shift.toNat % W ≠ 0 := fun h => h0 (by
        have : shift % BitVec.ofNat 64 W = 0#64 := BitVec.eq_of_toNat_eq (by rw [hsr, h]; rfl)
        simp [this])
      simp only [Mem.allocate_next]
      -- Before the loop, only blocks of the iterators, the lambda and `shifted_val` change: those after `M`.
      have hnd : ∀ mc, KeepsExcept (fun _ => False) (m2.deallocate (m.next + 1)) mc →
          KeepsExcept (fun b => m.next + 2 ≤ b ∧ b < m2.next) (m2.deallocate (m.next + 1)) mc :=
        fun mc h => h.mono fun _ _ h => h.elim
      have hvS : ∀ mc, KeepsExcept (fun _ => False) (m2.deallocate (m.next + 1)) mc →
          vectorAt 64 mc (.loc m.next []) ((List.replicate (xs.length - shift.toNat / W) (0#W)).map Storable.toVal) ∧
          vectorData mc (.loc m.next []) d := by
        intro mc h
        have hvb : ∀ b, (Ptr.loc m.next []).block = some b → mc.val b = (m2.deallocate (m.next + 1)).val b :=
          fun b hb => by simp [Ptr.block] at hb; subst hb; exact h.val _ (by simp; cxx_omega) id
        exact ⟨vectorAt_congr hvM.1 hvM.2 hvb (fun b hb => h.val b (by simpa using hdlt b hb) id),
          vectorData_frame hvM.2 hvb⟩
      have hK1 : KeepsExcept (fun _ => False) (m2.deallocate (m.next + 1))
          ((m2.deallocate (m.next + 1)).allocate (Storable.toVal (0#W))) := (Cxx.KeepsExcept.refl _ hMwf).allocate _
      refine wp_vector_end (hops _ (hnd _ (hK1.allocate _))).1.1 _ _ (fun d1 hd1 => ?_)
      rw [vectorData_unique hd1 (hops _ (hnd _ (hK1.allocate _))).2.1]
      cxx_vcgen [reverse_iterator.ctor, reverse_iterator.minus, reverse_iterator.base]
      refine exists_write_fresh (fun m3 hw3 => ?_)
      have hK3 : KeepsExcept (fun _ => False) (m2.deallocate (m.next + 1)) m3 := by cxx_kept
      refine wp_vector_begin (hops _ (hnd _ ((hK3.allocate _).allocate _))).1.1 _ _ (fun d1 hd1 => ?_)
      rw [vectorData_unique hd1 (hops _ (hnd _ ((hK3.allocate _).allocate _))).2.1]
      refine exists_write_fresh (fun m4 hw4 => ?_)
      have hK4 : KeepsExcept (fun _ => False) (m2.deallocate (m.next + 1)) m4 := by cxx_kept
      have hr4 := Mem.read_field _ _ _ 0 (Mem.read_write_same _ _ _ _ _ hw4)
      simp only [Mem.allocate_next, Ptr.field_loc] at hr4
      refine ⟨_, by rw [Ptr.field_loc]; exact hr4, dx, rfl, ?_⟩
      have hA4 := vectorAt_arrayAt (hops _ (hnd _ hK4)).1.1 (hops _ (hnd _ hK4)).2.1 (by cxx_omega)
      rw [hti, wp_ptrAdd_nat_arrayAt hA4 _ (by cxx_omega)]
      refine exists_write (by
        rw [Mem.read_write_other _ _ _ _ _ _ _ hw4 (Or.inl (by simp))]; simp [Mem.read_loc, Mem.val_allocate]; rfl)
        (fun m5 hw5 => ?_)
      have hK5 : KeepsExcept (fun _ => False) (m2.deallocate (m.next + 1)) m5 := by cxx_kept
      refine wp_vector_end (hvS _ (hK5.allocate _)).1 _ _ (fun d1 hd1 => ?_)
      rw [vectorData_unique hd1 (hvS _ (hK5.allocate _)).2]
      refine exists_write_fresh (fun m6 hw6 => ?_)
      have hK6 : KeepsExcept (fun _ => False) (m2.deallocate (m.next + 1)) m6 := by cxx_kept
      simp only [List.nil_append]
      refine exists_write (by
        simp [Mem.read_loc, Mem.val_allocate, CppClass.yabil.bigint.BigInt.«operator>>».lambda_1.indeterminate]; rfl)
        (fun m7 hw7 => ?_)
      refine exists_write (by
        rw [Mem.read_write_other _ _ _ _ _ _ _ hw7 (Or.inr (PathDisjoint.of_ne_head [] [] (by decide)))]
        simp [Mem.read_loc, Mem.val_allocate, CppClass.yabil.bigint.BigInt.«operator>>».lambda_1.indeterminate]; rfl)
        (fun m8 hw8 => ?_)
      have hn3 : m3.next = m2.next + 2 := by rw [Mem.write_next _ _ _ _ hw3]; simp
      have hn5 : m5.next = m2.next + 4 := by
        rw [Mem.write_next _ _ _ _ hw5, Mem.write_next _ _ _ _ hw4]; simp [hn3]
      have hn6 : m6.next = m2.next + 5 := by rw [Mem.write_next _ _ _ _ hw6]; simp [hn5]
      have hn8 : m8.next = m2.next + 6 := by
        rw [Mem.write_next _ _ _ _ hw8, Mem.write_next _ _ _ _ hw7]; simp [hn6]
      simp only [Mem.deallocate_next, hn3, hn5, hn6, hn8]
      refine wp_consequence (Q := fun _ mc => ∃ Z : List (BitVec W),
          vectorAt 64 mc (.loc m.next []) (Z.map Storable.toVal) ∧ vectorData mc (.loc m.next []) d ∧
          value Z = value xs / 2 ^ shift.toNat ∧ KeepsExcept (fun b => m.next + 2 ≤ b ∧ b < m2.next) (m2.deallocate (m.next + 1)) mc ∧
          mc.next = m2.next + 7 ∧
          ∀ b, m2.next ≤ b → b < m2.next + 7 → (mc.val b).isSome = true)
        (E := fun _ _ => False) (fun _ mc hP => ?_) (fun _ _ h => (h : False).elim) ?_
      · -- The frees of the iterators, the lambda and `shifted_val`, then the shared end.
        obtain ⟨Z, hvZ, hdZ, hval, hKc, hnc, hsome⟩ := hP
        have hm2 : m.next + 2 ≤ m2.next := by simpa using hn2
        have hCv : ∀ b, b < m2.next → (((((((mc.deallocate (m2.next + 6)).deallocate (m2.next + 5)).deallocate
            (m2.next + 4)).deallocate (m2.next + 2)).deallocate (m2.next + 2 + 1)).deallocate (m2.next + 1)).deallocate
            m2.next).val b = mc.val b := by
          intro b hb; repeat rw [Mem.val_deallocate_ne (by cxx_omega)]
        have hvb : ∀ b, (Ptr.loc m.next []).block = some b → (((((((mc.deallocate (m2.next + 6)).deallocate
            (m2.next + 5)).deallocate (m2.next + 4)).deallocate (m2.next + 2)).deallocate (m2.next + 2 + 1)).deallocate
            (m2.next + 1)).deallocate m2.next).val b = mc.val b :=
          fun b hb => by simp [Ptr.block] at hb; subst hb; exact hCv _ (by cxx_omega)
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hTail _ Z ?_ (vectorAt_congr hvZ hdZ hvb
          (fun b hb => hCv b (by simpa using hdlt b hb))) (vectorData_frame hdZ hvb) hval⟩
        rotate_right
        · cxx_kept
        all_goals (repeat rw [Mem.val_deallocate_ne (by cxx_omega)]); exact hsome _ (by cxx_omega) (by cxx_omega)
      · cxx_unfold
        have hK8n : KeepsExcept (fun _ => False) (m2.deallocate (m.next + 1)) m8 := by cxx_kept
        -- The iterators, the lambda and `shifted_val` before the loop.
        have hv83 : ∀ b, b < m2.next + 2 → m8.val b = m3.val b := by
          intro b hb
          rw [Mem.val_write_other _ _ _ _ _ _ hw8 (by rw [hn6]; cxx_omega), Mem.val_write_other _ _ _ _ _ _ hw7 (by rw [hn6]; cxx_omega),
            Mem.val_allocate_ne (by rw [hn6]; cxx_omega), Mem.val_write_other _ _ _ _ _ _ hw6 (by rw [hn5]; cxx_omega),
            Mem.val_allocate_ne (by rw [hn5]; cxx_omega), Mem.val_write_other _ _ _ _ _ _ hw5 (by rw [hn3]; cxx_omega),
            Mem.val_write_other _ _ _ _ _ _ hw4 (by simp only [Mem.allocate_next, hn3]; cxx_omega),
            Mem.val_allocate_ne (by simp only [Mem.allocate_next, hn3]; cxx_omega), Mem.val_allocate_ne (by rw [hn3]; cxx_omega)]
        have hv85 : ∀ b, b < m2.next + 4 → m2.next + 2 ≤ b → m8.val b = m5.val b := by
          intro b hb hb'
          rw [Mem.val_write_other _ _ _ _ _ _ hw8 (by rw [hn6]; cxx_omega), Mem.val_write_other _ _ _ _ _ _ hw7 (by rw [hn6]; cxx_omega),
            Mem.val_allocate_ne (by rw [hn6]; cxx_omega), Mem.val_write_other _ _ _ _ _ _ hw6 (by rw [hn5]; cxx_omega),
            Mem.val_allocate_ne (by rw [hn5]; cxx_omega)]
        have hv86 : m8.val (m2.next + 4) = m6.val (m2.next + 4) := by
          rw [Mem.val_write_other _ _ _ _ _ _ hw8 (by rw [hn6]; cxx_omega), Mem.val_write_other _ _ _ _ _ _ hw7 (by rw [hn6]; cxx_omega),
            Mem.val_allocate_ne (by rw [hn6]; cxx_omega)]
        have hr14 : m8.read (.loc (m2.next + 1) [0]) = some (.ptr (dx.offset ↑xs.length)) := by
          rw [Mem.read_of_val_eq (hv83 _ (by cxx_omega))]
          have := Mem.read_field _ _ _ 0 (Mem.read_write_same _ _ _ _ _ hw3)
          simpa [Ptr.field_loc] using this
        have hr17 : m8.read (.loc (m2.next + 2) [0]) = some (.ptr (dx.offset ↑(shift.toNat / W))) := by
          rw [Mem.read_of_val_eq (hv85 _ (by cxx_omega) (by cxx_omega))]
          have := Mem.read_field _ _ _ 0 (Mem.read_write_same _ _ _ _ _ hw5)
          simpa [Ptr.field_loc, hn3] using this
        have hr18 : (m8.val (m2.next + 3)).isSome = true := by
          rw [hv85 _ (by cxx_omega) (by cxx_omega), Mem.val_write_other _ _ _ _ _ _ hw5 (by rw [hn3]; cxx_omega)]
          have := Mem.val_isSome_of_read (Mem.read_write_same _ _ _ _ _ hw4)
          simpa [hn3] using this
        have hr21 : m8.read (.loc (m2.next + 4) [0]) =
            some (.ptr (d.offset ↑(xs.length - shift.toNat / W))) := by
          rw [Mem.read_of_val_eq hv86]
          have := Mem.read_field _ _ _ 0 (Mem.read_write_same _ _ _ _ _ hw6)
          simpa [Ptr.field_loc, hn5] using this
        have hrl0 : m8.read (.loc (m2.next + 5) [0]) = some (Storable.toVal (shift % BitVec.ofNat 64 W)) := by
          rw [← hn6, Mem.read_write_other _ _ _ _ _ _ _ hw8 (Or.inr (PathDisjoint.of_ne_head [] [] (by decide)))]
          exact Mem.read_write_same _ _ _ _ _ hw7
        have hrl1 : m8.read (.loc (m2.next + 5) [1]) = some (Storable.toVal (Ptr.loc m2.next [])) := by
          rw [← hn6]; simpa using Mem.read_write_same _ _ _ _ _ hw8
        have hrsv : m8.read (.loc m2.next []) = some (Storable.toVal (0#W)) := by
          rw [Mem.read_of_val_eq (hv83 _ (by cxx_omega)), Mem.read_loc,
            Mem.val_write_other _ _ _ _ _ _ hw3 (by simp), Mem.val_allocate_ne (by simp)]
          simp [Mem.val_allocate]
        obtain ⟨bx, prex, ix, esx, hdxe, -⟩ := hA4
        have hli : ∀ j : Nat, (dx.offset (j : Int)).lastIndex = ix + j := by
          intro j; rw [hdxe, Ptr.offset_elem]; simp [Ptr.lastIndex]; cxx_omega
        rw [wp_bind]
        -- The loop writes the result's storage, `shifted_val` and the iterators `first` and `result`.
        apply wp_forever_rel (KeepsExcept (fun b => (m.next + 2 ≤ b ∧ b < m2.next) ∨ b = m2.next ∨ b = m2.next + 1 ∨ b = m2.next + 4)) (fun h₁ h₂ => h₁.trans h₂ fun _ _ h => h) _ _
          (fun _ mc => ∃ k, ∃ T : List (BitVec W), ∃ sv : BitVec W,
            k ≤ xs.length - shift.toNat / W ∧ T.length = k ∧
            vectorAt 64 mc (.loc m.next [])
              ((List.replicate (xs.length - shift.toNat / W - k) (0#W) ++ T).map Storable.toVal) ∧
            vectorData mc (.loc m.next []) d ∧
            mc.read (.loc (m2.next + 1) [0]) = some (.ptr (dx.offset ↑(xs.length - k))) ∧
            mc.read (.loc (m2.next + 4) [0]) = some (.ptr (d.offset ↑(xs.length - shift.toNat / W - k))) ∧
            mc.read (.loc m2.next []) = some (Storable.toVal sv) ∧ mc.next = m2.next + 7 ∧
            value T * 2 ^ (shift.toNat % W) + sv.toNat / 2 ^ (W - shift.toNat % W) = value (xs.drop (xs.length - k)) ∧
            sv.toNat % 2 ^ (W - shift.toNat % W) = 0)
          (fun _ mc => match mc.read (.loc (m2.next + 1) [0]) with
            | some (.ptr p) => p.lastIndex
            | _ => 0) _ _ _ (KeepsExcept.refl _ (Mem.wf_allocate hK8n.wf _))
        · have hA8 : ∀ (v : Val) b, b < m2.next + 6 → (m8.allocate v).val b = m8.val b :=
            fun _ b hb => Mem.val_allocate_ne (by rw [hn8]; cxx_omega)
          refine ⟨0, [], 0#W, by cxx_omega, rfl, by simpa using (hvS _ (hK8n.allocate _)).1, (hvS _ (hK8n.allocate _)).2,
            ?_, ?_, ?_, by simp [hn8], by simp [value], by simp⟩
          · rw [Mem.read_of_val_eq (hA8 _ _ (by cxx_omega))]; simpa using hr14
          · rw [Mem.read_of_val_eq (hA8 _ _ (by cxx_omega))]; simpa using hr21
          · rw [Mem.read_of_val_eq (hA8 _ _ (by cxx_omega))]; exact hrsv
        · rintro _ mc ⟨k, T, sv, hkN, hTl, hvZ, hdZ, h14, h21, hsv, hnc, hval, hmod⟩ hR
          have hKc : KeepsExcept (fun b => m.next + 2 ≤ b ∧ b < m2.next) (m2.deallocate (m.next + 1)) mc := by cxx_kept
          -- The lambda and the end iterators are not written.
          have hfix : ∀ b, b = m2.next + 2 ∨ b = m2.next + 3 ∨ b = m2.next + 5 → mc.val b = m8.val b := fun b hb => by
            rw [hR.val b (by simp [hn8]; cxx_omega) (by cxx_omega), Mem.val_allocate_ne (by rw [hn8]; cxx_omega)]
          -- The copy of `result`, made after the loop, is the block the loop starts with.
          have h25 : (mc.val (m2.next + 6)).isSome = true := by
            rw [hR.val _ (by simp [hn8]) (by cxx_omega)]; simp [Mem.val_allocate, hn8]
          cxx_vcgen [reverse_iterator.ne, reverse_iterator.eq, reverse_iterator.base, reverse_iterator.deref,
            reverse_iterator.increment, reverse_iterator.inc, Cpp.yabil.bigint.BigInt.«operator>>».lambda_1.«operator()»]
          simp only [Ptr.field_loc, List.nil_append]
          have hAc := vectorAt_arrayAt (hops _ hKc).1.1 (hops _ hKc).2.1 (by cxx_omega)
          refine ⟨_, h14, _, rfl, _, by rw [Mem.read_of_val_eq (hfix _ (Or.inl rfl))]; exact hr17, _, rfl, ?_⟩
          rw [wp_ptrEq_offset_arrayAt hAc _ _ (by cxx_omega) (by cxx_omega)]
          refine ⟨fun hdone => ?_, fun hcont => ?_⟩
          · -- The loop is done: `shifted` holds the shifted limbs.
            have hk : k = xs.length - shift.toNat / W := by simp at hdone; cxx_omega
            subst hk
            obtain ⟨v4, hv4⟩ := exists_read_nil (Mem.val_isSome_of_read h21)
            obtain ⟨v6, hv6⟩ := exists_read_nil h25
            cxx_vcgen [reverse_iterator.ctor_copy]
            refine ⟨KeepsExcept.refl _ hR.wf, fun _ => ⟨v4, hv4, exists_write hv6 (fun m9 hw9 => ?_)⟩⟩
            have h9 : ∀ b, b ≠ m2.next + 6 → m9.val b = mc.val b :=
              fun b hb => Mem.val_write_other _ _ _ _ _ _ hw9 (Ne.symm hb)
            have hm2 : m.next + 2 ≤ m2.next := by simpa using hn2
            have hvb : ∀ b, (Ptr.loc m.next []).block = some b → m9.val b = mc.val b :=
              fun b hb => by simp [Ptr.block] at hb; subst hb; exact h9 _ (by cxx_omega)
            simp only [Nat.sub_self, List.replicate_zero, List.nil_append] at hvZ
            refine ⟨T, vectorAt_congr hvZ hdZ hvb (fun b hb => h9 b (by have := hdlt b hb; cxx_omega)),
              vectorData_frame hdZ hvb, ?_, hKc.write hw9 (fun h => by simp only [Mem.deallocate_next] at h; cxx_omega),
              by rw [Mem.write_next _ _ _ _ hw9, hnc], fun b hb1 hb2 => ?_⟩
            · have hq' : xs.length - (xs.length - shift.toNat / W) = shift.toNat / W := by cxx_omega
              rw [hq'] at hval
              have hsvlt : sv.toNat / 2 ^ (W - shift.toNat % W) < 2 ^ (shift.toNat % W) :=
                shr_lt W _ _ (by cxx_omega) sv.isLt
              rw [hsplit, ← Nat.div_div_eq_div_mul, value_drop xs _ (by cxx_omega), ← hval, Nat.add_comm,
                Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hsvlt, Nat.zero_add]
            · by_cases hb6 : b = m2.next + 6
              · subst hb6; exact Mem.val_isSome_of_read (Mem.read_write_same _ _ _ _ _ hw9)
              · rw [h9 b hb6]
                rcases (by cxx_omega : b = m2.next ∨ b = m2.next + 1 ∨ b = m2.next + 2 ∨ b = m2.next + 3 ∨
                    b = m2.next + 4 ∨ b = m2.next + 5) with rfl | rfl | rfl | rfl | rfl | rfl
                · exact Mem.val_isSome_of_read hsv
                · exact Mem.val_isSome_of_read h14
                · rw [hfix _ (Or.inl rfl)]; exact Mem.val_isSome_of_read hr17
                · rw [hfix _ (Or.inr (Or.inl rfl))]; exact hr18
                · exact Mem.val_isSome_of_read h21
                · rw [hfix _ (Or.inr (Or.inr rfl))]; exact Mem.val_isSome_of_read hrl0
          · -- Limb `xs.length - k - 1` goes to `shifted[xs.length - q - k - 1]`.
            have hkl : k < xs.length - shift.toNat / W := by simp at hcont; cxx_omega
            refine ⟨_, h14, _, rfl, ?_⟩
            have hAx := vectorAt_arrayAt (hops mc hKc).1.1 (hops mc hKc).2.1 (by cxx_omega)
            rw [wp_ptrAdd_offset_arrayAt hAx _ _ (by cxx_omega) (by cxx_omega)]
            have hj : ((xs.length - k : Nat) : Int) + -1 = ((xs.length - k - 1 : Nat) : Int) := by cxx_omega
            rw [hj]
            have hxi := read_offset_arrayAt hAx (xs.length - k - 1) (by cxx_omega)
            obtain ⟨x, hX⟩ : ∃ x, xs[xs.length - k - 1]'(by cxx_omega) = x := ⟨_, rfl⟩
            rw [hX] at hxi
            have hl0 : mc.read (.loc (m2.next + 5) [0]) = some (Storable.toVal (shift % BitVec.ofNat 64 W)) := by
              rw [Mem.read_of_val_eq (hfix _ (Or.inr (Or.inr rfl)))]; exact hrl0
            have hl1 : mc.read (.loc (m2.next + 5) [1]) = some (Storable.toVal (Ptr.loc m2.next [])) := by
              rw [Mem.read_of_val_eq (hfix _ (Or.inr (Or.inr rfl)))]; exact hrl1
            have hWs : (BitVec.ofNat 64 W - shift % BitVec.ofNat 64 W).toNat = W - shift.toNat % W := by
              rw [BitVec.toNat_sub, hK, hsr]
              have hW64 : W ≤ 64 := by decide
              generalize shift.toNat % W = r at hsW ⊢
              cxx_omega
            refine ⟨_, hxi, _, Storable.ofVal_toVal _, _, hl0, _, Storable.ofVal_toVal _, by simp,
              by rw [hsr]; exact hsW, _, hl1, _, rfl, _, hsv, _, Storable.ofVal_toVal _, _, hxi, _,
              Storable.ofVal_toVal _, _, hl0, _, Storable.ofVal_toVal _, by simp,
              by rw [hWs]; exact Nat.lt_of_lt_of_le (Nat.sub_lt hW0 (Nat.pos_of_ne_zero hs0)) (by decide), _, hl1, _,
              rfl, ?_⟩
            have hm2 : m.next + 2 ≤ m2.next := by simpa using hn2
            have hdrb : d.block ≠ some m.next := fun e => by have := hdfresh _ e; cxx_omega
            -- `shifted_val = v << (W - s)`.
            refine exists_write hsv (fun ma hwa => ?_)
            have hfa : ∀ b, b ≠ m2.next → ma.val b = mc.val b :=
              fun b hb => Mem.val_write_other _ _ _ _ _ _ hwa (Ne.symm hb)
            have hKa := hKc.write hwa (fun h => by simp only [Mem.deallocate_next] at h; cxx_omega)
            have hvba : ∀ b, (Ptr.loc m.next []).block = some b → ma.val b = mc.val b :=
              fun b hb => by simp [Ptr.block] at hb; subst hb; exact hfa _ (by cxx_omega)
            have hvZa := vectorAt_congr hvZ hdZ hvba (fun b hb => hfa b (by have := hdlt b hb; cxx_omega))
            have hdZa := vectorData_frame hdZ hvba
            refine ⟨_, by rw [Mem.read_of_val_eq (hfa _ (by cxx_omega))]; exact h21, _, rfl, ?_⟩
            have hAd := vectorAt_arrayAt hvZa hdZa (by simp <;> cxx_omega)
            rw [wp_ptrAdd_offset_arrayAt hAd _ _ (by cxx_omega) (by simp <;> cxx_omega)]
            have hj2 : ((xs.length - shift.toNat / W - k : Nat) : Int) + -1 =
                ((xs.length - shift.toNat / W - k - 1 : Nat) : Int) := by cxx_omega
            rw [hj2]
            -- `*result = transformed`.
            have hkR : xs.length - shift.toNat / W - k - 1 <
                (List.replicate (xs.length - shift.toNat / W - k) (0#W) ++ T).length := by simp; cxx_omega
            obtain ⟨mb, hwb⟩ := arrayAt_write_exists hAd _ hkR
              (Storable.toVal (x >>> (shift % BitVec.ofNat 64 W).toNat ||| sv))
            obtain ⟨hvb5, hdb5, b5, q5, hq5, hb5⟩ := store_result hvZa hdZa hdrb hkR hwb
            refine ⟨mb, hwb, ?_⟩
            rw [hq5] at hwb
            have hb5l : b5 < m2.next := by have := hdlt b5 hb5; cxx_omega
            have hfb : ∀ b, b ≠ b5 → mb.val b = ma.val b :=
              fun b hb => Mem.val_write_other _ _ _ _ _ _ hwb (Ne.symm hb)
            have hb5f := hdfresh b5 hb5
            have hKb := hKa.write hwb (fun _ => ⟨by cxx_omega, hb5l⟩)
            have h14b : mb.read (.loc (m2.next + 1) [0]) = some (.ptr (dx.offset ↑(xs.length - k))) := by
              rw [Mem.read_of_val_eq (hfb _ (by cxx_omega)), Mem.read_of_val_eq (hfa _ (by cxx_omega))]; exact h14
            -- `++first`.
            refine ⟨_, h14b, _, rfl, ?_⟩
            have hAxb := vectorAt_arrayAt (hops mb hKb).1.1 (hops mb hKb).2.1 (by cxx_omega)
            rw [wp_ptrAdd_offset_arrayAt hAxb _ _ (by cxx_omega) (by cxx_omega), hj]
            refine exists_write h14b (fun mcc hwc => ?_)
            have hfc : ∀ b, b ≠ m2.next + 1 → mcc.val b = mb.val b :=
              fun b hb => Mem.val_write_other _ _ _ _ _ _ hwc (Ne.symm hb)
            have h21c : mcc.read (.loc (m2.next + 4) [0]) =
                some (.ptr (d.offset ↑(xs.length - shift.toNat / W - k))) := by
              rw [Mem.read_of_val_eq (hfc _ (by cxx_omega)), Mem.read_of_val_eq (hfb _ (by cxx_omega)),
                Mem.read_of_val_eq (hfa _ (by cxx_omega))]; exact h21
            -- `++result`.
            refine ⟨_, h21c, _, rfl, ?_⟩
            have hvbc : ∀ b, (Ptr.loc m.next []).block = some b → mcc.val b = mb.val b :=
              fun b hb => by simp [Ptr.block] at hb; subst hb; exact hfc _ (by cxx_omega)
            have hvZc := vectorAt_congr hvb5 hdb5 hvbc (fun b hb => hfc b (by have := hdlt b hb; cxx_omega))
            have hdZc := vectorData_frame hdb5 hvbc
            have hAdc := vectorAt_arrayAt hvZc hdZc (by simp <;> cxx_omega)
            rw [wp_ptrAdd_offset_arrayAt hAdc _ _ (by cxx_omega) (by simp <;> cxx_omega), hj2]
            refine exists_write h21c (fun mdd hwd => ?_)
            have hfd : ∀ b, b ≠ m2.next + 4 → mdd.val b = mcc.val b :=
              fun b hb => Mem.val_write_other _ _ _ _ _ _ hwd (Ne.symm hb)
            have hvbd : ∀ b, (Ptr.loc m.next []).block = some b → mdd.val b = mcc.val b :=
              fun b hb => by simp [Ptr.block] at hb; subst hb; exact hfd _ (by cxx_omega)
            have h14d : mdd.read (.loc (m2.next + 1) [0]) = some (.ptr (dx.offset ↑(xs.length - (k + 1)))) := by
              rw [Mem.read_write_other _ _ _ _ _ _ _ hwd (Or.inl (by cxx_omega)), Mem.read_write_same _ _ _ _ _ hwc,
                show xs.length - (k + 1) = xs.length - k - 1 by cxx_omega]; rfl
            have hset : ∀ t : BitVec W, (List.replicate (xs.length - shift.toNat / W - k) (0#W) ++ T).set
                (xs.length - shift.toNat / W - k - 1) t =
                List.replicate (xs.length - shift.toNat / W - (k + 1)) (0#W) ++ t :: T := by
              intro t
              obtain ⟨a, ha⟩ : ∃ a, xs.length - shift.toNat / W - k = a + 1 := ⟨_, (Nat.succ_pred_eq_of_pos (by cxx_omega)).symm⟩
              rw [ha, show a + 1 - 1 = a by cxx_omega, set_replicate_append, show xs.length - shift.toNat / W - (k + 1) = a by cxx_omega]
            rw [hset] at hvZc
            refine ⟨by cxx_kept, ⟨k + 1, _ :: T, x <<< (BitVec.ofNat 64 W - shift % BitVec.ofNat 64 W).toNat, by cxx_omega, by simp [hTl], vectorAt_congr hvZc hdZc hvbd
              (fun b hb => hfd b (by have := hdlt b hb; cxx_omega)), vectorData_frame hdZc hvbd, h14d, ?_, ?_, ?_,
              ?_, ?_⟩, ?_⟩
            · rw [Mem.read_write_same _ _ _ _ _ hwd, show xs.length - shift.toNat / W - (k + 1) =
                xs.length - shift.toNat / W - k - 1 by cxx_omega]; rfl
            · rw [Mem.read_of_val_eq (hfd _ (by cxx_omega)), Mem.read_of_val_eq (hfc _ (by cxx_omega)),
                Mem.read_of_val_eq (hfb _ (by cxx_omega))]
              exact Mem.read_write_same _ _ _ _ _ hwa
            · rw [Mem.write_next _ _ _ _ hwd, Mem.write_next _ _ _ _ hwc, Mem.write_next _ _ _ _ hwb,
                Mem.write_next _ _ _ _ hwa, hnc]
            · rw [hWs, hsr]
              simp only [value]
              rw [shr_or x sv _ (by cxx_omega) hmod, shl_low x _ (by cxx_omega), Nat.mul_div_cancel_left _ (Nat.two_pow_pos _),
                show xs.length - (k + 1) = xs.length - k - 1 by cxx_omega, List.drop_eq_getElem_cons (by cxx_omega), hX,
                show xs.length - k - 1 + 1 = xs.length - k by cxx_omega]
              simp only [value]
              rw [← hval]
              have hc : sv.toNat = 2 ^ (W - shift.toNat % W) * (sv.toNat / 2 ^ (W - shift.toNat % W)) :=
                (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod)).symm
              have := shr_step_val W (shift.toNat % W) x.toNat (sv.toNat / 2 ^ (W - shift.toNat % W)) (value T) (by cxx_omega)
              rw [← hc] at this
              exact this
            · rw [hWs, shl_low x _ (by cxx_omega), Nat.mul_mod_right]
            · rw [h14d, h14]
              simp only [hli]
              cxx_omega

/-- **`operator<<=`**: `this` holds its value times `2^shift`, canonical, and only `this`
(its object and its storage) changes: below `m.next` only the block of `this` and its old storage change, its storage is
the old one or a new block, and the rest of the block of `this` (the paths disjoint from `tp`) reads the same. The
resized vector stays below half the size range (`resize` asks for `2 * n + 1 < 2^64`). -/
theorem shlAssign_correct (tb : Nat) (tp : List Nat) (xs : List (BitVec W)) (sx : BitVec 8) (shift : BitVec 64)
    (m : Mem) (hwf : m.wf) (hx : bigIntAt m tb tp xs sx) (hsx : sx = 0 ∨ sx = 1)
    (hlen : xs.length + shift.toNat / W + 1 < 2 ^ 60) :
    wpOk (Cpp.yabil.bigint.BigInt.«operator<<=» (.loc tb tp) shift) (fun r m' => r = .loc tb tp ∧
      ∃ zs : List (BitVec W), ∃ sz : BitVec 8, bigIntAt m' tb tp zs sz ∧ WellFormed zs sz ∧
        toInt zs sz = toInt xs sx * 2 ^ shift.toNat ∧ m'.wf ∧
        (∀ b, b < m.next → b ≠ tb → (∀ d, vectorData m (.loc tb (tp ++ [0])) d → d.block ≠ some b) →
          m'.val b = m.val b) ∧ m.next ≤ m'.next ∧
        (∀ d b', vectorData m' (.loc tb (tp ++ [0])) d → d.block = some b' → b' < m.next →
          vectorData m (.loc tb (tp ++ [0])) d) ∧
        (∀ q, PathDisjoint tp q → m'.read (.loc tb q) = m.read (.loc tb q))) m := by
  obtain ⟨hvx, hsx'⟩ := hx
  cxx_vcgen [Cpp.yabil.bigint.BigInt.«operator<<=»]
  refine ⟨by decide, by decide, ?_⟩
  simp only [Ptr.field_loc]
  have hW0 : 0 < W := by decide
  have hK : (BitVec.ofNat 64 W).toNat = W := by decide
  have hq : (shift / BitVec.ofNat 64 W).toNat = shift.toNat / W := by rw [BitVec.toNat_udiv, hK]
  have hsr : (shift % BitVec.ofNat 64 W).toNat = shift.toNat % W := by rw [BitVec.toNat_umod, hK]
  have hxl : xs.length < 2 ^ 64 := by cxx_omega
  have hN : (BitVec.ofNat 64 (List.map Storable.toVal xs).length + shift / BitVec.ofNat 64 W + 1#64).toNat =
      xs.length + shift.toNat / W + 1 := by
    rw [BitVec.toNat_add, BitVec.toNat_add, hq, List.length_map, toNat_ofNat_lt hxl]
    have : (1#64).toNat = 1 := rfl
    rw [this]
    cxx_omega
  rw [wp_vector_size hvx, wp_vector_size hvx]
  apply (wp_vector_checkResize hvx _ _ _ (.inr (max_size_ok (by rw [hN]; exact hlen))) _ _).2
  refine wp_vector_resize_grow _ _ _ hvx hwf _ (by rw [hN]; simp; cxx_omega) (by rw [hN]; cxx_omega) _ _
    (fun m1 hv1 hkm1 hdp1 hpath1 => ?_)
  have hwf1 := hkm1.wf
  have hn1 := hkm1.next_le
  have hfr1 := hkm1.val₂
  have hdis : PathDisjoint (tp ++ [0]) (tp ++ [1]) := PathDisjoint.append_singleton (by decide)
  have hs1 : m1.read (.loc tb (tp ++ [1])) = some (.bv 8 sx) := by
    rw [hpath1 tb (tp ++ [0]) rfl _ hdis]; exact hsx'
  have hv1' : vectorAt 64 m1 (.loc tb (tp ++ [0]))
      ((xs ++ List.replicate (shift.toNat / W + 1) (0#W)).map Storable.toVal) := by
    rw [hN] at hv1
    simp only [List.map_append, List.map_replicate, List.length_map] at hv1 ⊢
    rw [show xs.length + shift.toNat / W + 1 - xs.length = shift.toNat / W + 1 by cxx_omega] at hv1
    exact hv1
  have hti : (shift / BitVec.ofNat 64 W).toInt = ((shift.toNat / W : Nat) : Int) := by
    rw [BitVec.toInt_eq_toNat_of_lt (by rw [hq]; cxx_omega), hq]
  obtain ⟨d1, hd1⟩ := vectorAt_data hv1'
  have hne1 : d1.block ≠ some tb := vectorData_block_ne_self hv1' hd1
  have hsplit : 2 ^ shift.toNat = 2 ^ (W * (shift.toNat / W)) * 2 ^ (shift.toNat % W) := by
    rw [← Nat.pow_add, Nat.div_add_mod]
  -- The end shared by both branches: `std::fill_n` of `q` zeros, then `normalize()`.
  -- The `int` 0 of `fill_n` is converted to a limb by `f` (a sign extension for 64-bit limbs).
  have hTail : ∀ (f : BitVec 32 → BitVec W), f (0#32) = 0#W → ∀ (mc : Mem) (Z : List (BitVec W)), mc.wf → m1.next ≤ mc.next →
      vectorAt 64 mc (.loc tb (tp ++ [0])) (Z.map Storable.toVal) → vectorData mc (.loc tb (tp ++ [0])) d1 →
      (∀ b, d1.block ≠ some b → mc.val b = m1.val b) → Z.length = xs.length + (shift.toNat / W + 1) →
      value (Z.drop (shift.toNat / W)) = 2 ^ (shift.toNat % W) * value xs →
      wp (vector.begin_ 64 (Ptr.loc tb (tp ++ [0])))
        (fun a m' => ∃ v, (m'.allocate (Storable.toVal (0#32))).read (Ptr.loc m'.next []) = some v ∧
          ∃ a_1 : BitVec 32, Storable.ofVal v = some a_1 ∧
            wp (algorithm.fill_n algorithm.ptrOps a (↑(shift / BitVec.ofNat 64 W).toNat)
                (Storable.toVal (f a_1)))
              (fun a m'_1 => (m'_1.val m'.next).isSome = true ∧
                wp (Cpp.yabil.bigint.BigInt.normalize (Ptr.loc tb tp))
                  (fun a m' => ∃ zs sz, bigIntAt m' tb tp zs sz ∧ WellFormed zs sz ∧
                    toInt zs sz = toInt xs sx * 2 ^ shift.toNat ∧ m'.wf ∧
                    (∀ (b : Nat), b < m.next → b ≠ tb →
                      (∀ (d : Ptr), vectorData m (Ptr.loc tb (tp ++ [0])) d → d.block ≠ some b) → m'.val b = m.val b) ∧
                    m.next ≤ m'.next ∧ (∀ d b', vectorData m' (Ptr.loc tb (tp ++ [0])) d → d.block = some b' →
                      b' < m.next → vectorData m (Ptr.loc tb (tp ++ [0])) d) ∧
                    (∀ q, PathDisjoint tp q → m'.read (.loc tb q) = m.read (.loc tb q)))
                  (fun _ _ => False) (m'_1.deallocate m'.next))
              (fun _ _ => False) (m'.allocate (Storable.toVal (0#32))))
        (fun _ _ => False) mc := by
    intro f hf m2 Z hwf2' hn2 hv2 hd2 hfr2 hZl hvalZ
    refine wp_vector_begin hv2 _ _ (fun d' hd' => ?_)
    rw [vectorData_unique hd' hd2]
    refine ⟨_, by simp [Mem.read_loc, Mem.val_allocate], 0#32, Storable.ofVal_toVal _, ?_⟩
    have htb2 : tb < m2.next := by obtain ⟨_, _, he, h⟩ := vectorAt_blk_lt hv2 hwf2'; simp at he; cxx_omega
    have hdl2 := vectorData_blk_lt hv2 hd2 hwf2'
    have hvbA : ∀ b, (Ptr.loc tb (tp ++ [0])).block = some b →
        (m2.allocate (Storable.toVal (0#32))).val b = m2.val b :=
      fun b hb => by simp [Ptr.block] at hb; subst hb; exact Mem.val_allocate_ne (Nat.ne_of_lt htb2)
    have hv2a := vectorAt_congr hv2 hd2 hvbA (fun b hb => Mem.val_allocate_ne (Nat.ne_of_lt (hdl2 b hb)))
    have hd2a := vectorData_frame hd2 hvbA
    have hA2a := vectorAt_arrayAt hv2a hd2a (by cxx_omega)
    rw [hq]
    refine wp_fill_n_ptr (f (0#32)) (shift.toNat / W) (fun _ => hA2a) (by cxx_omega) _ _
      (fun m3 hA3 hcm3 hm3 => ?_)
    obtain ⟨hfr3, hlen3, hwf3, hn3, _, _⟩ := hcm3
    have hdm2 : d1.block ≠ some m2.next := fun e => by have := hdl2 _ e; cxx_omega
    refine ⟨by rw [hfr3 _ hdm2]; simp [Mem.val_allocate], ?_⟩
    have hvb3 : ∀ b, (Ptr.loc tb (tp ++ [0])).block = some b → m3.val b = (m2.allocate (Storable.toVal (0#32))).val b :=
      fun b hb => by simp [Ptr.block] at hb; subst hb; exact hfr3 _ (fun e => hne1 (e ▸ rfl))
    have hv3 := vectorAt_of_storage (xs := List.replicate (shift.toNat / W) (f (0#32)) ++
        Z.drop (shift.toNat / W)) hv2a hvb3 (by simp; cxx_omega) (fun d' hd' => by
        rw [vectorData_unique hd' hd2a]
        refine ⟨fun _ => ?_, hlen3⟩
        by_cases hq0 : shift.toNat / W = 0
        · -- A shift below one limb: `fill_n` writes nothing.
          rw [hm3 hq0]; simpa [hq0] using hA2a
        · exact hA3 (by cxx_omega))
    have hd3 := vectorData_frame hd2a hvb3
    have hn3' : m3.next = m2.next + 1 := by rw [hn3]; simp
    have hvbD : ∀ b, (Ptr.loc tb (tp ++ [0])).block = some b → (m3.deallocate m2.next).val b = m3.val b :=
      fun b hb => by simp [Ptr.block] at hb; subst hb; simp [Mem.val_deallocate]; cxx_omega
    have hv3d := vectorAt_congr hv3 hd3 hvbD (fun b hb => by simp [Mem.val_deallocate]; have := hdl2 b hb; cxx_omega)
    have hm1 : ∀ b, b < m2.next → d1.block ≠ some b → (m3.deallocate m2.next).val b = m1.val b := by
      intro b hb hne
      rw [Mem.val_deallocate, if_neg (by cxx_omega), hfr3 _ hne, Mem.val_allocate_ne (Nat.ne_of_lt hb), hfr2 _ hne]
    have hs3 : (m3.deallocate m2.next).read (.loc tb (tp ++ [1])) = some (.bv 8 sx) := by
      rw [Mem.read_of_val_eq (hm1 _ htb2 hne1)]; exact hs1
    have hwfD := Mem.wf_deallocate (hwf3 (Mem.wf_allocate hwf2' _)) (by cxx_omega : m2.next < m3.next)
    refine wp_consequence (fun _ m4 h => ?_) (fun _ _ h => h) (normalize_paths tb tp _ sx _ hwfD hv3d hs3)
    obtain ⟨ys, hvy, hsy, hvaly, hny, -, hk4, hkeep4, hp4⟩ := h
    have hwf4 := hk4.wf
    have hn4 := hk4.next_le
    have hfr4 := objectBlocks_val hk4
    have hval3 : value (List.replicate (shift.toNat / W) (f (0#32)) ++ Z.drop (shift.toNat / W)) =
        2 ^ shift.toNat * value xs := by
      rw [value_append, value_eq_zero_of_all_zero (List.replicate _ _) (fun x hx => by
          rw [(List.mem_replicate.mp hx).2, hf]; rfl), hvalZ, hsplit]
      simp [Nat.mul_assoc]
    refine ⟨ys, if ys = [] then 0 else sx, ⟨hvy, hsy⟩, ⟨hny, fun h => by simp [h], by
      by_cases h : ys = [] <;> rcases hsx with h' | h' <;> simp [h, h']⟩,
      ?_, hwf4, fun b hb hbt hnd => ?_, ?_, fun d' b' hd' hb' hlt => ?_, fun q hq => by
        rw [hp4 q hq, Mem.read_of_val_eq (hm1 _ htb2 hne1), hpath1 tb (tp ++ [0]) rfl q (hq.append_left 0)]⟩
    · have hz := eq_nil_iff_val_eq_zero ys hny
      rw [hvaly, hval3] at hz
      by_cases h0 : ys = []
      · have h1 := hz.1 h0
        have : value xs = 0 := by
          rcases Nat.mul_eq_zero.mp h1 with h | h
          · exact absurd h (Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos _))
          · exact h
        simp [h0, toInt, value, this]
      · simp only [h0, ite_false]
        rw [toInt_ofSign _ _ hsx, toInt_ofSign _ _ hsx, hvaly, hval3]
        split <;> simp [Int.mul_comm, Int.mul_neg, Int.neg_mul]
    · have hd1m : d1.block ≠ some b := fun e => hnd d1 (hdp1 d1 b hd1 e hb) e
      rw [hfr4 b (by simp; cxx_omega) hbt (fun d' hd' => by rw [vectorData_unique hd' (vectorData_frame hd3 hvbD)]; exact hd1m),
        hm1 b (by cxx_omega) hd1m, hfr1 b hb (by simpa [Ptr.block] using Ne.symm hbt) hnd]
    · simp only [Mem.deallocate_next] at hn4; cxx_omega
    · have he := vectorData_unique hd' (hkeep4 d1 (vectorData_frame hd3 hvbD))
      rw [he] at hb' ⊢
      exact hdp1 d1 b' hd1 hb' hlt
  refine ⟨fun h0 => ?_, fun h0 => ?_⟩
  · -- A whole number of limbs: `std::shift_right` by `q`, then the end.
    have hs0 : shift.toNat % W = 0 := by
      have h1 : shift % BitVec.ofNat 64 W = 0#64 := by simpa using h0
      have h2 := congrArg BitVec.toNat h1
      rwa [hsr] at h2
    refine wp_vector_begin hv1' _ _ (fun d' hd' => ?_)
    rw [vectorData_unique hd' hd1]
    refine wp_vector_end hv1' _ _ (fun d' hd' => ?_)
    rw [vectorData_unique hd' hd1, hti]
    simp only [List.length_map]
    have hA1 := vectorAt_arrayAt hv1' hd1 (by simp <;> cxx_omega)
    refine wp_shift_right_ptr _ (fun _ => by simp [Storable.toVal]) (fun _ => hA1) _ _
      (fun m2 hA2 hcm2 => ?_)
    obtain ⟨hfr2, hlen2, hwf2, hn2, _, _⟩ := hcm2
    have hvb2 : ∀ b, (Ptr.loc tb (tp ++ [0])).block = some b → m2.val b = m1.val b :=
      fun b hb => by simp [Ptr.block] at hb; subst hb; exact hfr2 _ (Ne.symm (fun e => hne1 (e ▸ rfl)))
    have hv2 := vectorAt_of_storage (xs := (xs ++ List.replicate (shift.toNat / W + 1) (0#W)).take (shift.toNat / W) ++
        (xs ++ List.replicate (shift.toNat / W + 1) (0#W)).take (xs.length + (shift.toNat / W + 1) - shift.toNat / W))
      hv1' hvb2 (by simp; cxx_omega) (fun d' hd' => by
        rw [vectorData_unique hd' hd1]; exact ⟨fun _ => by simpa using hA2 (by simp <;> cxx_omega), hlen2⟩)
    refine hTail _ (by decide) m2 _ (hwf2 hwf1) (by cxx_omega) hv2 (vectorData_frame hd1 hvb2) hfr2 (by simp; cxx_omega) ?_
    rw [List.drop_left' (by simp; cxx_omega), show xs.length + (shift.toNat / W + 1) - shift.toNat / W = xs.length + 1 by cxx_omega,
      List.take_append, List.take_of_length_le (by cxx_omega), Nat.add_sub_cancel_left, value_append, hs0]
    simp [value]
  · -- A partial limb shift `s`: from the top limb down, limb `j` goes to `j + q` (shifted left by
    -- `s`) and its top bits are or-ed into limb `j + q + 1`.
    have hs0 : shift.toNat % W ≠ 0 := fun h => h0 (by
      have : shift % BitVec.ofNat 64 W = 0#64 := BitVec.eq_of_toNat_eq (by rw [hsr, h]; rfl)
      simp [this])
    have hsW : shift.toNat % W < W := Nat.mod_lt _ hW0
    have hxl63 : xs.length < 2 ^ 63 := by cxx_omega
    have hn64 : (BitVec.ofNat 64 xs.length).toInt = xs.length :=
      by rw [toInt_of_toNat_lt (by rw [toNat_ofNat_lt hxl]; cxx_omega), toNat_ofNat_lt hxl]
    have h1 : (1#64).toInt = 1 := by decide
    refine ⟨by simp only [List.length_map, BitVec.ssubOverflow, hn64, h1]; simp; cxx_omega, ?_⟩
    apply wp_forever _ _ (fun (idx : BitVec 64) mc => ∃ i, ∃ t0 : BitVec W, ∃ rest : List (BitVec W),
        i ≤ xs.length ∧ idx.toInt = (i : Int) - 1 ∧ rest.length = xs.length - i ∧
        vectorAt 64 mc (.loc tb (tp ++ [0]))
          (((xs ++ List.replicate (shift.toNat / W + 1) (0#W)).take (i + shift.toNat / W) ++ t0 :: rest).map
            Storable.toVal) ∧
        vectorData mc (.loc tb (tp ++ [0])) d1 ∧
        value (t0 :: rest) = value (xs.drop i) * 2 ^ (shift.toNat % W) ∧ t0.toNat % 2 ^ (shift.toNat % W) = 0 ∧
        (∀ b, d1.block ≠ some b → mc.val b = m1.val b) ∧ mc.wf ∧ mc.next = m1.next)
      (fun idx _ => (idx.toInt + 1).toNat)
    · refine ⟨xs.length, 0#W, [], Nat.le_refl _, ?_, by simp, ?_, hd1, by simp [value], by simp, fun _ _ => rfl,
        hwf1, rfl⟩
      · simp only [List.length_map]
        rw [BitVec.toInt_sub, hn64, h1]
        rw [Int.bmod_eq_of_le (by cxx_omega) (by cxx_omega)]
      · rw [List.take_append, List.take_of_length_le (by cxx_omega), Nat.add_sub_cancel_left, List.take_replicate,
          Nat.min_eq_left (by cxx_omega), List.append_assoc, ← List.replicate_succ']
        exact hv1'
    · rintro idx mc ⟨i, t0, rest, hi, hidx, hrl, hvZ, hdZ, hval, hmod, hfrc, hwfc, hnc⟩
      cxx_vcgen
      have h0i : (0#64 : BitVec 64).toInt = 0 := by decide
      refine ⟨fun hge => ?_, fun hlt => ?_⟩
      · -- Done: `idx` is -1.
        have hi0 : i = 0 := by
          simp only [BitVec.sle, h0i, decide_eq_false_iff_not] at hge; cxx_omega
        subst hi0
        exact hTail _ (by decide) mc _ hwfc (by cxx_omega) hvZ hdZ hfrc (by simp; cxx_omega)
          (by rw [Nat.zero_add, List.drop_left' (by simp; cxx_omega), hval, List.drop_zero, Nat.mul_comm])
      · -- Limb `j = i - 1`.
        have hi1 : 1 ≤ i := by simp only [BitVec.sle, h0i, decide_eq_false_iff_not, Decidable.not_not] at hlt; cxx_omega
        have hj : idx.toNat = i - 1 := toNat_of_toInt_eq (by rw [hidx]; cxx_omega)
        have hil : i - 1 < xs.length := by cxx_omega
        have hq1 : (shift / BitVec.ofNat 64 W + 1#64).toNat = shift.toNat / W + 1 := by
          rw [BitVec.toNat_add, hq]; simp; cxx_omega
        have hq1i : (shift / BitVec.ofNat 64 W + 1#64).toInt = shift.toNat / W + 1 := by
          rw [toInt_of_toNat_lt (by cxx_omega), hq1]; simp
        have hpos : (idx + (shift / BitVec.ofNat 64 W + 1#64)).toNat = i + shift.toNat / W := by
          rw [BitVec.toNat_add, hj, hq1, Nat.mod_eq_of_lt (by cxx_omega)]; cxx_omega
        have hpos1 : (idx + (shift / BitVec.ofNat 64 W + 1#64) - 1#64).toNat = i - 1 + shift.toNat / W := by
          rw [BitVec.toNat_sub, hpos]; simp; cxx_omega
        have hZl : ((xs ++ List.replicate (shift.toNat / W + 1) (0#W)).take (i + shift.toNat / W) ++
            t0 :: rest).length = xs.length + shift.toNat / W + 1 := by simp; cxx_omega
        have hWs : (BitVec.ofNat 64 W - shift % BitVec.ofNat 64 W).toNat = W - shift.toNat % W := by
          rw [BitVec.toNat_sub, hK, hsr]
          have hW64 : W ≤ 64 := by decide
          generalize shift.toNat % W = r at hsW ⊢
          cxx_omega
        refine ⟨by rw [BitVec.saddOverflow, hidx, hq1i]; simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, Int.not_le, Int.not_lt]; constructor <;> cxx_omega, ?_⟩
        refine wp_vector_index hvZ idx (by simp; cxx_omega) _ _ (fun d' hd' => ?_)
        rw [vectorData_unique hd' hdZ]
        have hA := vectorAt_arrayAt hvZ hdZ (by simp <;> cxx_omega)
        -- The vector: the untouched low limbs `A`, the limb `c` at `j + q`, then `t0 :: rest`.
        have hZ0l : (xs ++ List.replicate (shift.toNat / W + 1) (0#W)).length = xs.length + shift.toNat / W + 1 := by
          simp; cxx_omega
        have hsplitZ : (xs ++ List.replicate (shift.toNat / W + 1) (0#W)).take (i + shift.toNat / W) =
            (xs ++ List.replicate (shift.toNat / W + 1) (0#W)).take (i - 1 + shift.toNat / W) ++
              [(xs ++ List.replicate (shift.toNat / W + 1) (0#W))[i - 1 + shift.toNat / W]'(by cxx_omega)] := by
          rw [show i + shift.toNat / W = i - 1 + shift.toNat / W + 1 by cxx_omega, List.take_succ_eq_append_getElem]
        have hxj0 : ((xs ++ List.replicate (shift.toNat / W + 1) (0#W)).take (i + shift.toNat / W) ++ t0 :: rest)[i - 1]'(by
            rw [hZl]; cxx_omega) = xs[i - 1]'hil := by
          rw [List.getElem_append_left (by simp; cxx_omega), List.getElem_take, List.getElem_append_left (by cxx_omega : i - 1 < xs.length)]
        have hA0l : ((xs ++ List.replicate (shift.toNat / W + 1) (0#W)).take (i - 1 + shift.toNat / W)).length = i - 1 + shift.toNat / W := by simp; cxx_omega
        have hZe : (xs ++ List.replicate (shift.toNat / W + 1) (0#W)).take (i + shift.toNat / W) ++ t0 :: rest =
            ((xs ++ List.replicate (shift.toNat / W + 1) (0#W)).take (i - 1 + shift.toNat / W)) ++ ((xs ++ List.replicate (shift.toNat / W + 1) (0#W))[i - 1 + shift.toNat / W]'(by simp; cxx_omega)) :: t0 :: rest := by rw [hsplitZ, List.append_assoc, List.singleton_append]
        have hxj : (((xs ++ List.replicate (shift.toNat / W + 1) (0#W)).take (i - 1 + shift.toNat / W)) ++ ((xs ++ List.replicate (shift.toNat / W + 1) (0#W))[i - 1 + shift.toNat / W]'(by simp; cxx_omega)) :: t0 :: rest)[i - 1]'(by simp only [List.length_append, List.length_cons, hA0l]; cxx_omega) =
            xs[i - 1]'hil := by
          rw [← hxj0]; congr 1 <;> simp [hZe]
        rw [hZe] at hvZ hA
        rw [hj]
        refine ⟨_, read_offset_arrayAt hA (i - 1) (by simp; cxx_omega), _, Storable.ofVal_toVal _, by simp,
          by rw [hWs]; exact Nat.lt_of_lt_of_le (Nat.sub_lt hW0 (Nat.pos_of_ne_zero hs0)) (by decide), ?_⟩
        refine wp_vector_index hvZ _ (by rw [hpos]; simp; cxx_omega) _ _ (fun d' hd' => ?_)
        rw [vectorData_unique hd' hdZ, hpos]
        have ht : (((xs ++ List.replicate (shift.toNat / W + 1) (0#W)).take (i - 1 + shift.toNat / W)) ++ ((xs ++ List.replicate (shift.toNat / W + 1) (0#W))[i - 1 + shift.toNat / W]'(by simp; cxx_omega)) :: t0 :: rest)[i + shift.toNat / W]'(by simp only [List.length_append, List.length_cons, hA0l]; cxx_omega) = t0 := by
          rw [List.getElem_append_right (by rw [hA0l]; cxx_omega : ((xs ++ List.replicate (shift.toNat / W + 1) (0#W)).take (i - 1 + shift.toNat / W)).length ≤ i + shift.toNat / W)]; simp [hA0l, show i + shift.toNat / W - (i - 1 + shift.toNat / W) = 1 by cxx_omega]
        refine ⟨_, read_offset_arrayAt hA (i + shift.toNat / W) (by simp; cxx_omega), _, Storable.ofVal_toVal _, ?_⟩
        rw [hxj, ht]
        obtain ⟨mA, hwA⟩ := arrayAt_write_exists hA (i + shift.toNat / W) (by simp; cxx_omega)
          (Storable.toVal (t0 ||| xs[i - 1]'hil >>> (BitVec.ofNat 64 W - shift % BitVec.ofNat 64 W).toNat))
        obtain ⟨hvA, hdA, bA, qA, hqA, hbA⟩ := store_result hvZ hdZ hne1 (by simp; cxx_omega) hwA
        refine ⟨mA, hwA, ?_⟩
        rw [hqA] at hwA
        refine wp_vector_index hvA idx (by simp; cxx_omega) _ _ (fun d' hd' => ?_)
        rw [vectorData_unique hd' hdA, hj]
        have hAA := vectorAt_arrayAt hvA hdA (by simp only [List.length_set, List.length_append, List.length_cons]; cxx_omega)
        have hposI : (idx + (shift / BitVec.ofNat 64 W + 1#64)).toInt = ((i + shift.toNat / W : Nat) : Int) := by
          rw [toInt_of_toNat_lt (by rw [hpos]; cxx_omega), hpos]
        refine ⟨_, read_offset_arrayAt hAA (i - 1) (by simp; cxx_omega), _, Storable.ofVal_toVal _, by simp,
          by rw [hsr]; exact hsW, by
            rw [BitVec.ssubOverflow, hposI, h1]
            simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, Int.not_le, Int.not_lt]
            constructor <;> cxx_omega, ?_⟩
        rw [List.getElem_set_ne (by cxx_omega), hxj]
        refine wp_vector_index hvA _ (by rw [hpos1]; simp; cxx_omega) _ _ (fun d' hd' => ?_)
        rw [vectorData_unique hd' hdA, hpos1]
        obtain ⟨mB, hwB⟩ := arrayAt_write_exists hAA (i - 1 + shift.toNat / W) (by simp; cxx_omega)
          (Storable.toVal (xs[i - 1]'hil <<< (shift % BitVec.ofNat 64 W).toNat))
        obtain ⟨hvB, hdB, bB, qB, hqB, hbB⟩ := store_result hvA hdA hne1 (by simp; cxx_omega) hwB
        refine ⟨mB, hwB, by
          rw [BitVec.ssubOverflow, hidx, h1]
          simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, Int.not_le, Int.not_lt]
          constructor <;> cxx_omega, ?_⟩
        rw [hqB] at hwB
        have h2 := set_two ((xs ++ List.replicate (shift.toNat / W + 1) (0#W)).take (i - 1 + shift.toNat / W)) ((xs ++ List.replicate (shift.toNat / W + 1) (0#W))[i - 1 + shift.toNat / W]'(by simp; cxx_omega)) t0 (t0 ||| xs[i - 1]'hil >>> (BitVec.ofNat 64 W - shift % BitVec.ofNat 64 W).toNat)
          (xs[i - 1]'hil <<< (shift % BitVec.ofNat 64 W).toNat) rest
        rw [hA0l, show i - 1 + shift.toNat / W + 1 = i + shift.toNat / W by cxx_omega] at h2
        rw [h2] at hvB
        have hbAB : bB = bA := by rw [hbA] at hbB; exact (Option.some.inj hbB).symm
        subst hbAB
        have hidx1 : (idx - 1#64).toInt = ((i - 1 : Nat) : Int) - 1 := by
          rw [BitVec.toInt_sub, hidx, h1, Int.bmod_eq_of_le (by cxx_omega) (by cxx_omega)]; cxx_omega
        refine ⟨⟨i - 1, xs[i - 1]'hil <<< (shift % BitVec.ofNat 64 W).toNat,
          (t0 ||| xs[i - 1]'hil >>> (BitVec.ofNat 64 W - shift % BitVec.ofNat 64 W).toNat) :: rest,
          by cxx_omega, ?_, ?_, ?_, hdB, ?_, ?_,
          fun b hb => ?_, Mem.wf_write (Mem.wf_write hwfc hwA) hwB,
          by rw [Mem.write_next _ _ _ _ hwB, Mem.write_next _ _ _ _ hwA, hnc]⟩, ?_⟩
        · exact hidx1
        · rw [List.length_cons, hrl]; exact sub_add_one_eq hi1 hi
        · exact hvB
        · have hv1N : (t0 ||| xs[i - 1]'hil >>> (BitVec.ofNat 64 W - shift % BitVec.ofNat 64 W).toNat).toNat =
              t0.toNat + (xs[i - 1]'hil).toNat / 2 ^ (W - shift.toNat % W) := by
            rw [hWs]; exact or_shr_high t0 _ _ (Nat.le_of_lt hsW) hmod
          have hv2N : (xs[i - 1]'hil <<< (shift % BitVec.ofNat 64 W).toNat).toNat =
              ((xs[i - 1]'hil).toNat * 2 ^ (shift.toNat % W)) % 2 ^ W := by
            rw [BitVec.toNat_shiftLeft, hsr, Nat.shiftLeft_eq]
          rw [value_cons, value_cons, hv2N, hv1N, List.drop_eq_getElem_cons (by cxx_omega : i - 1 < xs.length),
            Nat.sub_add_cancel hi1, value_cons]
          rw [value_cons] at hval
          exact shlAssign_step_val W _ _ _ _ _ (Nat.le_of_lt hsW) hval
        · rw [BitVec.toNat_shiftLeft, hsr, Nat.shiftLeft_eq]
          exact shl_mod_zero W _ _ (Nat.le_of_lt hsW)
        · have hb' : bB ≠ b := fun e => hb (by rw [hbA, e])
          rw [Mem.val_write_other _ _ _ _ _ _ hwB hb', Mem.val_write_other _ _ _ _ _ _ hwA hb']
          exact hfrc b hb
        · rw [hidx1, hidx]
          exact toNat_pred_lt i hi1

/-- `operator<<=` by a whole number of limbs (the division code's use): the value times `2^(W*k)`. -/
theorem shlAssignDigits_correct (tb : Nat) (tp : List Nat) (xs : List (BitVec W)) (sx : BitVec 8)
    (shift : BitVec 64) (k : Nat) (hk : shift.toNat = W * k)
    (m : Mem) (hwf : m.wf) (hx : bigIntAt m tb tp xs sx) (hsx : sx = 0 ∨ sx = 1)
    (hlen : xs.length + shift.toNat / W + 1 < 2 ^ 60) :
    wpOk (Cpp.yabil.bigint.BigInt.«operator<<=» (.loc tb tp) shift) (fun r m' => r = .loc tb tp ∧
      ∃ zs : List (BitVec W), ∃ sz : BitVec 8, bigIntAt m' tb tp zs sz ∧ WellFormed zs sz ∧
        toInt zs sz = toInt xs sx * 2 ^ (W * k) ∧ m'.wf ∧
        (∀ b, b < m.next → b ≠ tb → (∀ d, vectorData m (.loc tb (tp ++ [0])) d → d.block ≠ some b) →
          m'.val b = m.val b) ∧ m.next ≤ m'.next ∧
        (∀ d b', vectorData m' (.loc tb (tp ++ [0])) d → d.block = some b' → b' < m.next →
          vectorData m (.loc tb (tp ++ [0])) d)) m := by
  have h := shlAssign_correct tb tp xs sx shift m hwf hx hsx hlen
  rw [hk] at h
  exact wp_consequence (fun _ _ ⟨hr, zs, sz, h1, h2, h3, h4, h5, h6, h7, _⟩ => ⟨hr, zs, sz, h1, h2, h3, h4, h5, h6, h7⟩)
    (fun _ _ h => h) h

/-- The `get_digit` lambda of `operator>>=`: limb `idx` of `this`, or 0 past its end. -/
theorem get_digit_correct (L tb : Nat) (tp : List Nat) (Z : List (BitVec W)) (mc : Mem) (j : BitVec 64)
    (hL : mc.read (.loc L [0]) = some (.ptr (.loc tb tp)))
    (hv : vectorAt 64 mc (.loc tb (tp ++ [0])) (Z.map Storable.toVal)) (Q : BitVec W → Mem → Prop)
    (E : Exn → Mem → Prop) (hq : Q (Z.getD j.toNat 0#W) mc) :
    wp (cxx_fn% yabil.bigint.BigInt.«operator>>=».lambda_1.«operator()» (.loc L []) j) Q E mc := by
  cxx_vcgen [cxx_fn% yabil.bigint.BigInt.«operator>>=».lambda_1.«operator()»]
  simp only [Ptr.field_loc, List.nil_append]
  refine ⟨_, hL, _, rfl, ?_⟩
  simp only [Ptr.field_loc]
  rw [wp_vector_size hv]
  have hZl := vectorAt_length_lt hv
  simp only [List.length_map] at hZl
  refine ⟨vectorAt_obj hv, fun hj => ⟨_, hL, _, rfl, vectorAt_obj hv, ?_⟩, fun hj => ?_⟩
  · have hj' : j.toNat < Z.length := by
      simpa [BitVec.ult, toNat_ofNat_lt hZl] using hj
    simp only [Ptr.field_loc]
    refine wp_vector_index hv j (by simpa using hj') _ _ (fun d hd => ?_)
    refine ⟨_, read_offset_arrayAt (vectorAt_arrayAt hv hd (by cxx_omega)) _ hj', _, Storable.ofVal_toVal _, ?_⟩
    rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj', Option.getD_some] at hq
  · have hj' : Z.length ≤ j.toNat := by
      simp [BitVec.ult, toNat_ofNat_lt hZl] at hj; cxx_omega
    rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_none hj', Option.getD_none] at hq

/-- **`operator>>=`**: `this` holds its magnitude shifted right, the sign kept (zero is
made `Plus`), and only `this` changes: it keeps its storage, below `m.next` only the block of `this` and its storage
change, and the rest of the block of `this` (the paths disjoint from `tp`) reads the same. -/
theorem shrAssign_correct (tb : Nat) (tp : List Nat) (xs : List (BitVec W)) (sx : BitVec 8) (shift : BitVec 64)
    (m : Mem) (hwf : m.wf) (hx : bigIntAt m tb tp xs sx) (hsx : sx = 0 ∨ sx = 1) (hlen : xs.length < 2 ^ 63) :
    wpOk (Cpp.yabil.bigint.BigInt.«operator>>=» (.loc tb tp) shift) (fun r m' => r = .loc tb tp ∧
      ∃ zs : List (BitVec W), ∃ sz : BitVec 8, bigIntAt m' tb tp zs sz ∧ WellFormed zs sz ∧
        toInt zs sz = (if sx = 1 then -((value xs / 2 ^ shift.toNat : Nat) : Int) else (value xs / 2 ^ shift.toNat : Nat)) ∧
        m'.wf ∧ m.next ≤ m'.next ∧
        (∀ d, vectorData m (.loc tb (tp ++ [0])) d → vectorData m' (.loc tb (tp ++ [0])) d) ∧
        (∀ b, b < m.next → b ≠ tb → (∀ d, vectorData m (.loc tb (tp ++ [0])) d → d.block ≠ some b) →
          m'.val b = m.val b) ∧
        (∀ q, PathDisjoint tp q → m'.read (.loc tb q) = m.read (.loc tb q))) m := by
  obtain ⟨hvx, hsx'⟩ := hx
  cxx_vcgen [Cpp.yabil.bigint.BigInt.«operator>>=»]
  refine ⟨by decide, by decide, ?_⟩
  simp only [Ptr.field_loc]
  have hW0 : 0 < W := by decide
  have hK : (BitVec.ofNat 64 W).toNat = W := by decide
  have hq : (shift / BitVec.ofNat 64 W).toNat = shift.toNat / W := by rw [BitVec.toNat_udiv, hK]
  have hsr : (shift % BitVec.ofNat 64 W).toNat = shift.toNat % W := by rw [BitVec.toNat_umod, hK]
  have hxl : xs.length < 2 ^ 64 := by cxx_omega
  have hdis : PathDisjoint (tp ++ [0]) (tp ++ [1]) := PathDisjoint.append_singleton (by decide)
  obtain ⟨dx, hdx⟩ := vectorAt_data hvx
  have hne : dx.block ≠ some tb := vectorData_block_ne_self hvx hdx
  have htb : tb < m.next := by obtain ⟨_, _, he, h⟩ := vectorAt_blk_lt hvx hwf; simp at he; cxx_omega
  rw [wp_vector_size hvx]
  have hule : (BitVec.ofNat 64 (List.map Storable.toVal xs).length).ule (shift / BitVec.ofNat 64 W) =
      decide (xs.length ≤ shift.toNat / W) := by
    simp [BitVec.ule, toNat_ofNat_lt hxl, hq]
  rw [hule]
  refine ⟨fun hge => ?_, fun hlt => ?_⟩
  · -- Every limb is shifted out: `data.resize(0)`, `sign = Plus`.
    have hge' : xs.length ≤ shift.toNat / W := by simpa using hge
    apply (wp_vector_checkResize hvx _ _ _ (.inl (by simp)) _ _).2
    refine wp_vector_resize_shrink _ _ _ hvx hwf (0#64) (by simp) _ _ (fun m1 hv1 hk1 hd1 hn1 hpath1 => ?_)
    have hfr1 := fun b h1 h2 => hk1.val_of_next_eq hwf hn1 b ⟨h1, h2⟩
    have hs1 : m1.read (.loc tb (tp ++ [1])) = some (.bv 8 sx) := by
      rw [hpath1 tb (tp ++ [0]) rfl _ hdis]; exact hsx'
    refine exists_write hs1 (fun m2 hw2 => ?_)
    have hfr2 : ∀ b, b ≠ tb → m2.val b = m1.val b := fun b hb => Mem.val_write_other _ _ _ _ _ _ hw2 (Ne.symm hb)
    refine ⟨[], 0, ⟨by simpa using vectorAt_write_disjoint hv1 hw2 hdis, by
        rw [Mem.read_write_same _ _ _ _ _ hw2]; rfl⟩, ⟨by simp [Normalized], fun _ => rfl, Or.inl rfl⟩, ?_,
      Mem.wf_write hk1.wf hw2, by rw [Mem.write_next _ _ _ _ hw2, hn1] <;> cxx_omega,
      fun d hd => vectorData_write_disjoint (hd1 d hd) hw2 hdis, fun b hb hbt hnd => ?_, fun q hq => by
        rw [Mem.read_write_other _ _ _ _ _ _ _ hw2 (Or.inr (hq.append_left 1)),
          hpath1 tb (tp ++ [0]) rfl q (hq.append_left 0)]⟩
    · have h0 : value xs / 2 ^ shift.toNat = 0 := by
        apply Nat.div_eq_of_lt
        calc value xs < 2 ^ (W * xs.length) := value_lt xs
          _ ≤ 2 ^ (W * (shift.toNat / W)) := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left W hge')
          _ ≤ 2 ^ shift.toNat := Nat.pow_le_pow_right (by decide) (Nat.mul_div_le shift.toNat W)
      rw [h0]; simp [toInt, value]
    · rw [hfr2 b hbt, hfr1 b (by simpa [Ptr.block] using Ne.symm hbt) hnd]
  · have hlt' : shift.toNat / W < xs.length := by simpa using hlt
    -- The end shared by both branches: `data.resize(size - q)`, then `normalize()`.
    have hTail : ∀ (mc : Mem) (R : List (BitVec W)), mc.wf → m.next ≤ mc.next →
        vectorAt 64 mc (.loc tb (tp ++ [0])) (R.map Storable.toVal) → vectorData mc (.loc tb (tp ++ [0])) dx →
        (∀ b, b < m.next → dx.block ≠ some b → mc.val b = m.val b) → R.length = xs.length →
        value (R.take (xs.length - shift.toNat / W)) = value xs / 2 ^ shift.toNat →
        wp (vector.size 64 (Ptr.loc tb (tp ++ [0])))
          (fun a m' => wp (vector.checkResize 64 CxxTarget.stdImpl (W / 8) (Ptr.loc tb (tp ++ [0]))
              (a - shift / BitVec.ofNat 64 W)) (fun _ m' =>
            wp (vector.resize 64 CxxTarget.stdImpl Val.indeterminate (Storable.toVal (0#W)) (Ptr.loc tb (tp ++ [0]))
              (a - shift / BitVec.ofNat 64 W))
            (fun a m' => wp (Cpp.yabil.bigint.BigInt.normalize (Ptr.loc tb tp))
              (fun a m' => ∃ zs sz, bigIntAt m' tb tp zs sz ∧ WellFormed zs sz ∧
                (toInt zs sz = if sx = 1 then -↑(value xs / 2 ^ shift.toNat) else ↑(value xs / 2 ^ shift.toNat)) ∧
                m'.wf ∧ m.next ≤ m'.next ∧
                (∀ d, vectorData m (.loc tb (tp ++ [0])) d → vectorData m' (.loc tb (tp ++ [0])) d) ∧
                (∀ (b : Nat), b < m.next → b ≠ tb →
                  (∀ (d : Ptr), vectorData m (Ptr.loc tb (tp ++ [0])) d → d.block ≠ some b) → m'.val b = m.val b) ∧
                (∀ q, PathDisjoint tp q → m'.read (.loc tb q) = m.read (.loc tb q)))
              (fun _ _ => False) m')
            (fun _ _ => False) m')
            (fun _ _ => False) m')
          (fun _ _ => False) mc := by
      intro mc R hwfc hnc hvR hdR hfrc hRl hvalR
      rw [wp_vector_size hvR]
      have hN : (BitVec.ofNat 64 (List.map Storable.toVal R).length - shift / BitVec.ofNat 64 W).toNat =
          xs.length - shift.toNat / W := by
        rw [BitVec.toNat_sub, hq, List.length_map, hRl, toNat_ofNat_lt hxl]; cxx_omega
      apply (wp_vector_checkResize hvR _ _ _ (.inl (by rw [hN, List.length_map]; cxx_omega)) _ _).2
      refine wp_vector_resize_shrink _ _ _ hvR hwfc _ (by rw [hN]; simp; cxx_omega) _ _
        (fun m1 hv1 hk1 hd1 hn1 hpath1 => ?_)
      have hfr1 := fun b h1 h2 => hk1.val_of_next_eq hwfc hn1 b ⟨h1, h2⟩
      rw [hN, ← List.map_take] at hv1
      have hsc : mc.read (.loc tb (tp ++ [1])) = some (.bv 8 sx) := by
        rw [Mem.read_of_val_eq (hfrc _ htb hne)]; exact hsx'
      have hs1 : m1.read (.loc tb (tp ++ [1])) = some (.bv 8 sx) := by
        rw [hpath1 tb (tp ++ [0]) rfl _ hdis]; exact hsc
      refine wp_consequence (fun _ m4 h => ?_) (fun _ _ h => h) (normalize_paths tb tp _ sx _ hk1.wf hv1 hs1)
      obtain ⟨ys, hvy, hsy, hvaly, hny, -, hk4, hd4, hp4⟩ := h
      have hwf4 := hk4.wf
      have hn4 := hk4.next_le
      have hfr4 := objectBlocks_val hk4
      refine ⟨ys, if ys = [] then 0 else sx, ⟨hvy, hsy⟩, ⟨hny, fun h => by simp [h], by
        by_cases h : ys = [] <;> rcases hsx with h' | h' <;> simp [h, h']⟩, ?_, hwf4, by cxx_omega,
        fun d hd => by rw [vectorData_unique hd hdx]; exact hd4 dx (hd1 dx hdR), fun b hb hbt hnd => ?_, fun q hq => by
          rw [hp4 q hq, hpath1 tb (tp ++ [0]) rfl q (hq.append_left 0), Mem.read_of_val_eq (hfrc _ htb hne)]⟩
      · have hz := eq_nil_iff_val_eq_zero ys hny
        rw [hvaly, hvalR] at hz
        by_cases h0 : ys = []
        · rw [hz.1 h0]; simp [h0, toInt, value]
        · simp only [h0, ite_false]
          rw [toInt_ofSign _ _ hsx, hvaly, hvalR]
          rcases hsx with h | h <;> simp [h]
      · have hdb : dx.block ≠ some b := hnd dx hdx
        rw [hfr4 b (by rw [hn1]; cxx_omega) hbt (fun d' hd' => by rw [vectorData_unique hd' (hd1 dx hdR)]; exact hdb),
          hfr1 b (by simpa [Ptr.block] using Ne.symm hbt) (fun d' hd' => by rw [vectorData_unique hd' hdR]; exact hdb),
          hfrc b hb hdb]
    have hti : (shift / BitVec.ofNat 64 W).toInt = ((shift.toNat / W : Nat) : Int) := by
      rw [BitVec.toInt_eq_toNat_of_lt (by rw [hq]; cxx_omega), hq]
    have hsplit : 2 ^ shift.toNat = 2 ^ (W * (shift.toNat / W)) * 2 ^ (shift.toNat % W) := by
      rw [← Nat.pow_add, Nat.div_add_mod]
    refine ⟨fun h0 => ?_, fun h0 => ?_⟩
    · -- A whole number of limbs: `std::shift_left` by `q`.
      have hs0 : shift.toNat % W = 0 := by
        have h1 : shift % BitVec.ofNat 64 W = 0#64 := by simpa using h0
        have h2 := congrArg BitVec.toNat h1
        rwa [hsr] at h2
      refine wp_vector_begin hvx _ _ (fun d' hd' => ?_)
      rw [vectorData_unique hd' hdx]
      refine wp_vector_end hvx _ _ (fun d' hd' => ?_)
      rw [vectorData_unique hd' hdx, hti]
      simp only [List.length_map]
      have hA := vectorAt_arrayAt hvx hdx (by cxx_omega)
      refine wp_shift_left_ptr _ (fun _ => by simp [Storable.toVal]) (fun _ => hA) _ _
        (fun m2 hA2 hc2 => ?_)
      obtain ⟨hfr2, hlen2, hwf2, hn2, _, _⟩ := hc2
      have hvb2 : ∀ b, (Ptr.loc tb (tp ++ [0])).block = some b → m2.val b = m.val b :=
        fun b hb => by simp [Ptr.block] at hb; subst hb; exact hfr2 _ hne
      have hv2 := vectorAt_of_storage (xs := xs.drop (shift.toNat / W) ++ xs.drop (xs.length - shift.toNat / W))
        hvx hvb2 (by simp <;> cxx_omega) (fun d' hd' => by
          rw [vectorData_unique hd' hdx]; exact ⟨fun _ => hA2 (by cxx_omega), hlen2⟩)
      refine hTail m2 _ (hwf2 hwf) (by cxx_omega) hv2 (vectorData_frame hdx hvb2) (fun b _ hb => hfr2 b hb)
        (by simp <;> cxx_omega) ?_
      rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp), ← value_drop xs _ (by cxx_omega),
        hsplit, hs0]
      simp
    · -- A partial limb shift: limb `k` becomes `(x[k+q] >> s) | (x[k+q+1] << (W - s))`, from the bottom up.
      have hs0 : shift.toNat % W ≠ 0 := fun h => h0 (by
        have : shift % BitVec.ofNat 64 W = 0#64 := BitVec.eq_of_toNat_eq (by rw [hsr, h]; rfl)
        simp [this])
      have hsW : shift.toNat % W < W := Nat.mod_lt _ hW0
      simp only [List.nil_append]
      refine exists_write (by
        simp [Mem.read_loc, Mem.val_allocate, CppClass.yabil.bigint.BigInt.«operator>>=».lambda_1.indeterminate]; rfl)
        (fun mL hwL => ?_)
      have hdl := vectorData_blk_lt hvx hdx hwf
      have hfL : ∀ b, b < m.next → mL.val b = m.val b := fun b hb => by
        rw [Mem.val_write_other _ _ _ _ _ _ hwL (by cxx_omega), Mem.val_allocate_ne (Nat.ne_of_lt hb)]
      have hvbL : ∀ b, (Ptr.loc tb (tp ++ [0])).block = some b → mL.val b = m.val b :=
        fun b hb => by simp [Ptr.block] at hb; subst hb; exact hfL _ htb
      have hvL := vectorAt_congr hvx hdx hvbL (fun b hb => hfL b (hdl b hb))
      have hdL := vectorData_frame hdx hvbL
      apply wp_forever _ _ (fun (idx : BitVec 64) mc => ∃ k, ∃ R : List (BitVec W), idx.toNat = k ∧ k ≤ xs.length ∧
          R.length = k ∧ vectorAt 64 mc (.loc tb (tp ++ [0])) ((R ++ xs.drop k).map Storable.toVal) ∧
          vectorData mc (.loc tb (tp ++ [0])) dx ∧ mc.read (.loc m.next [0]) = some (.ptr (.loc tb tp)) ∧
          (∀ b, b < m.next → dx.block ≠ some b → mc.val b = m.val b) ∧ mc.wf ∧ mc.next = m.next + 1 ∧
          value R + 2 ^ (W * k) * (value ((xs.drop (shift.toNat / W)).drop k) / 2 ^ (shift.toNat % W)) =
            value (xs.drop (shift.toNat / W)) / 2 ^ (shift.toNat % W))
        (fun idx _ => xs.length - idx.toNat)
      · refine ⟨0, [], rfl, by cxx_omega, rfl, by simpa using hvL, hdL, ?_, fun b hb _ => hfL b hb,
          Mem.wf_write (Mem.wf_allocate hwf _) hwL, by rw [Mem.write_next _ _ _ _ hwL]; simp, by simp [value]⟩
        simpa using Mem.read_write_same _ _ _ _ _ hwL
      · rintro idx mc ⟨k, R, hk, hkn, hRl, hvZ, hdZ, hL, hfrc, hwfc, hnc, hval⟩
        cxx_vcgen
        have hZl : (R ++ xs.drop k).length = xs.length := by simp; cxx_omega
        rw [wp_vector_size hvZ]
        have hult : idx.ult (BitVec.ofNat 64 (List.map Storable.toVal (R ++ xs.drop k)).length) =
            decide (k < xs.length) := by
          rw [BitVec.ult, List.length_map, hZl, toNat_ofNat_lt hxl, hk]
        rw [hult]
        have hdm : ∀ b, dx.block = some b → b < m.next := hdl
        refine ⟨fun hge => ?_, fun hlt => ?_⟩
        · -- Done: `this` holds the shifted limbs, then the zeros from `get_digit` past the end.
          have hkn' : k = xs.length := by simp at hge; cxx_omega
          subst hkn'
          have hvbD : ∀ b, (Ptr.loc tb (tp ++ [0])).block = some b → (mc.deallocate m.next).val b = mc.val b :=
            fun b hb => by simp [Ptr.block] at hb; subst hb; simp [Mem.val_deallocate]; cxx_omega
          rw [List.drop_length, List.append_nil] at hvZ
          refine ⟨Mem.val_isSome_of_read hL, hTail _ R (Mem.wf_deallocate hwfc (by cxx_omega)) (by simp; cxx_omega)
            (vectorAt_congr hvZ hdZ hvbD (fun b hb => by simp [Mem.val_deallocate]; have := hdm b hb; cxx_omega))
            (vectorData_frame hdZ hvbD) (fun b hb hdb => by
              rw [Mem.val_deallocate, if_neg (by cxx_omega)]; exact hfrc b hb hdb) hRl ?_⟩
          rw [List.drop_drop, List.drop_of_length_le (by cxx_omega)] at hval
          simp only [value, Nat.zero_div, Nat.mul_zero, Nat.add_zero] at hval
          have hsplit' : value xs / 2 ^ shift.toNat = value (xs.drop (shift.toNat / W)) / 2 ^ (shift.toNat % W) := by
            rw [hsplit, ← Nat.div_div_eq_div_mul, value_drop xs _ (by cxx_omega)]
          rw [hsplit', ← hval]
          apply value_take_of_lt _ _ (by cxx_omega)
          rw [hval]
          calc value (xs.drop (shift.toNat / W)) / 2 ^ (shift.toNat % W) ≤ value (xs.drop (shift.toNat / W)) :=
                Nat.div_le_self _ _
            _ < 2 ^ (W * (xs.drop (shift.toNat / W)).length) := value_lt _
            _ = 2 ^ (W * (xs.length - shift.toNat / W)) := by rw [List.length_drop]
        · -- Limb `k`.
          have hkl : k < xs.length := by simpa using hlt
          have hsrc : (idx + shift / BitVec.ofNat 64 W).toNat = k + shift.toNat / W := by
            rw [BitVec.toNat_add, hk, hq, Nat.mod_eq_of_lt (by cxx_omega)]
          have hsrc1 : (idx + shift / BitVec.ofNat 64 W + 1#64).toNat = k + shift.toNat / W + 1 := by
            rw [BitVec.toNat_add, hsrc]; simp; cxx_omega
          have hWs : (BitVec.ofNat 64 W - shift % BitVec.ofNat 64 W).toNat = W - shift.toNat % W := by
            rw [BitVec.toNat_sub, hK, hsr]
            have hW64 : W ≤ 64 := by decide
            generalize shift.toNat % W = r at hsW ⊢
            cxx_omega
          refine get_digit_correct m.next tb tp (R ++ xs.drop k) mc _ hL hvZ _ _ ?_
          rw [hsrc, getD_append_drop R xs k _ _ hRl (by cxx_omega)]
          refine ⟨by simp, by rw [hsr]; exact hsW, ?_⟩
          refine wp_vector_index hvZ idx (by simp; cxx_omega) _ _ (fun d' hd' => ?_)
          rw [vectorData_unique hd' hdZ, hk]
          have hA := vectorAt_arrayAt hvZ hdZ (by simp; cxx_omega)
          obtain ⟨m1, hw1⟩ := arrayAt_write_exists hA k (by simp; cxx_omega)
            (Storable.toVal (xs.getD (k + shift.toNat / W) 0#W >>> (shift % BitVec.ofNat 64 W).toNat))
          obtain ⟨hv1, hd1, b1, q1, hq1, hb1⟩ := store_result hvZ hdZ hne (by simp; cxx_omega) hw1
          refine ⟨m1, hw1, ?_⟩
          rw [hq1] at hw1
          have hb1l : b1 < m.next := hdm b1 hb1
          have hL1 : m1.read (.loc m.next [0]) = some (.ptr (.loc tb tp)) := by
            rw [Mem.read_write_other _ _ _ _ _ _ _ hw1 (Or.inl (by cxx_omega))]; exact hL
          refine get_digit_correct m.next tb tp _ m1 _ hL1 hv1 _ _ ?_
          rw [hsrc1, getD_set_ne _ _ _ _ _ (by cxx_omega), getD_append_drop R xs k _ _ hRl (by cxx_omega)]
          refine ⟨by simp, by rw [hWs]; exact Nat.lt_of_lt_of_le (Nat.sub_lt hW0 (Nat.pos_of_ne_zero hs0)) (by decide),
            ?_⟩
          refine wp_vector_index hv1 idx (by simp; cxx_omega) _ _ (fun d' hd' => ?_)
          rw [vectorData_unique hd' hd1, hk]
          have hA1 := vectorAt_arrayAt hv1 hd1 (by simp; cxx_omega)
          refine ⟨_, read_offset_arrayAt hA1 k (by simp; cxx_omega), _, Storable.ofVal_toVal _, ?_⟩
          rw [List.getElem_set_self]
          obtain ⟨m2, hw2⟩ := arrayAt_write_exists hA1 k (by simp; cxx_omega)
            (Storable.toVal (xs.getD (k + shift.toNat / W) 0#W >>> (shift % BitVec.ofNat 64 W).toNat |||
              xs.getD (k + shift.toNat / W + 1) 0#W <<< (BitVec.ofNat 64 W - shift % BitVec.ofNat 64 W).toNat))
          obtain ⟨hv2, hd2, b2, q2, hq2, hb2⟩ := store_result hv1 hd1 hne (by simp; cxx_omega) hw2
          refine ⟨m2, hw2, ?_⟩
          rw [hq2] at hw2
          have hb21 : b2 = b1 := by rw [hb1] at hb2; exact (Option.some.inj hb2).symm
          subst hb21
          rw [set_set_append_drop R xs k hRl hkl] at hv2
          have hk1 : (idx + 1#64).toNat = k + 1 := by rw [BitVec.toNat_add, hk]; simp; cxx_omega
          refine ⟨⟨k + 1, _, hk1, by cxx_omega, by simp [hRl], hv2, hd2, ?_, fun b hb hdb => ?_,
            Mem.wf_write (Mem.wf_write hwfc hw1) hw2, by rw [Mem.write_next _ _ _ _ hw2, Mem.write_next _ _ _ _ hw1, hnc],
            ?_⟩, by cxx_omega⟩
          · rw [Mem.read_write_other _ _ _ _ _ _ _ hw2 (Or.inl (by cxx_omega))]; exact hL1
          · have hb' : b2 ≠ b := fun e => hdb (by rw [hb1, e])
            rw [Mem.val_write_other _ _ _ _ _ _ hw2 hb', Mem.val_write_other _ _ _ _ _ _ hw1 hb']
            exact hfrc b hb hdb
          · rw [value_append_single, hRl, hWs, hsr, shr_or_next _ _ _ (Nat.le_of_lt hsW), ← hval]
            have e := shrAssign_step_val W (shift.toNat % W) (((xs.drop (shift.toNat / W)).getD k 0#W).toNat)
              (((xs.drop (shift.toNat / W)).getD (k + 1) 0#W).toNat) (value ((xs.drop (shift.toNat / W)).drop (k + 1 + 1)))
              (Nat.le_of_lt hsW)
            rw [← value_drop_getD _ (k + 1), ← value_drop_getD _ k, getD_drop, getD_drop,
              show shift.toNat / W + k = k + shift.toNat / W by cxx_omega,
              show shift.toNat / W + (k + 1) = k + shift.toNat / W + 1 by cxx_omega] at e
            have hp : 2 ^ (W * (k + 1)) = 2 ^ (W * k) * 2 ^ W := by rw [Nat.mul_succ, Nat.pow_add]
            rw [e, hp, Nat.mul_assoc]
            simp only [Nat.mul_add]
            cxx_omega

end ShiftProofs
