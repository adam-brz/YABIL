/-
Proofs about the decimal conversion of BigInt (libs/bigint/src/impl/StrConversion.cpp, BigInt.cpp), for 64- and 32-bit
limbs: `to_string_10`, which divides a copy of the limbs by `10^18` (`10^9` for 32-bit limbs) in place, keeps the
remainders, and joins `std::to_string` of the most significant one with the zero-padded others; `to_string(number, 10)`
and `number.to_str(10)` on top of it.
-/
import Gen.Bigint
import CxxTactic
import ModDigitProofs
import OperatorPlusProofs
import Strings

open Cxx CxxStd
namespace ToString10Proofs
open BigIntBasics Limbs ModDigitProofs OperatorPlusProofs Strings

/-- The library's `conversion_base`: `10 ^ conversion_decimal_places_count`, `10^18` for 64-bit limbs and `10^9` for
32-bit limbs. -/
abbrev CB : Nat := CppConst.yabil.bigint.impl.anonymous.conversion_base.toNat

theorem CB_lt : CB < 2 ^ W := by decide
theorem two_le_CB : 2 ≤ CB := by decide

/-- The lambda `is_zero(data)` of `to_string_10` on a normalized vector: whether it is empty. -/
theorem is_zero_lambda_correct (z p : Ptr) (ds : List (BitVec W)) (mc : Mem)
    (hv : vectorAt 64 mc p (ds.map Storable.toVal)) (hn : Normalized ds) (Q : Bool → Mem → Prop)
    (E : Exn → Mem → Prop) (hq : Q (decide (ds = [])) mc) :
    wp (cxx_fn% yabil.bigint.impl.anonymous.to_string_10.lambda_1.«operator()» z p) Q E mc := by
  cxx_vcgen [cxx_fn% yabil.bigint.impl.anonymous.to_string_10.lambda_1.«operator()»]
  have hl := vectorAt_length_lt hv
  simp only [List.length_map] at hl
  rw [wp_vector_empty hv]
  rcases ds with _ | ⟨x, t⟩
  · exact ⟨fun h => by simp at h, fun _ => by simpa using hq⟩
  · have hne : BitVec.ofNat 64 (x :: t).length ≠ 0 := fun e => by
      have := congrArg BitVec.toNat e; rw [toNat_ofNat_lt (by simpa using hl)] at this; simp at this
    refine ⟨fun _ => ?_, fun h => absurd (by simpa using hne) h⟩
    rw [wp_vector_size hv]
    refine ⟨fun h1 => ?_, fun _ => by simpa using hq⟩
    have ht : t = [] := by
      have := congrArg BitVec.toNat (beq_iff_eq.mp h1)
      rw [toNat_ofNat_lt (by simpa using hl)] at this
      simpa using this
    subst ht
    refine wp_vector_index hv _ (by simp) _ _ (fun d hd => ?_)
    have hA := vectorAt_arrayAt hv hd (by simp)
    refine ⟨_, by simpa using read_offset_arrayAt hA 0 (by simp), _, Storable.ofVal_toVal _, ?_⟩
    have hx0 : x ≠ 0 := fun e => hn (by simp [e])
    exact (congrArg (fun b => Q b mc) (beq_eq_false_iff_ne.mpr hx0)).mpr hq

theorem wp_rev_ctor (p it : Ptr) (Q : Unit → Mem → Prop) (E : Exn → Mem → Prop) (m : Mem) :
    wp (reverse_iterator.ctor p it) Q E m ↔ ∃ m', m.write p (.struct [.ptr it]) = some m' ∧ Q () m' := by
  simp [reverse_iterator.ctor]

/-- One step of the inner loop of `to_string_10`: `current = (carry << w) | limb` in double width, then
`current / conversion_base` and `current % conversion_base`, narrowed back to a limb. -/
theorem div_step {v w sh : Nat} (hv : v = 2 * w) (hsh : sh = w) (c d : BitVec w) (o : BitVec v) (B : Nat)
    (ho : o.toNat = B) (hc : c.toNat < B) (hB : B ≤ 2 ^ w) :
    (BitVec.setWidth w ((BitVec.setWidth v c <<< sh ||| BitVec.setWidth v d) / o)).toNat =
        (c.toNat * 2 ^ w + d.toNat) / B ∧
      (BitVec.setWidth w ((BitVec.setWidth v c <<< sh ||| BitVec.setWidth v d) % o)).toNat =
        (c.toNat * 2 ^ w + d.toNat) % B := by
  subst hsh
  have hd := d.isLt
  have hww : 2 ^ v = 2 ^ sh * 2 ^ sh := by rw [hv, Nat.two_mul, Nat.pow_add]
  have hwv : 2 ^ sh ≤ 2 ^ v := by rw [hww]; exact Nat.le_mul_of_pos_left _ (Nat.two_pow_pos sh)
  have hcv : c.toNat < 2 ^ v := by cxx_omega
  have hdv : d.toNat < 2 ^ v := by cxx_omega
  have hshl : (BitVec.setWidth v c <<< sh).toNat = c.toNat * 2 ^ sh := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hcv, Nat.shiftLeft_eq]
    refine Nat.mod_eq_of_lt ?_
    rw [hww]; exact Nat.mul_lt_mul_of_pos_right (by cxx_omega) (Nat.two_pow_pos sh)
  have hor : (BitVec.setWidth v c <<< sh ||| BitVec.setWidth v d).toNat = c.toNat * 2 ^ sh + d.toNat := by
    rw [BitVec.toNat_or, hshl, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hdv, ← Nat.shiftLeft_eq,
      ← Nat.shiftLeft_add_eq_or_of_lt hd]
  have hlt : c.toNat * 2 ^ sh + d.toNat < B * 2 ^ sh := by
    have : (c.toNat + 1) * 2 ^ sh ≤ B * 2 ^ sh := Nat.mul_le_mul_right _ hc
    rw [Nat.succ_mul] at this; cxx_omega
  have hB0 : 0 < B := by cxx_omega
  constructor
  · rw [BitVec.toNat_setWidth, BitVec.toNat_udiv, hor, ho]
    exact Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul hB0).mpr (by rw [Nat.mul_comm (2 ^ sh) B]; exact hlt))
  · rw [BitVec.toNat_setWidth, BitVec.toNat_umod, hor, ho]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ hB0) hB)

/-- The invariant of the inner loop after one step: the limbs from `k - 1` on are `B` times the quotient limbs plus the
new carry. -/
theorem inner_inv {w : Nat} (B : Nat) (xs : List (BitVec w)) (k : Nat) (hk0 : 0 < k) (hk : k ≤ xs.length)
    (qs : List (BitVec w)) (c c' : Nat) (q : BitVec w)
    (hq : q.toNat = (c * 2 ^ w + (xs[k - 1]'(by cxx_omega)).toNat) / B)
    (hc' : c' = (c * 2 ^ w + (xs[k - 1]'(by cxx_omega)).toNat) % B)
    (hinv : value (xs.drop k) = B * value qs + c) : value (xs.drop (k - 1)) = B * value (q :: qs) + c' := by
  rw [List.drop_eq_getElem_cons (by cxx_omega : k - 1 < xs.length), Nat.sub_add_cancel hk0]
  simp only [value]
  rw [hinv, hq, hc']
  have := Nat.div_add_mod (c * 2 ^ w + (xs[k - 1]'(by cxx_omega)).toNat) B
  generalize (c * 2 ^ w + (xs[k - 1]'(by cxx_omega)).toNat) / B = Q at this ⊢
  generalize (c * 2 ^ w + (xs[k - 1]'(by cxx_omega)).toNat) % B = R at this ⊢
  generalize (xs[k - 1]'(by cxx_omega)).toNat = X at this ⊢
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_left_comm B (2 ^ w)]
  grind

theorem set_take_append {α : Type} (xs qs : List α) (k : Nat) (hk0 : 0 < k) (hk : k ≤ xs.length) (q : α) :
    (xs.take k ++ qs).set (k - 1) q = xs.take (k - 1) ++ q :: qs := by
  rw [List.set_append_left _ _ (by simp; cxx_omega)]
  have : xs.take k = xs.take (k - 1) ++ [xs[k - 1]'(by cxx_omega)] := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by cxx_omega⟩
    rw [List.take_add_one, List.getElem?_eq_getElem (show j < xs.length by cxx_omega)]
    simp
  rw [this, List.set_append_right _ _ (by simp; cxx_omega)]
  have : k - 1 - min (k - 1) xs.length = 0 := by cxx_omega
  simp [this]

/-- A vector whose object block and storage block keep their values. -/
theorem vec_keep {mA mB : Mem} {D : Nat} {l : List Val} {d : Ptr} (h : vectorAt 64 mA (.loc D []) l)
    (hd : vectorData mA (.loc D []) d) (hD : mB.val D = mA.val D)
    (hb : ∀ b, d.block = some b → mB.val b = mA.val b) :
    vectorAt 64 mB (.loc D []) l ∧ vectorData mB (.loc D []) d :=
  have hp : ∀ b, (Ptr.loc D []).block = some b → mB.val b = mA.val b := fun b hb' => by
    simp [Ptr.block] at hb'; subst hb'; exact hD
  ⟨vectorAt_congr h hd hp hb, vectorData_frame hd hp⟩

/-- What the steps that build the result string keep, from the memory `m0` the building starts in: the string at `ret`
holds `cs`, its storage is newer than `m0`, the blocks of `m0` other than `ret`'s are unchanged. -/
def Building (m0 : Mem) (rb : Nat) (rp : List Nat) (cs : List (BitVec 8)) (M : Mem) : Prop :=
  stringAt 64 M (.loc rb rp) cs ∧ (∀ d b, stringData M (.loc rb rp) d → d.block = some b → m0.next ≤ b) ∧
    (∀ b, b < m0.next → b ≠ rb → M.val b = m0.val b) ∧ M.wf ∧ m0.next ≤ M.next

/-- Steps that change no block of `M`: the result string and the frame stay. -/
theorem building_frame {m0 M M' : Mem} {rb : Nat} {rp : List Nat} {cs : List (BitVec 8)} (hB : Building m0 rb rp cs M)
    (hwf' : M'.wf) (hn : M.next ≤ M'.next) (hfr : ∀ b, b < M.next → M'.val b = M.val b) :
    Building m0 rb rp cs M' := by
  obtain ⟨hs, hfresh, hfr0, hwf, hn0⟩ := hB
  obtain ⟨pb, pp, he, hpb'⟩ := stringAt_blk_lt hs hwf
  have hpb : rb < M.next := by simp only [Ptr.loc.injEq] at he; cxx_omega
  have hs' : stringAt 64 M' (.loc rb rp) cs := stringAt_congr hs (Mem.read_of_val_eq (hfr _ hpb))
    (fun d b hd hb => by
      obtain ⟨b', hd', hv'⟩ := stringAt_data hs
      rw [stringData_unique hd hd'] at hb; simp [Ptr.block] at hb; subst hb
      exact hfr _ (Mem.blk_lt_of_val hwf hv'))
  refine ⟨hs', fun d b hd hb => ?_, fun b hb hbr => by rw [hfr b (by cxx_omega)]; exact hfr0 b hb hbr, hwf', by cxx_omega⟩
  have : stringData M (.loc rb rp) d := by
    unfold stringData at *; rw [Ptr.field_loc] at *; rw [← Mem.read_of_val_eq (hfr _ hpb)]; exact hd
  exact hfresh d b this hb

/-- Steps that keep the result string's object and storage and the blocks of `m0`. -/
theorem building_keep {m0 M M' : Mem} {rb : Nat} {rp : List Nat} {cs : List (BitVec 8)} (hB : Building m0 rb rp cs M)
    (hwf' : M'.wf) (hn : M.next ≤ M'.next) (hfr : ∀ b, b < m0.next → b ≠ rb → M'.val b = M.val b)
    (hrb : M'.val rb = M.val rb)
    (hst : ∀ d b, stringData M (.loc rb rp) d → d.block = some b → M'.val b = M.val b) :
    Building m0 rb rp cs M' := by
  obtain ⟨hs, hfresh, hfr0, hwf, hn0⟩ := hB
  have hs' : stringAt 64 M' (.loc rb rp) cs := stringAt_congr hs (Mem.read_of_val_eq hrb) hst
  refine ⟨hs', fun d b hd hb => ?_, fun b hb hbr => by rw [hfr b hb hbr]; exact hfr0 b hb hbr, hwf', by cxx_omega⟩
  have : stringData M (.loc rb rp) d := by
    unfold stringData at *; rw [Ptr.field_loc] at *; rw [← Mem.read_of_val_eq hrb]; exact hd
  exact hfresh d b this hb

/-- `result += t` of a string `t` whose storage is newer than `M`, as `wp_string_append` gives it. -/
theorem building_append {m0 M M' : Mem} {rb : Nat} {rp : List Nat} {cs cs' : List (BitVec 8)}
    (hB : Building m0 rb rp cs M) (hs' : stringAt 64 M' (.loc rb rp) cs') (hwf' : M'.wf) (hn : M.next ≤ M'.next)
    (hfr : ∀ b, b < M.next → (Ptr.loc rb rp).block ≠ some b →
      (∀ d, stringData M (.loc rb rp) d → d.block ≠ some b) → M'.val b = M.val b)
    (hfresh : ∀ d b, stringData M' (.loc rb rp) d → d.block = some b → M.next ≤ b) :
    Building m0 rb rp cs' M' := by
  obtain ⟨hs, hfresh0, hfr0, hwf, hn0⟩ := hB
  refine ⟨hs', fun d b hd hb => Nat.le_trans hn0 (hfresh d b hd hb), fun b hb hbr => ?_, hwf', by cxx_omega⟩
  rw [hfr b (by cxx_omega) (by simp [Ptr.block]; cxx_omega) (fun d hd e => by have := hfresh0 d b hd e; cxx_omega)]
  exact hfr0 b hb hbr

/-- `result += t; t.~string();` for a temporary string `t` in block `T` (not a block of `m0`), whose storage is newer
than the result's: the result holds `cs ++ ys`, and `t`'s block is still there to be freed. -/
theorem append_temp {m0 M : Mem} {rb : Nat} {rp : List Nat} {cs ys : List (BitVec 8)} {T : Nat}
    (hB : Building m0 rb rp cs M) (hrb : rb < m0.next) (hT : m0.next ≤ T) (hTM : T < M.next)
    (ht : stringAt 64 M (.loc T []) ys)
    (hsep : ∀ d e b c, stringData M (.loc rb rp) d → d.block = some b → stringData M (.loc T []) e →
      e.block = some c → b < T ∧ T < c)
    (hlen : cs.length + ys.length < 2 ^ 64) (K : Mem → Prop) (E : Exn → Mem → Prop)
    (hK : ∀ M', Building m0 rb rp (cs ++ ys) M' → M.next ≤ M'.next → (M'.val T).isSome = true →
      (∀ d b, stringData M' (.loc rb rp) d → d.block = some b → M.next ≤ b) →
      (∀ b, b < M.next → b ≠ rb → b ≠ T → (∀ d, stringData M (.loc rb rp) d → d.block ≠ some b) →
        (∀ e, stringData M (.loc T []) e → e.block ≠ some b) → M'.val b = M.val b) → K M') :
    wp (string.append 64 (.loc rb rp) (.loc T []))
      (fun _ m' => wp (string.dtor 64 (.loc T [])) (fun _ m'' => K m'') E m') E M := by
  obtain ⟨hs, hfresh, hfr0, hwf, hn0⟩ := hB
  refine wp_string_append hs ht hwf (fun pb pp ob op h1 h2 => by simp at h1 h2; cxx_omega)
    (fun d e hd he' => fun hde => by
      obtain ⟨b, hb, -⟩ := stringAt_data hs
      obtain ⟨c, hc, -⟩ := stringAt_data ht
      rw [stringData_unique hd hb, stringData_unique he' hc] at hde
      have := hsep _ _ b c hb rfl hc rfl
      simp at hde; cxx_omega) hlen _ _ (fun m8 hs8 ht8 hkm8 hold8 hfresh8 _ => ?_)
  have hwf8 := hkm8.wf
  have hn8 := hkm8.next_le
  have hfr8 := hkm8.val₂
  obtain ⟨b0, hb0, -⟩ := stringAt_data hs
  obtain ⟨c, hc, hcv⟩ := stringAt_data ht
  have hbc := hsep _ _ b0 c hb0 rfl hc rfl
  have hcM : c < M.next := Mem.blk_lt_of_val hwf hcv
  have hT8 : m8.val T = M.val T := hfr8 T hTM (by simp [Ptr.block]; cxx_omega) (fun d hd e => by
    rw [stringData_unique hd hb0] at e; simp [Ptr.block] at e; cxx_omega)
  have hc8 : stringData m8 (.loc T []) (.loc c [0]) := by
    unfold stringData at *; rw [Ptr.field_loc] at *; rw [Mem.read_of_val_eq hT8]; exact hc
  have hB8 : Building m0 rb rp (cs ++ ys) m8 :=
    building_append ⟨hs, hfresh, hfr0, hwf, hn0⟩ hs8 hwf8 hn8 hfr8 hfresh8
  refine wp_string_dtor ht8 hwf8 _ _ (fun m9 hkm9 hnone9 hn9 => ?_)
  have hfr9 := hkm9.val_of_next_eq hwf8 hn9
  have hwf9 := hkm9.wf
  have h9 : ∀ b, b ≠ c → m9.val b = m8.val b := fun b hb => hfr9 b (fun d hd => by
    rw [stringData_unique hd hc8]; simp [Ptr.block]; cxx_omega)
  have hrs : ∀ d b, stringData m8 (.loc rb rp) d → d.block = some b → b ≠ c := fun d b hd hb => by
    have := hfresh8 d b hd hb; cxx_omega
  refine hK m9 (building_keep hB8 hwf9 (by cxx_omega) (fun b hb _ => h9 b (by cxx_omega)) (h9 _ (by cxx_omega))
    (fun d b hd hb => h9 b (hrs d b hd hb))) (by cxx_omega) ?_ ?_ ?_
  · rw [h9 _ (by cxx_omega), hT8]
    obtain ⟨_, hr, _⟩ := ht
    exact Mem.val_isSome_of_read hr
  · intro d b hd hb
    have hd8 : stringData m8 (.loc rb rp) d := by
      unfold stringData at *; rw [Ptr.field_loc] at *; rw [← Mem.read_of_val_eq (h9 rb (by cxx_omega))]; exact hd
    exact hfresh8 d b hd8 hb
  · intro b hb hbr hbT hbd hbe
    rw [h9 b (fun e => hbe _ hc (by simp [Ptr.block, e])), hfr8 b hb (by simp [Ptr.block]; cxx_omega) hbd]

theorem decimal_pos (n : Nat) : 1 ≤ (string.decimal (n : Int)).length := by
  have h : (toString (n : Int)).toList = Nat.toDigits 10 n := by simp [toString, Int.repr]
  have := Nat.toDigits_ne_nil (b := 10) (n := n)
  simp only [string.decimal, List.length_map, h]
  exact List.length_pos_iff.mpr this

/-- `result += std::to_string(y).substr(1);` with the temporaries `t1` (the substring, block `S1`) and `t2` (the
`to_string`, block `S2`), both destroyed and freed after. -/
theorem piece_step {β : Type} {m0 M : Mem} {rb : Nat} {rp : List Nat} {cs : List (BitVec 8)} {S1 S2 : Nat}
    {o1 o2 : Val} {n : Nat} (y : BitVec 64) (hy : y.toNat = n) (hB : Building m0 rb rp cs M) (hrb : rb < m0.next)
    (hS1 : m0.next ≤ S1)
    (hS12 : S1 < S2) (hS2 : S2 < M.next) (ho1 : M.read (.loc S1 []) = some o1)
    (ho2 : M.read (.loc S2 []) = some o2)
    (hret : ∀ d b, stringData M (.loc rb rp) d → d.block = some b → b < S1)
    (hlen : cs.length + (string.decimal (n : Int)).length < 2 ^ 64)
    (rest : CxxM β) (Q : β → Mem → Prop) (E : Exn → Mem → Prop)
    (hK : ∀ M', Building m0 rb rp (cs ++ (string.decimal (n : Int)).drop 1) M' → M.next ≤ M'.next →
      (∀ d b, stringData M' (.loc rb rp) d → d.block = some b → M.next ≤ b) →
      (∀ b, b < M.next → b ≠ rb → b ≠ S1 → b ≠ S2 →
        (∀ d, stringData M (.loc rb rp) d → d.block ≠ some b) → M'.val b = M.val b) → wp rest Q E M') :
    wp (do
      string.to_string_unsigned 64 (.loc S2 []) y
      onThrow (string.substr 64 (.loc S1 []) (.loc S2 []) 1#64 18446744073709551615#64) (do
        string.dtor 64 (.loc S2 [])
        free (.loc S2 [])
        free (.loc S1 []))
      let _ ← string.append 64 (.loc rb rp) (.loc S1 [])
      string.dtor 64 (.loc S1 [])
      free (.loc S1 [])
      string.dtor 64 (.loc S2 [])
      free (.loc S2 [])
      rest) Q E M := by
  subst hy
  obtain ⟨hs, hfresh, hfr0, hwf, hn0⟩ := hB
  simp only [wp_bind, wp_onThrow]
  refine wp_string_to_string_unsigned hwf ho2 y (by decide) _ _ (fun m1 hs1 hkm1 hfresh1 _ => ?_)
  have hwf1 := hkm1.wf
  have hn1 := hkm1.next_le
  have hfr1 := hkm1.val
  have ho1' : m1.read (.loc S1 []) = some o1 := by
    rw [Mem.read_of_val_eq (hfr1 S1 (by cxx_omega) (by simp [Ptr.block]; cxx_omega))]; exact ho1
  obtain ⟨c2, hc2, hc2v⟩ := stringAt_data hs1
  have hc2M : M.next ≤ c2 := hfresh1 _ c2 hc2 rfl
  have hc2n : c2 < m1.next := Mem.blk_lt_of_val hwf1 hc2v
  refine wp_string_substr hwf1 ho1' hs1 1#64 _ (by simpa using decimal_pos y.toNat)
    (fun pb pp ob op h1 h2 => by simp at h1 h2; cxx_omega)
    (fun e he h => by
      rw [stringData_unique he hc2] at h; simp [Ptr.block] at h; cxx_omega) _ _
    (fun m2 hs2 ht2 hkm2 hfresh2 _ => ?_)
  have hwf2 := hkm2.wf
  have hn2 := hkm2.next_le
  have hfr2 := hkm2.val
  rw [List.take_of_length_le (by simp; cxx_omega)] at hs2
  have hS2v2 : m2.val S2 = m1.val S2 := hfr2 S2 (by cxx_omega) (by simp [Ptr.block]; cxx_omega)
  have hc2' : stringData m2 (.loc S2 []) (.loc c2 [0]) := (stringData_of_val hS2v2).mpr hc2
  have h2M : ∀ b, b < M.next → b ≠ S1 → b ≠ S2 → m2.val b = M.val b := fun b hb h1 h2 => by
    rw [hfr2 b (by cxx_omega) (by simp [Ptr.block]; cxx_omega), hfr1 b hb (by simp [Ptr.block]; cxx_omega)]
  have hrb2 : m2.val rb = M.val rb := h2M rb (by cxx_omega) (by cxx_omega) (by cxx_omega)
  have hret2 : ∀ d b, stringData m2 (.loc rb rp) d → d.block = some b → b < S1 := fun d b hd hb =>
    hret d b ((stringData_of_val hrb2).mp hd) hb
  have hB2 : Building m0 rb rp cs m2 := building_keep ⟨hs, hfresh, hfr0, hwf, hn0⟩ hwf2 (by cxx_omega)
    (fun b hb _ => h2M b (by cxx_omega) (by cxx_omega) (by cxx_omega)) hrb2
    (fun d b hd hb => h2M b (by have := hret d b hd hb; cxx_omega) (by have := hret d b hd hb; cxx_omega)
      (by have := hret d b hd hb; cxx_omega))
  refine append_temp hB2 hrb hS1 (by cxx_omega) hs2
    (fun d e b c hd hb he hc => ⟨hret2 d b hd hb, by have := hfresh2 e c he hc; cxx_omega⟩)
    (by have := decimal_pos y.toNat; simp; cxx_omega) _ _ (fun M3 hB3 hn3 hT3 hst3 hfr3 => ?_)
  rw [wp_free_loc]
  refine ⟨hT3, ?_⟩
  have hwf3 := hB3.2.2.2.1
  have hc2T : ∀ e, stringData m2 (.loc S1 []) e → e.block ≠ some c2 := fun e he h => by
    have := hfresh2 e c2 he h; cxx_omega
  have h43 : ∀ b, b < m2.next → b ≠ rb → b ≠ S1 →
      (∀ d, stringData m2 (.loc rb rp) d → d.block ≠ some b) →
      (∀ e, stringData m2 (.loc S1 []) e → e.block ≠ some b) → (M3.deallocate S1).val b = m2.val b :=
    fun b hb h1 h2 h3 h4 => by rw [Mem.val_deallocate_ne h2]; exact hfr3 b hb h1 h2 h3 h4
  have hretc : ∀ b, b ≥ S1 → ∀ d, stringData m2 (.loc rb rp) d → d.block ≠ some b := fun b hb d hd h => by
    have := hret2 d b hd h; cxx_omega
  have hS2v4 : (M3.deallocate S1).val S2 = m2.val S2 :=
    h43 S2 (by cxx_omega) (by cxx_omega) (by cxx_omega) (hretc S2 (by cxx_omega)) (fun e he h => by
      have := hfresh2 e S2 he h; cxx_omega)
  have hc2v4 : (M3.deallocate S1).val c2 = m2.val c2 :=
    h43 c2 (by cxx_omega) (by cxx_omega) (by cxx_omega) (hretc c2 (by cxx_omega)) hc2T
  have ht4 : stringAt 64 (M3.deallocate S1) (.loc S2 []) (string.decimal (y.toNat : Int)) :=
    stringAt_congr ht2 (Mem.read_of_val_eq hS2v4) (fun d b hd hb => by
      rw [stringData_unique hd hc2'] at hb; simp [Ptr.block] at hb; subst hb; exact hc2v4)
  have hwf4 := Mem.wf_deallocate hwf3 (show S1 < M3.next by cxx_omega)
  refine wp_string_dtor ht4 hwf4 _ _ (fun m5 hkm5 hnone5 hn5 => ?_)
  have hfr5 := hkm5.val_of_next_eq hwf4 hn5
  have hwf5 := hkm5.wf
  have hc4 : stringData (M3.deallocate S1) (.loc S2 []) (.loc c2 [0]) := (stringData_of_val hS2v4).mpr hc2'
  have h54 : ∀ b, b ≠ c2 → m5.val b = (M3.deallocate S1).val b := fun b hb => hfr5 b (fun d hd => by
    rw [stringData_unique hd hc4]; simp [Ptr.block]; cxx_omega)
  rw [wp_free_loc]
  refine ⟨by rw [h54 _ (by cxx_omega)]; obtain ⟨_, hr, _⟩ := ht4; exact Mem.val_isSome_of_read hr, ?_⟩
  have h65 : ∀ b, b ≠ S2 → (m5.deallocate S2).val b = m5.val b := fun b hb => Mem.val_deallocate_ne hb
  have hM3 : ∀ b, b ≠ S1 → b ≠ S2 → b ≠ c2 → (m5.deallocate S2).val b = M3.val b := fun b h1 h2 h3 => by
    rw [h65 b h2, h54 b h3, Mem.val_deallocate_ne h1]
  have hrb3 : (m5.deallocate S2).val rb = M3.val rb := hM3 rb (by cxx_omega) (by cxx_omega) (by cxx_omega)
  refine hK _ (building_keep hB3 (Mem.wf_deallocate hwf5 (by simp at hn5 ⊢; cxx_omega)) (by simp at hn5 ⊢; cxx_omega)
    (fun b hb _ => hM3 b (by cxx_omega) (by cxx_omega) (by cxx_omega)) hrb3
    (fun d b hd hb => by have := hst3 d b hd hb; exact hM3 b (by cxx_omega) (by cxx_omega) (by cxx_omega)))
    (by simp at hn5 ⊢; cxx_omega) (fun d b hd hb => by have := hst3 d b ((stringData_of_val hrb3).mp hd) hb; cxx_omega) ?_
  intro b hb h1 h2 h3 h4
  have hbd2 : ∀ d, stringData m2 (.loc rb rp) d → d.block ≠ some b := fun d hd =>
    h4 d ((stringData_of_val hrb2).mp hd)
  rw [hM3 b h2 h3 (by cxx_omega), hfr3 b (by cxx_omega) h1 h2 hbd2 (fun e he h => by have := hfresh2 e b he h; cxx_omega)]
  exact h2M b hb h2 h3

/-- `if (number.get_sign() == Sign::Minus) result += '-';` -/
theorem sign_prefix (m0 M : Mem) (rb : Nat) (rp : List Nat) (s : BitVec 8) (hM : Building m0 rb rp [] M)
    (K : Mem → Prop) (E : Exn → Mem → Prop)
    (hK : ∀ M', Building m0 rb rp (if s = 1 then [45#8] else []) M' → K M') :
    ((s == 1#8) = true → wp (string.append_char 64 (.loc rb rp) 45#8) (fun _ m' => K m') E M) ∧
      (¬(s == 1#8) = true → K M) := by
  obtain ⟨hs, hfresh, hfr, hwf, hn⟩ := hM
  have hF : ¬(s == 1#8) = true → K M := fun h1 => hK M (by
    rw [if_neg (show s ≠ 1 from fun e => h1 (by simp [e]))]; exact ⟨hs, hfresh, hfr, hwf, hn⟩)
  refine ⟨fun h1 => ?_, hF⟩
  have h1' : s = 1 := by simpa using h1
  refine wp_string_append_char hs hwf _ (by decide) _ _ (fun m' hs' hk' hold' hfresh' _ => hK m' ?_)
  rw [if_pos h1']
  refine ⟨by simpa using hs', fun d b hd hb => Nat.le_trans hn (hfresh' d b hd hb), fun b hb hbr => ?_, hk'.wf,
    Nat.le_trans hn hk'.next_le⟩
  rw [hk'.val₂ b (Nat.lt_of_lt_of_le hb hn) (by simp [Ptr.block]; cxx_omega) (fun d hd e => by
    have := hfresh d b hd e; cxx_omega)]
  exact hfr b hb hbr

/-- A little-endian list of digits in base `B`. -/
def lval (B : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => x + B * lval B xs

theorem lval_append_single (B : Nat) : ∀ (ds : List Nat) (x : Nat),
    lval B (ds ++ [x]) = lval B ds + B ^ ds.length * x
  | [], x => by simp [lval]
  | d :: ds, x => by
    simp only [List.cons_append, lval, lval_append_single B ds x, List.length_cons, Nat.pow_succ]
    rw [Nat.mul_add, Nat.mul_comm (B ^ ds.length) B, Nat.mul_assoc]
    cxx_omega

/-- One iteration of the outer loop: the remainder `c` joins the parts, the quotient `q` is the new number. -/
theorem outer_inv (B N v q c : Nat) (ps : List Nat) (hN : N = lval B ps + B ^ ps.length * v) (hv : v = B * q + c) :
    N = lval B (ps ++ [c]) + B ^ (ps ++ [c]).length * q := by
  rw [lval_append_single, List.length_append, List.length_singleton, Nat.pow_succ, hN, hv]
  rw [Nat.mul_add, Nat.mul_left_comm, Nat.mul_assoc]
  grind

/-- While the number is not zero, the parts are fewer than its bits. -/
theorem parts_lt (N v : Nat) (ps : List Nat) (n : Nat) (hN : N = lval CB ps + CB ^ ps.length * v) (hv : 0 < v)
    (hn : N < 2 ^ n) : ps.length < n := by
  have h1 : 2 ^ ps.length ≤ CB ^ ps.length := Nat.pow_le_pow_left two_le_CB _
  have h2 : CB ^ ps.length ≤ CB ^ ps.length * v := Nat.le_mul_of_pos_right _ hv
  have h3 : 2 ^ ps.length < 2 ^ n := by cxx_omega
  exact (Nat.pow_lt_pow_iff_right (by decide)).mp h3

/-- The state of the outer loop of `to_string_10` (`while (!is_zero(data))`), for the number `xs` and the memory `m` the
call starts in: the copy `data` (object in block `D`) holds `ds`, the vector `result_parts` (object in block `P`) holds
the remainders `ps` so far (least significant first), `xs = ps + CB^|ps| * ds`; the storages are fresh and apart; the
blocks of `m` are unchanged; the lambda object (block `Z`) is live. -/
def OuterInv (m : Mem) (D P Z : Nat) (xs : List (BitVec W)) (mc : Mem) : Prop :=
  ∃ ds ps : List (BitVec W),
    vectorAt 64 mc (.loc D []) (ds.map Storable.toVal) ∧ Normalized ds ∧
    vectorAt 64 mc (.loc P []) (ps.map Storable.toVal) ∧ (∀ p ∈ ps, p.toNat < CB) ∧
    (ds = [] → ps ≠ [] ∧ Normalized ps) ∧
    value xs = lval CB (ps.map BitVec.toNat) + CB ^ ps.length * value ds ∧ ps.length ≤ W * xs.length ∧
    (∀ d b, vectorData mc (.loc D []) d → d.block = some b →
      m.next < b ∧ b ≠ P ∧ b ≠ Z ∧ ∀ e, vectorData mc (.loc P []) e → e.block ≠ some b) ∧
    (∀ e b, vectorData mc (.loc P []) e → e.block = some b → m.next < b ∧ b ≠ D ∧ b ≠ Z) ∧
    (∀ b, b < m.next → mc.val b = m.val b) ∧ (mc.val Z).isSome ∧ mc.wf ∧ Z < mc.next

/-- The state of the inner loop of `to_string_10` (`for (digit_it = data.rbegin(); ...)`), in the iteration of the
outer loop that starts in `mc` with `data` (object in block `D`, storage `d`) holding `ds`: the iterator (cell
`mc.next + 1`) is at limb `k` (its base is `d + k`), the limbs from `k` on were replaced by the quotient limbs `qs`, the
carry (cell `mc.next`) is the remainder `c` of the limbs from `k` on. Only `d`'s block and the new cells changed. -/
def InnerInv (mc : Mem) (D : Nat) (d : Ptr) (ds : List (BitVec W)) (mi : Mem) : Prop :=
  ∃ (k : Nat) (qs : List (BitVec W)) (c : BitVec W), k ≤ ds.length ∧ qs.length = ds.length - k ∧
    vectorAt 64 mi (.loc D []) ((ds.take k ++ qs).map Storable.toVal) ∧ vectorData mi (.loc D []) d ∧
    mi.read (.loc mc.next []) = some (Storable.toVal c) ∧ c.toNat < CB ∧ value (ds.drop k) = CB * value qs + c.toNat ∧
    mi.read (.loc (mc.next + 1) [0]) = some (.ptr (d.offset (k : Int))) ∧ (mi.val (mc.next + 1)).isSome ∧
    (∀ b, b < mc.next → d.block ≠ some b → mi.val b = mc.val b) ∧ mi.wf ∧ mc.next + 2 ≤ mi.next

open Classical in
/-- The measure of the outer loop: the value of `data`. -/
noncomputable def mu (D : Nat) (mc : Mem) : Nat :=
  if h : ∃ ds : List (BitVec W), vectorAt 64 mc (.loc D []) (ds.map Storable.toVal) then value h.choose else 0

theorem mu_eq {D : Nat} {mc : Mem} {ds : List (BitVec W)} (h : vectorAt 64 mc (.loc D []) (ds.map Storable.toVal)) :
    mu D mc = value ds := by
  have he : ∃ ds : List (BitVec W), vectorAt 64 mc (.loc D []) (ds.map Storable.toVal) := ⟨ds, h⟩
  unfold mu
  rw [dif_pos he, vectorAt_unique_of he.choose_spec h]

/-! ### The decimal digits of the parts -/

end ToString10Proofs

namespace Dec

open ToString10Proofs (lval)

/-- The low `k` digits of `n` in base `b`, most significant first, with leading zeros. -/
def fixedDigits (b : Nat) : Nat → Nat → List Char
  | 0, _ => []
  | k + 1, n => fixedDigits b k (n / b) ++ [Nat.digitChar (n % b)]

theorem toDigits_mul_pow_add {b : Nat} (hb : 1 < b) : ∀ (k hi lo : Nat), 0 < hi → lo < b ^ k →
    Nat.toDigits b (hi * b ^ k + lo) = Nat.toDigits b hi ++ fixedDigits b k lo
  | 0, hi, lo, _, hlo => by
    have : lo = 0 := by simp at hlo; cxx_omega
    subst this; simp [fixedDigits]
  | k + 1, hi, lo, hhi, hlo => by
    have hb0 : 0 < b := by cxx_omega
    have hpos : 0 < b ^ k := Nat.pow_pos hb0
    have e : hi * b ^ (k + 1) + lo = lo + b * (hi * b ^ k) := by rw [Nat.pow_succ]; grind
    have hge : b ≤ hi * b ^ (k + 1) + lo := by
      have h1 : b ≤ b ^ (k + 1) := by rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_left b hpos
      have h2 : b ^ (k + 1) ≤ hi * b ^ (k + 1) := Nat.le_mul_of_pos_left _ hhi
      cxx_omega
    rw [Nat.toDigits_of_base_le hb hge, e, Nat.add_mul_div_left _ _ hb0, Nat.add_mul_mod_self_left,
      Nat.add_comm, toDigits_mul_pow_add hb k hi (lo / b) hhi
        ((Nat.div_lt_iff_lt_mul hb0).mpr (by rw [← Nat.pow_succ]; exact hlo))]
    simp [fixedDigits]

/-- `std::to_string(p + b^k).substr(1)`: the `k` digits of `p < b^k`, with leading zeros. -/
theorem toDigits_add_pow_drop {b : Nat} (hb : 1 < b) (k p : Nat) (hp : p < b ^ k) :
    (Nat.toDigits b (p + b ^ k)).drop 1 = fixedDigits b k p := by
  rw [Nat.add_comm, ← Nat.one_mul (b ^ k), toDigits_mul_pow_add hb k 1 p (by cxx_omega) hp,
    Nat.toDigits_of_lt_base hb]
  simp

theorem lval_pos {B : Nat} (hB : 0 < B) : ∀ ds : List Nat, ds ≠ [] → ds.getLastD 0 ≠ 0 → 0 < lval B ds
  | [], h, _ => absurd rfl h
  | [x], _, h => by simp [lval] at h ⊢; cxx_omega
  | x :: y :: t, _, h => by
    have := lval_pos hB (y :: t) (by simp) (by simpa using h)
    simp only [lval] at this ⊢
    have : 0 < B * (y + B * lval B t) := Nat.mul_pos hB this
    cxx_omega

theorem toDigits_groups {b : Nat} (hb : 1 < b) (k : Nat) : ∀ ds : List Nat, ds ≠ [] →
    (∀ d ∈ ds, d < b ^ k) → ds.getLastD 0 ≠ 0 →
    Nat.toDigits b (lval (b ^ k) ds) =
      Nat.toDigits b (ds.getLastD 0) ++ (ds.dropLast.reverse.map (fixedDigits b k)).flatten
  | [], h, _, _ => absurd rfl h
  | [x], _, _, _ => by simp [lval]
  | x :: y :: t, _, hlt, h => by
    have hb0 : 0 < b ^ k := Nat.pow_pos (by cxx_omega)
    have hpos := lval_pos hb0 (y :: t) (by simp) (by simpa using h)
    have ih := toDigits_groups hb k (y :: t) (by simp) (fun d hd => hlt d (by simp_all)) (by simpa using h)
    rw [lval, Nat.add_comm, Nat.mul_comm, toDigits_mul_pow_add hb k _ x hpos (hlt x (by simp)), ih]
    simp

/-- The characters of `std::to_string` of a natural number, as bytes. -/
theorem toString_natCast (n : Nat) : (toString (n : Int)).toList = Nat.toDigits 10 n := by
  simp [toString, Int.repr]

theorem toString_neg (n : Nat) (h : 0 < n) : (toString (-(n : Int))).toList = '-' :: Nat.toDigits 10 n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by cxx_omega⟩
  have : -((k + 1 : Nat) : Int) = Int.negSucc k := rfl
  rw [this]
  simp [toString, Int.repr, Nat.repr]

theorem reverse_drop_one {α : Type} (l : List α) : l.reverse.drop 1 = l.dropLast.reverse := by
  rw [List.drop_one, List.tail_reverse]

/-- The digits of the parts, as `to_string_10` writes them: the most significant part, then each other part as
`std::to_string(p + 10^D).substr(1)`. -/
theorem digits_parts (D : Nat) (ps : List Nat) (hne : ps ≠ []) (hlt : ∀ p ∈ ps, p < 10 ^ D)
    (h0 : ps.getLastD 0 ≠ 0) :
    Nat.toDigits 10 (lval (10 ^ D) ps) = Nat.toDigits 10 (ps.getLastD 0) ++
      ((ps.reverse.drop 1).map (fun p => (Nat.toDigits 10 (p + 10 ^ D)).drop 1)).flatten := by
  rw [toDigits_groups (by decide) D ps hne hlt h0, reverse_drop_one]
  congr 2
  apply List.map_congr_left
  intro p hp
  rw [toDigits_add_pow_drop (by decide) D p (hlt p (List.mem_reverse.mp hp |> List.dropLast_subset _))]

end Dec

namespace ToString10Proofs
open Cxx CxxStd
open BigIntBasics Limbs ModDigitProofs OperatorPlusProofs Strings

/-- The characters `std::to_string(p + CB).substr(1)` appends for a part `p`. -/
def piece (p : BitVec W) : List (BitVec 8) := (string.decimal ((p.toNat + CB : Nat) : Int)).drop 1

theorem decimal_nat (n : Nat) :
    string.decimal (n : Int) = (Nat.toDigits 10 n).map (fun ch => BitVec.ofNat 8 ch.toNat) := by
  rw [string.decimal, Dec.toString_natCast]

/-- The characters `to_string_10` builds: the sign, the most significant part, then the other parts. -/
theorem digits_eq (xs : List (BitVec W)) (s : BitVec 8) (hw : WellFormed xs s) (hne : xs ≠ [])
    (ps : List (BitVec W)) (hl : ps.length - 1 < ps.length) (hpn : Normalized ps) (hps : ∀ p ∈ ps, p.toNat < CB)
    (hval : value xs = lval CB (ps.map BitVec.toNat)) :
    (if s = 1 then [45#8] else []) ++ string.decimal ((ps[ps.length - 1]'hl).toNat : Int) ++
      ((ps.reverse.drop 1).map piece).flatten = string.decimal (toInt xs s) := by
  have hpne : ps ≠ [] := fun h => by simp [h] at hl
  have hlast : (ps.map BitVec.toNat).getLastD 0 = (ps[ps.length - 1]'hl).toNat := by
    rw [List.getLastD_eq_getLast?, List.getLast?_map, List.getLast?_eq_getElem?, List.getElem?_eq_getElem hl]
    rfl
  have h0 : (ps.map BitVec.toNat).getLastD 0 ≠ 0 := by
    rw [hlast]; intro h
    apply hpn
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem hl]
    congr 1; exact BitVec.eq_of_toNat_eq (by simpa using h)
  have hd : Nat.toDigits 10 (lval CB (ps.map BitVec.toNat)) = Nat.toDigits 10 ((ps.map BitVec.toNat).getLastD 0) ++
      (((ps.map BitVec.toNat).reverse.drop 1).map (fun p => (Nat.toDigits 10 (p + CB)).drop 1)).flatten :=
    Dec.digits_parts CppConst.yabil.bigint.impl.anonymous.conversion_decimal_places_count.toNat (ps.map BitVec.toNat) (by simpa using hpne)
    (fun p hp => by obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp; exact hps q hq) h0
  rw [hlast, ← hval] at hd
  have hrest : ((ps.reverse.drop 1).map piece).flatten = (((ps.map BitVec.toNat).reverse.drop 1).map
      (fun p => (Nat.toDigits 10 (p + CB)).drop 1)).flatten.map (fun ch => BitVec.ofNat 8 ch.toNat) := by
    have hp : piece = fun p => ((Nat.toDigits 10 (p.toNat + CB)).drop 1).map (fun ch => BitVec.ofNat 8 ch.toNat) := by
      funext p; rw [piece, decimal_nat, List.map_drop]
    rw [hp]
    simp [List.map_flatten, List.map_reverse, List.map_drop, Function.comp_def]
  have hpos : 0 < value xs := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) (pow_le_val xs hw.1 hne)
  rw [hrest]
  unfold toInt
  by_cases hs : s = 1
  · simp only [hs, ite_true]
    rw [show string.decimal (-(value xs : Int)) = 45#8 :: (Nat.toDigits 10 (value xs)).map
      (fun ch => BitVec.ofNat 8 ch.toNat) from by simp only [string.decimal]; rw [Dec.toString_neg _ hpos]; rfl]
    rw [hd, decimal_nat]
    simp
  · simp only [hs, ite_false]
    rw [decimal_nat (value xs), hd, decimal_nat]
    simp

/-- The loop over the other parts, `j` of them done: the result holds `cs0` and their pieces, and the iterator in
block `R1` has the base `e.offset (|ps| - 1 - j)`. -/
def StrInv (mc : Mem) (rb : Nat) (rp : List Nat) (cs0 : List (BitVec 8)) (ps : List (BitVec W)) (R1 : Nat) (e : Ptr)
    (M : Mem) : Prop :=
  ∃ j, j + 1 ≤ ps.length ∧ Building mc rb rp (cs0 ++ (((ps.reverse.drop 1).take j).map piece).flatten) M ∧
    M.read (.loc R1 [0]) = some (.ptr (e.offset ((ps.length - 1 - j : Nat) : Int))) ∧
    (∀ d b, stringData M (.loc rb rp) d → d.block = some b → b ≠ R1) ∧ mc.next ≤ R1 ∧ R1 < M.next ∧
    (cs0 ++ (((ps.reverse.drop 1).take j).map piece).flatten).length ≤ 66 * (j + 2)

theorem decimal_part_len (p : BitVec W) (hp : p.toNat < CB) :
    (string.decimal ((p.toNat + CB : Nat) : Int)).length ≤ 65 := by
  have hC : CB < 2 ^ 63 := by decide
  exact decimal_length_le (v := 64) ((p.toNat + CB : Nat) : Int) (by rw [Int.natAbs_natCast]; cxx_omega)

theorem piece_len (p : BitVec W) (hp : p.toNat < CB) : (piece p).length ≤ 65 := by
  have := decimal_part_len p hp
  simp only [piece, List.length_drop]; cxx_omega

/-- `x + conversion_base` in the `uint64_t` of `std::to_string`, for a part `x < CB`. -/
theorem add_CB (c : BitVec 64) (hc : c.toNat = CB) (z : BitVec 64) (n : Nat) (hz : z.toNat = n) (hn : n < CB) :
    (z + c).toNat = n + CB := by
  have : CB < 2 ^ 63 := by decide
  rw [BitVec.toNat_add, hc, hz]; exact Nat.mod_eq_of_lt (by cxx_omega)

theorem take_pieces (ps : List (BitVec W)) (j : Nat) (h : j + 2 ≤ ps.length) :
    (((ps.reverse.drop 1).take (j + 1)).map piece).flatten =
      (((ps.reverse.drop 1).take j).map piece).flatten ++ piece (ps[ps.length - 1 - j - 1]'(by cxx_omega)) := by
  have hg : (ps.reverse.drop 1)[j]? = some (ps[ps.length - 1 - j - 1]'(by cxx_omega)) := by
    rw [List.getElem?_drop, List.getElem?_reverse (by cxx_omega), List.getElem?_eq_getElem (by cxx_omega)]
    congr 2; cxx_omega
  rw [List.take_add_one, hg, List.map_append, List.flatten_append]
  simp

/-- **`to_string_10(number)`** of a nonzero well-formed number (`to_string` handles zero before): the decimal digits of
`number`, with a `-` for a negative one, in the string made at `ret` (`Building`: its storage is new, the other blocks
of `m` are unchanged). -/
theorem to_string_10_correct (nb : Nat) (np : List Nat) (xs : List (BitVec W)) (s : BitVec 8) (rb : Nat)
    (rp : List Nat) (old : Val) (m : Mem) (hwf : m.wf) (hx : bigIntAt m nb np xs s) (hw : WellFormed xs s)
    (hne : xs ≠ []) (hlx : xs.length < 2 ^ 50) (hold : m.read (.loc rb rp) = some old) (hrb : rb ≠ nb) :
    wpOk (Cpp.yabil.bigint.impl.anonymous.to_string_10 (.loc nb np) (.loc rb rp)) (fun _ m' =>
      Building m rb rp (string.decimal (toInt xs s)) m') m := by
  have hWx : W * xs.length ≤ 64 * xs.length := Nat.mul_le_mul_right _ (by decide)
  have hnb : nb < m.next := by obtain ⟨_, _, he, h⟩ := vectorAt_blk_lt hx.1 hwf; simp at he; cxx_omega
  unfold Cpp.yabil.bigint.impl.anonymous.to_string_10
  cxx_vcgen [Cpp.yabil.bigint.BigInt.raw_data]
  simp only [Ptr.field_loc]
  refine wp_vector_ctor_copy 64 _ m.next [] _ _ _ (Mem.wf_allocate hwf _) (vectorAt_allocate hx.1 hwf _) _
    (by simp [Mem.read_loc, Mem.val_allocate]; exact rfl) _ _ (fun m1 hv1 hkm1 hfresh1 hx1 _ => ?_)
  have hwf1 := hkm1.wf
  have hn1 := hkm1.next_le
  have hfr1 := hkm1.val
  simp only [vector.ctor, wp_storeVal]
  refine exists_write_fresh (fun m2 hw2 => ?_)
  have hDP : m.next < m1.next := by simp at hn1; cxx_omega
  have hm2n : m2.next = m1.next + 1 := by rw [Mem.write_next _ _ _ _ hw2]; simp
  have hr2 := Mem.read_write_same _ _ _ _ _ hw2
  have hwf2 := Mem.wf_write (Mem.wf_allocate hwf1 _) hw2
  have h2 : ∀ b, b < m1.next → m2.val b = m1.val b := fun b hb => by
    rw [Mem.val_write_other _ _ _ _ _ _ hw2 (by cxx_omega)]; simp [Mem.val_allocate]; cxx_omega
  have h1 : ∀ b, b < m.next → m1.val b = m.val b := fun b hb => by
    rw [hfr1 b (by simp; cxx_omega) (by cxx_omega)]; simp [Mem.val_allocate]; cxx_omega
  obtain ⟨d0, hd0⟩ := vectorAt_data hv1
  have hd0b : ∀ b, d0.block = some b → m.next < b ∧ b < m1.next := fun b hb =>
    ⟨by have := hfresh1 d0 hd0 b hb; simp at this; cxx_omega, vectorData_blk_lt hv1 hd0 hwf1 b hb⟩
  obtain ⟨hvd2, hdd2⟩ := vec_keep hv1 hd0 (h2 _ hDP) (fun b hb => h2 _ (hd0b b hb).2)
  have hvp2 : vectorAt 64 m2 (.loc m1.next []) (([] : List (BitVec W)).map Storable.toVal) :=
    vectorAt_empty_of_read hr2
  apply wp_forever _ _ (fun _ mc => OuterInv m m.next m1.next m2.next xs mc) (fun _ mc => mu m.next mc)
  · have hm3 : ∀ b, b < m2.next → (m2.allocate
        CppClass.yabil.bigint.impl.anonymous.to_string_10.lambda_1.indeterminate).val b = m2.val b := fun b hb => by
      simp [Mem.val_allocate]; cxx_omega
    have hpn : ∀ e, vectorData (m2.allocate
        CppClass.yabil.bigint.impl.anonymous.to_string_10.lambda_1.indeterminate) (.loc m1.next []) e → e = .null :=
      fun e he => by
        have := vectorData_frame (m' := m2) he (fun b hb => by
          simp [Ptr.block] at hb; subst hb; exact (hm3 _ (by cxx_omega)).symm)
        unfold vectorData at this; simp [Ptr.field_loc] at this
        have h0 := Mem.read_field m2 (.loc m1.next []) _ 0 hr2
        simp [Ptr.field_loc] at h0; rw [h0] at this; simpa using this.symm
    refine ⟨xs, [], vectorAt_frame hvd2 hwf2 hm3, hw.1, vectorAt_frame hvp2 hwf2 hm3, by simp, fun h => absurd h hne,
      by simp [lval], by simp, ?_, ?_, ?_, by simp [Mem.val_allocate], Mem.wf_allocate hwf2 _, by simp⟩
    · intro d b hd hb
      have hdd3 := vectorData_frame (m' := m2.allocate
        CppClass.yabil.bigint.impl.anonymous.to_string_10.lambda_1.indeterminate) hdd2
        (fun b hb => by simp [Ptr.block] at hb; subst hb; exact hm3 _ (by cxx_omega))
      rw [vectorData_unique hd hdd3] at hb
      have := hd0b b hb
      exact ⟨this.1, by cxx_omega, by cxx_omega, fun e he => by rw [hpn e he]; simp [Ptr.block]⟩
    · intro e b he hb; rw [hpn e he] at hb; simp [Ptr.block] at hb
    · intro b hb; rw [hm3 _ (by cxx_omega), h2 _ (by cxx_omega), h1 b hb]
  rintro _ mc ⟨ds, ps, hvd, hnd, hvp, hps, hfin, hval, hlenp, hsepd, hsepp, hfrm, hz, hwfc, hzn⟩
  have hDc : m.next < mc.next := by cxx_omega
  simp only [wp_bind]
  refine is_zero_lambda_correct _ _ ds mc hvd hnd _ _ ?_
  by_cases hd0 : ds = []
  · simp only [hd0, decide_true, Bool.not_true, ite_true, wp_pure]
    subst hd0
    obtain ⟨hpne, hpn⟩ := hfin rfl
    cxx_vcgen [Cpp.yabil.bigint.BigInt.get_sign]
    have hsgc : mc.read (.loc nb (np ++ [1])) = some (.bv 8 s) := by
      rw [Mem.read_of_val_eq (hfrm nb hnb)]; exact hx.2
    refine wp_string_ctor hwfc (Mem.read_of_val_eq (hfrm rb (Mem.blk_lt_of_read hwf hold)) ▸ hold) _ _
      (fun m5 hs5 hkm5 hfresh5 hpath5 => ?_)
    have hwf5 := hkm5.wf
    have hn5 := hkm5.next_le
    have hfr5 := hkm5.val
    have hsg : m5.read ((Ptr.loc nb np).field 1) = some (.bv 8 s) := by
      rw [Ptr.field_loc, Mem.read_of_val_eq (hfr5 nb (by cxx_omega) (by simp [Ptr.block]; cxx_omega))]; exact hsgc
    refine ⟨_, hsg, _, rfl, ?_⟩
    refine sign_prefix mc m5 rb rp s
      ⟨hs5, hfresh5, fun b hb hbr => hfr5 b hb (by simp [Ptr.block]; cxx_omega), hwf5, hn5⟩ _ _ (fun M6 hM6 => ?_)
    -- `result += std::to_string(result_parts.back());`
    have hrbm : rb < m.next := Mem.blk_lt_of_read hwf hold
    obtain ⟨e, he⟩ := vectorAt_data hvp
    have heb : ∀ b, e.block = some b → m.next < b ∧ b < mc.next := fun b hb =>
      ⟨(hsepp e b he hb).1, vectorData_blk_lt hvp he hwfc b hb⟩
    obtain ⟨hvp6, hep6⟩ := vec_keep hvp he (hM6.2.2.1 _ (by cxx_omega) (by cxx_omega))
      (fun b hb => hM6.2.2.1 _ (heb b hb).2 (by have := (heb b hb).1; cxx_omega))
    have hwf6 := hM6.2.2.2.1
    have hpl : 0 < ps.length := List.length_pos_iff.mpr hpne
    refine wp_vector_back (vectorAt_allocate hvp6 hwf6 _) (by simpa using hpl) _ _ (fun e' he' => ?_)
    rw [← vectorData_unique (vectorData_allocate hvp6 hwf6 hep6 _) he']
    have hA6 := vectorAt_arrayAt (vectorAt_allocate hvp6 hwf6 CppClass.std.string_i8.indeterminate)
      (vectorData_allocate hvp6 hwf6 hep6 _) (by simpa using hpl)
    simp only [List.length_map]
    refine ⟨_, read_offset_arrayAt hA6 (ps.length - 1) (by cxx_omega), _, Storable.ofVal_toVal _, ?_⟩
    refine wp_string_to_string_unsigned (Mem.wf_allocate hwf6 _) (by simp [Mem.read_loc, Mem.val_allocate]; exact rfl)
      _ (by decide) _ _ (fun m7 hs7 hkm7 hfresh7 hpath7 => ?_)
    have hwf7 := hkm7.wf
    have hn7 := hkm7.next_le
    have hfr7 := hkm7.val
    simp only [Mem.allocate_next] at hn7 hfr7 hfresh7
    have hB7 : Building mc rb rp (if s = 1 then [45#8] else []) m7 :=
      building_frame hM6 hwf7 (by cxx_omega) (fun b hb => by
        rw [hfr7 b (by cxx_omega) (by simp [Ptr.block]; cxx_omega)]; simp [Mem.val_allocate]; cxx_omega)
    have hM6n := hM6.2.2.2.2
    have hret6 : ∀ d b, stringData m7 (.loc rb rp) d → d.block = some b → b < M6.next := fun d b hd hb => by
      have hrb7 : m7.val rb = M6.val rb := by
        rw [hfr7 rb (by cxx_omega) (by simp [Ptr.block]; cxx_omega)]; simp [Mem.val_allocate]; cxx_omega
      have hd6 : stringData M6 (.loc rb rp) d := by
        unfold stringData at *; rw [Ptr.field_loc] at *
        rw [← Mem.read_of_val_eq hrb7]; exact hd
      obtain ⟨b', hb', hv'⟩ := stringAt_data hM6.1
      rw [stringData_unique hd6 hb'] at hb; simp [Ptr.block] at hb; subst hb
      exact Mem.blk_lt_of_val hwf6 hv'
    have hdl : (string.decimal ((ps[ps.length - 1]'(by cxx_omega)).toNat : Int)).length ≤ W + 1 :=
      decimal_length_le _ (by simpa using (ps[ps.length - 1]'(by cxx_omega)).isLt)
    refine append_temp hB7 (by cxx_omega) (by cxx_omega) (by cxx_omega) hs7
      (fun d e b c hd hb he hc => ⟨hret6 d b hd hb, by have := hfresh7 e c he hc; cxx_omega⟩)
      (by have : W + 1 + 1 < 2 ^ 64 := by decide
          split <;> simp <;> cxx_omega) _ _ (fun M8 hB8 hn8 hT8 hst8 _ => ⟨hT8, ?_⟩)
    have hwf8 := hB8.2.2.2.1
    have hB9 := building_keep (M' := M8.deallocate M6.next) hB8 (Mem.wf_deallocate hwf8 (by cxx_omega)) (by simp)
      (fun b hb _ => by simp [Mem.val_deallocate]; cxx_omega) (by simp [Mem.val_deallocate]; cxx_omega)
      (fun d b hd hb => by have := hst8 d b hd hb; simp [Mem.val_deallocate]; cxx_omega)
    generalize M8.deallocate M6.next = M9 at hB9 ⊢
    -- `result_digit_it = result_parts.rbegin() + 1`.
    obtain ⟨hvp9, hep9⟩ := vec_keep hvp he (hB9.2.2.1 _ (by cxx_omega) (by cxx_omega))
      (fun b hb => hB9.2.2.1 _ (heb b hb).2 (by have := (heb b hb).1; cxx_omega))
    have hwf9 := hB9.2.2.2.1
    refine wp_vector_end (vectorAt_allocate (vectorAt_allocate hvp9 hwf9 _) (Mem.wf_allocate hwf9 _) _) _ _
      (fun e' he' => ?_)
    rw [← vectorData_unique (vectorData_allocate (vectorAt_allocate hvp9 hwf9 _) (Mem.wf_allocate hwf9 _)
      (vectorData_allocate hvp9 hwf9 hep9 _) _) he', wp_rev_ctor]
    refine exists_write_fresh (fun m10 hw10 => ?_)
    simp only [reverse_iterator.plus, reverse_iterator.base, wp_bind, wp_load, Ptr.field_loc,
      List.nil_append, Mem.allocate_next, List.length_map] at hw10 ⊢
    have hr10 := Mem.read_write_same _ _ _ _ _ hw10
    have h10 : ∀ b, b < M9.next → m10.val b = M9.val b := fun b hb => by
      rw [Mem.val_write_other _ _ _ _ _ _ hw10 (by cxx_omega)]
      simp [Mem.val_allocate, show b ≠ M9.next by cxx_omega, show b ≠ M9.next + 1 by cxx_omega]
    have hA10 : arrayAt m10 e ps := vectorAt_arrayAt (vectorAt_frame hvp9 hwf9 h10)
      (vectorData_frame hep9 (fun b hb => by simp [Ptr.block] at hb; subst hb; exact h10 _ (by
        have := hB9.2.2.2.2; cxx_omega))) (by simpa using hpl)
    refine ⟨_, read_field0 hr10, _, rfl, ?_⟩
    rw [show -(1#64).toInt = -1 from by decide]
    rw [wp_ptrAdd_offset_arrayAt hA10 ps.length (-1) (by cxx_omega) (by cxx_omega), wp_rev_ctor]
    have hR1v : (m10.val M9.next).isSome = true := by
      rw [Mem.val_write_other _ _ _ _ _ _ hw10 (by cxx_omega)]; simp [Mem.val_allocate]
    obtain ⟨V1, hV1⟩ := Option.isSome_iff_exists.mp hR1v
    obtain ⟨m11, hw11⟩ := Mem.write_exists m10 M9.next [] (.struct [.ptr (e.offset (↑ps.length + -1))]) V1
      (by rw [Mem.read_loc, hV1]; rfl)
    have h11 : ∀ b, b ≠ M9.next → m11.val b = m10.val b := fun b hb =>
      Mem.val_write_other _ _ _ _ _ _ hw11 (Ne.symm hb)
    refine ⟨m11, hw11, by rw [h11 _ (by cxx_omega)]; exact Mem.val_isSome_of_read hr10, ?_⟩
    have hwf11 : m11.wf := Mem.wf_write (Mem.wf_write (Mem.wf_allocate (Mem.wf_allocate hwf9 _) _) hw10) hw11
    have hn11 : m11.next = M9.next + 2 := by rw [Mem.write_next _ _ _ _ hw11, Mem.write_next _ _ _ _ hw10]; simp
    have h12 : ∀ b, b < M9.next → (m11.deallocate (M9.next + 1)).val b = M9.val b := fun b hb => by
      rw [Mem.val_deallocate_ne (by cxx_omega), h11 _ (by cxx_omega), h10 _ hb]
    have hmc9 := hB9.2.2.2.2
    have hB12 := building_frame hB9 (Mem.wf_deallocate hwf11 (by cxx_omega)) (by simp; cxx_omega) h12
    have hR12 : (m11.deallocate (M9.next + 1)).read (.loc M9.next [0]) =
        some (.ptr (e.offset ((ps.length - 1 - 0 : Nat) : Int))) := by
      have := read_field0 (Mem.read_write_same _ _ _ _ _ hw11)
      simp only [List.nil_append] at this
      rw [Mem.read_deallocate_other (by cxx_omega), this]
      congr 3; cxx_omega
    have hret12 : ∀ d b, stringData (m11.deallocate (M9.next + 1)) (.loc rb rp) d → d.block = some b →
        b ≠ M9.next := fun d b hd hb => by
      have hd9 := (stringData_of_val (h12 rb (by cxx_omega))).mp hd
      obtain ⟨b', hb', hv'⟩ := stringAt_data hB9.1
      rw [stringData_unique hd9 hb'] at hb; simp [Ptr.block] at hb; subst hb
      have := Mem.blk_lt_of_val hwf9 hv'; cxx_omega
    have hW64 : W ≤ 64 := by decide
    apply wp_forever _ _ (fun _ M => StrInv mc rb rp ((if s = 1 then [45#8] else []) ++
        string.decimal ((ps[ps.length - 1]'(by cxx_omega)).toNat : Int)) ps M9.next e M)
      (fun _ M => match M.read (.loc M9.next [0]) with
        | some (.ptr p) => p.lastIndex
        | _ => 0)
    · refine ⟨0, by cxx_omega, ?_, hR12, hret12, by cxx_omega, by simp; cxx_omega, ?_⟩
      · rw [List.take_zero, List.map_nil, List.flatten_nil, List.append_nil]; exact hB12
      · simp only [List.take_zero, List.map_nil, List.flatten_nil, List.append_nil, List.length_append]
        split <;> simp <;> cxx_omega
    rintro _ M ⟨j, hj, hB, hR, hretR, hR1c, hR1n, hlen⟩
    have hwfM := hB.2.2.2.1
    obtain ⟨hvM, heM⟩ := vec_keep hvp he (hB.2.2.1 _ (by cxx_omega) (by cxx_omega))
      (fun b hb => hB.2.2.1 _ (heb b hb).2 (by have := (heb b hb).1; cxx_omega))
    first
      | refine iter_test hwfM hvM heM (show ps.length - 1 - j ≤ ps.length by cxx_omega) hR _ _ _
          (fun M1 hn1 hk1M => ?_)
      | refine iter_test_eq hwfM hvM heM (show ps.length - 1 - j ≤ ps.length by cxx_omega) hR _ _ _
          (fun M1 hn1 hk1M => ?_)
    have hwf1 := hk1M.wf
    have hfr1 := hk1M.val
    by_cases hk0 : ps.length - 1 - j = 0
    · rw [hk0]
      simp only [ne_eq, not_true_eq_false, decide_false, decide_true, Bool.not_true, ite_true, wp_pure]
      have hj' : j = ps.length - 1 := by cxx_omega
      have hmcM := hB.2.2.2.2
      refine ⟨by rw [hfr1 _ (by cxx_omega)]; exact Mem.val_isSome_of_read hR, ?_, ?_⟩
      · rw [Mem.val_deallocate_ne (by cxx_omega), hfr1 _ (by cxx_omega), hB.2.2.1 _ hzn (by cxx_omega)]; exact hz
      have hF0 : ∀ b, b < M.next → b ≠ M9.next → b ≠ m2.next →
          ((M1.deallocate M9.next).deallocate m2.next).val b = M.val b := fun b h3 h1 h2 => by
        rw [Mem.val_deallocate_ne h2, Mem.val_deallocate_ne h1, hfr1 b h3]
      have hF0mc : ∀ b, b < mc.next → b ≠ rb → b ≠ m2.next →
          ((M1.deallocate M9.next).deallocate m2.next).val b = mc.val b := fun b hb h1 h2 => by
        rw [hF0 b (by cxx_omega) (by cxx_omega) h2, hB.2.2.1 b hb h1]
      obtain ⟨hvF0, heF0⟩ := vec_keep hvp he (hF0mc _ (by cxx_omega) (by cxx_omega) (by cxx_omega))
        (fun b hb => hF0mc _ (heb b hb).2 (by have := (heb b hb).1; cxx_omega) (hsepp e b he hb).2.2)
      have hwfF0 : ((M1.deallocate M9.next).deallocate m2.next).wf :=
        Mem.wf_deallocate (Mem.wf_deallocate hwf1 (by cxx_omega)) (by simp; cxx_omega)
      -- `~result_parts()`.
      refine wp_vector_dtor hwfF0 hvF0 _ _ (fun F1 hkF1 hnF1 _ => ?_)
      have hfrF1 := hkF1.val_of_next_eq hwfF0 hnF1
      have hwfF1 := hkF1.wf
      have hF1 : ∀ b, (∀ x, e.block = some x → x ≠ b) →
          F1.val b = ((M1.deallocate M9.next).deallocate m2.next).val b := fun b hb =>
        hfrF1 b (fun d hd h => by rw [vectorData_unique hd heF0] at h; exact hb b h rfl)
      have heP : ∀ x, e.block = some x → x ≠ m1.next := fun x hx h =>
        vectorData_block_ne_self hvp he (by rw [hx, h])
      refine ⟨by
        rw [hF1 _ heP, hF0mc _ (by cxx_omega) (by cxx_omega) (by cxx_omega)]
        obtain ⟨_, _, hr, _⟩ := hvp; exact Mem.val_isSome_of_read hr, ?_⟩
      have hF2 : ∀ b, b < mc.next → b ≠ rb → b ≠ m1.next → b ≠ m2.next →
          (∀ x, e.block = some x → x ≠ b) → (F1.deallocate m1.next).val b = mc.val b :=
        fun b hb h1 h2 h3 h4 => by
        rw [Mem.val_deallocate_ne h2, hF1 b h4, hF0mc b hb h1 h3]
      obtain ⟨d0', hd0'⟩ := vectorAt_data hvd
      have hd0B : ∀ b, d0'.block = some b → m.next < b ∧ b < mc.next ∧ b ≠ m1.next ∧ b ≠ m2.next ∧
          ∀ x, e.block = some x → x ≠ b := fun b hb =>
        ⟨(hsepd d0' b hd0' hb).1, vectorData_blk_lt hvd hd0' hwfc b hb, (hsepd d0' b hd0' hb).2.1,
          (hsepd d0' b hd0' hb).2.2.1, fun x hx h => (hsepd d0' b hd0' hb).2.2.2 e he (by rw [hx, h])⟩
      obtain ⟨hvF2, hdF2⟩ := vec_keep hvd hd0'
        (hF2 _ (by cxx_omega) (by cxx_omega) (by cxx_omega) (by cxx_omega) (fun x hx h => by have := (heb x hx).1; cxx_omega))
        (fun b hb => have h := hd0B b hb; hF2 b h.2.1 (by cxx_omega) h.2.2.1 h.2.2.2.1 h.2.2.2.2)
      have hwfF2 : (F1.deallocate m1.next).wf := Mem.wf_deallocate hwfF1 (by rw [hnF1]; simp; cxx_omega)
      -- `~data()`.
      refine wp_vector_dtor hwfF2 hvF2 _ _ (fun F3 hkF3 hnF3 _ => ?_)
      have hfrF3 := hkF3.val_of_next_eq hwfF2 hnF3
      have hwfF3 := hkF3.wf
      have hF3 : ∀ b, (∀ x, d0'.block = some x → x ≠ b) → F3.val b = (F1.deallocate m1.next).val b :=
        fun b hb =>
        hfrF3 b (fun d hd h => by rw [vectorData_unique hd hdF2] at h; exact hb b h rfl)
      refine ⟨by
        rw [hF3 _ (fun x hx => by have := (hd0B x hx).1; cxx_omega),
          hF2 _ (by cxx_omega) (by cxx_omega) (by cxx_omega) (by cxx_omega) (fun x hx h => by have := (heb x hx).1; cxx_omega)]
        obtain ⟨_, _, hr, _⟩ := hvd; exact Mem.val_isSome_of_read hr, ?_⟩
      have hG : ∀ b, (b = rb ∨ (mc.next ≤ b ∧ b < M.next ∧ b ≠ M9.next)) →
          (F3.deallocate m.next).val b = M.val b := by
        intro b hb
        rw [Mem.val_deallocate_ne (by rcases hb with h | h <;> cxx_omega),
          hF3 b (fun x hx => by have := hd0B x hx; rcases hb with h | h <;> cxx_omega),
          Mem.val_deallocate_ne (by rcases hb with h | h <;> cxx_omega),
          hF1 b (fun x hx => by have := heb x hx; rcases hb with h | h <;> cxx_omega),
          hF0 b (by rcases hb with h | h <;> cxx_omega) (by rcases hb with h | h <;> cxx_omega)
            (by rcases hb with h | h <;> cxx_omega)]
      have hst := hB.1
      rw [hj', List.take_of_length_le (by simp),
        digits_eq xs s hw hne ps (by cxx_omega) hpn hps (by rw [hval]; simp [value])] at hst
      have hstF : stringAt 64 (F3.deallocate m.next) (.loc rb rp) (string.decimal (toInt xs s)) := by
        refine stringAt_congr hst (Mem.read_of_val_eq (hG rb (Or.inl rfl))) (fun d b hd hb => hG b (Or.inr ?_))
        obtain ⟨b', hb', hv'⟩ := stringAt_data hB.1
        have := hB.2.1 d b hd hb
        have := hretR d b hd hb
        rw [stringData_unique hd hb'] at hb; simp [Ptr.block] at hb; subst hb
        exact ⟨by cxx_omega, Mem.blk_lt_of_val hB.2.2.2.1 hv', by cxx_omega⟩
      -- The frame: only `ret` changed below `m.next`; the result's characters are in new blocks.
      refine ⟨hstF, fun d b hd hb => ?_, fun b hb hbr => ?_, Mem.wf_deallocate hwfF3 ?_, ?_⟩
      · have := hB.2.1 d b ((stringData_of_val (hG rb (Or.inl rfl))).mp hd) hb
        cxx_omega
      · rw [Mem.val_deallocate_ne (by cxx_omega), hF3 b (fun x hx => by have := (hd0B x hx).1; cxx_omega),
          hF2 b (by cxx_omega) hbr (by cxx_omega) (by cxx_omega) (fun x hx h => by have := (heb x hx).1; cxx_omega), hfrm b hb]
      · simp only [hnF3, hnF1, Mem.deallocate_next, hn1]; cxx_omega
      · simp only [hnF3, hnF1, Mem.deallocate_next, hn1]; cxx_omega
    · simp only [hk0, ne_eq, not_false_eq_true, decide_true, decide_false, Bool.not_false, Bool.true_eq_false,
        ↓reduceIte]
      have hMM1 : ∀ b, b < M.next → M1.val b = M.val b := fun b hb => hfr1 b (by cxx_omega)
      rw [wp_bind, wp_alloc, wp_bind, wp_alloc, wp_bind, reverse_iterator.deref, wp_bind, reverse_iterator.base,
        wp_load]
      have hMa : ∀ b, b < M.next → ((M1.allocate CppClass.std.string_i8.indeterminate).allocate
          CppClass.std.string_i8.indeterminate).val b = M.val b := fun b hb => by
        simp [Mem.val_allocate, show b ≠ M1.next by cxx_omega, show b ≠ M1.next + 1 by cxx_omega]; exact hMM1 b hb
      have hRa := hR
      rw [← Mem.read_of_val_eq (hMa _ hR1n)] at hRa
      have hBa := building_frame hB (Mem.wf_allocate (Mem.wf_allocate hwf1 _) _) (by simp; cxx_omega) hMa
      obtain ⟨hva, hea⟩ := vec_keep hvM heM (hMa _ (by cxx_omega))
        (fun b hb => hMa _ (by have := (heb b hb).2; cxx_omega))
      have hAa := vectorAt_arrayAt hva hea (by simpa using hpl)
      have hj1 : ((ps.length - 1 - j : Nat) : Int) + -1 = ((ps.length - 1 - j - 1 : Nat) : Int) := by cxx_omega
      refine ⟨_, by rw [Ptr.field_loc]; exact hRa, _, rfl, ?_⟩
      rw [wp_ptrAdd_offset_arrayAt hAa (ps.length - 1 - j) (-1) (by cxx_omega) (by cxx_omega), hj1, wp_bind,
        wp_load]
      refine ⟨_, read_offset_arrayAt hAa (ps.length - 1 - j - 1) (by cxx_omega), _, Storable.ofVal_toVal _, ?_⟩
      have hxlt := hps _ (List.getElem_mem (l := ps) (show ps.length - 1 - j - 1 < ps.length by cxx_omega))
      have hpl' := piece_len _ hxlt
      have hretM : ∀ d b, stringData M (.loc rb rp) d → d.block = some b → b < M.next := fun d b hd hb => by
        obtain ⟨b', hb', hv'⟩ := stringAt_data hB.1
        rw [stringData_unique hd hb'] at hb; simp [Ptr.block] at hb; subst hb
        exact Mem.blk_lt_of_val hwfM hv'
      have hrbM : (((M1.allocate CppClass.std.string_i8.indeterminate).allocate
          CppClass.std.string_i8.indeterminate)).val rb = M.val rb := hMa _ (by cxx_omega)
      have hC63 : CB < 2 ^ 63 := by decide
      refine piece_step (n := (ps[ps.length - 1 - j - 1]'(by cxx_omega)).toNat + CB) _
        (add_CB _ (by decide) _ _ (by simp [BitVec.toNat_setWidth] <;> cxx_omega) hxlt) hBa (by cxx_omega) (by cxx_omega)
        (by simp) (by simp)
        (by simp [Mem.read_loc, Mem.val_allocate]; exact rfl) (by simp [Mem.read_loc, Mem.val_allocate]; exact rfl)
        (fun d b hd hb => by have := hretM d b ((stringData_of_val hrbM).mp hd) hb; cxx_omega) ?_ _ _ _
        (fun M3 hB3 hn3 hfresh3 hfr3 => ?_)
      · have := decimal_part_len _ hxlt
        have : ps.length < 2 ^ 57 := by cxx_omega
        cxx_omega
      -- `++result_digit_it`.
      simp only [Mem.allocate_next] at hn3 hfr3 hfresh3
      have hR3v : M3.val M9.next = M.val M9.next := by
        rw [hfr3 _ (by cxx_omega) (by cxx_omega) (by cxx_omega) (by cxx_omega)
          (fun d hd h => hretR d _ ((stringData_of_val hrbM).mp hd) h rfl), hMa _ hR1n]
      have hR3 : M3.read (.loc M9.next [0]) = some (.ptr (e.offset ((ps.length - 1 - j : Nat) : Int))) := by
        rw [Mem.read_of_val_eq hR3v]; exact hR
      have hwf3 := hB3.2.2.2.1
      obtain ⟨hv3, he3⟩ := vec_keep hvp he (hB3.2.2.1 _ (by cxx_omega) (by cxx_omega))
        (fun b hb => hB3.2.2.1 _ (heb b hb).2 (by have := (heb b hb).1; cxx_omega))
      have hA3 := vectorAt_arrayAt hv3 he3 (by simpa using hpl)
      simp only [reverse_iterator.increment, reverse_iterator.inc, reverse_iterator.base, wp_bind, wp_load, wp_store,
        wp_pure, Ptr.field_loc, List.nil_append]
      refine ⟨_, hR3, _, rfl, ?_⟩
      rw [wp_ptrAdd_offset_arrayAt hA3 (ps.length - 1 - j) (-1) (by cxx_omega) (by cxx_omega), hj1]
      refine (Mem.write_exists M3 M9.next [0] _ _ hR3).elim (fun M4 hw4 => ⟨M4, hw4, ?_⟩)
      have h4 : ∀ b, b ≠ M9.next → M4.val b = M3.val b := fun b hb =>
        Mem.val_write_other _ _ _ _ _ _ hw4 (Ne.symm hb)
      have hr4 := Mem.read_write_same _ _ _ _ _ hw4
      have hrb43 : M4.val rb = M3.val rb := h4 rb (by cxx_omega)
      have hn4 : M4.next = M3.next := Mem.write_next _ _ _ _ hw4
      refine ⟨⟨j + 1, by cxx_omega, ?_, ?_, ?_, by cxx_omega, by cxx_omega, ?_⟩, ?_⟩
      · rw [take_pieces ps j (by cxx_omega), ← List.append_assoc]
        exact building_keep hB3 (Mem.wf_write hwf3 hw4) (by cxx_omega) (fun b hb _ => h4 b (by cxx_omega)) hrb43
          (fun d b hd hb => h4 b (by have := hfresh3 d b hd hb; cxx_omega))
      · rw [hr4, show ps.length - 1 - (j + 1) = ps.length - 1 - j - 1 by cxx_omega]; rfl
      · intro d b hd hb; have := hfresh3 d b ((stringData_of_val hrb43).mp hd) hb; cxx_omega
      · rw [take_pieces ps j (by cxx_omega)]; simp only [List.length_append] at hlen ⊢; cxx_omega
      · rw [hr4, hR]
        obtain ⟨b, pre, i, es, hde, -⟩ := hA3
        show (e.offset ((ps.length - 1 - j - 1 : Nat) : Int)).lastIndex <
          (e.offset ((ps.length - 1 - j : Nat) : Int)).lastIndex
        rw [hde, Ptr.offset_elem, Ptr.offset_elem]
        simp [Ptr.lastIndex]
        cxx_omega
  simp only [hd0, decide_false, Bool.not_false, Bool.true_eq_false, ite_false]
  cxx_vcgen
  simp only [Mem.allocate_next]
  have hpos : 0 < ds.length := List.length_pos_iff.mpr hd0
  obtain ⟨d, hd⟩ := vectorAt_data hvd
  have hA := vectorAt_arrayAt hvd hd (by simpa using hpos)
  have hwfa := Mem.wf_allocate hwfc (Storable.toVal (0 : BitVec W))
  have hvda := vectorAt_allocate hvd hwfc (Storable.toVal (0 : BitVec W))
  have hdda := vectorData_allocate hvd hwfc hd (Storable.toVal (0 : BitVec W))
  refine wp_vector_end (vectorAt_allocate hvda hwfa _) _ _ (fun d' hd' => ?_)
  rw [← vectorData_unique (vectorData_allocate hvda hwfa hdda _) hd']
  rw [wp_rev_ctor]
  simp only [List.length_map]
  refine exists_write_fresh (fun m4 hw4 => ?_)
  simp only [Mem.allocate_next] at hw4
  have hr4 := Mem.read_write_same _ _ _ _ _ hw4
  have hm4 : ∀ b, b < mc.next → m4.val b = mc.val b := fun b hb => by
    rw [Mem.val_write_other _ _ _ _ _ _ hw4 (by cxx_omega)]
    simp [Mem.val_allocate, show b ≠ mc.next + 1 by cxx_omega, show b ≠ mc.next by cxx_omega]
  apply wp_forever _ _ (fun _ mi => InnerInv mc m.next d ds mi)
    (fun _ mi => match mi.read (.loc (mc.next + 1) [0]) with
      | some (.ptr p) => p.lastIndex
      | _ => 0)
  · refine ⟨ds.length, [], 0, Nat.le_refl _, by simp, by simpa using vectorAt_frame hvd hwfc hm4,
      vectorData_frame hd (fun b hb => by simp [Ptr.block] at hb; subst hb; exact hm4 _ (by cxx_omega)), ?_,
      by simpa using (show 0 < CB by decide), by simp [value], read_field0 hr4, Mem.val_isSome_of_read hr4,
      fun b hb _ => hm4 b hb, Mem.wf_write (Mem.wf_allocate hwfa _) hw4, by rw [Mem.write_next _ _ _ _ hw4]; simp⟩
    rw [Mem.read_of_val_eq (m := mc.allocate (Storable.toVal (0 : BitVec W)))]
    · simp [Mem.read_loc, Mem.val_allocate]
    · rw [Mem.val_write_other _ _ _ _ _ _ hw4 (by cxx_omega)]; simp [Mem.val_allocate]
  rintro _ mi ⟨k, qs, c, hkl, hqsl, hvi, hdi, hci, hcB, hinv, hit, hits, hfri, hwfi, hni⟩
  first
    | refine iter_test hwfi hvi hdi (by simp; cxx_omega) hit _ _ _ (fun M hnM hkMi => ?_)
    | refine iter_test_eq hwfi hvi hdi (by simp; cxx_omega) hit _ _ _ (fun M hnM hkMi => ?_)
  have hwfM := hkMi.wf
  have hfrM := hkMi.val
  by_cases hk0 : k = 0
  · subst hk0
    simp only [ne_eq, not_true_eq_false, decide_false, decide_true, Bool.not_true, ite_true]
    cxx_vcgen
    simp only [List.take_zero, List.nil_append, List.drop_zero, Nat.sub_zero] at hvi hinv hqsl
    have hMi : ∀ b, b < mi.next → M.val b = mi.val b := fun b hb => hfrM b (by cxx_omega)
    have hD' : ∀ b, b ≠ mc.next + 1 → (M.deallocate (mc.next + 1)).val b = M.val b := fun b hb => by
      simp [Mem.val_deallocate, hb]
    have hwfD := Mem.wf_deallocate hwfM (show mc.next + 1 < M.next by cxx_omega)
    have hdD : ∀ b, d.block = some b → m.next < b ∧ b < mc.next := fun b hb =>
      ⟨(hsepd d b hd hb).1, vectorData_blk_lt hvd hd hwfc b hb⟩
    refine ⟨by rw [hMi _ (by cxx_omega)]; exact hits, _, ?_, _, Storable.ofVal_toVal c, ?_⟩
    · rw [Mem.read_deallocate_other (by cxx_omega), Mem.read_of_val_eq (hMi _ (by cxx_omega))]; exact hci
    -- `result_parts.push_back(carry)`.
    obtain ⟨e, he⟩ := vectorAt_data hvp
    have heD : ∀ b, e.block = some b → (M.deallocate (mc.next + 1)).val b = mc.val b := fun b hb => by
      have hb1 := hsepp e b he hb
      have hb2 := vectorData_blk_lt hvp he hwfc b hb
      rw [hD' _ (by cxx_omega), hMi _ (by cxx_omega)]
      exact hfri b hb2 (fun h => hsepd d b hd h |>.2.2.2 e he hb)
    have hPD : (M.deallocate (mc.next + 1)).val m1.next = mc.val m1.next := by
      rw [hD' _ (by cxx_omega), hMi _ (by cxx_omega)]
      exact hfri _ (by cxx_omega) (fun h => (hsepd d _ hd h).2.1 rfl)
    obtain ⟨hvpD, hepD⟩ := vec_keep hvp he hPD heD
    have hlx' : ps.length < W * xs.length := by
      simpa using parts_lt _ _ (ps.map BitVec.toNat) _ (by simpa using hval)
        (Nat.lt_of_lt_of_le (Nat.two_pow_pos _) (pow_le_val ds hnd hd0)) (value_lt xs)
    refine wp_vector_push_back _ _ hvpD hwfD (Nat.lt_of_le_of_lt (StdImpl.grow_le _ _ _ _) (by simp; cxx_omega)) _ _ _
      (fun m8 hv8 hkm8 hd8 hpath8 => ?_)
    have hwf8 := hkm8.wf
    have hn8 := hkm8.next_le
    have hfr8 := hkm8.val₂
    -- `remove_trailing_zeros(data)`.
    have h8 : ∀ b, b < mc.next → b ≠ m1.next →
        (∀ e', vectorData (M.deallocate (mc.next + 1)) (.loc m1.next []) e' → e'.block ≠ some b) →
        m8.val b = (M.deallocate (mc.next + 1)).val b := fun b hb hbP hbe =>
      hfr8 b (by simp; cxx_omega) (by simp [Ptr.block]; cxx_omega) hbe
    have hDd8 : ∀ b, d.block = some b → m8.val b = (M.deallocate (mc.next + 1)).val b := fun b hb =>
      h8 b (hdD b hb).2 (fun e => (hsepd d b hd hb).2.1 e) (fun e' he' => by
        rw [vectorData_unique he' hepD]; exact fun h => (hsepd d b hd hb).2.2.2 e he h)
    have hvi8 : vectorAt 64 m8 (.loc m.next []) (qs.map Storable.toVal) ∧ vectorData m8 (.loc m.next []) d := by
      obtain ⟨h1, h2⟩ := vec_keep hvi hdi (hMi _ (by cxx_omega)) (fun b hb => hMi _ (by have := (hdD b hb).2; cxx_omega))
      obtain ⟨h3, h4⟩ := vec_keep h1 h2 (hD' _ (by cxx_omega)) (fun b hb => hD' _ (by have := (hdD b hb).2; cxx_omega))
      exact vec_keep h3 h4 (h8 _ (by cxx_omega) (by cxx_omega) (fun e' he' => by
        rw [vectorData_unique he' hepD]; exact fun h => (hsepp e _ he h).2.1 rfl)) hDd8
    refine wp_consequence (fun _ m9 h9 => ?_) (fun _ _ h => h.elim)
      (OperatorPlusProofs.remove_trailing_zeros_correct _ qs m8 hwf8 hvi8.1)
    obtain ⟨ys, hv9, hval9, hn9, hl9, hk9, hd9, hpath9⟩ := h9
    have hwf9 := hk9.wf
    have hn89 := hk9.next_le
    have hfr9 := vectorBlocks_val hk9
    have hn8M : (M.deallocate (mc.next + 1)).next ≤ m8.next := hn8
    simp only [Mem.deallocate_next] at hn8M
    -- The blocks other than the two vector objects and their storages keep their values.
    have hchain : ∀ b, b < mc.next → b ≠ m.next → b ≠ m1.next → d.block ≠ some b → e.block ≠ some b →
        m9.val b = mc.val b := fun b hb hbD hbP hdb heb => by
      rw [hfr9 b (by cxx_omega) (by simp [Ptr.block]; cxx_omega)
          (fun d' hd' => by rw [vectorData_unique hd' hvi8.2]; exact hdb),
        h8 b hb hbP (fun e' he' => by rw [vectorData_unique he' hepD]; exact heb), hD' _ (by cxx_omega), hMi _ (by cxx_omega)]
      exact hfri b hb hdb
    obtain ⟨e8, he8⟩ := vectorAt_data hv8
    -- The storage of `result_parts` afterwards: the old one, or a block allocated by `push_back`.
    have he8b : ∀ b, e8.block = some b → (e = e8 ∧ b < mc.next) ∨ mc.next + 2 ≤ b := fun b hb => by
      by_cases hlt : b < (M.deallocate (mc.next + 1)).next
      · have := vectorData_unique (hd8 e8 b he8 hb hlt) hepD
        subst this
        exact Or.inl ⟨rfl, vectorData_blk_lt hvp he hwfc b hb⟩
      · simp at hlt; exact Or.inr (by cxx_omega)
    have he8n : ∀ b, e8.block = some b → b < m8.next := vectorData_blk_lt hv8 he8 hwf8
    have hdb8 : ∀ b, d.block = some b → ¬ e8.block = some b := fun b hb he8' => by
      rcases he8b b he8' with ⟨rfl, -⟩ | h
      · exact (hsepd d b hd hb).2.2.2 e he he8'
      · have := (hdD b hb).2; cxx_omega
    have he8D : ∀ b, e8.block = some b → m.next < b ∧ b ≠ m1.next ∧ b ≠ m2.next ∧ b ≠ mc.next :=
      fun b hb => by
      rcases he8b b hb with ⟨rfl, hlt⟩ | h
      · have := hsepp e b he hb
        exact ⟨this.1, fun h => vectorData_block_ne_self hvp he (by rw [hb, h]), this.2.2, by cxx_omega⟩
      · cxx_omega
    have hP9 : m9.val m1.next = m8.val m1.next :=
      hfr9 _ (by cxx_omega) (by simp [Ptr.block]; cxx_omega) (fun d' hd' => by
        rw [vectorData_unique hd' hvi8.2]; exact fun h => (hsepd d _ hd h).2.1 rfl)
    obtain ⟨hvp9, hep9⟩ := vec_keep hv8 he8 hP9 (fun b hb => hfr9 b (he8n b hb)
      (by have := (he8D b hb).1; simp [Ptr.block]; cxx_omega) (fun d' hd' => by
        rw [vectorData_unique hd' hvi8.2]; exact fun h => hdb8 b h hb))
    have hdv9 := hd9 d hvi8.2
    have hm10 : ∀ b, b ≠ mc.next → (m9.deallocate mc.next).val b = m9.val b := fun b hb => by
      simp [Mem.val_deallocate, hb]
    obtain ⟨hvd10, hdd10⟩ := vec_keep hv9 hdv9 (hm10 _ (by cxx_omega))
      (fun b hb => hm10 _ (by have := (hdD b hb).2; cxx_omega))
    obtain ⟨hvp10, hep10⟩ := vec_keep hvp9 hep9 (hm10 _ (by cxx_omega)) (fun b hb => hm10 _ (he8D b hb).2.2.2)
    have hvalds : 0 < value ds := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) (pow_le_val ds hnd hd0)
    have hvq : value ys = value qs := hval9
    have hc8 : m8.val mc.next = (M.deallocate (mc.next + 1)).val mc.next :=
      hfr8 _ (by simp; cxx_omega) (by simp [Ptr.block]; cxx_omega) (fun e' he' => by
        rw [vectorData_unique he' hepD]; exact fun h => by have := vectorData_blk_lt hvp he hwfc _ h; cxx_omega)
    have hc9 : m9.val mc.next = mi.val mc.next := by
      rw [hfr9 _ (by cxx_omega) (by simp [Ptr.block]; cxx_omega) (fun d' hd' => by
        rw [vectorData_unique hd' hvi8.2]; exact fun h => by have := (hdD _ h).2; cxx_omega), hc8, hD' _ (by cxx_omega),
        hMi _ (by cxx_omega)]
    have hcne : ys = [] → c ≠ 0 := fun hy he0 => by
      rw [hy] at hval9; simp [value] at hval9
      rw [← hval9, he0] at hinv; simp at hinv; cxx_omega
    have hlt9 : value ys < value ds := by
      rw [hvq, hinv]
      by_cases h0 : value qs = 0
      · rw [h0]; simp; have := hcne; rw [h0] at hinv; simp at hinv; cxx_omega
      · have : 2 * value qs ≤ CB * value qs := Nat.mul_le_mul_right _ two_le_CB
        cxx_omega
    refine ⟨by rw [hc9]; exact Mem.val_isSome_of_read hci, ⟨ys, ps ++ [c], hvd10, hn9, by simpa using hvp10,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, Mem.wf_deallocate hwf9 (by cxx_omega), by simp; cxx_omega⟩, ?_⟩
    · intro p hp
      rcases List.mem_append.mp hp with h | h
      · exact hps p h
      · simp at h; subst h; exact hcB
    · exact fun hy => ⟨by simp, by simpa [Normalized] using hcne hy⟩
    · have := outer_inv CB (value xs) (value ds) (value ys) c.toNat (ps.map BitVec.toNat)
        (by simpa using hval) (by rw [hvq]; exact hinv)
      simpa using this
    · simp; cxx_omega
    · intro d' b hd' hb
      rw [vectorData_unique hd' hdd10] at hb
      exact ⟨(hdD b hb).1, (hsepd d b hd hb).2.1, (hsepd d b hd hb).2.2.1, fun e' he' => by
        rw [vectorData_unique he' hep10]; exact fun h => hdb8 b hb h⟩
    · intro e' b he' hb
      rw [vectorData_unique he' hep10] at hb
      exact ⟨(he8D b hb).1, by have := (he8D b hb).1; cxx_omega, (he8D b hb).2.2.1⟩
    · intro b hb
      rw [hm10 _ (by cxx_omega), hchain b (by cxx_omega) (by cxx_omega) (by cxx_omega) (fun h => by have := (hdD b h).1; cxx_omega)
        (fun h => by have := (hsepp e b he h).1; cxx_omega)]
      exact hfrm b hb
    · rw [hm10 _ (by cxx_omega), hchain _ (by cxx_omega) (by cxx_omega) (by cxx_omega) (fun h => (hsepd d _ hd h).2.2.1 rfl)
        (fun h => (hsepp e _ he h).2.2 rfl)]
      exact hz
    · rw [mu_eq hvd10, mu_eq hvd]; exact hlt9
  simp only [ne_eq, hk0, not_false_eq_true, decide_true, decide_false, Bool.not_false]
  cxx_vcgen [reverse_iterator.deref, reverse_iterator.increment, reverse_iterator.inc, reverse_iterator.base]
  simp only [Ptr.field_loc, List.nil_append]
  have hMi : ∀ b, b < mi.next → M.val b = mi.val b := fun b hb => hfrM b (by cxx_omega)
  have hciM : M.read (.loc mc.next []) = some (Storable.toVal c) := by
    rw [Mem.read_of_val_eq (hMi _ (by cxx_omega))]; exact hci
  have hitM : M.read (.loc (mc.next + 1) [0]) = some (.ptr (d.offset (k : Int))) := by
    rw [Mem.read_of_val_eq (hMi _ (by cxx_omega))]; exact hit
  have hdD : ∀ b, d.block = some b → m.next < b ∧ b < mc.next := fun b hb =>
    ⟨(hsepd d b hd hb).1, vectorData_blk_lt hvd hd hwfc b hb⟩
  obtain ⟨hvM, hdM⟩ := vec_keep hvi hdi (hMi _ (by cxx_omega)) (fun b hb => hMi _ (by have := (hdD b hb).2; cxx_omega))
  have hLl : (ds.take k ++ qs).length = ds.length := by simp; cxx_omega
  have hAM : arrayAt M d (ds.take k ++ qs) := vectorAt_arrayAt hvM hdM (by simp; cxx_omega)
  have hj : ((k : Int) + -1) = ((k - 1 : Nat) : Int) := by cxx_omega
  have hxr := read_offset_arrayAt hAM (k - 1) (by cxx_omega)
  have hget : (ds.take k ++ qs)[k - 1]'(by cxx_omega) = ds[k - 1]'(by cxx_omega) := by
    rw [List.getElem_append_left (by simp; cxx_omega), List.getElem_take]
  rw [hget] at hxr
  refine ⟨_, hciM, _, Storable.ofVal_toVal _, by decide, by decide, _, hitM, _, rfl, ?_⟩
  rw [wp_ptrAdd_offset_arrayAt hAM k (-1) (by cxx_omega) (by cxx_omega), hj]
  refine ⟨_, hxr, _, Storable.ofVal_toVal _, by decide, _, hitM, _, rfl, ?_⟩
  rw [wp_ptrAdd_offset_arrayAt hAM k (-1) (by cxx_omega) (by cxx_omega), hj]
  -- The quotient limb and the new carry, in the width-generic form of `div_step`.
  have hq1 := (div_step (v := 2 * W) (sh := W) rfl rfl c (ds[k - 1]'(by cxx_omega)) (BitVec.ofNat (2 * W) CB) CB
    (by decide) hcB (Nat.le_of_lt CB_lt)).1
  have hc1 := (div_step (v := 2 * W) (sh := W) rfl rfl c (ds[k - 1]'(by cxx_omega)) (BitVec.ofNat (2 * W) CB) CB
    (by decide) hcB (Nat.le_of_lt CB_lt)).2
  generalize hqd : BitVec.setWidth W ((BitVec.setWidth (2 * W) c <<< W |||
    BitVec.setWidth (2 * W) (ds[k - 1]'(by cxx_omega))) / BitVec.ofNat (2 * W) CB) = q at hq1
  generalize hcd : BitVec.setWidth W ((BitVec.setWidth (2 * W) c <<< W |||
    BitVec.setWidth (2 * W) (ds[k - 1]'(by cxx_omega))) % BitVec.ofNat (2 * W) CB) = c' at hc1
  obtain ⟨m5, hw5⟩ := arrayAt_write_exists hAM (k - 1) (by cxx_omega) (Storable.toVal q)
  refine ⟨m5, by rw [← hqd] at hw5; exact hw5, by decide, ?_⟩
  have hwf5 := Mem.wf_write hwfM hw5
  obtain ⟨hv5, hd5, bq, pq, hbq, hdb⟩ := store_result hvM hdM
    (fun e => by have := (hdD _ e).1; cxx_omega) (by cxx_omega) hw5
  have hbqc : bq < mc.next := (hdD bq hdb).2
  have h5 : ∀ b, b ≠ bq → m5.val b = M.val b := fun b hb => by
    rw [hbq] at hw5; exact Mem.val_write_other _ _ _ _ _ _ hw5 (Ne.symm hb)
  have hc5 : m5.read (.loc mc.next []) = some (Storable.toVal c) := by
    rw [Mem.read_of_val_eq (h5 _ (by cxx_omega))]; exact hciM
  obtain ⟨m6, hw6⟩ := Mem.write_exists m5 mc.next [] (Storable.toVal c') _ hc5
  refine ⟨m6, by rw [← hcd] at hw6; exact hw6, ?_⟩
  have h6 : ∀ b, b ≠ mc.next → m6.val b = m5.val b := fun b hb => Mem.val_write_other _ _ _ _ _ _ hw6 (Ne.symm hb)
  have hit6 : m6.read (.loc (mc.next + 1) [0]) = some (.ptr (d.offset (k : Int))) := by
    rw [Mem.read_of_val_eq (h6 _ (by cxx_omega)), Mem.read_of_val_eq (h5 _ (by cxx_omega))]; exact hitM
  obtain ⟨hv6, hd6⟩ := vec_keep hv5 hd5 (h6 _ (by cxx_omega)) (fun b hb => h6 _ (by
    rw [hdb] at hb; simp at hb; cxx_omega))
  have hA6 : arrayAt m6 d ((ds.take k ++ qs).set (k - 1) q) := vectorAt_arrayAt hv6 hd6 (by simp; cxx_omega)
  refine ⟨_, hit6, _, rfl, ?_⟩
  rw [wp_ptrAdd_offset_arrayAt hA6 k (-1) (by cxx_omega) (by simp; cxx_omega), hj]
  obtain ⟨m7, hw7⟩ := Mem.write_exists m6 (mc.next + 1) [0] (Storable.toVal (d.offset ((k - 1 : Nat) : Int))) _ hit6
  refine ⟨m7, hw7, ?_⟩
  have h7 : ∀ b, b ≠ mc.next + 1 → m7.val b = m6.val b := fun b hb =>
    Mem.val_write_other _ _ _ _ _ _ hw7 (Ne.symm hb)
  have hr7 := Mem.read_write_same _ _ _ _ _ hw7
  obtain ⟨hv7, hd7⟩ := vec_keep hv6 hd6 (h7 _ (by cxx_omega)) (fun b hb => h7 _ (by
    rw [hdb] at hb; simp at hb; cxx_omega))
  rw [set_take_append ds qs k (by cxx_omega) hkl q] at hv7
  refine ⟨⟨k - 1, q :: qs, c', by cxx_omega, by simp; cxx_omega, hv7, hd7, ?_, ?_, ?_, hr7, ?_, ?_,
    Mem.wf_write (Mem.wf_write hwf5 hw6) hw7, ?_⟩, ?_⟩
  · rw [Mem.read_of_val_eq (h7 _ (by cxx_omega))]; exact Mem.read_write_same _ _ _ _ _ hw6
  · rw [hc1]; exact Nat.mod_lt _ (by decide)
  · exact inner_inv CB ds k (by cxx_omega) hkl qs c.toNat c'.toNat q hq1 hc1 hinv
  · exact Mem.val_isSome_of_read hr7
  · intro b hb hdb'
    have hbq' : b ≠ bq := fun e => hdb' (by rw [hdb, e])
    rw [h7 _ (by cxx_omega), h6 _ (by cxx_omega), h5 _ hbq', hMi _ (by cxx_omega)]; exact hfri b hb hdb'
  · rw [Mem.write_next _ _ _ _ hw7, Mem.write_next _ _ _ _ hw6]
    rw [hbq] at hw5; rw [Mem.write_next _ _ _ _ hw5]; cxx_omega
  · rw [hr7, hit]
    obtain ⟨b, pre, j, es, hde, -⟩ := hAM
    show (d.offset ((k - 1 : Nat) : Int)).lastIndex < (d.offset (k : Int)).lastIndex
    rw [hde, Ptr.offset_elem, Ptr.offset_elem]
    simp [Ptr.lastIndex]
    cxx_omega

/-- The literal `"0"` (the hypothesis `hlit` of the `to_string` theorems) holds its characters in `Cpp.initialMem impl`,
the memory the program starts with, on every implementation `impl`. -/
theorem zero_literal_initial (impl : Implementation) :
    (Cpp.initialMem impl).read Cpp.string_literal_4907F150260F32CE = some (.array [.bv 8 48, .bv 8 0]) := by
  rw [Cpp.string_literal_4907F150260F32CE.eq_loc]
  simp [Cpp.initialMem, Mem.read_loc]

/-- **`to_string(number, 10)`**: `"0"` for zero (the literal `"0"` still holding its initial characters), else
`to_string_10(number)`. -/
theorem to_string_base10_correct (nb : Nat) (np : List Nat) (xs : List (BitVec W)) (s : BitVec 8) (rb : Nat)
    (rp : List Nat) (old : Val) (m : Mem) (hwf : m.wf) (hx : bigIntAt m nb np xs s) (hw : WellFormed xs s)
    (hlx : xs.length < 2 ^ 50) (hold : m.read (.loc rb rp) = some old) (hrb : rb ≠ nb)
    (hlit : m.read Cpp.string_literal_4907F150260F32CE = some (.array [.bv 8 48, .bv 8 0])) :
    wpOk (Cpp.yabil.bigint.impl.to_string (.loc nb np) 10#32 (.loc rb rp)) (fun _ m' =>
      Building m rb rp (string.decimal (toInt xs s)) m') m := by
  unfold Cpp.yabil.bigint.impl.to_string
  cxx_vcgen [Cpp.yabil.bigint.impl.anonymous.check_base, Cpp.yabil.bigint.BigInt.is_zero]
  refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
  simp only [Ptr.field_loc]
  rw [wp_vector_size hx.1]
  have hl := vectorAt_length_lt hx.1
  simp only [List.length_map] at hl ⊢
  by_cases hxs : xs = []
  · subst hxs
    refine ⟨fun _ => ?_, fun h => absurd (by decide) h⟩
    have hA : arrayAt m (Cpp.string_literal_4907F150260F32CE.field 0) ([48#8] ++ [0#8]) :=
      ⟨_, [], 0, _, rfl, hlit, by simp, fun k hk => by
        rcases k with _ | _ | k
        · rfl
        · rfl
        · simp at hk; cxx_omega⟩
    refine wp_string_ctor_cstr hwf hold hA (by decide) (by decide) _ _ (fun m' hs' hkm' hfresh' _ => ?_)
    have hwf' := hkm'.wf
    have hn' := hkm'.next_le
    have hfr' := hkm'.val
    rw [hw.2.1 rfl]
    exact ⟨hs', hfresh', fun b hb hbr => hfr' b hb (by simp [Ptr.block]; cxx_omega), hwf', hn'⟩
  · have hne : BitVec.ofNat 64 xs.length ≠ 0 := fun e => by
      have := congrArg BitVec.toNat e
      rw [toNat_ofNat_lt hl] at this
      exact hxs (List.length_eq_zero_iff.mp (by simpa using this))
    refine ⟨fun h => absurd (by simpa using h) hne, fun _ => ⟨fun h => absurd h (by decide), fun _ =>
      ⟨fun h => absurd h (by decide), fun _ => ⟨fun _ => ?_, fun h => absurd (by decide) h⟩⟩⟩⟩
    exact to_string_10_correct nb np xs s rb rp old m hwf hx hw hxs hlx hold hrb

end ToString10Proofs
