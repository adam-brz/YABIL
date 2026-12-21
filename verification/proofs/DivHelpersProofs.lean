/-
Proofs about the helpers of the recursive division (libs/bigint/src/impl/Arithmetic.cpp, arithmetic/Sub.cpp), for 64- and
32-bit limbs: `impl::shift_digits_left`, `arithmetic::decrement_unsigned`, and `div_unsigned` below the recursion
threshold.
-/
import Gen.Bigint
import CxxTactic
import DivBasecaseProofs

open Cxx CxxStd
namespace DivHelpersProofs
open BigIntBasics DivBasecaseProofs Limbs

/-- **`impl::shift_digits_left(data, shift)`** (`Arithmetic.cpp:99`), for `shift > 0`: the vector `result` of
`|data| + shift` zeros with `data` copied in from limb `shift` on, i.e. `shift` zero limbs then the limbs of `data`;
fresh storage, among the existing blocks only `ret`'s changes. -/
theorem shift_digits_left_correct (s d : Ptr) (xs : List (BitVec W)) (k : BitVec 64) (rb : Nat) (rp : List Nat)
    (m : Mem) (hwf : m.wf) (hs : spanAt 64 m s d xs) (hk0 : 0 < k.toNat) (hk : xs.length + k.toNat < 2 ^ 60)
    (old : Val) (hret : m.read (.loc rb rp) = some old) (hsr : s.block ≠ some rb)
    (hdr : 0 < xs.length → d.block ≠ some rb) :
    wpOk (Cpp.yabil.bigint.impl.shift_digits_left s k (.loc rb rp)) (fun _ m' =>
      vectorAt 64 m' (.loc rb rp) ((List.replicate k.toNat (0#W) ++ xs).map Storable.toVal) ∧ m'.wf ∧
        m.next ≤ m'.next ∧ (∀ b, b < m.next → b ≠ rb → m'.val b = m.val b) ∧
        (∀ dd, vectorData m' (.loc rb rp) dd → ∀ b, dd.block = some b → m.next ≤ b)) m := by
  have hxl := hs.2.1
  cxx_vcgen [Cpp.yabil.bigint.impl.shift_digits_left]
  rw [wp_span_size hs]
  have hn : (BitVec.ofNat 64 xs.length + k).toNat = xs.length + k.toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hxl]; exact Nat.mod_eq_of_lt (by cxx_omega)
  cxx_step
  · exact max_size_ok (by rw [hn]; exact hk)
  refine wp_vector_ctor_n 64 _ rb rp _ m hwf old hret _ _ (fun M1 hv1 hkM1 hfr1 _ => ?_)
  have hwf1 := hkM1.wf
  have hn1 := hkM1.next_le
  have hf1 := hkM1.val
  rw [hn] at hv1
  have hrb : rb < m.next := Mem.blk_lt_of_read hwf hret
  have hv1' : vectorAt 64 M1 (.loc rb rp) ((List.replicate (xs.length + k.toNat) (0#W)).map Storable.toVal) := by
    rw [List.map_replicate]; exact hv1
  have hsM1 : spanAt 64 M1 s d xs := spanAt_congr hs
    (fun b hb => hf1 b (spanAt_blk_lt hs hwf b hb) (fun e => hsr (e ▸ hb)))
    (fun hpos b hb => hf1 b (arrayAt_blk_lt (hs.2.2 hpos) hwf b hb) (fun e => hdr hpos (e ▸ hb)))
  rw [wp_span_begin hsM1, wp_span_end hsM1]
  obtain ⟨dv, hdv⟩ := vectorAt_data hv1'
  refine wp_vector_begin hv1' _ _ (fun d1 hd1 => ?_)
  rw [vectorData_unique hd1 hdv]
  refine ⟨_, by simp [Mem.read_loc, Mem.val_allocate], dv, Storable.ofVal_toVal _, ?_⟩
  have hki : k.toInt = (k.toNat : Int) := BitVec.toInt_eq_toNat_of_lt (by cxx_omega)
  have hdvb : ∀ b, dv.block = some b → m.next ≤ b ∧ b < M1.next := fun b hb =>
    ⟨hfr1 dv hdv b hb, vectorData_blk_lt hv1' hdv hwf1 b hb⟩
  have hA : ∀ b, b < M1.next → (M1.allocate (Storable.toVal dv)).val b = M1.val b := fun b hb => by
    simp [Mem.val_allocate, show b ≠ M1.next by cxx_omega]
  have hvA := vectorAt_congr hv1' hdv (fun b hb => by simp [Ptr.block] at hb; subst hb; exact hA _ (by cxx_omega))
    (fun b hb => hA b (hdvb b hb).2)
  have hdA := vectorData_frame hdv (m' := M1.allocate (Storable.toVal dv)) (fun b hb => by
    simp [Ptr.block] at hb; subst hb; exact hA _ (by cxx_omega))
  have hAd := vectorAt_arrayAt hvA hdA (by simp; cxx_omega)
  rw [hki, wp_ptrAdd_nat_arrayAt hAd _ (by simp <;> cxx_omega)]
  have hsA : spanAt 64 (M1.allocate (Storable.toVal dv)) s d xs := spanAt_frame hsM1 hwf1 hA
  refine wp_copy_ptr_into k.toNat (fun _ => by simp [Storable.toVal]) (fun h => hsA.2.2 h) (fun _ => hAd)
    (by simp; cxx_omega) (fun hpos e => ?_) _ _ (fun m' hA' hcm' hm' => ?_)
  · obtain ⟨b0, pre0, i0, es0, hd0, _⟩ := hs.2.2 hpos
    have h1 := arrayAt_blk_lt (hs.2.2 hpos) hwf b0 (by rw [hd0]; rfl)
    have h2 := hdvb b0 (by rw [← e, hd0]; rfl)
    cxx_omega
  obtain ⟨hfr', hlen', hwf', hn', _, _⟩ := hcm'
  have hL : (List.replicate (xs.length + k.toNat) (0#W)).take k.toNat ++ xs ++
      (List.replicate (xs.length + k.toNat) (0#W)).drop (k.toNat + xs.length) = List.replicate k.toNat (0#W) ++ xs := by
    rw [List.take_replicate, List.drop_replicate, Nat.min_eq_left (by cxx_omega),
      show xs.length + k.toNat - (k.toNat + xs.length) = 0 by cxx_omega]
    simp
  have hfrv : ∀ b, (Ptr.loc rb rp).block = some b → m'.val b = (M1.allocate (Storable.toVal dv)).val b :=
    fun b hb => by simp [Ptr.block] at hb; subst hb; exact hfr' _ (fun e => by have := hdvb _ e; cxx_omega)
  have hvm' : vectorAt 64 m' (.loc rb rp) ((List.replicate k.toNat (0#W) ++ xs).map Storable.toVal) := by
    rw [← hL]
    refine vectorAt_of_storage hvA hfrv (by simp; cxx_omega) (fun d' hd' => ?_)
    rw [vectorData_unique hd' hdA]
    refine ⟨fun _ => ?_, hlen'⟩
    by_cases hpos : 0 < xs.length
    · exact hA' hpos
    · rw [hm' (by cxx_omega)]
      have hx0 : xs = [] := List.eq_nil_of_length_eq_zero (by cxx_omega)
      subst hx0
      simpa using hAd
  have hdm' : vectorData m' (.loc rb rp) dv := vectorData_frame hdA hfrv
  have hD : ∀ b, b ≠ M1.next → (m'.deallocate M1.next).val b = m'.val b := fun b hb => by
    simp [Mem.val_deallocate, hb]
  have hnm' : m'.next = M1.next + 1 := by rw [hn']; simp
  refine ⟨by rw [hfr' _ (fun e => by have := hdvb _ e; cxx_omega)]; simp [Mem.val_allocate],
    vectorAt_congr hvm' hdm' (fun b hb => by simp [Ptr.block] at hb; subst hb; exact hD _ (by cxx_omega))
      (fun b hb => hD b (by have := hdvb b hb; cxx_omega)),
    Mem.wf_deallocate (hwf' (Mem.wf_allocate hwf1 _)) (by cxx_omega), by simp only [Mem.deallocate_next]; cxx_omega,
    fun b hb hne => ?_, fun dd hdd b hb => ?_⟩
  · rw [hD b (by cxx_omega), hfr' b (fun e => by have := hdvb _ e; cxx_omega), hA b (by cxx_omega), hf1 b hb hne]
  · have : vectorData m' (.loc rb rp) dd := vectorData_frame hdd (fun b' hb' => by
      simp [Ptr.block] at hb'; subst hb'; exact (hD _ (by cxx_omega)).symm)
    rw [vectorData_unique this hdm'] at hb
    exact (hdvb b hb).1

/-- `i` limbs `2^w - 1`. -/
theorem value_replicate_allOnes {w : Nat} (i : Nat) : value (List.replicate i (BitVec.allOnes w)) = 2 ^ (w * i) - 1 := by
  induction i with
  | zero => simp [value]
  | succ i ih =>
    rw [List.replicate_succ, value, ih, BitVec.toNat_allOnes, Nat.mul_succ, Nat.pow_add]
    have h1 : 1 ≤ 2 ^ w := Nat.one_le_two_pow
    have h2 : 1 ≤ 2 ^ (w * i) := Nat.one_le_two_pow
    have h3 : 2 ^ w * (2 ^ (w * i) - 1) = 2 ^ w * 2 ^ (w * i) - 2 ^ w := Nat.mul_sub_one _ _
    have h4 : 2 ^ w ≤ 2 ^ w * 2 ^ (w * i) := Nat.le_mul_of_pos_right _ h2
    rw [h3, Nat.mul_comm (2 ^ (w * i)) (2 ^ w)]
    cxx_omega

/-- One borrow step: `i` zero limbs become `2^w - 1` and the first nonzero limb loses 1. -/
theorem value_decrement_step {w : Nat} (i : Nat) (x : BitVec w) (rest : List (BitVec w)) (hx : x ≠ 0#w) :
    value (List.replicate i (BitVec.allOnes w) ++ (x - 1#w) :: rest) = value (List.replicate i (0#w) ++ x :: rest) - 1 := by
  have hx0 : 1 ≤ x.toNat := by
    rcases Nat.eq_zero_or_pos x.toNat with h | h
    · exact absurd (BitVec.eq_of_toNat_eq (by simp [h])) hx
    · exact h
  have hx1 := toNat_sub_one x hx0
  rw [value_append, value_append, value_replicate_allOnes,
    value_eq_zero_of_all_zero (List.replicate i (0#w)) (fun y hy => (List.mem_replicate.mp hy).2)]
  simp only [value, hx1, List.length_replicate]
  have h2 : 1 ≤ 2 ^ (w * i) := Nat.one_le_two_pow
  have h3 : 2 ^ (w * i) * (x.toNat - 1 + 2 ^ w * value rest) + 2 ^ (w * i) =
      2 ^ (w * i) * (x.toNat + 2 ^ w * value rest) := by
    rw [← Nat.mul_succ]; congr 1; cxx_omega
  cxx_omega

/-- `x - 1 = 2^w - 1` exactly when `x = 0`. -/
theorem sub_one_eq_max_iff {w : Nat} (x L : BitVec w) (hL : L.toNat = 2 ^ w - 1) : x - 1#w = L ↔ x = 0#w := by
  rw [← BitVec.toNat_inj, ← BitVec.toNat_inj, hL, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have := x.isLt
  have h2 : 0 < 2 ^ w := Nat.two_pow_pos w
  rcases Nat.eq_zero_or_pos w with h0 | h0
  · subst h0; simp at this ⊢; cxx_omega
  · have h1 : 1 % 2 ^ w = 1 := Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by cxx_omega))
    rw [h1, Nat.zero_mod]
    by_cases hx : x.toNat = 0
    · rw [hx]; simp
    · rw [show 2 ^ w - 1 + x.toNat = (x.toNat - 1) + 2 ^ w by cxx_omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by cxx_omega)]
      cxx_omega

/-- Setting the entry after `i` equal entries. -/
theorem set_replicate_append {α : Type} (i : Nat) (a x y : α) (rest : List α) :
    (List.replicate i a ++ x :: rest).set i y = List.replicate i a ++ y :: rest := by
  induction i with
  | zero => simp
  | succ i ih => simp [List.replicate_succ, ih]

/-- **`arithmetic::decrement_unsigned(n)`** (`Sub.cpp:20`) for `n > 0`: the borrow loop over the limbs leaves
`n - 1` in the same storage, with the same number of limbs. -/
theorem decrement_unsigned_correct (n : Ptr) (ns : List (BitVec W)) (m : Mem) (hwf : m.wf)
    (hv : vectorAt 64 m n (ns.map Storable.toVal)) (hpos : 0 < value ns) :
    wpOk (Cpp.yabil.bigint.arithmetic.decrement_unsigned n) (fun r m' => r = n ∧ ∃ ns' : List (BitVec W),
      vectorAt 64 m' n (ns'.map Storable.toVal) ∧ ns'.length = ns.length ∧ value ns' = value ns - 1 ∧ m'.wf ∧
        m.next ≤ m'.next ∧ (∀ b, b < m.next → (∀ d, vectorData m n d → d.block ≠ some b) → m'.val b = m.val b) ∧
        (∀ d, vectorData m n d → vectorData m' n d)) m := by
  obtain ⟨nb, np, rfl, hnb⟩ := vectorAt_blk_lt hv hwf
  obtain ⟨d, hd⟩ := vectorAt_data hv
  have hne : 0 < ns.length := by
    rcases ns with _ | ⟨x, l⟩
    · simp [value] at hpos
    · simp
  have hA0 : arrayAt m d (ns : List (BitVec W)) := vectorAt_arrayAt hv hd hne
  obtain ⟨db, hdb⟩ : ∃ db, d.block = some db := by
    obtain ⟨b, pre, i, es, hde, _⟩ := hA0; exact ⟨b, by rw [hde]; rfl⟩
  have hdbl : db < m.next := arrayAt_blk_lt hA0 hwf db hdb
  have hdn : db ≠ nb := fun e => vectorData_block_ne_self hv hd (by rw [hdb, e])
  cxx_vcgen [Cpp.yabil.bigint.arithmetic.decrement_unsigned]
  refine wp_vector_begin hv _ _ (fun d1 hd1 => ?_)
  rw [vectorData_unique hd1 hd]
  have hvA := vectorAt_allocate hv hwf (Storable.toVal d)
  refine wp_vector_end hvA _ _ (fun d1 hd1 => ?_)
  rw [← vectorData_unique (vectorData_allocate hv hwf hd _) hd1]
  simp only [List.length_map, Mem.allocate_next]
  have hrd : ∀ (v : Val) (M : Mem), (M.allocate v).read (.loc M.next []) = some v := by
    intro v M; simp [Mem.read_loc, Mem.val_allocate]
  have hA : ∀ (v : Val) (M : Mem) b, b < M.next → (M.allocate v).val b = M.val b := by
    intro v M b hb; simp [Mem.val_allocate, show b ≠ M.next by cxx_omega]
  have hM2wf : ((m.allocate (Storable.toVal d)).allocate (Storable.toVal (d.offset (ns.length : Int)))).wf :=
    Mem.wf_allocate (Mem.wf_allocate hwf _) _
  have hM2b : ((m.allocate (Storable.toVal d)).allocate (Storable.toVal (d.offset (ns.length : Int)))).read
      (.loc m.next []) = some (.ptr (d.offset ((0 : Nat) : Int))) := by
    rw [Mem.read_of_val_eq (hA _ _ _ (by simp)), hrd]; simp
  have hM2e : ((m.allocate (Storable.toVal d)).allocate (Storable.toVal (d.offset (ns.length : Int)))).read
      (.loc (m.next + 1) []) = some (.ptr (d.offset (ns.length : Int))) := by
    have := hrd (Storable.toVal (d.offset (ns.length : Int))) (m.allocate (Storable.toVal d))
    simp only [Mem.allocate_next] at this; rw [this]; rfl
  have hM2v : ∀ b, b < m.next →
      ((m.allocate (Storable.toVal d)).allocate (Storable.toVal (d.offset (ns.length : Int)))).val b = m.val b :=
    fun b hb => by rw [hA _ _ _ (by simp; cxx_omega), hA _ _ _ hb]
  generalize hM2 : (m.allocate (Storable.toVal d)).allocate (Storable.toVal (d.offset (ns.length : Int))) = M2
    at hM2wf hM2b hM2e hM2v ⊢
  have hM2n : M2.next = m.next + 2 := by rw [← hM2]; simp
  have hA2 : arrayAt M2 d (List.replicate 0 (BitVec.allOnes W) ++ ns.drop 0) := by
    simpa using arrayAt_congr hA0 (fun b hb => hM2v b (arrayAt_blk_lt hA0 hwf b hb))
  refine wp_forever _ _ (fun _ M => ∃ i, i ≤ ns.length ∧ ns.take i = List.replicate i 0#W ∧
      M.read (.loc m.next []) = some (.ptr (d.offset (i : Int))) ∧
      M.read (.loc (m.next + 1) []) = some (.ptr (d.offset (ns.length : Int))) ∧
      arrayAt M d (List.replicate i (BitVec.allOnes W) ++ ns.drop i) ∧ M.wf ∧ M.next = m.next + 2 ∧
      (∀ b, b ≠ db → b ≠ m.next → M.val b = M2.val b) ∧
      (∀ es, M2.val db = some (.array es) → ∃ es', M.val db = some (.array es') ∧ es'.length = es.length))
    (fun _ M => match M.read (.loc m.next []) with
      | some (.ptr p) => d.lastIndex + ns.length - p.lastIndex
      | _ => 0) _ _ M2
    ⟨0, by cxx_omega, by simp, hM2b, hM2e, hA2, hM2wf, hM2n, fun _ _ _ => rfl, fun es h => ⟨es, h, rfl⟩⟩
    (fun _ M hI => ?_)
  obtain ⟨i, hil, htz, hbc, hec, hAr, hwfM, hnM, hfrM, hlenM⟩ := hI
  cxx_vcgen
  have hlenL : (List.replicate i (BitVec.allOnes W) ++ ns.drop i).length = ns.length := by simp; cxx_omega
  have hMm : ∀ b, b < m.next → b ≠ db → M.val b = m.val b := fun b hb h1 => by
    rw [hfrM b h1 (by cxx_omega), hM2v b hb]
  refine ⟨_, hbc, _, rfl, _, hec, _, rfl, ?_⟩
  rw [wp_ptrEq_range (fun _ => hAr) i ns.length (by rw [hlenL]; exact hil) (by rw [hlenL]; exact Nat.le_refl _)]
  refine ⟨fun hc => ?_, fun hc => ?_⟩
  · -- `begin == end`: every limb was 0, against `n > 0`.
    exfalso
    have hi : i = ns.length := by simpa using hc
    rw [hi, List.take_length] at htz
    have : value ns = 0 := value_eq_zero_of_all_zero ns (fun x hx => by
      rw [htz] at hx; exact (List.mem_replicate.mp hx).2)
    cxx_omega
  have hi : i < ns.length := by simp at hc; cxx_omega
  have hdi : ns.drop i = ns[i] :: ns.drop (i + 1) := List.drop_eq_getElem_cons hi
  have hil' : i < (List.replicate i (BitVec.allOnes W) ++ ns.drop i).length := by rw [hlenL]; exact hi
  have hr : M.read (d.offset (i : Int)) = some (Storable.toVal ns[i]) := by
    have := read_offset_arrayAt hAr i hil'
    rw [this]; congr 2; simp [List.getElem_append_right]
  obtain ⟨M3, hw3⟩ := arrayAt_write_exists hAr i hil' (Storable.toVal (ns[i] - 1#W))
  have hA3 := arrayAt_write hAr i hil' (ns[i] - 1#W) hw3
  rw [hdi, set_replicate_append] at hA3
  have hr3 : M3.read (d.offset (i : Int)) = some (Storable.toVal (ns[i] - 1#W)) := by
    have := read_offset_arrayAt hA3 i (by simp)
    rw [this]; congr 2; simp
  obtain ⟨b3, q3, hbq3, hb3⟩ := arrayAt_loc hAr (i : Int)
  rw [hdb] at hb3; cases hb3
  have hq3 : q3 ≠ [] := by
    obtain ⟨b, pre, j, es, hde, _⟩ := hAr
    rw [hde, Ptr.offset_elem] at hbq3; cases hbq3; simp
  have hw3l : M.write (.loc db q3) (Storable.toVal (ns[i] - 1#W)) = some M3 := by rw [← hbq3]; exact hw3
  have hM3 : ∀ b, b ≠ db → M3.val b = M.val b := fun b hb => Mem.val_write_other _ _ _ _ _ _ hw3l (Ne.symm hb)
  have hwf3 : M3.wf := Mem.wf_write hwfM hw3
  have hn3 : M3.next = M.next := Mem.write_next _ _ _ _ hw3
  have hlen3 : ∀ es, M2.val db = some (.array es) → ∃ es', M3.val db = some (.array es') ∧ es'.length = es.length :=
    fun es h => by
      obtain ⟨es1, h1, hl1⟩ := hlenM es h
      obtain ⟨es2, h2, hl2⟩ := Mem.write_array_length _ _ _ _ _ hq3 hw3l es1 h1
      exact ⟨es2, h2, hl2.trans hl1⟩
  refine ⟨_, hbc, _, rfl, ⟨_, hr⟩, _, hr, _, Storable.ofVal_toVal _, M3, hw3, _, hr3, _, Storable.ofVal_toVal _,
    fun hc2 => ?_, fun hc2 => ?_⟩
  · -- The first nonzero limb: done.
    have hx : ns[i] ≠ 0#W := fun h0 => by
      rw [bne_iff_ne] at hc2
      exact hc2 ((sub_one_eq_max_iff _ _ (by decide)).mpr h0)
    have hns : ns = List.replicate i (0#W) ++ ns[i] :: ns.drop (i + 1) := by
      rw [← hdi, ← htz, List.take_append_drop]
    have hF : ∀ b, b ≠ m.next + 1 → b ≠ m.next →
        ((M3.deallocate (m.next + 1)).deallocate m.next).val b = M3.val b := fun b h1 h2 => by
      simp [Mem.val_deallocate, h1, h2]
    have hFm : ∀ b, b < m.next → b ≠ db →
        ((M3.deallocate (m.next + 1)).deallocate m.next).val b = m.val b := fun b hb h1 => by
      rw [hF b (by cxx_omega) (by cxx_omega), hM3 b h1, hMm b hb h1]
    have hFd : ((M3.deallocate (m.next + 1)).deallocate m.next).val db = M3.val db := hF db (by cxx_omega) (by cxx_omega)
    have hdF : ∀ d', vectorData m (.loc nb np) d' →
        vectorData ((M3.deallocate (m.next + 1)).deallocate m.next) (.loc nb np) d' := fun d' hd' =>
      vectorData_frame hd' (fun b hb => by simp [Ptr.block] at hb; subst hb; exact hFm _ hnb (Ne.symm hdn))
    refine ⟨by rw [hM3 _ (by cxx_omega)]; exact Mem.val_isSome_of_read hec,
      by rw [Mem.val_deallocate_ne (by cxx_omega), hM3 _ (by cxx_omega)]; exact Mem.val_isSome_of_read hbc,
      List.replicate i (BitVec.allOnes W) ++ (ns[i] - 1#W) :: ns.drop (i + 1), ?_, by simp; cxx_omega, ?_,
      Mem.wf_deallocate (Mem.wf_deallocate hwf3 (by cxx_omega)) (by simp; cxx_omega), by simp; cxx_omega,
      fun b hb hnd => hFm b hb (fun e => hnd d hd (by rw [hdb, e])), hdF⟩
    · refine vectorAt_of_storage hv (fun b hb => by simp [Ptr.block] at hb; subst hb; exact hFm _ hnb (Ne.symm hdn))
        (by simp; cxx_omega) (fun d' hd' => ?_)
      rw [vectorData_unique hd' hd]
      refine ⟨fun _ => arrayAt_congr hA3 (fun b hb => by rw [hdb] at hb; cases hb; exact hFd), fun b es hb hes => ?_⟩
      rw [hdb] at hb; cases hb
      obtain ⟨es', h1, h2⟩ := hlen3 es (by rw [hM2v _ hdbl]; exact hes)
      exact ⟨es', by rw [hFd]; exact h1, h2⟩
    · rw [value_decrement_step i _ _ hx]
      conv => rhs; rw [hns]
  · -- A zero limb (now `2^W - 1`): `++begin`.
    have hx : ns[i] = 0#W := by
      simp only [bne_iff_ne, ne_eq] at hc2
      exact (sub_one_eq_max_iff _ _ (by decide)).mp (Classical.not_not.mp hc2)
    have hbc3 : M3.read (.loc m.next []) = some (.ptr (d.offset (i : Int))) := by
      rw [Mem.read_of_val_eq (hM3 _ (by cxx_omega))]; exact hbc
    have hmax : ns[i] - 1#W = BitVec.allOnes W := by rw [hx]; decide
    have hrep : List.replicate i (BitVec.allOnes W) ++ BitVec.allOnes W :: ns.drop (i + 1) =
        List.replicate (i + 1) (BitVec.allOnes W) ++ ns.drop (i + 1) := by
      rw [List.replicate_succ', List.append_assoc]; rfl
    rw [hmax, hrep] at hA3
    refine ⟨_, hbc3, _, rfl, ?_⟩
    rw [wp_ptrAdd_offset_arrayAt hA3 i 1 (by cxx_omega) (by simp; cxx_omega)]
    obtain ⟨M4, hw4⟩ := Mem.write_exists M3 m.next [] (Storable.toVal (d.offset ((i : Int) + 1))) _ hbc3
    have hM4 : ∀ b, b ≠ m.next → M4.val b = M3.val b := fun b hb => Mem.val_write_other _ _ _ _ _ _ hw4 (Ne.symm hb)
    have hr4 : M4.read (.loc m.next []) = some (.ptr (d.offset (((i + 1 : Nat) : Int)))) := by
      rw [Mem.read_write_same _ _ _ _ _ hw4]; push_cast; rfl
    have hdbm : db ≠ m.next := by cxx_omega
    refine ⟨M4, hw4, ⟨i + 1, by cxx_omega, ?_, hr4, ?_, arrayAt_congr hA3 (fun b hb => by
        rw [hdb] at hb; cases hb; exact hM4 _ hdbm), Mem.wf_write hwf3 hw4,
      by rw [Mem.write_next _ _ _ _ hw4, hn3, hnM], fun b h1 h2 => by rw [hM4 b h2, hM3 b h1, hfrM b h1 h2],
      fun es h => by rw [hM4 _ hdbm]; exact hlen3 es h⟩, ?_⟩
    · rw [List.take_succ_eq_append_getElem hi, htz, hx, List.replicate_succ']
    · rw [Mem.read_of_val_eq (hM4 _ (by cxx_omega)), Mem.read_of_val_eq (hM3 _ (by cxx_omega))]; exact hec
    · rw [hr4, hbc]
      show d.lastIndex + ns.length - (d.offset (((i + 1 : Nat) : Int))).lastIndex <
        d.lastIndex + ns.length - (d.offset (i : Int)).lastIndex
      rw [arrayAt_lastIndex_offset hAr, arrayAt_lastIndex_offset hAr]
      cxx_omega

/-- **`arithmetic::div_unsigned(a, b)`** (`Div.cpp:26`) when `a` or `b` has at most `recursive_div_threshold` limbs:
the dispatch to `div_unsigned_basecase`, with its result. -/
theorem div_unsigned_small_correct (sa da sb db : Ptr)
    (xs ys : List (BitVec W)) (rb : Nat) (rp : List Nat) (m : Mem) (hwf : m.wf)
    (hsmall : xs.length ≤ CppConst.yabil.bigint.«BigIntConfig<true>».recursive_div_threshold.toNat ∨
      ys.length ≤ CppConst.yabil.bigint.«BigIntConfig<true>».recursive_div_threshold.toNat)
    (ha : spanAt 64 m sa da xs) (hb : spanAt 64 m sb db ys) (hxl : xs.length < 2 ^ 55) (hyl : ys.length < 2 ^ 55)
    (hbne : ys ≠ []) (htop : 2 ^ (W - 1) ≤ (ys.getLast hbne).toNat)
    (v0 v1 : Val) (hret : m.read (.loc rb rp) = some (.struct [v0, v1])) :
    wpOk (Cpp.yabil.bigint.arithmetic.div_unsigned sa sb (.loc rb rp)) (fun _ m' =>
      ∃ qs rs : List (BitVec W), vectorAt 64 m' (.loc rb (rp ++ [0])) (qs.map Storable.toVal) ∧
        vectorAt 64 m' (.loc rb (rp ++ [1])) (rs.map Storable.toVal) ∧
        value xs = value qs * value ys + value rs ∧ value rs < value ys ∧ Normalized qs ∧ m'.wf ∧ m.next ≤ m'.next ∧
        (∀ b, b < m.next → b ≠ rb → m'.val b = m.val b) ∧ rs.length ≤ ys.length ∧
        (∀ d, vectorData m' (.loc rb (rp ++ [0])) d → ∀ b, d.block = some b → m.next ≤ b) ∧
        (∀ d, vectorData m' (.loc rb (rp ++ [1])) d → ∀ b, d.block = some b → m.next ≤ b) ∧
        StorageApart m' (.loc rb (rp ++ [0])) (.loc rb (rp ++ [1]))) m := by
  replace hsmall : xs.length ≤ 1200 ∨ ys.length ≤ 1200 := hsmall
  have hpos : 0 < ys.length := List.length_pos_iff.mpr hbne
  have hlast : ys.getLast hbne = ys[ys.length - 1] := List.getLast_eq_getElem hbne
  have hbase := div_unsigned_basecase_correct sa da sb db xs ys rb rp m hwf ha hb hxl hyl hbne htop
    v0 v1 hret
  cxx_vcgen [Cpp.yabil.bigint.arithmetic.div_unsigned, span.empty, span.back,
    Cpp.yabil.utils.«GlobalInstance<yabil::bigint::BigIntConfig<true>>».«instance»]
  refine ⟨_, Mem.read_field _ _ _ 1 hb.1, _, Storable.ofVal_toVal _, fun hne => ?_, fun he => ?_⟩
  rotate_left
  · exfalso; apply he
    simp only [beq_eq_false_iff_ne, ne_eq]
    intro h0
    have := congrArg BitVec.toNat h0
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by cxx_omega)] at this
    have : ys.length = 0 := this.trans rfl
    cxx_omega
  rw [wp_span_fields hb]
  refine ⟨fun _ => ?_, fun h => absurd hpos h⟩
  have hoff : ((ys.length : Int) - 1) = ((ys.length - 1 : Nat) : Int) := by cxx_omega
  simp only [hoff]
  refine ⟨_, read_offset_arrayAt (hb.2.2 hpos) _ (by cxx_omega), _, Storable.ofVal_toVal _, ?_⟩
  refine ⟨fun _ => ?_, fun h => by rw [← hlast, countl_zero_top _ htop] at h; simp at h⟩
  rw [wp_span_size ha]
  refine ⟨fun hxa => ?_, fun _ => hbase⟩
  rw [wp_span_size hb]
  refine ⟨fun hyb => ?_, fun _ => hbase⟩
  exfalso
  simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show xs.length < 2 ^ 64 by cxx_omega),
    Nat.mod_eq_of_lt (show ys.length < 2 ^ 64 by cxx_omega)] at hxa hyb
  cxx_omega

end DivHelpersProofs
