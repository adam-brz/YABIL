/-
Proofs about `to_string_2`, `to_string_8`, `to_string_16` and `merge_converted_parts` of
libs/bigint/src/impl/StrConversion.cpp (from line 57), for 64- and 32-bit limbs: the parts of a number written with
`std::stringstream` into a `std::vector<std::string>` (`str_push`), the leading zeros of the last part stripped in place
(`strip_merge`), the parts merged back to front (`merge_correct`), and `to_string(number, base)` for every base from 2
to 16 (`to_string_correct`).
-/
import Gen.Bigint
import CxxTactic
import ToStringAnyProofs

open Cxx CxxStd
namespace ToStringPow2Proofs
open AbsNegProofs BigIntBasics BigIntMembers ConversionProofs CtorProofs DivUnbalancedProofs Limbs ShiftProofs Strings
  ToString10Proofs ToStringAnyProofs

/-! ### Digits in groups -/

/-- A digit character as a byte. -/
def byte (c : Char) : BitVec 8 := BitVec.ofNat 8 c.toNat

/-- The low `k` digits of `n` in base `b` as bytes, with leading zeros. -/
def fixedBytes (b k n : Nat) : List (BitVec 8) := (Dec.fixedDigits b k n).map byte

theorem fixedDigits_zero (b : Nat) : ∀ k, Dec.fixedDigits b k 0 = List.replicate k '0'
  | 0 => rfl
  | k + 1 => by simp [Dec.fixedDigits, fixedDigits_zero b k, List.replicate_succ', Nat.digitChar]

/-- The low `k > 0` digits of `n < b^k`: its digits after leading zeros. -/
theorem fixedDigits_eq_pad {b : Nat} (hb : 1 < b) : ∀ k n, 0 < k → n < b ^ k →
    Dec.fixedDigits b k n = List.replicate (k - (Nat.toDigits b n).length) '0' ++ Nat.toDigits b n
  | 0, _, hk, _ => absurd hk (by decide)
  | k + 1, n, _, hn => by
    by_cases h : n < b
    · rw [Nat.toDigits_of_lt_base h]
      simp [Dec.fixedDigits, Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h, fixedDigits_zero]
    · have hk : 0 < k := by
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · simp at hn; cxx_omega
        · exact hk
      have hq : n / b < b ^ k := (Nat.div_lt_iff_lt_mul (by cxx_omega)).mpr (by rw [← Nat.pow_succ]; exact hn)
      rw [Nat.toDigits_of_base_le hb (by cxx_omega)]
      simp only [Dec.fixedDigits, fixedDigits_eq_pad hb k (n / b) hk hq, List.length_append, List.length_singleton,
        List.append_assoc]
      congr 2
      cxx_omega

theorem byte_digitChar_ne_zero : ∀ n < 16, 0 < n → byte (Nat.digitChar n) ≠ 48#8 := by decide

/-- The digits of `n > 0` do not start with `0`. -/
theorem toDigits_head {b : Nat} (hb : 1 < b) (hb16 : b ≤ 16) :
    ∀ n, 0 < n → ∃ c t, Nat.toDigits b n = c :: t ∧ byte c ≠ 48#8 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases h : n < b
    · exact ⟨_, [], Nat.toDigits_of_lt_base h, byte_digitChar_ne_zero n (by cxx_omega) hn⟩
    · obtain ⟨c, t, he, hc⟩ := ih (n / b) (Nat.div_lt_self hn hb) (Nat.div_pos (by cxx_omega) (by cxx_omega))
      exact ⟨c, t ++ [Nat.digitChar (n % b)], by rw [Nat.toDigits_of_base_le hb (by cxx_omega), he]; rfl, hc⟩

/-- The first character other than `0` from the start, as `find_first_not_of('0')` looks for it. -/
theorem find_zeros (p : BitVec 8 × Nat → Bool) (hz : ∀ i, p (48#8, i) = false) (c : BitVec 8)
    (hc : ∀ i, p (c, i) = true)
    (t : List (BitVec 8)) : ∀ z k, ((List.replicate z (48#8) ++ c :: t).zipIdx k).find? p = some (c, k + z)
  | 0, k => by simp [List.zipIdx_cons, hc]
  | z + 1, k => by
    rw [List.replicate_succ, List.cons_append, List.zipIdx_cons, List.find?_cons, hz, find_zeros p hz c hc t z (k + 1)]
    simp only [Option.some.injEq, Prod.mk.injEq, true_and]
    cxx_omega

theorem scan_zeros {w : Nat} (z : Nat) (c : BitVec 8) (hc : c ≠ 48#8) (t : List (BitVec 8)) :
    string.scan w false false (List.replicate z (48#8) ++ c :: t) [48#8] 0 = BitVec.ofNat w z := by
  unfold string.scan
  simp only [Bool.false_eq_true, ite_false]
  rw [find_zeros _ (fun i => by simp) c (fun i => by simp [hc]) t z 0]
  simp [string.indexOrNpos]

/-- The low `k` binary digits of `n`, highest first, as `std::bitset` writes them. -/
theorem fixedDigits_two : ∀ k n, Dec.fixedDigits 2 k n =
    (List.range k).reverse.map fun i => if n.testBit i then '1' else '0'
  | 0, _ => rfl
  | k + 1, n => by
    rw [Dec.fixedDigits, fixedDigits_two k (n / 2), List.range_succ_eq_map, List.reverse_cons, List.map_append,
      ← List.map_reverse, List.map_map]
    congr 1
    · apply List.map_congr_left
      intro i _
      simp [Function.comp, Nat.testBit_succ]
    · rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [Nat.testBit_zero, h, Nat.digitChar]

theorem bitset_chars_eq (N : Nat) (bits : BitVec N) : bitset.chars N bits = fixedBytes 2 N bits.toNat := by
  rw [fixedBytes, fixedDigits_two, bitset.chars, List.map_map]
  apply List.map_congr_left
  intro i _
  by_cases h : bits.toNat.testBit i <;> simp [BitVec.getLsbD, h, byte] <;> rfl

/-- `ss << std::setfill('0') << std::setw(k) << n` in base `b` for `n < b^k`: the low `k` digits. -/
theorem padded_digits {b : Nat} (hb : 1 < b) (k n : Nat) (hk : 0 < k) (hn : n < b ^ k) :
    output.padded 48#8 k (output.digits b false n) = fixedBytes b k n := by
  rw [fixedBytes, fixedDigits_eq_pad hb k n hk hn]
  simp [output.padded, output.digits, output.bytes, String.length, byte]

/-- `ss << n` in base `b` with no width: the digits. -/
theorem padded_zero (b n : Nat) : output.padded 48#8 0 (output.digits b false n) = digits b n := by
  simp [output.padded, output.digits, output.bytes, digits]

theorem fixedDigits_length (b : Nat) : ∀ k n, (Dec.fixedDigits b k n).length = k
  | 0, _ => rfl
  | k + 1, n => by simp [Dec.fixedDigits, fixedDigits_length b k]

theorem flatten_len_le {α : Type} (K : Nat) : ∀ L : List (List α), (∀ x ∈ L, x.length ≤ K) →
    L.flatten.length ≤ L.length * K
  | [], _ => by simp
  | x :: L, h => by
    have := flatten_len_le K L (fun y hy => h y (by simp [hy]))
    have := h x (by simp)
    simp only [List.flatten_cons, List.length_append, List.length_cons, Nat.succ_mul]
    cxx_omega

/-- The parts in groups of `k` digits of `b`, the last without leading zeros, read back to front. -/
theorem groups_digits {b k : Nat} (hb : 1 < b) (gs : List Nat) (v : Nat) (hgs : ∀ g ∈ gs, g < b ^ k) (hv0 : 0 < v)
    (hvk : v < b ^ k) :
    ((gs.map fun g => fixedBytes b k g) ++ [digits b v]).reverse.flatten =
      digits b (ToString10Proofs.lval (b ^ k) (gs ++ [v])) := by
  rw [show digits b (ToString10Proofs.lval (b ^ k) (gs ++ [v])) =
    (Nat.toDigits b (ToString10Proofs.lval (b ^ k) (gs ++ [v]))).map byte from rfl,
    Dec.toDigits_groups hb k (gs ++ [v]) (by simp) (fun g hg => by
    rcases List.mem_append.mp hg with h | h
    · exact hgs g h
    · simp at h; subst h; exact hvk) (by simp; cxx_omega)]
  simp [fixedBytes, digits, List.map_flatten, List.map_reverse, Function.comp_def, byte]

/-- The sign character `merge_converted_parts` writes. -/
theorem sign_chars {xs : List (BitVec W)} {s : BitVec 8} (hw : WellFormed xs s) (hne : xs ≠ []) :
    (if s = 1#8 then [45#8] else []) = (if toInt xs s < 0 then [45#8] else ([] : List (BitVec 8))) := by
  have hp : 0 < value xs := Nat.pos_of_ne_zero fun e => hne ((eq_nil_iff_val_eq_zero xs hw.1).mpr e)
  rcases hw.2.2 with h | h <;> subst h <;> simp [toInt] <;> cxx_omega

/-- The size `reserve` asks for in `merge_converted_parts`: below `2^61` for fewer than `2^52` parts of at most 64
characters. -/
theorem reserve_lt (n : Nat) (c : BitVec 64) (hc : c.toNat ≤ 64) (hn : n < 2 ^ 52) :
    ((BitVec.ofNat 64 n * c) + 1#64).toNat < 2 ^ 61 := by
  have h1 : n * c.toNat ≤ n * 64 := Nat.mul_le_mul_left _ hc
  rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show n < 2 ^ 64 by cxx_omega),
    Nat.mod_eq_of_lt (show n * c.toNat < 2 ^ 64 by cxx_omega)]
  simp only [BitVec.toNat_ofNat]
  cxx_omega

theorem lval_val : ∀ xs : List (BitVec W), ToString10Proofs.lval (2 ^ W) (xs.map BitVec.toNat) = value xs
  | [] => rfl
  | x :: t => by simp [ToString10Proofs.lval, value, lval_val t]

/-! ### `merge_converted_parts` -/

theorem arrayAt_prefix {m : Mem} {p : Ptr} {l₁ l₂ : List (BitVec 8)} (h : arrayAt m p (l₁ ++ l₂)) : arrayAt m p l₁ := by
  obtain ⟨b, pre, i, es, hp, hr, hl, he⟩ := h
  refine ⟨b, pre, i, es, hp, hr, by simp at hl; cxx_omega, fun k hk => ?_⟩
  have := he k (by simp; cxx_omega)
  rwa [List.getElem_append_left hk] at this

theorem flatten_drop_len {α : Type} (ss : List (List α)) (j : Nat) :
    ((ss.drop j).reverse.flatten).length ≤ ss.flatten.length := by
  have : (ss.map List.length).sum = ((ss.map List.length).take j).sum + ((ss.map List.length).drop j).sum := by
    rw [← List.sum_append, List.take_append_drop]
  simp only [List.length_flatten, List.map_reverse, List.sum_reverse, List.map_drop]
  cxx_omega

theorem drop_pred_flatten {α : Type} (ss : List (List α)) (k : Nat) (hk0 : 0 < k) (hk : k ≤ ss.length) :
    (ss.drop (k - 1)).reverse.flatten = (ss.drop k).reverse.flatten ++ ss[k - 1] := by
  rw [List.drop_eq_getElem_cons (show k - 1 < ss.length by cxx_omega), Nat.sub_add_cancel hk0]
  simp

/-- The index of the element the reverse iterator in block `I` is based on. -/
def itIdx (I : Nat) (mc : Mem) : Nat :=
  match mc.read (.loc I []) with
  | some (.struct [.ptr (.loc _ [k])]) => k
  | _ => 0

/-- `&a[i] == &a[j]` for two positions of the array in block `b`, each an element or one past the last. -/
theorem wp_ptrEq_elem {m : Mem} {b : Nat} {es : List Val} (hread : m.read (.loc b []) = some (.array es))
    (i j : Nat) (hi : i ≤ es.length) (hj : j ≤ es.length) (Q : Bool → Mem → Prop) (E : Exn → Mem → Prop) :
    wp (Cxx.ptrEq (.loc b [i]) (.loc b [j])) Q E m ↔ Q (decide (i = j)) m := by
  by_cases hij : i = j
  · subst hij; simp
  · have h1 : ¬es.length < i := by cxx_omega
    have h2 : ¬es.length < j := by cxx_omega
    have hp : Path.part [i] [j] = ([], [i], [j]) := by simpa using Path.part_append_ne [] hij
    unfold wp Cxx.ptrEq
    simp only [Ptr.loc.injEq, true_and, List.cons.injEq, and_true, hij, ite_false, hread, ne_eq,
      not_true_eq_false, hp, Val.get_nil, h1, h2, or_self, decide_false]
    simp [Val.passesEndAt_nil]

theorem itIdx_eq {I B k : Nat} {mc : Mem} (h : mc.read (.loc I []) = some (.struct [.ptr (.loc B [k])])) :
    itIdx I mc = k := by
  simp [itIdx, h]

/-- The loop of `merge_converted_parts` with the iterator at `B[k]`: the parts after `k` are in the result. -/
def MergeInv (m : Mem) (B : Nat) (ss : List (List (BitVec 8))) (rb : Nat) (rp : List Nat) (pre : List (BitVec 8))
    (I : Nat) (mc : Mem) : Prop :=
  ∃ k, k ≤ ss.length ∧ ToString10Proofs.Building m rb rp (pre ++ (ss.drop k).reverse.flatten) mc ∧
    mc.read (.loc I []) = some (.struct [.ptr (.loc B [k])]) ∧ I < mc.next ∧
    (∀ d c, stringData mc (.loc rb rp) d → d.block = some c → c ≠ I)

/-- The parts vector stays while the blocks of `m` other than the result's keep their values. -/
theorem vec_of_frame {P B rb : Nat} {pp sbs : List Nat} {ss : List (List (BitVec 8))} {m : Mem} (hwf : m.wf)
    (hv : stringVectorAt 64 m (.loc P pp) sbs ss) (hd : vectorData m (.loc P pp) (.loc B [0])) (hrP : rb ≠ P)
    (hrB : rb ≠ B) (hrs : rb ∉ sbs) (X : Mem) (hX : ∀ b, b < m.next → b ≠ rb → X.val b = m.val b) :
    stringVectorAt 64 X (.loc P pp) sbs ss ∧ vectorData X (.loc P pp) (.loc B [0]) ∧ X.val B = m.val B := by
  have hPm : P < m.next := by obtain ⟨_, _, he, h⟩ := vectorAt_blk_lt hv.1 hwf; simp at he; cxx_omega
  have hBm : B < m.next := vectorData_blk_lt hv.1 hd hwf B rfl
  have hsbm : ∀ b ∈ sbs, b < m.next := fun b hb => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
    exact Mem.blk_lt_of_val hwf (hv.2.2.2 j hj (by rw [← hv.2.1]; exact hj)).1
  exact ⟨stringVectorAt_frame hv hd (fun b hb => by
    rcases hb with hb | hb | hb
    · simp [Ptr.block] at hb; subst hb; exact hX _ hPm (Ne.symm hrP)
    · simp [Ptr.block] at hb; subst hb; exact hX _ hBm (Ne.symm hrB)
    · exact hX b (hsbm b hb) (fun e => hrs (e ▸ hb))),
    (vectorData_iff (hX _ hPm (Ne.symm hrP)) _ _).2 hd, hX _ hBm (Ne.symm hrB)⟩

set_option maxHeartbeats 4000000 in
theorem merge_loop (P : Nat) (pp : List Nat) (B : Nat) (sbs : List Nat) (ss : List (List (BitVec 8))) (rb : Nat)
    (rp : List Nat) (pre : List (BitVec 8)) (I : Nat) (m : Mem) (hwf : m.wf)
    (hv : stringVectorAt 64 m (.loc P pp) sbs ss) (hd : vectorData m (.loc P pp) (.loc B [0]))
    (hn : 0 < ss.length) (hrbm : rb < m.next) (hrP : rb ≠ P)
    (hrB : rb ≠ B) (hrs : rb ∉ sbs) (hI : m.next ≤ I) (hlen : pre.length + ss.flatten.length < 2 ^ 63)
    (mc : Mem) (h0 : MergeInv m B ss rb rp pre I mc) (Q : PUnit → Mem → Prop) (E : Exn → Mem → Prop)
    (hQ : ∀ M, ToString10Proofs.Building m rb rp (pre ++ ss.reverse.flatten) M → MergeInv m B ss rb rp pre I M →
      Q () M) :
    wp (forIn forever PUnit.unit fun _ _ => do
      -- The reverse iterator's indeterminate struct (its `CppClass` name depends on the standard library).
      let __t5 ← alloc (.struct [Val.indeterminate])
      let __t6 ← vector.begin_ 64 (Ptr.loc P pp)
      reverse_iterator.ctor __t5 __t6
      let __t7 ← reverse_iterator.ne (Ptr.loc I []) __t5
      free __t5
      if __t7 = false then pure (ForInStep.done PUnit.unit)
        else do
          let __t9 ← string.end_ 64 (Ptr.loc rb rp)
          let __t8 ← alloc (Storable.toVal __t9)
          let __t10 ← load __t8
          let __t11 ← reverse_iterator.deref (Ptr.loc I [])
          checkObject __t11
          let __t12 ← string.begin_ 64 __t11
          let __t13 ← reverse_iterator.deref (Ptr.loc I [])
          checkObject __t13
          let __t14 ← string.end_ 64 __t13
          let _ ← string.insert_range 64 (Ptr.loc rb rp) __t10 __t12 __t14
          free __t8
          let _ ← reverse_iterator.increment (Ptr.loc I [])
          pure (ForInStep.yield PUnit.unit)) Q E mc := by
  apply wp_forever _ _ (fun _ mc => MergeInv m B ss rb rp pre I mc) (fun _ mc => itIdx I mc) _ _ _ h0
  rintro _ mc ⟨k, hk, hB, hit, hIn, hrI⟩
  have hB0 := hB
  obtain ⟨hS, hfresh, hfr0, hwfc, hn0⟩ := hB
  have hPm : P < m.next := by obtain ⟨_, _, he, h⟩ := vectorAt_blk_lt hv.1 hwf; simp at he; cxx_omega
  have hBm : B < m.next := vectorData_blk_lt hv.1 hd hwf B rfl
  have hsbm : ∀ b ∈ sbs, b < m.next := fun b hb => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
    exact Mem.blk_lt_of_val hwf (hv.2.2.2 j hj (by rw [← hv.2.1]; exact hj)).1
  have hvc : stringVectorAt 64 mc (.loc P pp) sbs ss := stringVectorAt_frame hv hd (fun b hb => by
    rcases hb with hb | hb | hb
    · simp [Ptr.block] at hb; subst hb; exact hfr0 _ hPm (Ne.symm hrP)
    · simp [Ptr.block] at hb; subst hb; exact hfr0 _ hBm (Ne.symm hrB)
    · exact hfr0 b (hsbm b hb) (fun e => hrs (e ▸ hb)))
  have hvX : ∀ X : Mem, (∀ b, b < m.next → b ≠ rb → X.val b = m.val b) →
      stringVectorAt 64 X (.loc P pp) sbs ss ∧ vectorData X (.loc P pp) (.loc B [0]) ∧ X.val B = m.val B :=
    fun X hX => ⟨stringVectorAt_frame hv hd (fun b hb => by
      rcases hb with hb | hb | hb
      · simp [Ptr.block] at hb; subst hb; exact hX _ hPm (Ne.symm hrP)
      · simp [Ptr.block] at hb; subst hb; exact hX _ hBm (Ne.symm hrB)
      · exact hX b (hsbm b hb) (fun e => hrs (e ▸ hb))),
      (vectorData_iff (hX _ hPm (Ne.symm hrP)) _ _).2 hd, hX _ hBm (Ne.symm hrB)⟩
  obtain ⟨hvm, -, hBv⟩ := hvX m (fun _ _ _ => rfl)
  obtain ⟨B', hB', -, hBarr⟩ := stringVectorAt_storage hvm hd (by cxx_omega)
  cases hB'
  cxx_vcgen
  -- `parts.rbegin()` in `__t5`
  have hA : ∀ b, b < mc.next → (mc.allocate (.struct [Val.indeterminate])).val b =
      mc.val b := alloc_val _ _
  have hBA := ToString10Proofs.building_frame hB0 (Mem.wf_allocate hwfc _) (by simp) hA
  obtain ⟨-, hdA, -⟩ := hvX _ hBA.2.2.1
  refine wp_vector_begin (hvX _ hBA.2.2.1).1.1 _ _ (fun d1 hd1 => ?_)
  obtain rfl := vectorData_unique hd1 hdA
  refine wp_reverse_iterator_ctor (by simp [Mem.read_loc, Mem.val_allocate]; exact rfl) _ _
    (fun A1 hr1 hcA1 => ?_)
  obtain ⟨hf1, hwf1, hn1, _, _⟩ := hcA1
  have hf1' : ∀ b, b < mc.next → A1.val b = mc.val b := fun b hb => by
    rw [hf1 b (by simp [Ptr.block]; cxx_omega), hA b hb]
  have hit1 : A1.read (.loc I []) = some (.struct [.ptr (.loc B [k])]) := by
    rw [Mem.read_of_val_eq (hf1' I hIn)]; exact hit
  rw [wp_reverse_iterator_ne hit1 hr1]
  -- `it != parts.rend()` compares `&parts[k]` with `&parts[0]` in the live array of the parts.
  have hB1 : A1.read (.loc B []) = some (.array (stringObjects 64 sbs ss)) := by
    rw [Mem.read_loc, hf1' B (by cxx_omega), hfr0 _ hBm (Ne.symm hrB), hBarr]; rfl
  rw [wp_ptrEq_elem hB1 k 0 (by rw [stringObjects_length hv.2.1]; exact hk) (Nat.zero_le _)]
  have hwfA1 := hwf1 (Mem.wf_allocate hwfc _)
  simp only [Mem.allocate_next] at hn1
  have hwfD : (A1.deallocate mc.next).wf := Mem.wf_deallocate hwfA1 (by cxx_omega)
  have hBD := ToString10Proofs.building_frame hB0 hwfD (by rw [Mem.deallocate_next]; cxx_omega) (fun b hb => by
    rw [Mem.val_deallocate_ne (by cxx_omega), hf1' b hb])
  have hitD : (A1.deallocate mc.next).read (.loc I []) = some (.struct [.ptr (.loc B [k])]) := by
    rw [Mem.read_of_val_eq (Mem.val_deallocate_ne (by cxx_omega))]; exact hit1
  refine ⟨Mem.val_isSome_of_read hr1, fun hdone => ?_, fun hcont => ?_⟩
  · -- `it == parts.rend()`: all parts are in the result.
    have hk0 : k = 0 := by simpa using hdone
    subst hk0
    refine hQ _ (by simpa using hBD) ⟨0, Nat.zero_le _, hBD, hitD, by simp; cxx_omega, fun d c hd hc => ?_⟩
    exact hrI d c ((stringData_of_val (by
      rw [Mem.val_deallocate_ne (by cxx_omega), hf1' rb (by cxx_omega)])).mp hd) hc
  · have hk0 : k ≠ 0 := by simpa using hcont
    generalize hD : A1.deallocate mc.next = D at hwfD hBD hitD
    have hDn : D.next = mc.next + 1 := by rw [← hD, Mem.deallocate_next]; cxx_omega
    -- `result.end()` into `__t8`
    refine wp_string_end hBD.1 _ _ (fun dr hdr => ?_)
    refine ⟨_, by simp [Mem.read_loc, Mem.val_allocate]; rfl, _, Storable.ofVal_toVal _, ?_⟩
    have hA2 : ∀ b, b < D.next → (D.allocate (Storable.toVal (dr.offset
        (pre ++ (List.drop k ss).reverse.flatten).length))).val b = D.val b := alloc_val _ _
    have hB2 := ToString10Proofs.building_frame hBD (Mem.wf_allocate hwfD _) (by simp) hA2
    have hT8 : ((D.allocate (Storable.toVal (dr.offset (pre ++ (List.drop k ss).reverse.flatten).length))).val
      D.next).isSome = true := by simp [Mem.val_allocate]
    have hD2n : (D.allocate (Storable.toVal (dr.offset (pre ++ (List.drop k ss).reverse.flatten).length))).next =
      D.next + 1 := by simp
    generalize D.allocate (Storable.toVal (dr.offset (pre ++ (List.drop k ss).reverse.flatten).length)) = D2
      at hA2 hB2 hT8 hD2n ⊢
    have hwf2 := hB2.2.2.2.1
    obtain ⟨hv2, hd2, hBv2⟩ := hvX D2 hB2.2.2.1
    have hit2 : D2.read (.loc I []) = some (.struct [.ptr (.loc B [k])]) := by
      rw [Mem.read_of_val_eq (hA2 I (by cxx_omega))]; exact hitD
    have harr2 : D2.read (.loc B []) = some (.array (stringObjects 64 sbs ss)) := by
      rw [Mem.read_loc, hBv2, hBarr]; rfl
    have hkl : k ≤ (stringObjects 64 sbs ss).length := by rw [stringObjects_length hv.2.1]; exact hk
    have hsp : (Ptr.loc B [k]).split = some (B, [], k) := rfl
    -- `*it`: the part `k - 1`
    rw [wp_reverse_iterator_deref hit2 hsp harr2 (by cxx_omega) hkl]
    obtain ⟨hel, hel'⟩ := stringVectorAt_elem hv2 hd2 (k - 1) (by cxx_omega)
    rw [loc_offset] at hel hel'
    simp only [List.nil_append]
    refine ⟨let ⟨_, hr, _⟩ := hel; ⟨_, hr⟩, wp_string_begin hel _ _ (fun e1 he1 => ?_)⟩
    rw [wp_reverse_iterator_deref hit2 hsp harr2 (by cxx_omega) hkl]
    simp only [List.nil_append]
    refine ⟨let ⟨_, hr, _⟩ := hel; ⟨_, hr⟩, wp_string_end hel _ _ (fun e2 he2 => ?_)⟩
    obtain rfl := stringData_unique he2 he1
    have hdr2 : stringData D2 (.loc rb rp) dr := (stringData_of_val (hA2 rb (by cxx_omega))).mpr hdr
    -- the result storage in `D2` is the one in `mc`
    have hrv2 : D2.val rb = mc.val rb := by
      rw [hA2 rb (by cxx_omega), ← hD, Mem.val_deallocate_ne (by cxx_omega), hf1' rb (by cxx_omega)]
    have hst2 : ∀ c, dr.block = some c → c ≠ I ∧ c < D.next := fun c hc => by
      have hdm : stringData mc (.loc rb rp) dr := (stringData_of_val hrv2).mp hdr2
      obtain ⟨b0, hb0, hv0⟩ := stringAt_data hS
      rw [stringData_unique hdm hb0] at hc; simp [Ptr.block] at hc; subst hc
      exact ⟨hrI _ _ hb0 rfl, by have := Mem.blk_lt_of_val hwfc hv0; cxx_omega⟩
    have hcl : (pre ++ (List.drop k ss).reverse.flatten).length + ss[k - 1].length < 2 ^ 64 := by
      have h1 := flatten_drop_len ss (k - 1)
      rw [drop_pred_flatten ss k (by cxx_omega) hk] at h1
      simp only [List.length_append] at h1 ⊢
      cxx_omega
    -- `result.insert(result.end(), it->begin(), it->end())`
    refine wp_string_insert_range hB2.1 hwf2 hdr2 (i := (pre ++ (List.drop k ss).reverse.flatten).length)
      (Nat.le_refl _) (by simp [List.length_flatten, List.map_reverse, List.sum_reverse, List.map_drop])
      (fun _ => arrayAt_prefix (stringAt_arrayAt hel he2)) rfl hcl _ _
      (fun M5 d5 hs5 hd5 hkM5 hold5 hfresh5 hpath5 => ?_)
    have hwf5 := hkM5.wf
    have hn5 := hkM5.next_le
    have hfr5 := hkM5.val₂
    simp only [List.take_length, List.drop_length, List.append_nil] at hs5
    have hB5 := ToString10Proofs.building_append hB2 hs5 hwf5 hn5 hfr5 hfresh5
    rw [List.append_assoc, ← drop_pred_flatten ss k (by cxx_omega) hk] at hB5
    have hf5 : ∀ c, c < D2.next → c ≠ rb → (∀ c', dr.block = some c' → c' ≠ c) → M5.val c = D2.val c :=
      fun c h1 h2 h3 => hfr5 c h1 (by simp [Ptr.block]; cxx_omega) (fun d hd e => by
        rw [stringData_unique hd hdr2] at e; exact h3 c e rfl)
    refine ⟨by rw [hf5 _ (by cxx_omega) (by cxx_omega) (fun c' hc' e => by have := (hst2 c' hc').2; cxx_omega)]; exact hT8, ?_⟩
    have hwf6 : (M5.deallocate D.next).wf := Mem.wf_deallocate hwf5 (by cxx_omega)
    have hst5 : ∀ d c, stringData M5 (.loc rb rp) d → d.block = some c → D2.next ≤ c := hfresh5
    have hB6 := ToString10Proofs.building_keep hB5 hwf6 (by rw [Mem.deallocate_next]; exact Nat.le_refl _)
      (fun b hb _ => Mem.val_deallocate_ne (by cxx_omega))
      (Mem.val_deallocate_ne (by cxx_omega))
      (fun d c hd hc => Mem.val_deallocate_ne (by have := hst5 d c hd hc; cxx_omega))
    generalize hM6 : M5.deallocate D.next = M6 at hwf6 hB6
    have hv6 : ∀ c, c ≠ D.next → M6.val c = M5.val c := fun c hc => by
      rw [← hM6]; exact Mem.val_deallocate_ne hc
    have hit6 : M6.read (.loc I []) = some (.struct [.ptr (.loc B [k])]) := by
      rw [Mem.read_of_val_eq (hv6 I (by cxx_omega)), Mem.read_of_val_eq (hf5 I (by cxx_omega) (by cxx_omega)
        (fun c' hc' e => (hst2 c' hc').1 e))]
      exact hit2
    have harr6 : M6.read (.loc B []) = some (.array (stringObjects 64 sbs ss)) := by
      rw [Mem.read_loc, hB6.2.2.1 B hBm (Ne.symm hrB), hBarr]; rfl
    -- `++it`
    refine wp_reverse_iterator_increment hit6 hsp harr6 (by cxx_omega) hkl _ _ (fun M7 hr7 hcM7 => ?_)
    obtain ⟨hf7, hwf7, hn7, _, _⟩ := hcM7
    simp only [List.nil_append] at hr7
    have hf7' : ∀ c, c ≠ I → M7.val c = M6.val c := fun c hc => hf7 c (by simp [Ptr.block]; cxx_omega)
    have hrv7 : M7.val rb = M5.val rb := by rw [hf7' rb (by cxx_omega), hv6 rb (by cxx_omega)]
    have hst7 : ∀ d c, stringData M7 (.loc rb rp) d → d.block = some c → D2.next ≤ c := fun d c hd hc =>
      hst5 d c ((stringData_of_val hrv7).mp hd) hc
    have hB7 := ToString10Proofs.building_keep hB6 (hwf7 hwf6) (by cxx_omega) (fun b hb _ => hf7' b (by cxx_omega))
      (hf7' rb (by cxx_omega)) (fun d c hd hc => hf7' c (by
        have := hst5 d c ((stringData_of_val (hv6 rb (by cxx_omega))).mp hd) hc; cxx_omega))
    refine ⟨⟨k - 1, by cxx_omega, hB7, hr7, by rw [hn7, ← hM6, Mem.deallocate_next]; cxx_omega,
      fun d c hd hc => by
      have := hst7 d c hd hc; cxx_omega⟩, by rw [itIdx_eq hr7, itIdx_eq hit]; cxx_omega⟩

/-- `merge_loop` with `it != parts.rend()` compiled as `!(it == parts.rend())`, as libstdc++ emits it. -/
theorem merge_loop_eq (P : Nat) (pp : List Nat) (B : Nat) (sbs : List Nat) (ss : List (List (BitVec 8))) (rb : Nat)
    (rp : List Nat) (pre : List (BitVec 8)) (I : Nat) (m : Mem) (hwf : m.wf)
    (hv : stringVectorAt 64 m (.loc P pp) sbs ss) (hd : vectorData m (.loc P pp) (.loc B [0]))
    (hn : 0 < ss.length) (hrbm : rb < m.next) (hrP : rb ≠ P)
    (hrB : rb ≠ B) (hrs : rb ∉ sbs) (hI : m.next ≤ I) (hlen : pre.length + ss.flatten.length < 2 ^ 63)
    (mc : Mem) (h0 : MergeInv m B ss rb rp pre I mc) (Q : PUnit → Mem → Prop) (E : Exn → Mem → Prop)
    (hQ : ∀ M, ToString10Proofs.Building m rb rp (pre ++ ss.reverse.flatten) M → MergeInv m B ss rb rp pre I M →
      Q () M) :
    wp (forIn forever PUnit.unit fun _ _ => do
      let __t5 ← alloc (.struct [Val.indeterminate])
      let __t6 ← vector.begin_ 64 (Ptr.loc P pp)
      reverse_iterator.ctor __t5 __t6
      let __t7 ← reverse_iterator.eq (Ptr.loc I []) __t5
      free __t5
      if (!__t7) = false then pure (ForInStep.done PUnit.unit)
        else do
          let __t9 ← string.end_ 64 (Ptr.loc rb rp)
          let __t8 ← alloc (Storable.toVal __t9)
          let __t10 ← load __t8
          let __t11 ← reverse_iterator.deref (Ptr.loc I [])
          checkObject __t11
          let __t12 ← string.begin_ 64 __t11
          let __t13 ← reverse_iterator.deref (Ptr.loc I [])
          checkObject __t13
          let __t14 ← string.end_ 64 __t13
          let _ ← string.insert_range 64 (Ptr.loc rb rp) __t10 __t12 __t14
          free __t8
          let _ ← reverse_iterator.increment (Ptr.loc I [])
          pure (ForInStep.yield PUnit.unit)) Q E mc := by
  have h := merge_loop P pp B sbs ss rb rp pre I m hwf hv hd hn hrbm hrP hrB hrs hI hlen mc h0 Q E hQ
  simp only [reverse_iterator.ne, bind_assoc, pure_bind] at h
  exact h

/-- **`merge_converted_parts(result_parts, K, sign)`** on a vector of strings `ss` into the string at `ret`: a `-` for a
negative `sign`, then the parts from the last to the first. -/
theorem merge_correct (P : Nat) (pp : List Nat) (sbs : List Nat) (ss : List (List (BitVec 8))) (k : BitVec 32)
    (sg : BitVec 8) (rb : Nat) (rp : List Nat) (old : Val) (m : Mem) (hwf : m.wf)
    (hv : stringVectorAt 64 m (.loc P pp) sbs ss) (hn : 0 < ss.length) (hold : m.read (.loc rb rp) = some old)
    (hrP : rb ≠ P) (hrd : ∀ d, vectorData m (.loc P pp) d → d.block ≠ some rb) (hrs : rb ∉ sbs)
    (hres : ((BitVec.ofNat 64 ss.length * BitVec.signExtend 64 k) + 1#64).toNat < 2 ^ 61)
    (hlen : ss.flatten.length + 1 < 2 ^ 63) :
    wpOk (Cpp.yabil.bigint.impl.anonymous.merge_converted_parts (.loc P pp) k sg (.loc rb rp)) (fun _ m' =>
      ToString10Proofs.Building m rb rp ((if sg = 1#8 then [45#8] else []) ++ ss.reverse.flatten) m') m := by
  have hrbm : rb < m.next := Mem.blk_lt_of_read hwf hold
  obtain ⟨d0, hd0⟩ := vectorAt_data hv.1
  obtain ⟨B, rfl, -, -⟩ := stringVectorAt_storage hv hd0 hn
  have hrB : rb ≠ B := fun e => hrd _ hd0 (by simp [Ptr.block, e])
  unfold Cpp.yabil.bigint.impl.anonymous.merge_converted_parts
  cxx_vcgen
  -- `std::string result; result.reserve(...)`
  refine wp_string_ctor hwf hold _ _ (fun m1 hs1 hkm1 hfresh1 _ => ?_)
  have hwf1 := hkm1.wf
  have hn1 := hkm1.next_le
  have hfr1 := hkm1.val
  have hB1 : ToString10Proofs.Building m rb rp [] m1 :=
    ⟨hs1, hfresh1, fun b hb hne => hfr1 b hb (by simp [Ptr.block]; cxx_omega), hwf1, hn1⟩
  rw [wp_stringVector_size (vec_of_frame hwf hv hd0 hrP hrB hrs m1 hB1.2.2.1).1]
  refine wp_string_reserve hs1 hwf1 _ hres _ _ (fun m2 hs2 hkm2 hold2 hfresh2 _ => ?_)
  have hwf2 := hkm2.wf
  have hn2 := hkm2.next_le
  have hfr2 := hkm2.val₂
  have hB2 := ToString10Proofs.building_append hB1 hs2 hwf2 hn2 hfr2 hfresh2
  refine ⟨fun h1 => ?_, fun h0 => ?_⟩
  -- `result += '-'`
  refine wp_string_append_char hs2 hwf2 45#8 (by simp) _ _ (fun m3 hs3 hkm3 hold3 hfresh3 _ => ?_)
  have hwf3 := hkm3.wf
  have hn3 := hkm3.next_le
  have hfr3 := hkm3.val₂
  have hP : ToString10Proofs.Building m rb rp (if sg = 1#8 then [45#8] else []) m3 := by
    have hsg : sg = 1#8 := by simpa using h1
    simpa [hsg] using ToString10Proofs.building_append hB2 hs3 hwf3 hn3 hfr3 hfresh3
  clear hs3 hwf3 hn3 hfr3 hold3 hfresh3
  generalize m3 = M at hP ⊢
  rotate_left
  have hP : ToString10Proofs.Building m rb rp (if sg = 1#8 then [45#8] else []) m2 := by
    have hsg : sg ≠ 1#8 := by simpa using h0
    simpa [hsg] using hB2
  generalize m2 = M at hP ⊢
  -- the iterator `it = parts.rbegin()` at `M.next`, then the loop
  all_goals
    have hwfM := hP.2.2.2.1
    have hmM := hP.2.2.2.2
    have hvA := vec_of_frame hwf hv hd0 hrP hrB hrs
      (M.allocate (.struct [Val.indeterminate]))
      (fun b hb hne => by rw [alloc_val _ _ b (by have := hP.2.2.2.2; cxx_omega)]; exact hP.2.2.1 b hb hne)
    refine wp_vector_end hvA.1.1 _ _ (fun d hd' => ?_)
    obtain rfl := vectorData_unique hd' hvA.2.1
    rw [stringObjects_length hv.2.1, loc_offset]
    refine wp_reverse_iterator_ctor (by simp [Mem.read_loc, Mem.val_allocate]; exact rfl) _ _
      (fun A1 hr1 hcA1 => ?_)
    obtain ⟨hf1, hwf1, hn1, _, _⟩ := hcA1
    have hf1' : ∀ b, b < M.next → A1.val b = M.val b := fun b hb => by
      rw [hf1 b (by simp [Ptr.block]; cxx_omega), alloc_val _ _ b hb]
    simp only [Mem.allocate_next] at hn1
    have hBA := ToString10Proofs.building_frame hP (hwf1 (Mem.wf_allocate hwfM _)) (by cxx_omega) hf1'
    have hlen : (if sg = 1#8 then [45#8] else []).length + ss.flatten.length < 2 ^ 63 := by
      split <;> simp only [List.length_cons, List.length_nil] <;> cxx_omega
    first
      | refine merge_loop P pp B sbs ss rb rp _ M.next m hwf hv hd0 hn hrbm hrP hrB hrs hP.2.2.2.2 hlen A1
          ⟨ss.length, Nat.le_refl _, by simpa using hBA, hr1, by cxx_omega, fun d c hd hc => ?_⟩ _ _
          (fun M' hB' hI' => ?_)
      | refine merge_loop_eq P pp B sbs ss rb rp _ M.next m hwf hv hd0 hn hrbm hrP hrB hrs hP.2.2.2.2 hlen A1
          ⟨ss.length, Nat.le_refl _, by simpa using hBA, hr1, by cxx_omega, fun d c hd hc => ?_⟩ _ _
          (fun M' hB' hI' => ?_)
    · obtain ⟨b0, hb0, hv0⟩ := stringAt_data hP.1
      have hdM := (stringData_of_val (hf1' rb (by have := hP.2.2.2.2; cxx_omega))).mp hd
      rw [stringData_unique hdM hb0] at hc; simp [Ptr.block] at hc; subst hc
      have := Mem.blk_lt_of_val hwfM hv0; cxx_omega
    · obtain ⟨j, -, -, hrI, hIn, hst⟩ := hI'
      exact ⟨Mem.val_isSome_of_read hrI, ToString10Proofs.building_keep hB' (Mem.wf_deallocate hB'.2.2.2.1 hIn)
        (by rw [Mem.deallocate_next]; exact Nat.le_refl _)
        (fun b hb _ => Mem.val_deallocate_ne (by cxx_omega))
        (Mem.val_deallocate_ne (by cxx_omega))
        (fun d c hd hc => Mem.val_deallocate_ne (hst d c hd hc))⟩

/-! ### The parts of `to_string_2`, `to_string_8` and `to_string_16` -/

/-- The parts vector in block `P` holds `ps` in the storages `sbs`: its storage and the strings' storages are blocks
above `P`. -/
def PartsAt (P : Nat) (ps : List (List (BitVec 8))) (sbs : List Nat) (mc : Mem) : Prop :=
  stringVectorAt 64 mc (.loc P []) sbs ps ∧ mc.wf ∧ P < mc.next ∧ (∀ b ∈ sbs, P < b) ∧
    (∀ d c, vectorData mc (.loc P []) d → d.block = some c → P < c)

theorem parts_frame {P : Nat} {M M' : Mem} {ps : List (List (BitVec 8))} {sbs : List Nat} (h : PartsAt P ps sbs M)
    (hwf' : M'.wf) (hn : M.next ≤ M'.next) (hf : ∀ b, b < M.next → P ≤ b → M'.val b = M.val b) :
    PartsAt P ps sbs M' := by
  obtain ⟨hv, hwf, hnM, hsb, hsd⟩ := h
  obtain ⟨d, hd⟩ := vectorAt_data hv.1
  have hsbn : ∀ b ∈ sbs, b < M.next := fun b hb => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
    exact Mem.blk_lt_of_val hwf (hv.2.2.2 j hj (by rw [← hv.2.1]; exact hj)).1
  have hPv : M'.val P = M.val P := hf _ hnM (Nat.le_refl _)
  refine ⟨stringVectorAt_frame hv hd (fun b hb => ?_), hwf', by cxx_omega, hsb,
    fun d' c hd' hc => hsd d' c ((vectorData_iff hPv _ d').1 hd') hc⟩
  rcases hb with hb | hb | hb
  · simp [Ptr.block] at hb; subst hb; exact hPv
  · exact hf b (vectorData_blk_lt hv.1 hd hwf b hb) (by have := hsd d b hd hb; cxx_omega)
  · exact hf b (hsbn b hb) (by have := hsb b hb; cxx_omega)

theorem parts_dealloc {P : Nat} {M : Mem} {ps : List (List (BitVec 8))} {sbs : List Nat} (h : PartsAt P ps sbs M)
    {c : Nat}
    (hc : P < c) (hcM : c < M.next) (hcs : c ∉ sbs) (hcd : ∀ d, vectorData M (.loc P []) d → d.block ≠ some c) :
    PartsAt P ps sbs (M.deallocate c) := by
  obtain ⟨hv, hwf, hnM, hsb, hsd⟩ := h
  obtain ⟨d, hd⟩ := vectorAt_data hv.1
  have hPv : (M.deallocate c).val P = M.val P := Mem.val_deallocate_ne (by cxx_omega)
  refine ⟨stringVectorAt_frame hv hd (fun b hb => ?_), Mem.wf_deallocate hwf hcM, by rw [Mem.deallocate_next]; cxx_omega,
    hsb, fun d' c' hd' hc' => hsd d' c' ((vectorData_iff hPv _ d').1 hd') hc'⟩
  rcases hb with hb | hb | hb
  · simp [Ptr.block] at hb; subst hb; exact hPv
  · exact Mem.val_deallocate_ne (fun e => hcd d hd (e ▸ hb))
  · exact Mem.val_deallocate_ne (fun e => hcs (e ▸ hb))

set_option maxHeartbeats 4000000 in
/-- `std::string t = ss.str(); result_parts.push_back(std::move(t));` and the end of `t`: the parts get the text of
the stream at `SS`; the blocks before other than the parts' keep their values. -/
theorem str_push (P : Nat) (ps : List (List (BitVec 8))) (sbs : List Nat) (X : Mem) (SS : Nat) (hSS : P < SS)
    (hSX : SS < X.next) (T : List (BitVec 8)) (base : Nat) (fill : BitVec 8) (width : Nat)
    (hst : sstreamAt X (.loc SS []) T base fill width) (hP : PartsAt P ps sbs X) (hps : ps.length < 2 ^ 60)
    (K : Mem → Prop) (E1 E2 E3 : Exn → Mem → Prop)
    (hK : ∀ M6 sbs', PartsAt P (ps ++ [T]) sbs' (M6.deallocate X.next) → X.next < M6.next →
      (∀ b, b < X.next → b ≠ P → b ∉ sbs → (∀ d, vectorData X (.loc P []) d → d.block ≠ some b) →
        (M6.deallocate X.next).val b = X.val b) → (∀ b ∈ sbs', b ∈ sbs ∨ X.next ≤ b) →
      (∀ d c, vectorData (M6.deallocate X.next) (.loc P []) d → d.block = some c → c < X.next →
        vectorData X (.loc P []) d) → K M6) :
    wp (sstream.str 64 (.loc X.next []) (.loc SS [])) (fun _ m4 =>
      wp (objectVector.push_back_move 64 CxxTarget.stdImpl (Elem.ofString 64 CxxTarget.stdImpl) (.loc P [])
        (.loc X.next [])) (fun _ m5 => wp (string.dtor 64 (.loc X.next [])) (fun _ m6 =>
          (m6.val X.next).isSome = true ∧ K m6) E1 m5) E2 m4) E3
      (X.allocate CppClass.std.string_i8.indeterminate) := by
  obtain ⟨hv, hwfX, hnX, hsbX, hsdX⟩ := hP
  have hwfA := Mem.wf_allocate hwfX CppClass.std.string_i8.indeterminate
  have hA : ∀ b, b < X.next → (X.allocate CppClass.std.string_i8.indeterminate).val b = X.val b := alloc_val _ _
  have hTl : T.length < 2 ^ 64 := by obtain ⟨_, _, _, h, _⟩ := hst; exact h
  refine wp_sstream_str (sstreamAt_allocate hst hwfX _) hwfA (by simp [Mem.read_loc, Mem.val_allocate]; exact rfl) hTl
    (fun pb pp ob op h1 h2 => by simp at h1 h2; cxx_omega) _ _ (fun m4 hs4 hst4 hkm4 hfresh4 _ => ?_)
  have hwf4 := hkm4.wf
  have hn4 := hkm4.next_le
  have hfr4 := hkm4.val
  simp only [Mem.allocate_next] at hn4 hfr4 hfresh4
  have hf4 : ∀ b, b < X.next → m4.val b = X.val b := fun b hb => by
    rw [hfr4 b (by cxx_omega) (by simp [Ptr.block]; cxx_omega), hA b hb]
  have hsbn : ∀ b ∈ sbs, b < X.next := fun b hb => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
    exact Mem.blk_lt_of_val hwfX (hv.2.2.2 j hj (by rw [← hv.2.1]; exact hj)).1
  have hv4 : stringVectorAt 64 m4 (.loc P []) sbs ps := by
    obtain ⟨d, hd⟩ := vectorAt_data hv.1
    exact stringVectorAt_frame hv hd (fun b hb => by
      rcases hb with hb | hb | hb
      · simp [Ptr.block] at hb; subst hb; exact hf4 _ (by cxx_omega)
      · exact hf4 b (vectorData_blk_lt hv.1 hd hwfX b hb)
      · exact hf4 b (hsbn b hb))
  have hPd : ∀ d, vectorData m4 (.loc P []) d → vectorData X (.loc P []) d := fun d hd =>
    (vectorData_iff (hf4 _ (by cxx_omega)) _ d).1 hd
  refine wp_objectVector_push_back_move_string CxxTarget.stdImpl hv4 hwf4 hs4 (by simp [Ptr.block]; cxx_omega)
    (fun d hd => by
      have hdX := hPd d hd
      intro e
      obtain ⟨c, hc⟩ : ∃ c, d.block = some c := ⟨X.next, by rw [e]; rfl⟩
      have := vectorData_blk_lt hv.1 hdX hwfX c hc
      rw [hc] at e; simp [Ptr.block] at e; cxx_omega)
    (fun e b he hb hmem => by have := hfresh4 e b he hb; have := hsbn b hmem; cxx_omega)
    (by have := CxxTarget.stdImpl.grow_le ps.length ps.length (ps.length + 1)
        simp only [Nat.max_self] at this; cxx_omega) _ _ (fun m5 sbs5 hP5 _ => ?_)
  obtain ⟨hv5, hx5, hwf5, hn5, hsb5, hold5, hxs5, hxd5, hfr5, -, -⟩ := hP5
  refine wp_string_dtor hx5 hwf5 _ _ (fun m6 hkm6 hnone6 hn6 => ?_)
  have hfr6 := hkm6.val_of_next_eq hwf5 hn6
  have hwf6 := hkm6.wf
  obtain ⟨xb, hxb, hxv⟩ := stringAt_data hx5
  have hxb5 := hxs5 _ xb hxb rfl
  have hf6 : ∀ b, b ≠ xb → m6.val b = m5.val b := fun b hb => hfr6 b (fun d hd => by
    rw [stringData_unique hd hxb]; simp [Ptr.block]; exact Ne.symm hb)
  have hT6 : (m6.val X.next).isSome = true := by
    rw [hf6 _ (by cxx_omega)]; obtain ⟨_, hr, _⟩ := hx5; exact Mem.val_isSome_of_read hr
  have hxbn : m4.next ≤ xb := (hxs5 _ xb hxb rfl).1
  have hD : ∀ b, b ≠ X.next → b ≠ xb → (m6.deallocate X.next).val b = m5.val b := fun b h1 h2 => by
    rw [Mem.val_deallocate_ne h1, hf6 b h2]
  have hfr : ∀ b, b < X.next → b ≠ P → b ∉ sbs → (∀ d, vectorData X (.loc P []) d → d.block ≠ some b) →
      (m6.deallocate X.next).val b = X.val b := fun b h1 h2 h3 h4 => by
    rw [hD b (by cxx_omega) (by cxx_omega), hfr5 b (by cxx_omega) (by simp [Ptr.block]; cxx_omega) (by simp [Ptr.block]; cxx_omega)
      (fun d hd => h4 d (hPd d hd)) h3 (fun e he hb => by have := hfresh4 e b he hb; cxx_omega), hf4 b h1]
  refine ⟨hT6, hK m6 sbs5 ⟨?_, Mem.wf_deallocate hwf6 (by cxx_omega), by rw [Mem.deallocate_next]; cxx_omega,
    fun b hb => by rcases hsb5 b hb with h | h; exact hsbX b h; cxx_omega, fun d c hd hc => ?_⟩ (by cxx_omega) hfr
    (fun b hb => by rcases hsb5 b hb with h | h; exact Or.inl h; exact Or.inr (by cxx_omega))
    (fun d c hd hc hcX => hPd d (hold5 d c ((vectorData_iff (hD _ (by cxx_omega) (by cxx_omega)).symm _ d).2 hd) hc
      (by cxx_omega)))⟩
  · obtain ⟨d5, hd5⟩ := vectorAt_data hv5.1
    obtain ⟨c5, rfl, -, hc5⟩ := stringVectorAt_storage hv5 hd5 (by simp)
    have hc5x := ne_of_objects_chars hc5 hxv
    refine stringVectorAt_frame hv5 hd5 (fun b hb => ?_)
    rcases hb with hb | hb | hb
    · simp [Ptr.block] at hb; subst hb; exact hD _ (by cxx_omega) (by cxx_omega)
    · simp [Ptr.block] at hb; subst hb
      exact hD _ (fun e => hxd5 _ hd5 (by simp [Ptr.block, e])) hc5x
    · exact hD b (by rcases hsb5 b hb with h | h <;> (try have := hsbn b h) <;> cxx_omega) (fun e => hxb5.2 (e ▸ hb))
  · have hd5 : vectorData m5 (.loc P []) d :=
      (vectorData_iff (hD _ (by cxx_omega) (by cxx_omega)).symm _ d).2 hd
    by_cases hc4 : c < m4.next
    · exact hsdX d c (hPd d (hold5 d c hd5 hc hc4)) hc
    · cxx_omega

set_option maxHeartbeats 4000000 in
/-- `merge_converted_parts(result_parts, K, sign)` into `ret`, then `~vector` of the parts at `P` and its free: the
result as `Building` from `m0` (before the parts), the blocks below `P` other than `ret`'s keep their values. -/
theorem merge_dtor (P : Nat) (ps : List (List (BitVec 8))) (sbs : List Nat) (K : BitVec 32) (sg : BitVec 8)
    (rb : Nat) (rp : List Nat) (old : Val) (m0 D : Mem) (hP : PartsAt P ps sbs D) (hn : 0 < ps.length)
    (hold : D.read (.loc rb rp) = some old) (hrb : rb < m0.next) (hm0 : m0.next ≤ P)
    (hDm : ∀ b, b < m0.next → b ≠ rb → D.val b = m0.val b)
    (hres : ((BitVec.ofNat 64 ps.length * BitVec.signExtend 64 K) + 1#64).toNat < 2 ^ 61)
    (hlen : ps.flatten.length + 1 < 2 ^ 63) (Kc : Mem → Prop) (E1 E2 : Exn → Mem → Prop)
    (hK : ∀ M, ToString10Proofs.Building m0 rb rp ((if sg = 1#8 then [45#8] else []) ++ ps.reverse.flatten)
      (M.deallocate P) → (∀ b, b < P → b ≠ rb → (M.deallocate P).val b = D.val b) →
      (∀ d c, stringData (M.deallocate P) (.loc rb rp) d → d.block = some c → D.next ≤ c) → Kc M) :
    wp (Cpp.yabil.bigint.impl.anonymous.merge_converted_parts (.loc P []) K sg (.loc rb rp)) (fun _ m' =>
      wp (objectVector.dtor 64 CxxTarget.stdImpl (Elem.ofString 64 CxxTarget.stdImpl) (.loc P []))
        (fun _ m'' => (m''.val P).isSome = true ∧ Kc m'') E2 m') E1 D := by
  obtain ⟨hv, hwfD, hPD, hsb, hsd⟩ := hP
  obtain ⟨d0, hd0⟩ := vectorAt_data hv.1
  refine wp_consequence (fun _ M1 hB1 => ?_) (fun _ _ h => h.elim)
    (merge_correct P [] sbs ps K sg rb rp old D hwfD hv hn hold (by cxx_omega)
      (fun d hd e => by have := hsd d rb hd e; cxx_omega) (fun h => by have := hsb rb h; cxx_omega) hres hlen)
  obtain ⟨hs1, hfresh1, hfr1, hwf1, hn1⟩ := hB1
  have hsbn : ∀ b ∈ sbs, b < D.next := fun b hb => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
    exact Mem.blk_lt_of_val hwfD (hv.2.2.2 j hj (by rw [← hv.2.1]; exact hj)).1
  have hv1 : stringVectorAt 64 M1 (.loc P []) sbs ps := stringVectorAt_frame hv hd0 (fun b hb => by
    rcases hb with hb | hb | hb
    · simp [Ptr.block] at hb; subst hb; exact hfr1 _ hPD (by cxx_omega)
    · exact hfr1 b (vectorData_blk_lt hv.1 hd0 hwfD b hb) (by have := hsd d0 b hd0 hb; cxx_omega)
    · exact hfr1 b (hsbn b hb) (by have := hsb b hb; cxx_omega))
  have hPv : M1.val P = D.val P := hfr1 _ hPD (by cxx_omega)
  refine wp_objectVector_dtor_string CxxTarget.stdImpl hv1 hwf1 _ _ (fun M2 hk2 hnone2 hst2 hn2 => ?_)
  have hf2 := fun b h1 h2 => hk2.val_of_next_eq hwf1 hn2 b ⟨h1, h2⟩
  have hwf2 := hk2.wf
  have hf2' : ∀ b, (P ≤ b → b ∉ sbs ∧ ∀ d, vectorData M1 (.loc P []) d → d.block ≠ some b) → b ≠ P →
      (M2.deallocate P).val b = M1.val b := fun b h1 h2 => by
    rw [Mem.val_deallocate_ne h2]
    by_cases hb : P ≤ b
    · exact hf2 b (h1 hb).1 (h1 hb).2
    · exact hf2 b (fun h => by have := hsb b h; cxx_omega) (fun d hd e => by
        have := hsd d b ((vectorData_iff hPv _ d).1 hd) e; cxx_omega)
  have hlow : ∀ b, b < P → b ≠ rb → (M2.deallocate P).val b = D.val b := fun b h1 h2 => by
    rw [hf2' b (fun h => absurd h (by cxx_omega)) (by cxx_omega), hfr1 b (by cxx_omega) h2]
  have hP2 : M2.val P = M1.val P := hf2 P (fun h => by have := hsb P h; cxx_omega) (fun d hd e => by
    have := hsd d P ((vectorData_iff hPv _ d).1 hd) e; cxx_omega)
  have hrb2 : (M2.deallocate P).val rb = M1.val rb := hf2' rb (fun h => absurd h (by cxx_omega)) (by cxx_omega)
  refine ⟨by rw [hP2, hPv]; obtain ⟨_, _, hr, _⟩ := hv.1; exact Mem.val_isSome_of_read hr, hK M2 ?_ hlow
    (fun d c hd hc => hfresh1 d c ((stringData_of_val hrb2).mp hd) hc)⟩
  have hkc : ∀ b, D.next ≤ b → (M2.deallocate P).val b = M1.val b := fun b hb =>
    hf2' b (fun _ => ⟨fun h => by have := hsbn b h; cxx_omega, fun d hd e => by
      have := vectorData_blk_lt hv.1 ((vectorData_iff hPv _ d).1 hd) hwfD b e; cxx_omega⟩) (by cxx_omega)
  have hB1 : ToString10Proofs.Building m0 rb rp ((if sg = 1#8 then [45#8] else []) ++ ps.reverse.flatten) M1 :=
    ⟨hs1, fun d b hd hb => by have := hfresh1 d b hd hb; cxx_omega,
      fun b hb hne => by rw [hfr1 b (by cxx_omega) hne, hDm b hb hne], hwf1, by cxx_omega⟩
  exact ToString10Proofs.building_keep hB1 (Mem.wf_deallocate hwf2 (by cxx_omega))
    (by rw [Mem.deallocate_next]; cxx_omega)
    (fun b hb _ => hf2' b (fun h => absurd h (by cxx_omega)) (by cxx_omega))
    hrb2 (fun d b hd hb => hkc b (hfresh1 d b hd hb))

/-! ### `to_string_8` -/

open Classical in
/-- The measure of the loop of `to_string_8`: the value of `n`. -/
noncomputable def muN (N : Nat) (mc : Mem) : Nat :=
  if h : ∃ zs : List (BitVec W), vectorAt 64 mc (.loc N [0]) (zs.map Storable.toVal) then value h.choose else 0

theorem muN_eq {N : Nat} {mc : Mem} {zs : List (BitVec W)} (h : vectorAt 64 mc (.loc N [0]) (zs.map Storable.toVal)) :
    muN N mc = value zs := by
  have he : ∃ zs : List (BitVec W), vectorAt 64 mc (.loc N [0]) (zs.map Storable.toVal) := ⟨zs, h⟩
  unfold muN
  rw [dif_pos he, vectorAt_unique_of he.choose_spec h]

/-- The loop of `to_string_8` with `n` at `N` holding `v > 0` and the octal groups `gs` of `|number|` in the parts
vector at `P`: `|number| = gs + 2^(63 |gs|) v`; below `m.next` the blocks keep their values. -/
def Oct8Inv (m : Mem) (X : Nat) (N P : Nat) (mc : Mem) : Prop :=
  ∃ (zs : List (BitVec W)) (gs : List Nat) (sbs : List Nat), bigIntAt mc N [] zs 0 ∧ WellFormed zs 0 ∧ 0 < value zs ∧
    X = ToString10Proofs.lval (2 ^ 63) gs + 2 ^ (63 * gs.length) * value zs ∧ (∀ g ∈ gs, g < 2 ^ 63) ∧
    PartsAt P (gs.map fun g => fixedBytes 8 21 g) sbs mc ∧ (∀ b, b < m.next → mc.val b = m.val b) ∧
    (∀ d c, vectorData mc (.loc N [0]) d → d.block = some c → m.next < c ∧ c < P) ∧ m.next = N ∧ N < P

/-- **`to_string_8(number)`** of a nonzero canonical number: the sign, then the octal digits of `|number|`. -/
theorem to_string_8_correct (nb : Nat) (np : List Nat) (xs : List (BitVec W)) (s : BitVec 8) (rb : Nat)
    (rp : List Nat) (old : Val) (m : Mem) (hwf : m.wf) (hx : bigIntAt m nb np xs s) (hw : WellFormed xs s)
    (hne : xs ≠ []) (hlx : xs.length < 2 ^ 50) (hold : m.read (.loc rb rp) = some old) :
    wpOk (Cpp.yabil.bigint.impl.anonymous.to_string_8 (.loc nb np) (.loc rb rp)) (fun _ m' =>
      ToString10Proofs.Building m rb rp ((if toInt xs s < 0 then [45#8] else []) ++ digits 8 (toInt xs s).natAbs) m')
      m := by
  have hnb : nb < m.next := Mem.blk_lt_of_read hwf hx.2
  have hrbm : rb < m.next := Mem.blk_lt_of_read hwf hold
  have hx0 : 0 < value xs := Nat.pos_of_ne_zero fun e => hne ((eq_nil_iff_val_eq_zero xs hw.1).mpr e)
  unfold Cpp.yabil.bigint.impl.anonymous.to_string_8
  cxx_vcgen
  -- `BigInt n = number.abs()` at `m.next`
  obtain ⟨v0, v1, hBi⟩ := bigint_ind_eq
  refine wp_consequence (fun _ M1 h1 => ?_) (fun _ _ h => h.elim)
    (abs_correct nb np xs s (m.allocate CppClass.yabil.bigint.BigInt.indeterminate) (Mem.wf_allocate hwf _)
      (bigIntAt_frame hx hwf (alloc_val _ _)) (by cxx_omega) m.next [] v0 v1
      (by simp [Mem.read_loc, Mem.val_allocate, hBi]) (fun d hd e => by
        have := vectorData_blk_lt hx.1 ((vectorData_iff (alloc_val _ _ nb hnb) _ d).1 hd) hwf _ e; cxx_omega))
  obtain ⟨zs1, sz1, hZ1, hwZ1, hvZ1, hwf1, hn1, hf1, hs1⟩ := h1
  simp only [Mem.allocate_next] at hn1 hf1 hs1
  have hsz1 : sz1 = 0 := sign_zero_of_nonneg zs1 sz1 hwZ1 (by rw [hvZ1]; exact Int.natCast_nonneg _)
  subst hsz1
  have hvz1 : value zs1 = value xs := by rw [toInt_zero] at hvZ1; exact_mod_cast hvZ1
  have hm1 : ∀ b, b < m.next → M1.val b = m.val b := fun b hb => by
    rw [hf1 b (by cxx_omega) (by cxx_omega), alloc_val _ _ b hb]
  -- `std::vector<std::string> result_parts` at `P = M1.next`: no storage
  simp only [vector.ctor, wp_storeVal]
  refine Limbs.exists_write_fresh (fun m2 hw2 => ?_)
  have hr2 := Mem.read_write_same _ _ _ _ _ hw2
  have hwf2 := Mem.wf_write (Mem.wf_allocate hwf1 _) hw2
  have hn2 : m2.next = M1.next + 1 := by rw [Mem.write_next _ _ _ _ hw2]; simp
  have hm2 : ∀ b, b < M1.next → m2.val b = M1.val b := fun b hb => by
    rw [Mem.val_write_other _ _ _ _ _ _ hw2 (by cxx_omega), alloc_val _ _ b hb]
  have hZ2 := bigIntAt_frame hZ1 hwf1 hm2
  apply wp_forever _ _ (fun _ mc => Oct8Inv m (value xs) m.next M1.next mc) (fun _ mc => muN m.next mc) _ _ _
    ⟨zs1, [], [], hZ2, hwZ1, by cxx_omega, by simp [ToString10Proofs.lval, hvz1], by simp,
      ⟨stringVectorAt_nil (vectorAt_empty_of_read hr2), hwf2, by cxx_omega, by simp,
        fun d c hd hc => by rw [vectorData_null_block hr2 hd] at hc; simp at hc⟩,
      fun b hb => by rw [hm2 b (by cxx_omega), hm1 b hb],
      fun d c hd hc => ⟨by have := hs1 d ((vectorData_iff (hm2 _ (by cxx_omega)) _ d).1 hd) c hc; cxx_omega,
        by have := vectorData_blk_lt hZ1.1 ((vectorData_iff (hm2 _ (by cxx_omega)) _ d).1 hd) hwf1 c hc; cxx_omega⟩,
      rfl, by cxx_omega⟩
  rintro _ mc ⟨zs, gs, sbs, hZ, hwZ, hZp, hX, hgs, hP, hfrc, hsN, -, hNP⟩
  obtain ⟨hv, hwfc, hnc, hsb, hsd⟩ := id hP
  have hzx : value zs ≤ value xs := by
    rw [hX]; exact Nat.le_add_left_of_le (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))
  have hzl : zs.length ≤ xs.length := length_le_of_value_le zs xs hwZ.1 hzx
  simp only [wp_bind]
  -- `n.to<uint64_t>()`, then `n >>= 63`
  refine ConversionProofs.to_uint64_correct _ _ zs 0 mc hZ _ _ ?_
  refine wp_consequence (fun r M3 h3 => ?_) (fun _ _ h => h.elim)
    (shrAssign_correct m.next [] zs 0 63#64 mc hwfc hZ (Or.inl rfl) (by cxx_omega))
  obtain ⟨rfl, zs3, sz3, hZ3, hwZ3, hvZ3, hwf3, hn3, hd3, hf3⟩ := h3
  simp only [show ¬((0 : BitVec 8) = 1) by decide, ite_false] at hvZ3
  have hsz3 : sz3 = 0 := sign_zero_of_nonneg zs3 sz3 hwZ3 (by rw [hvZ3]; exact Int.natCast_nonneg _)
  subst hsz3
  have hvz3 : value zs3 = value zs / 2 ^ 63 := by rw [toInt_zero] at hvZ3; exact_mod_cast hvZ3
  have hNst : ∀ c, StoreIn mc m.next c → m.next < c ∧ c < M1.next := fun c ⟨d, hd, e⟩ => hsN d c hd e
  have hk3 : ∀ b, b < mc.next → M1.next ≤ b → M3.val b = mc.val b := fun b h1 h2 =>
    hf3 b h1 (by cxx_omega) (fun d hd e => by have := hsN d b hd e; cxx_omega)
  have hk3' : ∀ b, b < m.next → M3.val b = mc.val b := fun b hb =>
    hf3 b (by cxx_omega) (by cxx_omega) (fun d hd e => by have := hsN d b hd e; cxx_omega)
  cxx_vcgen
  -- `std::stringstream ss` at `SS = M3.next`, `ss << std::oct << std::setfill('0')`
  refine wp_sstream_ctor (by simp [Mem.read_loc, Mem.val_allocate]; exact rfl) _ _ (fun m4 hs4 hcm4 => ?_)
  obtain ⟨hf4, hwf4, hn4, _, _⟩ := hcm4
  simp only [Mem.allocate_next] at hn4
  have hwf4' := hwf4 (Mem.wf_allocate hwf3 _)
  have hf4' : ∀ b, b < M3.next → m4.val b = M3.val b := fun b hb => by
    rw [hf4 b (by simp [Ptr.block]; cxx_omega), alloc_val _ _ b hb]
  refine wp_output_oct hs4 _ _ (fun m5 hs5 hcm5 => ?_)
  obtain ⟨hf5, hwf5, hn5, _, _⟩ := hcm5
  refine wp_output_setfill hs5 48#8 _ _ (fun m6 hs6 hcm6 => ?_)
  obtain ⟨hf6, hwf6, hn6, _, _⟩ := hcm6
  have hf6' : ∀ b, b < M3.next → m6.val b = M3.val b := fun b hb => by
    rw [hf6 b (by simp [Ptr.block]; cxx_omega), hf5 b (by simp [Ptr.block]; cxx_omega), hf4' b hb]
  have hZ6 : bigIntAt m6 m.next [] zs3 0 := bigIntAt_frame hZ3 hwf3 hf6'
  -- `std::setw(n.is_zero() ? 0 : 21) << remainder_value`
  refine is_zero_correct m.next [] zs3 m6 hZ6.1 _ _ ?_
  refine wp_output_setw hs6 _ _ _ (fun m7 hs7 hcm7 => ?_)
  obtain ⟨hf7, hwf7, hn7, _, _⟩ := hcm7
  have hwd : (if decide (zs3 = []) = true then 0#32 else 21#32).toInt.toNat % 2 ^ 64 = if zs3 = [] then 0 else 21 := by
    by_cases h : zs3 = [] <;> simp [h]
  rw [hwd] at hs7
  have hr : (BitVec.ofNat 64 (value zs) &&& 9223372036854775807#64).toNat = value zs % 2 ^ 63 := by
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, show (9223372036854775807#64).toNat = 2 ^ 63 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd _ (by decide)]
  have hrl : value zs % 2 ^ 63 < 8 ^ 21 := by have := Nat.mod_lt (value zs) (Nat.two_pow_pos 63); cxx_omega
  have hdl := output.digits_length_le false (b := 8) (k := 21) (by decide) (by decide) hrl
  refine wp_output_int false hs7 _ (by
      simp only [List.nil_append, show (8 : Nat) ≠ 10 by decide, ite_false, output.padded_length, hr]
      split <;> cxx_omega) _ _ (fun m8 hs8 hcm8 => ?_)
  obtain ⟨hf8, hwf8, hn8, _, _⟩ := hcm8
  simp only [List.nil_append, show (8 : Nat) ≠ 10 by decide, ite_false, hr] at hs8
  have hwf8' : m8.wf := hwf8 (hwf7 (hwf6 (hwf5 hwf4')))
  have hf8' : ∀ b, b < M3.next → m8.val b = M3.val b := fun b hb => by
    rw [hf8 b (by simp [Ptr.block]; cxx_omega), hf7 b (by simp [Ptr.block]; cxx_omega), hf6' b hb]
  have hn8' : m8.next = M3.next + 1 := by cxx_omega
  have hP8 : PartsAt M1.next (gs.map fun g => fixedBytes 8 21 g) sbs m8 :=
    parts_frame hP hwf8' (by cxx_omega) (fun b hb hPb => by rw [hf8' b (by cxx_omega), hk3 b hb hPb])
  have hgl : gs.length < 2 ^ 51 := by
    have h1 : 2 ^ (63 * gs.length) ≤ value xs := by
      rw [hX]; exact Nat.le_add_left_of_le (Nat.le_mul_of_pos_right _ hZp)
    have h3 : 63 * gs.length < W * xs.length :=
      (Nat.pow_lt_pow_iff_right (by decide)).mp (Nat.lt_of_le_of_lt h1 (Limbs.value_lt xs))
    have : W ≤ 64 := by decide
    have : W * xs.length ≤ 64 * xs.length := Nat.mul_le_mul_right _ this
    cxx_omega
  -- `result_parts.push_back(ss.str())`
  refine str_push M1.next _ sbs m8 M3.next (by cxx_omega) (by cxx_omega) _ _ _ _ hs8 hP8 (by simp; cxx_omega) _ _ _ _
    (fun M6 sbs' hP6 hn6 hfr6 hsb6 hsd6 => ?_)
  have hsbc : ∀ b ∈ sbs, b < mc.next := fun b hb => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
    exact Mem.blk_lt_of_val hwfc (hv.2.2.2 i hi (by rw [← hv.2.1]; exact hi)).1
  have hsdc : ∀ d c, vectorData m8 (.loc M1.next []) d → d.block = some c → c < mc.next := fun d c hd hc =>
    vectorData_blk_lt hv.1 ((vectorData_iff (by rw [hf8' _ (by cxx_omega), hk3 _ (by cxx_omega) (Nat.le_refl _)]) _ d).1 hd)
      hwfc c hc
  have hkeep : ∀ b, b < M1.next → ((M6.deallocate m8.next).deallocate M3.next).val b = M3.val b := fun b hb => by
    rw [Mem.val_deallocate_ne (by cxx_omega), hfr6 b (by cxx_omega) (by cxx_omega)
      (fun h => by have := hsb b h; cxx_omega) (fun d hd e => by have := hP8.2.2.2.2 d b hd e; cxx_omega), hf8' b (by cxx_omega)]
  have hSS6 : (M6.deallocate m8.next).val M3.next = m8.val M3.next := hfr6 _ (by cxx_omega) (by cxx_omega)
    (fun h => by have := hsbc _ h; cxx_omega) (fun d hd e => by have := hsdc d _ hd e; cxx_omega)
  have hPD := parts_dealloc hP6 (c := M3.next) (by cxx_omega) (by rw [Mem.deallocate_next]; cxx_omega)
    (fun h => by rcases hsb6 _ h with h' | h'; have := hsbc _ h'; cxx_omega; cxx_omega)
    (fun d hd e => by have := hsdc d _ (hsd6 d _ hd e (by cxx_omega)) e; cxx_omega)
  have hDn : M1.next < ((M6.deallocate m8.next).deallocate M3.next).next := by
    simp only [Mem.deallocate_next]; cxx_omega
  generalize hD : (M6.deallocate m8.next).deallocate M3.next = D at hkeep hPD hDn ⊢
  obtain ⟨d0, hd0⟩ := vectorAt_data hZ.1
  have hst3 : ∀ d c, vectorData M3 (.loc m.next [0]) d → d.block = some c → m.next < c ∧ c < M1.next :=
    fun d c hd hc => by rw [vectorData_unique hd (hd3 d0 hd0)] at hc; exact hsN d0 c hd0 hc
  have hZD : bigIntAt D m.next [] zs3 0 := bigIntAt_congr hZ3 (hkeep _ (by cxx_omega)) (fun d hd c hc =>
    hkeep c (hst3 d c hd hc).2)
  refine ⟨by rw [hSS6]; obtain ⟨_, _, hr8, _⟩ := hs8; exact Mem.val_isSome_of_read hr8, ?_⟩
  have hfrD : ∀ b, b < m.next → D.val b = m.val b := fun b hb => by
    rw [hkeep b (by cxx_omega), hk3' b hb, hfrc b hb]
  have hdv : value zs = value zs % 2 ^ 63 + 2 ^ 63 * value zs3 := by rw [hvz3]; exact (Nat.mod_add_div _ _).symm
  refine is_zero_correct m.next [] zs3 D hZD.1 _ _ ⟨fun hz => ?_, fun hz => ?_⟩
  · -- `n == 0`: the last group, without leading zeros, then `merge_converted_parts`
    have hz3 : zs3 = [] := by simpa using hz
    subst hz3
    have hzl63 : value zs < 2 ^ 63 := by
      have h0 : value zs / 2 ^ 63 = 0 := by simpa [value] using hvz3.symm
      exact (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos 63)).mp h0
    simp only [ite_true] at hPD
    rw [padded_zero, Nat.mod_eq_of_lt hzl63] at hPD
    have hsg : D.read ((Ptr.loc nb np).field 1) = some (.bv 8 s) := by
      rw [Ptr.field_loc, Mem.read_of_val_eq (hfrD nb hnb)]; exact hx.2
    unfold Cpp.yabil.bigint.BigInt.get_sign
    rw [wp_load]
    refine ⟨_, hsg, s, by simp [ofVal_bv], ?_⟩
    have h8 : (8 : Nat) ^ 21 = 2 ^ 63 := by decide
    have hpl : ∀ x ∈ (gs.map fun g => fixedBytes 8 21 g) ++ [digits 8 (value zs)], x.length ≤ 63 := by
      intro x hx
      rcases List.mem_append.mp hx with h | h
      · obtain ⟨g, -, rfl⟩ := List.mem_map.mp h; simp [fixedBytes, fixedDigits_length]
      · simp at h; subst h; exact ToStringAnyProofs.digits_length_le (by decide) 63 _ (by decide) hzl63
    have hfl := flatten_len_le 63 _ hpl
    simp only [List.length_append, List.length_map, List.length_singleton] at hfl
    -- `merge_converted_parts(result_parts, 21, number.get_sign())`, `~vector`
    refine merge_dtor M1.next _ sbs' 21#32 s rb rp old m D hPD (by simp)
      (by rw [Mem.read_of_val_eq (hfrD rb hrbm)]; exact hold) hrbm (by cxx_omega) (fun b hb _ => hfrD b hb)
      (by rw [show BitVec.signExtend 64 21#32 = 21#64 by decide]
          exact reserve_lt _ _ (by decide) (by simp; cxx_omega)) (by cxx_omega) _ _ _ (fun M hBM hlowM hfrM => ?_)
    have hNst : ∀ d c, vectorData (M.deallocate M1.next) (.loc m.next [0]) d → d.block = some c →
        m.next < c ∧ c < M1.next := fun d c hd hc =>
      hst3 d c ((vectorData_iff (hkeep _ (by cxx_omega)) _ d).1
        ((vectorData_iff (hlowM _ (by cxx_omega) (by cxx_omega)) _ d).1 hd)) hc
    have hNM : bigIntAt (M.deallocate M1.next) m.next [] [] 0 := bigIntAt_congr hZD (hlowM _ (by cxx_omega) (by cxx_omega))
      (fun d hd c hc => by
        have := hst3 d c ((vectorData_iff (hkeep _ (by cxx_omega)) _ d).1 hd) hc
        exact hlowM c (by cxx_omega) (by cxx_omega))
    -- `~BigInt()` of `n`
    refine dtor_free_temp hBM.2.2.2.1 hNM (fun d hd e => by have := hNst d _ hd e; cxx_omega) _ _
      (fun M' hwf' hn' hfr'' => ?_)
    have hfr' : ∀ b, b ≠ m.next → ¬StoreIn (M.deallocate M1.next) m.next b → M'.val b = (M.deallocate M1.next).val b :=
      fun b h1 h2 => hfr'' b h1 (fun d hd e => h2 ⟨d, hd, e⟩)
    have hst' : ∀ c, StoreIn (M.deallocate M1.next) m.next c → c < M1.next := fun c ⟨d, hd, e⟩ =>
      (hNst d c hd e).2
    have htext : (if s = 1#8 then [45#8] else []) ++
        ((gs.map fun g => fixedBytes 8 21 g) ++ [digits 8 (value zs)]).reverse.flatten =
        (if toInt xs s < 0 then [45#8] else []) ++ digits 8 (toInt xs s).natAbs := by
      rw [sign_chars hw hne, groups_digits (by decide) gs (value zs) (fun g hg => h8 ▸ hgs g hg) hZp (h8 ▸ hzl63),
        natAbs_toInt, hX, h8, ToString10Proofs.lval_append_single, ← Nat.pow_mul]
    rw [htext] at hBM
    refine ToString10Proofs.building_keep hBM hwf' (by cxx_omega)
      (fun b hb hne => hfr' b (by cxx_omega) (fun h => by have := hNst _ b h.choose_spec.1 h.choose_spec.2; cxx_omega))
      (hfr' rb (by cxx_omega) (fun h => by have := hNst _ rb h.choose_spec.1 h.choose_spec.2; cxx_omega))
      (fun d c hd hc => hfr' c (by have := hfrM d c hd hc; cxx_omega) (fun h => by
        have := hst' c h; have := hfrM d c hd hc; cxx_omega))
  · -- `n != 0`: another group of 21 octal digits
    have hz3 : zs3 ≠ [] := by simpa using hz
    simp only [hz3, ite_false] at hPD
    rw [padded_digits (by decide) 21 _ (by decide) hrl] at hPD
    have hz3p : 0 < value zs3 := Nat.pos_of_ne_zero fun e => hz3 ((eq_nil_iff_val_eq_zero zs3 hwZ3.1).mpr e)
    refine ⟨⟨zs3, gs ++ [value zs % 2 ^ 63], sbs', hZD, hwZ3, hz3p, ?_, ?_, by simpa using hPD, hfrD, ?_, rfl, hNP⟩, ?_⟩
    · rw [hX, ToString10Proofs.lval_append_single, ← Nat.pow_mul, List.length_append, List.length_singleton,
        Nat.mul_add 63, Nat.mul_one, Nat.pow_add]
      generalize value zs % 2 ^ 63 = r at hdv ⊢
      rw [hdv, Nat.mul_add, ← Nat.mul_assoc]
      cxx_omega
    · intro g hg
      rcases List.mem_append.mp hg with h | h
      · exact hgs g h
      · simp at h; subst h; exact Nat.mod_lt _ (Nat.two_pow_pos 63)
    · intro d c hd hc
      exact hst3 d c ((vectorData_iff (hkeep _ (by cxx_omega)) _ d).1 hd) hc
    · rw [muN_eq hZD.1, muN_eq hZ.1, hvz3]
      exact Nat.div_lt_self hZp (by decide)

/-- **`to_string(number, 8)`** (as `to_string_8_correct`, also for zero): the sign, then the octal digits of
`|number|`. -/
theorem to_string_base8_correct (nb : Nat) (np : List Nat) (xs : List (BitVec W)) (s : BitVec 8) (rb : Nat)
    (rp : List Nat) (os : List Val) (m : Mem) (hwf : m.wf) (hx : bigIntAt m nb np xs s) (hw : WellFormed xs s)
    (hxl : xs.length < 2 ^ 50) (hold : m.read (.loc rb rp) = some (.struct os))
    (hlit : m.read Cpp.string_literal_4907F150260F32CE = some (.array [.bv 8 48, .bv 8 0])) :
    wpOk (Cpp.yabil.bigint.impl.to_string (.loc nb np) (BitVec.ofNat 32 8) (.loc rb rp)) (fun _ m' =>
      ToString10Proofs.Building m rb rp ((if toInt xs s < 0 then [45#8] else []) ++ digits 8 (toInt xs s).natAbs) m')
      m := by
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
    rw [hw.2.1 rfl, show toInt [] (0 : BitVec 8) = 0 from rfl, if_neg (by decide), Int.natAbs_zero,
      digits_of_lt (by cxx_omega : 0 < 8)]
    exact ⟨hs', hfresh', fun c hc hcr => hfr' c hc (by simp [Ptr.block]; cxx_omega), hwf', hn'⟩
  · have hne : BitVec.ofNat 64 xs.length ≠ 0 := fun e => by
      have := congrArg BitVec.toNat e
      rw [toNat_ofNat_lt hl] at this
      exact hxs (List.length_eq_zero_iff.mp (by simpa using this))
    refine ⟨fun h => absurd (by simpa using h) hne, fun _ => ⟨fun h => absurd h (by decide),
      fun _ => ⟨fun _ => ?_, fun h => absurd (by decide) h⟩⟩⟩
    exact to_string_8_correct nb np xs s rb rp _ m hwf hx hw hxs hxl hold

/-- The low `k` digits of `0 < n < b^k`: zeros, then the digits, which start with another character. -/
theorem fixed_split {b : Nat} (hb : 1 < b) (hb16 : b ≤ 16) (k n : Nat) (hk : 0 < k) (hn0 : 0 < n) (hn : n < b ^ k) :
    ∃ z c t, fixedBytes b k n = List.replicate z (48#8) ++ c :: t ∧ c ≠ 48#8 ∧ digits b n = c :: t := by
  obtain ⟨c, t, he, hc⟩ := toDigits_head hb hb16 n hn0
  refine ⟨k - (Nat.toDigits b n).length, byte c, t.map byte, ?_, hc, by simp [digits, he, byte]⟩
  rw [fixedBytes, fixedDigits_eq_pad hb k n hk hn, List.map_append, List.map_replicate, he]
  rfl

theorem set_last {α : Type} (l : List α) (hl : l ≠ []) (x : α) : l.set (l.length - 1) x = l.dropLast ++ [x] := by
  obtain ⟨init, a, rfl⟩ : ∃ init a, l = init ++ [a] :=
    ⟨l.dropLast, l.getLast hl, (List.dropLast_concat_getLast hl).symm⟩
  simp

set_option maxHeartbeats 4000000 in
/-- After the loop of `to_string_2` or `to_string_16`: `result_parts.back().erase(0, find_first_not_of('0'))`, then
`merge_converted_parts` and `~vector`. -/
theorem strip_merge (nb : Nat) (np : List Nat) (xs : List (BitVec W)) (s : BitVec 8) (rb : Nat) (rp : List Nat)
    (old : Val) (m : Mem) (hx : bigIntAt m nb np xs s) (hw : WellFormed xs s) (hne : xs ≠ [])
    (hlx : xs.length < 2 ^ 50) (hold : m.read (.loc rb rp) = some old) (hrbm : rb < m.next) (hnb : nb < m.next)
    {b k : Nat} (hb : 1 < b) (hb16 : b ≤ 16) (hk : 0 < k) (hk64 : k ≤ 64) (hbk : b ^ k = 2 ^ W) (K : BitVec 32)
    (hK : (BitVec.signExtend 64 K).toNat ≤ 64) (sbs : List Nat) (mc : Mem)
    (hP : PartsAt m.next (xs.map fun d => fixedBytes b k d.toNat) sbs mc) (hfrc : ∀ b, b < m.next → mc.val b = m.val b)
    (E1 E2 : Exn → Mem → Prop) :
    wp (vector.back 64 (.loc m.next [])) (fun a m1 =>
      wp (vector.back 64 (.loc m.next [])) (fun a_1 m2 =>
        wp (string.find_first_not_of_char 64 a_1 48#8 0#64) (fun a_2 m3 =>
          wp (string.erase 64 a (0#64) a_2) (fun _ m4 =>
            wp (Cpp.yabil.bigint.BigInt.get_sign (.loc nb np)) (fun a m5 =>
              wp (Cpp.yabil.bigint.impl.anonymous.merge_converted_parts (.loc m.next []) K a (.loc rb rp))
                (fun _ m6 =>
                  wp (objectVector.dtor 64 CxxTarget.stdImpl (Elem.ofString 64 CxxTarget.stdImpl) (.loc m.next []))
                    (fun _ m7 => (m7.val m.next).isSome = true ∧
                      ToString10Proofs.Building m rb rp
                        ((if toInt xs s < 0 then [45#8] else []) ++ digits b (toInt xs s).natAbs)
                        (m7.deallocate m.next)) E2 m6) E1 m5) E1 m4) E1 m3) E1 m2) E1 m1) E1 mc := by
  obtain ⟨hv, hwfc, hnc, hsb, hsd⟩ := hP
  have hn : 0 < xs.length := List.length_pos_iff.mpr hne
  have hlen : (xs.map fun d => fixedBytes b k d.toNat).length = xs.length := by simp
  refine wp_stringVector_back hv (by cxx_omega) _ _ (fun d hd hel => ?_)
  refine wp_stringVector_back hv (by cxx_omega) _ _ (fun d' hd' hel' => ?_)
  obtain rfl := vectorData_unique hd' hd
  -- the last part: `0 < L < b^k`
  have hL0 : xs[xs.length - 1] ≠ 0 := fun h0 => hw.1 (by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by cxx_omega), h0])
  have hL : xs[xs.length - 1].toNat ≠ 0 := fun h => hL0 (BitVec.eq_of_toNat_eq (by simpa using h))
  obtain ⟨z, c, t, hfix, hc, hdig⟩ := fixed_split hb hb16 k _ hk (Nat.pos_of_ne_zero hL)
    (hbk ▸ xs[xs.length - 1].isLt)
  simp only [List.getElem_map, hlen, hfix] at hel'
  simp only [List.length_map]
  rw [show string.find_first_not_of_char 64 = string.scanChar 64 false false from rfl,
    wp_string_scanChar false false hel' 48#8 0#64,
    show string.scan 64 false false (List.replicate z 48#8 ++ c :: t) [48#8] 0#64 = BitVec.ofNat 64 z from
      scan_zeros z c hc t]
  have hzk : z ≤ 64 := by
    have := congrArg List.length hfix
    simp [fixedBytes, fixedDigits_length] at this; cxx_omega
  -- `result_parts.back().erase(0, z)`: the last part without its leading zeros
  refine wp_stringVector_erase hv hwfc hd (xs.length - 1) (by simp; cxx_omega) 0#64 (BitVec.ofNat 64 z) (by simp) _ _
    (fun M1 hv1 hd1 hkM1 hnone1 => ?_)
  have hwf1 := hkM1.wf
  have hn1 := hkM1.next_le
  have hfr1 := hkM1.val₂
  have hpart : List.take (0#64).toNat (List.map (fun d => fixedBytes b k d.toNat) xs)[xs.length - 1] ++
      List.drop ((0#64).toNat + (BitVec.ofNat 64 z).toNat)
        (List.map (fun d => fixedBytes b k d.toNat) xs)[xs.length - 1] = digits b xs[xs.length - 1].toNat := by
    rw [List.getElem_map, hdig]
    simp only [hfix, BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_add, Nat.mod_eq_of_lt (show z < 2 ^ 64 by cxx_omega),
      List.take_zero, List.nil_append]
    simp
  have hset : (List.map (fun d => fixedBytes b k d.toNat) xs).set (xs.length - 1) (digits b xs[xs.length - 1].toNat) =
      xs.dropLast.map (fun d => fixedBytes b k d.toNat) ++ [digits b xs[xs.length - 1].toNat] := by
    have := set_last (List.map (fun d => fixedBytes b k d.toNat) xs) (by simpa using hne)
      (digits b xs[xs.length - 1].toNat)
    simpa [List.map_dropLast] using this
  rw [hpart, hset] at hv1
  have hsdc : ∀ c, d'.block = some c → m.next < c := fun c hc => hsd d' c hd hc
  have hsbk : m.next < sbs[xs.length - 1]'(by rw [hv.2.1]; simp; cxx_omega) := hsb _ (List.getElem_mem _)
  have hfrM1 : ∀ b', b' < m.next → M1.val b' = m.val b' := fun b' hb' => by
    rw [hfr1 b' (by cxx_omega) (fun e => by have := hsdc b' e; cxx_omega) (by cxx_omega), hfrc b' hb']
  have hP1 : PartsAt m.next (xs.dropLast.map (fun d => fixedBytes b k d.toNat) ++ [digits b xs[xs.length - 1].toNat])
      (sbs.set (xs.length - 1) mc.next) M1 :=
    ⟨hv1, hwf1, by cxx_omega, fun b' hb' => by
      rcases List.mem_or_eq_of_mem_set hb' with h | h
      · exact hsb b' h
      · cxx_omega,
      fun d'' c hd'' hc => by rw [vectorData_unique hd'' hd1] at hc; exact hsdc c hc⟩
  -- `number.get_sign()`
  have hsg : M1.read ((Ptr.loc nb np).field 1) = some (.bv 8 s) := by
    rw [Ptr.field_loc, Mem.read_of_val_eq (hfrM1 nb hnb)]; exact hx.2
  unfold Cpp.yabil.bigint.BigInt.get_sign
  rw [wp_load]
  refine ⟨_, hsg, s, by simp [ofVal_bv], ?_⟩
  have hLW : xs[xs.length - 1].toNat < 2 ^ 64 :=
    Nat.lt_of_lt_of_le xs[xs.length - 1].isLt (Nat.pow_le_pow_right (by decide) (by decide))
  have hpl : ∀ x ∈ xs.dropLast.map (fun d => fixedBytes b k d.toNat) ++ [digits b xs[xs.length - 1].toNat],
      x.length ≤ 64 := by
    intro x hx
    rcases List.mem_append.mp hx with h | h
    · obtain ⟨g, -, rfl⟩ := List.mem_map.mp h; simp [fixedBytes, fixedDigits_length]; cxx_omega
    · simp at h; subst h; exact ToStringAnyProofs.digits_length_le (by cxx_omega) 64 _ (by decide) hLW
  have hfl := flatten_len_le 64 _ hpl
  simp only [List.length_append, List.length_map, List.length_singleton, List.length_dropLast] at hfl
  refine merge_dtor m.next _ _ K s rb rp old m M1 hP1 (by simp)
    (by rw [Mem.read_of_val_eq (hfrM1 rb hrbm)]; exact hold) hrbm (Nat.le_refl _) (fun b' hb' _ => hfrM1 b' hb')
    (reserve_lt _ _ hK (by simp; cxx_omega)) (by cxx_omega) _ _ _ (fun M hB _ _ => ?_)
  have htext : (if s = 1#8 then [45#8] else []) ++
      (xs.dropLast.map (fun d => fixedBytes b k d.toNat) ++ [digits b xs[xs.length - 1].toNat]).reverse.flatten =
      (if toInt xs s < 0 then [45#8] else []) ++ digits b (toInt xs s).natAbs := by
    rw [sign_chars hw hne, natAbs_toInt]
    congr 1
    have e1 : xs.dropLast.map (fun d => fixedBytes b k d.toNat) =
        (xs.dropLast.map BitVec.toNat).map fun g => fixedBytes b k g := by
      simp [List.map_map, Function.comp_def]
    have e2 : xs.dropLast.map BitVec.toNat ++ [xs[xs.length - 1].toNat] = xs.map BitVec.toNat := by
      have := congrArg (List.map BitVec.toNat) (List.dropLast_concat_getLast hne)
      simpa [List.getLast_eq_getElem] using this
    rw [e1, groups_digits hb _ _ (fun g hg => by
        obtain ⟨d0, -, rfl⟩ := List.mem_map.mp hg; exact hbk ▸ d0.isLt) (Nat.pos_of_ne_zero hL)
      (hbk ▸ xs[xs.length - 1].isLt),
      e2, hbk, lval_val]
  rw [htext] at hB
  exact hB

/-! ### `to_string_2` -/

/-- **`to_string_2(number)`** of a nonzero canonical number: the sign, then the binary digits of `|number|`. -/
theorem to_string_2_correct (nb : Nat) (np : List Nat) (xs : List (BitVec W)) (s : BitVec 8) (rb : Nat)
    (rp : List Nat) (old : Val) (m : Mem) (hwf : m.wf) (hx : bigIntAt m nb np xs s) (hw : WellFormed xs s)
    (hne : xs ≠ []) (hlx : xs.length < 2 ^ 50) (hold : m.read (.loc rb rp) = some old) :
    wpOk (Cpp.yabil.bigint.impl.anonymous.to_string_2 (.loc nb np) (.loc rb rp)) (fun _ m' =>
      ToString10Proofs.Building m rb rp ((if toInt xs s < 0 then [45#8] else []) ++ digits 2 (toInt xs s).natAbs) m')
      m := by
  have hnb : nb < m.next := Mem.blk_lt_of_read hwf hx.2
  have hrbm : rb < m.next := Mem.blk_lt_of_read hwf hold
  have hxl64 : xs.length < 2 ^ 64 := by cxx_omega
  unfold Cpp.yabil.bigint.impl.anonymous.to_string_2
  cxx_vcgen [Cpp.yabil.bigint.BigInt.raw_data]
  simp only [Ptr.field_loc]
  -- `std::vector<std::string> result_parts` at `m.next`: no storage
  simp only [vector.ctor, wp_storeVal]
  refine Limbs.exists_write_fresh (fun m1 hw1 => ?_)
  have hr1 := Mem.read_write_same _ _ _ _ _ hw1
  have hwf1 := Mem.wf_write (Mem.wf_allocate hwf _) hw1
  have hn1 : m1.next = m.next + 1 := by rw [Mem.write_next _ _ _ _ hw1]; simp
  have hm1 : ∀ b, b < m.next → m1.val b = m.val b := fun b hb => by
    rw [Mem.val_write_other _ _ _ _ _ _ hw1 (by cxx_omega), alloc_val _ _ b hb]
  apply wp_forever _ _ (fun j mc => j.toNat ≤ xs.length ∧
    ∃ sbs, PartsAt m.next ((xs.take j.toNat).map fun d => fixedBytes 2 W d.toNat) sbs mc ∧
      ∀ b, b < m.next → mc.val b = m.val b) (fun j _ => xs.length - j.toNat)
    _ _ _ ⟨by simp, [], ⟨stringVectorAt_nil (vectorAt_empty_of_read hr1), hwf1, by cxx_omega, by simp,
      fun d c hd hc => by rw [vectorData_null_block hr1 hd] at hc; simp at hc⟩, hm1⟩
  rintro j mc ⟨hj, sbs, hP, hfrc⟩
  obtain ⟨hv, hwfc, hnc, hsb, hsd⟩ := id hP
  have hxc : bigIntAt mc nb np xs s := bigIntAt_frame hx hwf hfrc
  cxx_vcgen
  rw [wp_vector_size hxc.1]
  simp only [List.length_map]
  refine ⟨fun hdone => ?_, fun hcont => ?_⟩
  · have hjn : j.toNat = xs.length := by
      simp [BitVec.ult, Nat.mod_eq_of_lt hxl64] at hdone; cxx_omega
    rw [hjn, List.take_of_length_le (Nat.le_refl _)] at hP
    rw [wp_stringVector_empty hP.1]
    have ha : BitVec.ofNat 64 xs.length ≠ 0#64 := fun e => by
      have := congrArg BitVec.toNat e
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hxl64] at this
      exact hne (List.length_eq_zero_iff.mp (by simpa using this))
    refine ⟨fun _ => ?_, fun h => ha (by simpa using h)⟩
    exact strip_merge nb np xs s rb rp old m hx hw hne hlx hold hrbm hnb (b := 2) (k := W) (by decide) (by decide)
      (by decide) (by decide) rfl _ (by decide) sbs mc hP hfrc _ _
  · have hjn : j.toNat < xs.length := by simpa [BitVec.ult, Nat.mod_eq_of_lt hxl64] using hcont
    refine wp_vector_index hxc.1 j (by simpa using hjn) _ _ (fun d hd => ?_)
    -- `std::stringstream ss` at `mc.next`
    refine wp_sstream_ctor (by simp [Mem.read_loc, Mem.val_allocate]; exact rfl) _ _
      (fun m2 hs2 hcm2 => ?_)
    obtain ⟨hf2, hwf2, hn2, _, _⟩ := hcm2
    simp only [Mem.allocate_next] at hn2
    have hwf2' := hwf2 (Mem.wf_allocate hwfc _)
    have hf2' : ∀ b, b < mc.next → m2.val b = mc.val b := fun b hb => by
      rw [hf2 b (by simp [Ptr.block]; cxx_omega), alloc_val _ _ b hb]
    have hA2 : ∀ (v : Val) b, b < m2.next → (m2.allocate v).val b = m2.val b := fun v => alloc_val _ _
    -- `std::bitset<digit_size_bits>(digit)` at `m2.next`
    have hxA : ∀ v, bigIntAt (m2.allocate v) nb np xs s := fun v =>
      bigIntAt_frame hxc hwfc (fun b hb => by rw [hA2 v b (by cxx_omega), hf2' b hb])
    have hdA : ∀ v, vectorData (m2.allocate v) (.loc nb (np ++ [0])) d := fun v =>
      (vectorData_iff (by rw [hA2 v _ (by cxx_omega), hf2' _ (by cxx_omega)]) _ d).2 hd
    refine ⟨_, read_offset_arrayAt (vectorAt_arrayAt (hxA _).1 (hdA _) (by cxx_omega)) j.toNat hjn, _,
      Storable.ofVal_toVal _, ?_⟩
    refine wp_bitset_ctor_ull _ (by simp [Mem.read_loc, Mem.val_allocate]; exact rfl) _ _ _
      (fun m3 hr3 hcm3 => ?_)
    obtain ⟨hf3, hwf3, hn3, _, _⟩ := hcm3
    simp only [Mem.allocate_next] at hn3
    have hwf3' := hwf3 (Mem.wf_allocate hwf2' _)
    have hst3 : sstreamAt m3 (.loc mc.next []) [] 10 0x20 0 :=
      sstreamAt_frame (sstreamAt_allocate hs2 hwf2' _) (Mem.wf_allocate hwf2' _) (fun b hb e => by
        simp [Ptr.block] at e; subst e; exact hf3 _ (by simp [Ptr.block]; cxx_omega))
    -- `ss << bits`
    refine wp_bitset_output _ hst3 hr3 (by decide) _ _ (fun m4 hs4 hcm4 => ?_)
    obtain ⟨hf4, hwf4, hn4, _, _⟩ := hcm4
    have hwf4' := hwf4 hwf3'
    refine ⟨by rw [hf4 _ (by simp [Ptr.block]; cxx_omega)]; exact Mem.val_isSome_of_read hr3, ?_⟩
    have hX : ∀ b, b < mc.next → (m4.deallocate m2.next).val b = mc.val b := fun b hb => by
      rw [Mem.val_deallocate_ne (by cxx_omega), hf4 b (by simp [Ptr.block]; cxx_omega),
        hf3 b (by simp [Ptr.block]; cxx_omega), hA2 _ b (by cxx_omega), hf2' b hb]
    have hPX := parts_frame hP (Mem.wf_deallocate hwf4' (by cxx_omega)) (by rw [Mem.deallocate_next]; cxx_omega)
      (fun b hb _ => hX b hb)
    have hstX := sstreamAt_frame hs4 hwf4' (m' := m4.deallocate m2.next) (fun b hb e => by
      simp [Ptr.block] at e; subst e; exact Mem.val_deallocate_ne (by cxx_omega))
    -- The bits of the limb, through `unsigned long long` (wider than a 32-bit limb).
    have hstT : sstreamAt (m4.deallocate m2.next) (.loc mc.next []) (fixedBytes 2 W xs[j.toNat].toNat) 10 0x20 0 := by
      refine (fun T (h : sstreamAt (m4.deallocate m2.next) (.loc mc.next []) T 10 0x20 0)
        (e : T = fixedBytes 2 W xs[j.toNat].toNat) => e ▸ h) _ hstX ?_
      have h1 := xs[j.toNat].isLt
      simp only [W, CppType.yabil.bigint.bigint_base_t.width] at h1
      simp only [List.nil_append, Nat.zero_sub, List.replicate_zero, bitset_chars_eq, BitVec.toNat_setWidth]
      congr 1
      cxx_omega
    -- `result_parts.push_back(ss.str())`
    refine str_push m.next _ sbs _ mc.next (by cxx_omega) (by rw [Mem.deallocate_next]; cxx_omega) _ _ _ _ hstT hPX
      (by simp; cxx_omega) _ _ _ _ (fun M6 sbs' hP6 hn6 hfr6 hsb6 hsd6 => ?_)
    have hXn : (m4.deallocate m2.next).next = mc.next + 2 := by rw [Mem.deallocate_next]; cxx_omega
    have hsbc : ∀ b ∈ sbs, b < mc.next := fun b hb => by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
      exact Mem.blk_lt_of_val hwfc (hv.2.2.2 i hi (by rw [← hv.2.1]; exact hi)).1
    have hsdc : ∀ d c, vectorData (m4.deallocate m2.next) (.loc m.next []) d → d.block = some c → c < mc.next :=
      fun d c hd hc => vectorData_blk_lt hv.1 ((vectorData_iff (hX _ (by cxx_omega)) _ d).1 hd) hwfc c hc
    have hSSv := hfr6 mc.next (by cxx_omega) (by cxx_omega) (fun h => by have := hsbc _ h; cxx_omega)
      (fun d hd e => by have := hsdc d _ hd e; cxx_omega)
    have hj1 : (j + 1#64).toNat = j.toNat + 1 := by rw [BitVec.toNat_add]; simp; cxx_omega
    refine ⟨by rw [hSSv]; obtain ⟨_, _, hr, _⟩ := hstX; exact Mem.val_isSome_of_read hr, ⟨by cxx_omega, sbs', ?_, ?_⟩,
      by cxx_omega⟩
    · rw [hj1, List.take_add_one, List.getElem?_eq_getElem hjn]
      simp only [Option.toList, List.map_append, List.map_cons, List.map_nil]
      exact parts_dealloc hP6 (by cxx_omega) (by rw [Mem.deallocate_next]; cxx_omega)
        (fun h => by rcases hsb6 _ h with h' | h'; have := hsbc _ h'; cxx_omega; cxx_omega)
        (fun d hd e => by have := hsdc d _ (hsd6 d mc.next hd e (by cxx_omega)) e; cxx_omega)
    · intro b hb
      rw [Mem.val_deallocate_ne (by cxx_omega), hfr6 b (by cxx_omega) (by cxx_omega)
        (fun h => by have := hsb b h; cxx_omega) (fun d hd e => by
          have := hsd d b ((vectorData_iff (hX _ (by cxx_omega)) _ d).1 hd) e; cxx_omega), hX b (by cxx_omega), hfrc b hb]

/-! ### `to_string_16` -/

/-- The parts vector keeps its contents when its own blocks keep their values. -/
theorem parts_keep {P : Nat} {M M' : Mem} {ps : List (List (BitVec 8))} {sbs : List Nat} (h : PartsAt P ps sbs M)
    (hwf' : M'.wf) (hn : M.next ≤ M'.next)
    (hf : ∀ b, b < M.next → (b = P ∨ b ∈ sbs ∨ ∃ d, vectorData M (.loc P []) d ∧ d.block = some b) →
      M'.val b = M.val b) :
    PartsAt P ps sbs M' := by
  obtain ⟨hv, hwf, hnM, hsb, hsd⟩ := h
  obtain ⟨d, hd⟩ := vectorAt_data hv.1
  have hsbn : ∀ b ∈ sbs, b < M.next := fun b hb => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
    exact Mem.blk_lt_of_val hwf (hv.2.2.2 j hj (by rw [← hv.2.1]; exact hj)).1
  have hPv : M'.val P = M.val P := hf _ hnM (Or.inl rfl)
  refine ⟨stringVectorAt_frame hv hd (fun b hb => ?_), hwf', by cxx_omega, hsb,
    fun d' c hd' hc => hsd d' c ((vectorData_iff hPv _ d').1 hd') hc⟩
  rcases hb with hb | hb | hb
  · simp [Ptr.block] at hb; subst hb; exact hPv
  · exact hf b (vectorData_blk_lt hv.1 hd hwf b hb) (Or.inr (Or.inr ⟨d, hd, hb⟩))
  · exact hf b (hsbn b hb) (Or.inr (Or.inl hb))

set_option maxHeartbeats 4000000 in
/-- **`to_string_16(number)`** of a nonzero canonical number: the sign, then the hexadecimal digits of `|number|`. -/
theorem to_string_16_correct (nb : Nat) (np : List Nat) (xs : List (BitVec W)) (s : BitVec 8) (rb : Nat)
    (rp : List Nat) (old : Val) (m : Mem) (hwf : m.wf) (hx : bigIntAt m nb np xs s) (hw : WellFormed xs s)
    (hne : xs ≠ []) (hlx : xs.length < 2 ^ 50) (hold : m.read (.loc rb rp) = some old) :
    wpOk (Cpp.yabil.bigint.impl.anonymous.to_string_16 (.loc nb np) (.loc rb rp)) (fun _ m' =>
      ToString10Proofs.Building m rb rp ((if toInt xs s < 0 then [45#8] else []) ++ digits 16 (toInt xs s).natAbs)
      m') m := by
  have hnb : nb < m.next := Mem.blk_lt_of_read hwf hx.2
  have hrbm : rb < m.next := Mem.blk_lt_of_read hwf hold
  have hxl64 : xs.length < 2 ^ 64 := by cxx_omega
  unfold Cpp.yabil.bigint.impl.anonymous.to_string_16
  cxx_vcgen [Cpp.yabil.bigint.BigInt.raw_data]
  simp only [Ptr.field_loc]
  -- `std::vector<std::string> result_parts` at `m.next`: no storage
  simp only [vector.ctor, wp_storeVal]
  refine Limbs.exists_write_fresh (fun m1 hw1 => ?_)
  have hr1 := Mem.read_write_same _ _ _ _ _ hw1
  have hwf1 := Mem.wf_write (Mem.wf_allocate hwf _) hw1
  have hn1 : m1.next = m.next + 1 := by rw [Mem.write_next _ _ _ _ hw1]; simp
  have hm1 : ∀ b, b < m.next → m1.val b = m.val b := fun b hb => by
    rw [Mem.val_write_other _ _ _ _ _ _ hw1 (by cxx_omega), alloc_val _ _ b hb]
  have hx1 : bigIntAt m1 nb np xs s := bigIntAt_frame hx hwf hm1
  obtain ⟨d, hd⟩ := vectorAt_data hx.1
  have hd1 : vectorData m1 (.loc nb (np ++ [0])) d := (vectorData_iff (hm1 _ hnb) _ d).2 hd
  have hA : arrayAt m d xs := vectorAt_arrayAt hx.1 hd (List.length_pos_iff.mpr hne)
  refine wp_vector_begin hx1.1 _ _ (fun d' hd' => ?_)
  rw [← vectorData_unique hd1 hd']
  refine wp_vector_end (vectorAt_allocate hx1.1 hwf1 _) _ _ (fun d' hd' => ?_)
  rw [← vectorData_unique (vectorData_allocate hx1.1 hwf1 hd1 _) hd']
  simp only [List.length_map, Mem.allocate_next, hn1]
  obtain ⟨b0, pre0, i0, es0, hde, -⟩ := id hA
  have hoff : ∀ j : Nat, d.offset (j : Int) = .loc b0 (pre0 ++ [i0 + j]) := fun j => by
    rw [hde, Ptr.offset_elem]; congr
  have hP1 : PartsAt m.next [] [] m1 := ⟨stringVectorAt_nil (vectorAt_empty_of_read hr1), hwf1, by cxx_omega, by simp,
    fun d c hd hc => by rw [vectorData_null_block hr1 hd] at hc; simp at hc⟩
  have hwfM := Mem.wf_allocate (Mem.wf_allocate hwf1 (Storable.toVal d)) (Storable.toVal (d.offset (xs.length : Int)))
  apply wp_forever _ _ (fun _ mc => ∃ j, j ≤ xs.length ∧
    ∃ sbs, PartsAt m.next ((xs.take j).map fun x => fixedBytes 16 (W / 4) x.toNat) sbs mc ∧
      (∀ b, b < m.next → mc.val b = m.val b) ∧ mc.read (.loc (m.next + 1) []) = some (.ptr (d.offset (j : Int))) ∧
      mc.read (.loc (m.next + 1 + 1) []) = some (.ptr (d.offset (xs.length : Int))) ∧
      (∀ b ∈ sbs, m.next + 2 < b) ∧ (∀ d c, vectorData mc (.loc m.next []) d → d.block = some c → m.next + 2 < c) ∧
      m.next + 2 < mc.next)
    (fun _ mc => match mc.read (.loc (m.next + 1) []) with
      | some (.ptr p) => i0 + xs.length - p.lastIndex
      | _ => 0) _ _ _
  · refine ⟨0, by cxx_omega, [], parts_frame hP1 hwfM (by simp only [Mem.allocate_next]; cxx_omega) (fun b hb _ => by
      rw [alloc_val _ _ b (by simp; cxx_omega), alloc_val _ _ b (by cxx_omega)]), fun b hb => by
      rw [alloc_val _ _ b (by simp; cxx_omega), alloc_val _ _ b (by cxx_omega), hm1 b hb], ?_, ?_, by simp, ?_, by simp; cxx_omega⟩
    · simp [Mem.read_loc, Mem.val_allocate, hn1]
    · simp [Mem.read_loc, Mem.val_allocate, hn1]
    · intro d' c hd' hc
      rw [vectorData_null_block hr1 ((vectorData_iff (by rw [alloc_val _ _ _ (by simp; cxx_omega),
        alloc_val _ _ _ (by cxx_omega)]) _ d').1 hd')] at hc
      simp at hc
  rintro _ mc ⟨j, hj, sbs, hP, hfrc, hit, hen, hsbE, hsdE, hnE⟩
  obtain ⟨hv, hwfc, hnc, hsb, hsd⟩ := id hP
  have hxc : bigIntAt mc nb np xs s := bigIntAt_frame hx hwf hfrc
  have hAc : arrayAt mc d xs :=
    vectorAt_arrayAt hxc.1 ((vectorData_iff (hfrc nb hnb) _ d).2 hd) (List.length_pos_iff.mpr hne)
  cxx_vcgen
  refine ⟨_, hit, _, Storable.ofVal_toVal _, _, hen, _, Storable.ofVal_toVal _, ?_⟩
  rw [wp_ptrEq_offset_arrayAt hAc j xs.length hj (Nat.le_refl _)]
  by_cases hjn : j = xs.length
  · subst hjn
    simp only [decide_true, Bool.not_true]
    refine ⟨fun _ => ?_, fun h => (h trivial).elim⟩
    refine ⟨Mem.val_isSome_of_read hen, by
      rw [Mem.val_deallocate_ne (by cxx_omega)]; exact Mem.val_isSome_of_read hit, ?_⟩
    rw [List.take_of_length_le (Nat.le_refl _)] at hP
    have hP2 := parts_dealloc hP (c := m.next + 1 + 1) (by cxx_omega) (by cxx_omega) (fun h => by have := hsbE _ h; cxx_omega)
      (fun d' hd' e => by have := hsdE d' _ hd' e; cxx_omega)
    have hPD := parts_dealloc hP2 (c := m.next + 1) (by cxx_omega) (by rw [Mem.deallocate_next]; cxx_omega)
      (fun h => by have := hsbE _ h; cxx_omega)
      (fun d' hd' e => by
        have := hsdE d' _ ((vectorData_iff (Mem.val_deallocate_ne (by cxx_omega)) _ d').1 hd') e; cxx_omega)
    have hfrD : ∀ b, b < m.next → ((mc.deallocate (m.next + 1 + 1)).deallocate (m.next + 1)).val b = m.val b :=
      fun b hb => by
        rw [Mem.val_deallocate_ne (by cxx_omega), Mem.val_deallocate_ne (by cxx_omega),
          hfrc b hb]
    rw [wp_stringVector_empty hPD.1]
    have ha : BitVec.ofNat 64 xs.length ≠ 0#64 := fun e => by
      have := congrArg BitVec.toNat e
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hxl64] at this
      exact hne (List.length_eq_zero_iff.mp (by simpa using this))
    simp only [List.length_map]
    refine ⟨fun _ => ?_, fun h => ha (by simpa using h)⟩
    exact strip_merge nb np xs s rb rp old m hx hw hne hlx hold hrbm hnb (b := 16) (k := W / 4) (by decide)
      (by decide) (by decide) (by decide) (by decide) _ (by decide) sbs _ hPD hfrD _ _
  · simp only [hjn, decide_false, Bool.not_false]
    have hjl : j < xs.length := by cxx_omega
    have hb0 : b0 < m.next := vectorData_blk_lt hx.1 hd hwf b0 (by rw [hde]; rfl)
    refine ⟨fun h => absurd h (by simp), fun _ => ?_⟩
    refine ⟨_, hit, _, Storable.ofVal_toVal _, ⟨_, read_offset_arrayAt hAc j hjl⟩, ?_⟩
    -- `std::stringstream ss` at `mc.next`, `ss << std::hex << std::setfill('0') << std::setw(digit_size_bits / 4)`
    refine wp_sstream_ctor (by simp [Mem.read_loc, Mem.val_allocate]; exact rfl) _ _
      (fun m2 hs2 hcm2 => ?_)
    obtain ⟨hf2, hwf2, hn2, _, _⟩ := hcm2
    simp only [Mem.allocate_next] at hn2
    have hwf2' := hwf2 (Mem.wf_allocate hwfc _)
    have hf2' : ∀ b, b < mc.next → m2.val b = mc.val b := fun b hb => by
      rw [hf2 b (by simp [Ptr.block]; cxx_omega), alloc_val _ _ b hb]
    refine wp_output_hex hs2 _ _ (fun m3 hs3 hcm3 => ?_)
    obtain ⟨hf3, hwf3, hn3, _, _⟩ := hcm3
    refine wp_output_setfill hs3 48#8 _ _ (fun m4 hs4 hcm4 => ?_)
    obtain ⟨hf4, hwf4, hn4, _, _⟩ := hcm4
    refine wp_output_setw hs4 _ _ _ (fun m5 hs5 hcm5 => ?_)
    obtain ⟨hf5, hwf5, hn5, _, _⟩ := hcm5
    have hs5' := (show ∀ x, x = W / 4 → sstreamAt m5 (.loc mc.next []) [] 16 48#8 x →
        sstreamAt m5 (.loc mc.next []) [] 16 48#8 (W / 4) from fun _ e h => e ▸ h) _ (by decide) hs5
    have hf5' : ∀ b, b < mc.next → m5.val b = mc.val b := fun b hb => by
      rw [hf5 b (by simp [Ptr.block]; cxx_omega), hf4 b (by simp [Ptr.block]; cxx_omega), hf3 b (by simp [Ptr.block]; cxx_omega),
        hf2' b hb]
    have hrd : m5.read (d.offset (j : Int)) = some (Storable.toVal xs[j]) := by
      rw [hoff, Mem.read_of_val_eq (hf5' b0 (by cxx_omega)), ← hoff]; exact read_offset_arrayAt hAc j hjl
    refine ⟨_, hrd, _, Storable.ofVal_toVal _, ?_⟩
    -- `ss << digit`
    have h16 : (16 : Nat) ^ (W / 4) = 2 ^ W := by decide
    have hpd : output.padded 48#8 (W / 4) (output.digits 16 false xs[j].toNat) = fixedBytes 16 (W / 4) xs[j].toNat :=
      padded_digits (by decide) (W / 4) _ (by decide) (by rw [h16]; exact xs[j].isLt)
    have hfl : (fixedBytes 16 (W / 4) xs[j].toNat).length = W / 4 := by simp [fixedBytes, fixedDigits_length]
    refine wp_output_int false hs5' _ (by
      simp only [List.nil_append, show (16 : Nat) ≠ 10 by decide, ite_false, hpd, hfl]; decide)
      _ _ (fun m6 hs6 hcm6 => ?_)
    obtain ⟨hf6, hwf6, hn6, _, _⟩ := hcm6
    simp only [List.nil_append, show (16 : Nat) ≠ 10 by decide, ite_false, hpd] at hs6
    have hwf6' : m6.wf := hwf6 (hwf5 (hwf4 (hwf3 hwf2')))
    have hf6' : ∀ b, b < mc.next → m6.val b = mc.val b := fun b hb => by
      rw [hf6 b (by simp [Ptr.block]; cxx_omega), hf5' b hb]
    have hn6' : m6.next = mc.next + 1 := by cxx_omega
    have hP6 := parts_frame hP hwf6' (by cxx_omega) (fun b hb _ => hf6' b hb)
    -- `result_parts.push_back(ss.str())`
    refine str_push m.next _ sbs m6 mc.next (by cxx_omega) (by cxx_omega) _ _ _ _ hs6 hP6 (by simp; cxx_omega) _ _ _ _
      (fun M6 sbs' hP6' hn6'' hfr6 hsb6 hsd6 => ?_)
    have hsbc : ∀ b ∈ sbs, b < mc.next := fun b hb => by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
      exact Mem.blk_lt_of_val hwfc (hv.2.2.2 i hi (by rw [← hv.2.1]; exact hi)).1
    have hvd6 : ∀ d', vectorData m6 (.loc m.next []) d' → vectorData mc (.loc m.next []) d' := fun d' hd' =>
      (vectorData_iff (hf6' _ (by cxx_omega)) _ d').1 hd'
    have hsdc : ∀ d c, vectorData m6 (.loc m.next []) d → d.block = some c → c < mc.next :=
      fun d c hd hc => vectorData_blk_lt hv.1 (hvd6 d hd) hwfc c hc
    have hkeep : ∀ b, b < mc.next → m.next < b → b ∉ sbs →
        (∀ d', vectorData mc (.loc m.next []) d' → d'.block ≠ some b) →
        ((M6.deallocate m6.next).deallocate mc.next).val b = mc.val b := fun b hb hPb hbs hbd => by
      rw [Mem.val_deallocate_ne (by cxx_omega), hfr6 b (by cxx_omega) (by cxx_omega) hbs
        (fun d' hd' e => hbd d' (hvd6 d' hd') e), hf6' b hb]
    have hfrD : ∀ b, b < m.next → ((M6.deallocate m6.next).deallocate mc.next).val b = m.val b := fun b hb => by
      rw [Mem.val_deallocate_ne (by cxx_omega), hfr6 b (by cxx_omega) (by cxx_omega)
        (fun h => by have := hsb b h; cxx_omega) (fun d' hd' e => by have := hsd d' b (hvd6 d' hd') e; cxx_omega),
        hf6' b (by cxx_omega), hfrc b hb]
    have hITD := hkeep (m.next + 1) (by cxx_omega) (by cxx_omega) (fun h => by have := hsbE _ h; cxx_omega)
      (fun d' hd' e => by have := hsdE d' _ hd' e; cxx_omega)
    have hEND := hkeep (m.next + 1 + 1) (by cxx_omega) (by cxx_omega) (fun h => by have := hsbE _ h; cxx_omega)
      (fun d' hd' e => by have := hsdE d' _ hd' e; cxx_omega)
    have hSSv := hfr6 mc.next (by cxx_omega) (by cxx_omega) (fun h => by have := hsbc _ h; cxx_omega)
      (fun d hd e => by have := hsdc d _ hd e; cxx_omega)
    have hPD : PartsAt m.next ((xs.take (j + 1)).map fun x => fixedBytes 16 (W / 4) x.toNat) sbs'
        ((M6.deallocate m6.next).deallocate mc.next) := by
      rw [List.take_add_one, List.getElem?_eq_getElem hjl]
      simp only [Option.toList, List.map_append, List.map_cons, List.map_nil]
      exact parts_dealloc hP6' (by cxx_omega) (by rw [Mem.deallocate_next]; cxx_omega)
        (fun h => by rcases hsb6 _ h with h' | h'; have := hsbc _ h'; cxx_omega; cxx_omega)
        (fun d hd e => by have := hsdc d _ (hsd6 d mc.next hd e (by cxx_omega)) e; cxx_omega)
    have hsbE' : ∀ b ∈ sbs', m.next + 2 < b := fun b h => by
      rcases hsb6 b h with h' | h'
      · exact hsbE b h'
      · cxx_omega
    have hsdD : ∀ d' c, vectorData ((M6.deallocate m6.next).deallocate mc.next) (.loc m.next []) d' →
        d'.block = some c → m.next + 2 < c := fun d' c hd' hc => by
      have hd'' := (vectorData_iff (Mem.val_deallocate_ne (by cxx_omega)) _ d').1 hd'
      by_cases hcl : c < m6.next
      · exact hsdE d' c (hvd6 d' (hsd6 d' c hd'' hc hcl)) hc
      · cxx_omega
    have hDn : m.next + 2 < ((M6.deallocate m6.next).deallocate mc.next).next := by
      simp only [Mem.deallocate_next]; cxx_omega
    generalize hD : (M6.deallocate m6.next).deallocate mc.next = D at hfrD hITD hEND hPD hsdD hDn
    have hAD : arrayAt D d xs :=
      vectorAt_arrayAt (bigIntAt_frame hx hwf hfrD).1 ((vectorData_iff (hfrD nb hnb) _ d).2 hd)
        (List.length_pos_iff.mpr hne)
    have hitD : D.read (.loc (m.next + 1) []) = some (.ptr (d.offset (j : Int))) := by
      rw [Mem.read_of_val_eq hITD]; exact hit
    have henD : D.read (.loc (m.next + 1 + 1) []) = some (.ptr (d.offset (xs.length : Int))) := by
      rw [Mem.read_of_val_eq hEND]; exact hen
    refine ⟨by rw [hSSv]; obtain ⟨_, _, hr, _⟩ := hs6; exact Mem.val_isSome_of_read hr, _, hitD, _,
      Storable.ofVal_toVal _, ?_⟩
    rw [wp_ptrAdd_offset_arrayAt hAD j 1 (by cxx_omega) (by cxx_omega), show (j : Int) + 1 = ((j + 1 : Nat) : Int) by cxx_omega]
    obtain ⟨m', hw⟩ := Mem.write_exists D (m.next + 1) [] (Storable.toVal (d.offset ((j + 1 : Nat) : Int))) _ hitD
    have hr' := Mem.read_write_same _ _ _ _ _ hw
    have hwn : m'.next = D.next := Mem.write_next _ _ _ _ hw
    have hwk : ∀ b, b ≠ m.next + 1 → m'.val b = D.val b := fun b hb =>
      Mem.val_write_other _ _ _ _ _ _ hw (by cxx_omega)
    refine ⟨m', hw, ⟨j + 1, by cxx_omega, sbs', parts_keep hPD (Mem.wf_write hPD.2.1 hw) (by cxx_omega) (fun b _ hb' => by
        refine hwk b ?_
        rcases hb' with h | h | ⟨d', hd', e⟩
        · cxx_omega
        · have := hsbE' b h; cxx_omega
        · have := hsdD d' b hd' e; cxx_omega),
      fun b hb => by rw [hwk b (by cxx_omega)]; exact hfrD b hb, hr',
      by rw [Mem.read_of_val_eq (hwk _ (by cxx_omega))]; exact henD, hsbE',
      fun d' c hd' hc => hsdD d' c ((vectorData_iff (hwk _ (by cxx_omega)) _ d').1 hd') hc, by cxx_omega⟩, ?_⟩
    rw [hr', hit]
    show i0 + xs.length - (d.offset ((j + 1 : Nat) : Int)).lastIndex < i0 + xs.length - (d.offset (j : Int)).lastIndex
    rw [hoff, hoff]
    simp only [Ptr.lastIndex, List.getLast?_append, List.getLast?_singleton, Option.some_or, Option.getD_some]
    cxx_omega

/-- **`to_string(number, 2)`** (as `to_string_2_correct`, also for zero): the sign, then the binary digits of
`|number|`. -/
theorem to_string_base2_correct (nb : Nat) (np : List Nat) (xs : List (BitVec W)) (s : BitVec 8) (rb : Nat)
    (rp : List Nat) (os : List Val) (m : Mem) (hwf : m.wf) (hx : bigIntAt m nb np xs s) (hw : WellFormed xs s)
    (hxl : xs.length < 2 ^ 50) (hold : m.read (.loc rb rp) = some (.struct os))
    (hlit : m.read Cpp.string_literal_4907F150260F32CE = some (.array [.bv 8 48, .bv 8 0])) :
    wpOk (Cpp.yabil.bigint.impl.to_string (.loc nb np) (BitVec.ofNat 32 2) (.loc rb rp)) (fun _ m' =>
      ToString10Proofs.Building m rb rp ((if toInt xs s < 0 then [45#8] else []) ++ digits 2 (toInt xs s).natAbs) m')
      m := by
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
    rw [hw.2.1 rfl, show toInt [] (0 : BitVec 8) = 0 from rfl, if_neg (by decide), Int.natAbs_zero,
      digits_of_lt (by cxx_omega : 0 < 2)]
    exact ⟨hs', hfresh', fun c hc hcr => hfr' c hc (by simp [Ptr.block]; cxx_omega), hwf', hn'⟩
  · have hne : BitVec.ofNat 64 xs.length ≠ 0 := fun e => by
      have := congrArg BitVec.toNat e
      rw [toNat_ofNat_lt hl] at this
      exact hxs (List.length_eq_zero_iff.mp (by simpa using this))
    refine ⟨fun h => absurd (by simpa using h) hne, fun _ => ⟨fun _ => ?_, fun h => absurd (by decide) h⟩⟩
    exact to_string_2_correct nb np xs s rb rp _ m hwf hx hw hxs hxl hold

/-- **`to_string(number, 16)`** (as `to_string_16_correct`, also for zero): the sign, then the hexadecimal digits of
`|number|`. -/
theorem to_string_base16_correct (nb : Nat) (np : List Nat) (xs : List (BitVec W)) (s : BitVec 8) (rb : Nat)
    (rp : List Nat) (os : List Val) (m : Mem) (hwf : m.wf) (hx : bigIntAt m nb np xs s) (hw : WellFormed xs s)
    (hxl : xs.length < 2 ^ 50) (hold : m.read (.loc rb rp) = some (.struct os))
    (hlit : m.read Cpp.string_literal_4907F150260F32CE = some (.array [.bv 8 48, .bv 8 0])) :
    wpOk (Cpp.yabil.bigint.impl.to_string (.loc nb np) (BitVec.ofNat 32 16) (.loc rb rp)) (fun _ m' =>
      ToString10Proofs.Building m rb rp ((if toInt xs s < 0 then [45#8] else []) ++ digits 16 (toInt xs s).natAbs) m')
      m := by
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
    rw [hw.2.1 rfl, show toInt [] (0 : BitVec 8) = 0 from rfl, if_neg (by decide), Int.natAbs_zero,
      digits_of_lt (by cxx_omega : 0 < 16)]
    exact ⟨hs', hfresh', fun c hc hcr => hfr' c hc (by simp [Ptr.block]; cxx_omega), hwf', hn'⟩
  · have hne : BitVec.ofNat 64 xs.length ≠ 0 := fun e => by
      have := congrArg BitVec.toNat e
      rw [toNat_ofNat_lt hl] at this
      exact hxs (List.length_eq_zero_iff.mp (by simpa using this))
    refine ⟨fun h => absurd (by simpa using h) hne, fun _ => ⟨fun h => absurd h (by decide),
      fun _ => ⟨fun h => absurd h (by decide), fun _ => ⟨fun h => absurd h (by decide),
        fun _ => ⟨fun _ => ?_, fun h => absurd (by decide) h⟩⟩⟩⟩⟩
    exact to_string_16_correct nb np xs s rb rp _ m hwf hx hw hxs hxl hold

/-- `std::to_string` of an integer: the sign, then the decimal digits of its absolute value. -/
theorem decimal_sign (z : Int) : string.decimal z = (if z < 0 then [45#8] else []) ++ digits 10 z.natAbs := by
  rcases z with n | n
  · rw [show Int.ofNat n = (n : Int) from rfl, ToString10Proofs.decimal_nat]
    simp [digits]
  · have := ToString10Proofs.decimal_nat (n + 1)
    simp only [string.decimal] at this ⊢
    rw [show toString (Int.negSucc n) = "-" ++ toString (n + 1) from rfl]
    rw [show toString ((n + 1 : Nat) : Int) = toString (n + 1) from rfl] at this
    simp [digits, Int.negSucc_lt_zero, String.toList_append]

/-- The characters `to_string(number, b)` writes for the number `xs, s`: its sign, then the digits of its absolute
value in base `b` (`to_string_correct`). -/
def toText (b : Nat) (xs : List (BitVec W)) (s : BitVec 8) : List (BitVec 8) :=
  (if toInt xs s < 0 then [45#8] else []) ++ digits b (toInt xs s).natAbs

/-- **`to_string(number, base)`** for every base from 2 to 16 (the literal `"0"` still holding its initial
characters): the sign, then the digits of `|number|` in that base. -/
theorem to_string_correct (nb : Nat) (np : List Nat)
    (xs : List (BitVec W)) (s : BitVec 8) (b : Nat) (hb2 : 2 ≤ b) (hb16 : b ≤ 16) (rb : Nat) (rp : List Nat)
    (os : List Val) (m : Mem) (hwf : m.wf)
    (hx : bigIntAt m nb np xs s) (hw : WellFormed xs s) (hxl : xs.length < 2 ^ 50)
    (hold : m.read (.loc rb rp) = some (.struct os)) (hrb : rb ≠ nb)
    (hrs : ∀ d, vectorData m (.loc nb (np ++ [0])) d → d.block ≠ some rb)
    (hlit : m.read Cpp.string_literal_4907F150260F32CE = some (.array [.bv 8 48, .bv 8 0])) :
    wpOk (Cpp.yabil.bigint.impl.to_string (.loc nb np) (BitVec.ofNat 32 b) (.loc rb rp)) (fun _ m' =>
      ToString10Proofs.Building m rb rp (toText b xs s) m')
      m := by
  by_cases h2 : b = 2
  · subst h2; exact to_string_base2_correct nb np xs s rb rp os m hwf hx hw hxl hold hlit
  by_cases h8 : b = 8
  · subst h8; exact to_string_base8_correct nb np xs s rb rp os m hwf hx hw hxl hold hlit
  by_cases h10 : b = 10
  · subst h10
    refine wp_consequence (fun _ _ h => ?_) (fun _ _ h => h)
      (ToString10Proofs.to_string_base10_correct nb np xs s rb rp _ m hwf hx hw hxl hold hrb hlit)
    rwa [decimal_sign] at h
  by_cases h16 : b = 16
  · subst h16; exact to_string_base16_correct nb np xs s rb rp os m hwf hx hw hxl hold hlit
  exact to_string_other_base_correct nb np xs s b hb2 hb16 ⟨h2, h8, h10, h16⟩ rb rp os m hwf hx hw
    hxl hold hrb hrs hlit

/-- **`number.to_str(base)`** for every base from 2 to 16 (`to_string(*this, base)`, the literal `"0"` still holding
its initial characters): the sign, then the digits of `|number|` in that base (`toText`). -/
theorem to_str_correct (nb : Nat) (np : List Nat) (xs : List (BitVec W)) (s : BitVec 8) (b : Nat) (hb2 : 2 ≤ b)
    (hb16 : b ≤ 16) (rb : Nat) (rp : List Nat) (os : List Val) (m : Mem) (hwf : m.wf)
    (hx : bigIntAt m nb np xs s) (hw : WellFormed xs s) (hxl : xs.length < 2 ^ 50)
    (hold : m.read (.loc rb rp) = some (.struct os)) (hrb : rb ≠ nb)
    (hrs : ∀ d, vectorData m (.loc nb (np ++ [0])) d → d.block ≠ some rb)
    (hlit : m.read Cpp.string_literal_4907F150260F32CE = some (.array [.bv 8 48, .bv 8 0])) :
    wpOk (Cpp.yabil.bigint.BigInt.to_str (.loc nb np) (BitVec.ofNat 32 b) (.loc rb rp))
      (fun _ m' => ToString10Proofs.Building m rb rp (toText b xs s) m') m := by
  unfold Cpp.yabil.bigint.BigInt.to_str
  rw [wpOk, wp_bind]
  exact wp_consequence (fun _ _ h => (wp_pure _ _ _ _).mpr h) (fun _ _ h => h)
    (to_string_correct nb np xs s b hb2 hb16 rb rp os m hwf hx hw hxl hold hrb hrs hlit)

end ToStringPow2Proofs

