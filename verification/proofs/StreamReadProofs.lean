/-
Proof about the input of a BigInt from a stream (libs/bigint/src/io.cpp:18, `in >> first`, then `in.peek()` and
`in.get()` up to the next white space), for 64- and 32-bit limbs, on a string stream (or a `std::istream &` bound to
one) in the good state: only white space left fails the stream; a token that is a base-10 number (`parseSpec 10`)
becomes the canonical `bigint`, the stream left at the white space after it; any other token throws
`std::invalid_argument`, the stream left just after the character that throws (`operator_shr_stream_correct`). On a
stream not in the good state `operator>>` only sets `failbit` (`operator_shr_stream_not_good`). White space is the
"C" locale's. The proof follows the code as `cxx_vcgen` leaves it: the loop (`read_digits`), its end (`read_tail`) and
the code after a sign (`after_sign`) are stated in that form (`readLoop`, `readTail`, `afterSign`, `unwind`).
-/
import Gen.Bigint
import CxxTactic
import FromStringProofs

open Cxx CxxStd
namespace StreamReadProofs
open AddAssignProofs BigIntBasics CheckBaseProofs CtorProofs FromStringProofs Limbs OperatorMulProofs SignParityProofs

/-- Not white space in the "C" locale (`!std::isspace(c)`): a character of the token `operator>>` reads. -/
abbrev notSpace (c : BitVec 8) : Bool := !input.isSpace c

/-! ## The stream -/

/-- What `takeWhile` leaves: `dropWhile`. -/
theorem drop_length_takeWhile (p : BitVec 8 → Bool) (L : List (BitVec 8)) :
    L.drop (L.takeWhile p).length = L.dropWhile p := by
  have := List.drop_left (l₁ := L.takeWhile p) (l₂ := L.dropWhile p)
  rwa [List.takeWhile_append_dropWhile] at this

/-- Inside the part `takeWhile p` takes: the next character satisfies `p`. -/
theorem drop_of_lt_takeWhile (p : BitVec 8 → Bool) (L : List (BitVec 8)) {j : Nat}
    (hj : j < (L.takeWhile p).length) :
    L.drop j = (L.takeWhile p)[j] :: L.drop (j + 1) ∧ p (L.takeWhile p)[j] = true := by
  have e := List.takeWhile_append_dropWhile (p := p) (l := L)
  refine ⟨?_, ?_⟩
  · conv => lhs; rw [← e]
    rw [List.drop_append_of_le_length (by cxx_omega), List.drop_eq_getElem_cons hj, List.cons_append]
    congr 1
    conv => rhs; rw [← e]
    rw [List.drop_append_of_le_length (by cxx_omega)]
  · have := List.all_takeWhile (p := p) (l := L)
    rw [List.all_eq_true] at this
    exact this _ (List.getElem_mem hj)

/-- Up to the first character that fails `p`: `takeWhile p` stops at index `j` when the characters before `j` pass. -/
theorem takeWhile_length_of_false {p : BitVec 8 → Bool} :
    ∀ {L : List (BitVec 8)} {j : Nat} (hj : j < L.length), (∀ c ∈ L.take j, p c = true) → p L[j] = false →
      (L.takeWhile p).length = j
  | [], _, hj, _, _ => absurd hj (Nat.not_lt_zero _)
  | a :: t, 0, _, _, hb => by simp_all [List.takeWhile_cons]
  | a :: t, j + 1, hj, hok, hb => by
    have ha : p a = true := hok a (by simp)
    rw [List.takeWhile_cons, if_pos ha, List.length_cons,
      takeWhile_length_of_false (by simpa using hj) (fun c hc => hok c (by simp [hc])) (by simpa using hb)]

/-- What `at_number_end()` returns on the text `l` left: the end, or white space next. -/
def atEnd : List (BitVec 8) → Bool
  | [] => true
  | c :: _ => input.isSpace c

/-- After the token: the end, or white space. -/
theorem atEnd_dropWhile (L : List (BitVec 8)) : atEnd (L.dropWhile notSpace) = true := by
  cases hD : L.dropWhile notSpace with
  | nil => rfl
  | cons c t =>
    have := List.head_dropWhile_not notSpace (l := L) (by rw [hD]; simp)
    simp only [hD, List.head_cons, notSpace, Bool.not_eq_false'] at this
    exact this

/-- `in >> first` with only white space left: nothing is read, the end is reached and the stream fails. -/
theorem charEffect_blank {cs : List (BitVec 8)} {k : Nat} (hk : k ≤ cs.length)
    (h : (cs.drop k).dropWhile input.isSpace = []) :
    input.charEffect cs k 0 = (none, cs.length, input.eofBit ||| input.failBit) := by
  have e := List.takeWhile_append_dropWhile (p := input.isSpace) (l := cs.drop k)
  rw [h, List.append_nil] at e
  unfold input.charEffect input.sentryEffect
  simp only [bne_self_eq_false, Bool.false_eq_true, ite_false, e, ite_true, BitVec.zero_or, List.length_drop]
  congr 2
  cxx_omega

/-- `in >> first` after white space: the first character of the token, the position after it. -/
theorem charEffect_token {cs : List (BitVec 8)} {k : Nat} {first : BitVec 8} {rest : List (BitVec 8)}
    (hk : k ≤ cs.length) (h : (cs.drop k).dropWhile input.isSpace = first :: rest) :
    input.charEffect cs k 0 = (some first, cs.length - rest.length, 0) := by
  have e := List.takeWhile_append_dropWhile (p := input.isSpace) (l := cs.drop k)
  rw [h] at e
  have hl := congrArg List.length e
  simp only [List.length_append, List.length_cons, List.length_drop] at hl
  have hd : cs.drop (k + ((cs.drop k).takeWhile input.isSpace).length) = first :: rest := by
    rw [← List.drop_drop, drop_length_takeWhile, h]
  unfold input.charEffect input.sentryEffect
  simp only [bne_self_eq_false, Bool.false_eq_true, ite_false]
  rw [if_neg (by rw [List.length_drop]; cxx_omega)]
  simp only [hd, List.headD_cons]
  congr 2
  cxx_omega

/-- The character `get` returned, as `static_cast<char>`. -/
theorem signExtend_asInt (c : BitVec 8) : BitVec.signExtend 8 (input.asInt c) = c := by revert c; decide

/-- A character `get` or `peek` returned is not `EOF`. -/
theorem asInt_ne_eof : ∀ c : BitVec 8, (input.asInt c == 4294967295#32) = false := by decide

/-- **`at_number_end()`** (the lambda of `operator>>`, `io.cpp:39`), whose object at `L` holds the stream `p`: the
next character is white space or the end (`in.peek()` then sets the end bit); only the stream's block changes. -/
theorem at_number_end_correct (L : Nat) (p : Ptr) (cs : List (BitVec 8)) (j : Nat) (M : Mem)
    (hL : M.read (.loc L [0]) = some (.ptr p)) (h : istreamAt M p cs j 0) (Q : Bool → Mem → Prop)
    (E : Exn → Mem → Prop)
    (hq : ∀ M', istreamAt M' p cs j (if cs.drop j = [] then input.eofBit else 0) →
      (∀ b, p.block ≠ some b → M'.val b = M.val b) → (M.wf → M'.wf) → M'.next = M.next →
      Q (atEnd (cs.drop j)) M') :
    wp (Cpp.yabil.bigint.«operator>>».lambda_1.«operator()» (.loc L [])) Q E M := by
  unfold Cpp.yabil.bigint.«operator>>».lambda_1.«operator()»
  simp only [wp_bind, Ptr.field_loc, List.nil_append, wp_load, hL]
  refine ⟨_, rfl, p, rfl, ?_⟩
  refine wp_input_peek h _ _ (fun M' h' hcM' => ?_)
  obtain ⟨hfr, hwf', hn', _, _⟩ := hcM'
  unfold input.peekEffect at h' ⊢
  cases hd : cs.drop j with
  | nil =>
    simp only [hd, bne_self_eq_false, Bool.false_eq_true, ite_false, ite_true, atEnd] at h' hq ⊢
    rw [show (0 : BitVec 8) ||| input.eofBit = input.eofBit from by decide] at h'
    have heof : (input.eof == 4294967295#32) = true := by decide
    simp only [heof, Bool.true_eq_false, false_implies, true_and, not_false_eq_true, true_implies]
    exact hq M' h' hfr hwf' hn'
  | cons c t =>
    simp only [hd, bne_self_eq_false, Bool.false_eq_true, ite_false, reduceCtorEq, atEnd] at h' hq ⊢
    simp only [asInt_ne_eof, Bool.not_false, ite_true, wp_bind, ctype.isspace, wp_ctype_classify_char, wp_pure]
    have := hq M' h' hfr hwf' hn'
    simp only [input.isSpace] at this
    cases hs : ctype.space c.toNat <;> simp_all [Arith.toBool]

/-! ## The digits after the first character -/

/-- The get position of the stream object at `p`. -/
def getPos (M : Mem) (p : Ptr) : Nat :=
  match M.read (p.field 4) with
  | some (.bv _ x) => x.toNat
  | _ => 0

/-- `getPos` reads the position of a stream. -/
theorem getPos_eq {M : Mem} {p : Ptr} {cs : List (BitVec 8)} {j : Nat} {st : BitVec 8}
    (h : istreamAt M p cs j st) : getPos M p = j := by
  obtain ⟨base, fill, width, put, hr, hk, hlen⟩ := h
  unfold getPos
  rw [Mem.read_field _ _ _ 4 hr]
  simp only [istreamFields, List.getElem?_cons_succ, List.getElem?_cons_zero, BitVec.toNat_ofNat]
  cxx_omega

/-- `result` of `operator>>`, in block `R`, while it reads the digits: canonical, worth `v`, its storage in blocks from
`m.next + 2` on but the lambda's `L`. -/
def ResultAt (m M : Mem) (R L : Nat) (v : Nat) : Prop :=
  ∃ xs s, bigIntAt M R [] xs s ∧ WellFormed xs s ∧ toInt xs s = v ∧
    ∀ d b, vectorData M (.loc R ([] ++ [0])) d → d.block = some b → m.next + 2 ≤ b ∧ b ≠ L

/-- The blocks `operator>>` keeps while it reads: those below `m.next` but the stream's `ib`, `first`'s `F` and the
lambda's `L`. -/
def ReadBlocksUnchanged (m : Mem) (ib F L : Nat) (M M' : Mem) : Prop :=
  ∀ b, (b < m.next ∧ b ≠ ib) ∨ b = F ∨ b = L → M'.val b = M.val b

/-- `result` is kept by a change of no block from `m.next` on below `M.next`. -/
theorem resultAt_frame {m M M' : Mem} {R L v : Nat} (h : ResultAt m M R L v) (hwf : M.wf) (hR : m.next < R)
    (hf : ∀ b, m.next ≤ b → b < M.next → M'.val b = M.val b) : ResultAt m M' R L v := by
  obtain ⟨xs, s, hb, hw, ht, hs⟩ := h
  have hRn : R < M.next := Mem.blk_lt_of_read hwf hb.2
  have hk := bigint_keep hb (hf R (by cxx_omega) hRn) (fun d b hd e =>
    hf b (by have := hs d b hd e; cxx_omega) (vectorData_blk_lt hb.1 hd hwf b e))
  exact ⟨xs, s, hk.1, hw, ht, fun d b hd e => hs d b ((hk.2 d).mp hd) e⟩

/-- The loop of `operator>>` as `cxx_vcgen` leaves it, on the stream at `(ib, ip)`, with `result` at `R` and the lambda
at `L`. -/
abbrev readLoop (ib : Nat) (ip : List Nat) (R L : Nat) : CxxM Cpp.yabil.bigint.«operator>>».loop1.State :=
  forIn forever ({} : Cpp.yabil.bigint.«operator>>».loop1.State) fun _ __s => do
    let __t17 ← Cpp.yabil.bigint.«operator>>».lambda_1.«operator()» (Ptr.loc L [])
    if (!__t17) = false then pure (ForInStep.done {})
      else do
        let __t18 ← input.get (Ptr.loc ib ip)
        let __t19 ← ctype.tolower (BitVec.setWidth 32 (BitVec.signExtend 8 __t18))
        let __t20 ← Cpp.yabil.bigint.get_digit_value __t19
        Cpp.yabil.bigint.check_conversion (BitVec.signExtend 8 __t18) __t20 10#32
        let __t21 ← alloc CppClass.yabil.bigint.BigInt.indeterminate
        onThrow (Cpp.yabil.bigint.BigInt.«ctor<int>» __t21 10#32) (free __t21)
        let _ ← onThrow (Cpp.yabil.bigint.BigInt.«operator*=» (Ptr.loc R []) __t21) do
          Cpp.yabil.bigint.BigInt.dtor __t21
          free __t21
        Cpp.yabil.bigint.BigInt.dtor __t21
        free __t21
        let __t25 ← alloc CppClass.yabil.bigint.BigInt.indeterminate
        onThrow (Cpp.yabil.bigint.BigInt.«ctor<int>» __t25 __t20) (free __t25)
        let _ ← onThrow (Cpp.yabil.bigint.BigInt.«operator+=» (Ptr.loc R []) __t25) do
          Cpp.yabil.bigint.BigInt.dtor __t25
          free __t25
        Cpp.yabil.bigint.BigInt.dtor __t25
        free __t25
        pure (ForInStep.yield {})

set_option maxHeartbeats 4000000 in
/-- The loop of `operator>>` (`io.cpp:50`) on the stream at `(ib, ip)`, read up to `j0`, with the text `rest` left: for
each character up to the next white space (the token `rest.takeWhile notSpace`), `in.get()`, `check_conversion`, then
`result *= BigInt(10); result += BigInt(converted)`. From `result` worth the value of `pre`, it ends worth the value of
`pre` and the token when its characters are digits, at the white space or the end after it (the end bit then set);
otherwise `check_conversion` throws on the first character of the token that is not a digit, the stream just after
it. -/
theorem read_digits (m : Mem) (ib : Nat) (ip : List Nat) (cs rest : List (BitVec 8)) (j0 : Nat)
    (hj0 : cs.drop j0 = rest) (F R L : Nat) (hF : F = m.next) (hR : R = m.next + 1) (hLm : m.next + 2 ≤ L)
    (hib : ib < m.next) (hcc : Cpp.string_literal_82683723CC06759E.memoryBlock < m.next ∧ Cpp.string_literal_82683723CC06759E.memoryBlock ≠ ib)
    (htn : Cpp.string_literal_C0D00CC892FF84B.memoryBlock < m.next ∧ Cpp.string_literal_C0D00CC892FF84B.memoryBlock ≠ ib)
    (pre : List (BitVec 8)) (hpre : pre.length ≤ 1) (hpreok : ∀ c ∈ pre, digitOk 10 c = true)
    (hlen : cs.length < 2 ^ 50) (M : Mem) (hwf : M.wf) (hLM : L < M.next) (h : istreamAt M (.loc ib ip) cs j0 0)
    (hL : M.read (.loc L [0]) = some (.ptr (.loc ib ip))) (hl : ConvLits M)
    (hacc : ResultAt m M R L (digitsValue 10 pre))
    (Q : Cpp.yabil.bigint.«operator>>».loop1.State → Mem → Prop) (E : Exn → Mem → Prop)
    (hq : (∀ c ∈ rest.takeWhile notSpace, digitOk 10 c = true) → ∀ M', M'.wf → M.next ≤ M'.next →
      istreamAt M' (.loc ib ip) cs (j0 + (rest.takeWhile notSpace).length)
        (if rest.dropWhile notSpace = [] then input.eofBit else 0) →
      ResultAt m M' R L (digitsValue 10 (pre ++ rest.takeWhile notSpace)) → ReadBlocksUnchanged m ib F L M M' → Q {} M')
    (hE : (∃ c ∈ rest.takeWhile notSpace, digitOk 10 c = false) → ∀ e M', e.type = "std::invalid_argument" →
      M'.wf → M.next ≤ M'.next →
      istreamAt M' (.loc ib ip) cs (j0 + ((rest.takeWhile notSpace).takeWhile (digitOk 10)).length + 1) 0 →
      (∃ v, ResultAt m M' R L v) → ReadBlocksUnchanged m ib F L M M' → E e M') :
    wp (readLoop ib ip R L) Q E M := by
  unfold readLoop
  have hTle : j0 + (rest.takeWhile notSpace).length ≤ cs.length := by
    have h1 := (List.takeWhile_prefix notSpace (l := rest)).length_le
    have h2 : rest.length = cs.length - j0 := by rw [← hj0, List.length_drop]
    obtain ⟨_, _, _, _, _, hk0, _⟩ := h
    cxx_omega
  have hRL : R ≠ L := by cxx_omega
  apply wp_forever _ _ (fun _ M' => ∃ j, j ≤ (rest.takeWhile notSpace).length ∧
      (∀ c ∈ (rest.takeWhile notSpace).take j, digitOk 10 c = true) ∧
      istreamAt M' (.loc ib ip) cs (j0 + j) 0 ∧
      ResultAt m M' R L (digitsValue 10 (pre ++ (rest.takeWhile notSpace).take j)) ∧
      ReadBlocksUnchanged m ib F L M M' ∧ M'.wf ∧ M.next ≤ M'.next)
    (fun _ M' => cs.length - getPos M' (.loc ib ip))
  · exact ⟨0, Nat.zero_le _, by simp, h, by simpa using hacc, fun _ _ => rfl, hwf, Nat.le_refl _⟩
  rintro _ M' ⟨j, hjT, hok, hs', hacc', hkeep, hwf', hn'⟩
  have hL' : M'.read (.loc L [0]) = some (.ptr (.loc ib ip)) := by
    rw [Mem.read_of_val_eq (hkeep L (.inr (.inr rfl)))]; exact hL
  have hdrop : cs.drop (j0 + j) = rest.drop j := by rw [← List.drop_drop, hj0]
  simp only [wp_bind]
  refine at_number_end_correct L _ cs (j0 + j) M' hL' hs' _ _ (fun M1 hs1 hfr1 hwf1 hn1 => ?_)
  have hwf1 := hwf1 hwf'
  have hM1 : ∀ b, b ≠ ib → M1.val b = M'.val b := fun b hb => hfr1 b (by simp [Ptr.block]; exact Ne.symm hb)
  by_cases hjn : j = (rest.takeWhile notSpace).length
  · -- The end of the token: white space or the end follows.
    subst hjn
    have hD : rest.drop (rest.takeWhile notSpace).length = rest.dropWhile notSpace := drop_length_takeWhile _ _
    rw [hdrop, hD] at hs1 ⊢
    rw [atEnd_dropWhile]
    simp only [Bool.not_true, ite_true, wp_pure]
    rw [List.take_length] at hok hacc'
    exact hq hok M1 hwf1 (by cxx_omega) hs1 (resultAt_frame hacc' hwf' (by cxx_omega) (fun b hb _ => hM1 b (by cxx_omega)))
      (fun b hb => by rw [hM1 b (by cxx_omega), hkeep b hb])
  -- A character of the token: `get` reads it.
  have hj : j < (rest.takeWhile notSpace).length := by cxx_omega
  obtain ⟨hdj, hpj⟩ := drop_of_lt_takeWhile notSpace rest hj
  have hcT : (rest.takeWhile notSpace)[j] ∈ rest.takeWhile notSpace := List.getElem_mem hj
  have hsnoc : (rest.takeWhile notSpace).take (j + 1) =
      (rest.takeWhile notSpace).take j ++ [(rest.takeWhile notSpace)[j]] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hj]; rfl
  have htw : digitOk 10 (rest.takeWhile notSpace)[j] = false →
      ((rest.takeWhile notSpace).takeWhile (digitOk 10)).length = j := takeWhile_length_of_false hj hok
  generalize (rest.takeWhile notSpace)[j] = c at hdj hpj hcT hsnoc htw
  rw [hdrop, hdj] at hs1 ⊢
  simp only [reduceCtorEq, ite_false] at hs1
  have hsp : input.isSpace c = false := by simpa [notSpace] using hpj
  simp only [atEnd, hsp, Bool.not_false, Bool.true_eq_false, ite_false, wp_bind]
  refine wp_input_get hs1 _ _ (fun M2 hs2 hcM2 => ?_)
  obtain ⟨hfr2, hwf2, hn2, _, _⟩ := hcM2
  have hge : input.getEffect cs (j0 + j) 0 = (input.asInt c, j0 + j + 1, 0) := by
    unfold input.getEffect; simp [hdrop, hdj]
  rw [hge] at hs2 ⊢
  have hwf2 := hwf2 hwf1
  have hM2 : ∀ b, b ≠ ib → M2.val b = M'.val b := fun b hb => by
    rw [hfr2 b (by simp [Ptr.block]; exact Ne.symm hb), hM1 b hb]
  simp only []
  rw [signExtend_asInt, wp_ctype_tolower]
  refine wp_consequence (fun r M3 h => ?_) (fun _ _ h => h.elim) (get_digit_value_lower c M2)
  obtain ⟨hM3, rfl⟩ := h
  subst M3
  have hl2 : ConvLits M2 := convLits_of_val hl (by rw [hM2 _ hcc.2, hkeep _ (.inl hcc)])
    (by rw [hM2 _ htn.2, hkeep _ (.inl htn)])
  have hn2' : M2.next = M'.next := by cxx_omega
  by_cases hbad : digitOk 10 c = false
  · -- Not a digit: `check_conversion` throws.
    refine check_conversion_throws c (10#32) hbad M2 hwf2 hl2 _ _ (fun e M'' ⟨hty, hwf'', hn'', hfr''⟩ => ?_)
    refine hE ⟨c, hcT, hbad⟩ e M'' hty hwf'' (by cxx_omega)
      (by rw [htw hbad]; exact istreamAt_of_read hs2 (Mem.read_of_val_eq (hfr'' ib (by cxx_omega))))
      ⟨_, resultAt_frame hacc' hwf' (by cxx_omega) (fun b hb hb' => by rw [hfr'' b (by cxx_omega), hM2 b (by cxx_omega)])⟩
      (fun b hb => by rw [hfr'' b (by cxx_omega), hM2 b (by cxx_omega), hkeep b hb])
  have hokc : digitOk 10 c = true := by simpa using hbad
  refine check_conversion_ok c (10#32) hokc _ _ _ ?_
  have hacc2 := resultAt_frame hacc' hwf' (by cxx_omega) (fun b hb _ => hM2 b (by cxx_omega))
  obtain ⟨xs, sx, hbx, hwx, htx, hsx⟩ := hacc2
  have hpok : ∀ x ∈ pre ++ (rest.takeWhile notSpace).take j, digitOk 10 x = true := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hpreok x hx
    · exact hok x hx
  have hlx := length_le_digits (by decide : 10 ≤ 16) hwx hpok htx
  have hplen : (pre ++ (rest.takeWhile notSpace).take j).length ≤ j + 1 := by simp; cxx_omega
  have hVlt := digitsValue_lt_pow _ hpok
  have hV16 : digitsValue 10 (pre ++ (rest.takeWhile notSpace).take j) < 16 ^ (j + 1) :=
    Nat.lt_of_lt_of_le hVlt (Nat.le_trans (Nat.pow_le_pow_left (by decide) _)
      (Nat.pow_le_pow_right (by decide) hplen))
  have hxst : ∀ d b, vectorData M2 (.loc R ([] ++ [0])) d → d.block = some b →
      (m.next + 2 ≤ b ∧ b ≠ L) ∧ b < M2.next :=
    fun d b hd hb => ⟨hsx d b hd hb, vectorData_blk_lt hbx.1 hd hwf2 b hb⟩
  -- `BigInt(10)` in block `X = M2.next`.
  rw [wp_alloc, wp_onThrow]
  obtain ⟨u0, u1, hu⟩ := alloc_bigint_read M2
  refine wp_consequence (fun _ M3 h3 => ?_) (fun _ _ h => h.elim)
    (ctor_int_correct M2.next [] (10#32) _ (Mem.wf_allocate hwf2 _) u0 u1 hu)
  obtain ⟨ys, sy, hby, hwy, hty, hwf3, hn3, hfr3, hst3, -⟩ := h3
  simp only [Mem.allocate_next] at hn3 hfr3 hst3
  have hty' : toInt ys sy = 10 := by rw [hty]; rfl
  have hf3 : ∀ b, b < M2.next → M3.val b = M2.val b := fun b hb => by
    rw [hfr3 b (by cxx_omega) (by cxx_omega), alloc_val _ _ b hb]
  have hbx3 := bigint_keep hbx (hf3 R (by cxx_omega)) (fun d b hd hb => hf3 b (hxst d b hd hb).2)
  have hly : ys.length ≤ 1 := length_le_of_value_lt_pow16 hwy.1
    (by rw [value_eq_of_toInt (v := 10) hty']; decide)
  -- `result *= BigInt(10)`.
  rw [wp_onThrow]
  refine wp_consequence (fun _ M4 h4 => ?_) (fun _ _ h => h.elim)
    (mulAssign_correct R [] M2.next [] xs ys sx sy M3 hwf3 hbx3.1 hby hwx.2.2 hwy.2.2 (by cxx_omega) (by cxx_omega))
  obtain ⟨-, zs, sz, hbz, hwz, htz, hwf4, hn4, hfr4, hst4, -⟩ := h4
  have hxst3 : ∀ d b, vectorData M3 (.loc R ([] ++ [0])) d → d.block = some b →
      (m.next + 2 ≤ b ∧ b ≠ L) ∧ b < M2.next :=
    fun d b hd hb => hxst d b ((hbx3.2 d).mp hd) hb
  have hf4 : ∀ b, b < M3.next → b ≠ R → (b < m.next + 2 ∨ b = L ∨ M2.next ≤ b) → M4.val b = M3.val b :=
    fun b hb hbr hbl => hfr4 b hb hbr (fun d hd e => by have := hxst3 d b hd e; cxx_omega)
  have hzst : ∀ d b, vectorData M4 (.loc R ([] ++ [0])) d → d.block = some b → M3.next ≤ b ∧ b < M4.next :=
    fun d b hd hb => ⟨hst4 d hd b hb, vectorData_blk_lt hbz.1 hd hwf4 b hb⟩
  -- `~BigInt()` and the free of the temporary.
  have hby4 := bigint_keep hby (hf4 _ (by cxx_omega) (by cxx_omega) (.inr (.inr (Nat.le_refl _))))
    (fun d b hd hb => hf4 b (vectorData_blk_lt hby.1 hd hwf3 b hb) (by have := hst3 d hd b hb; cxx_omega)
      (.inr (.inr (by have := hst3 d hd b hb; cxx_omega))))
  simp only [wp_free_loc]
  refine dtor_free_temp hwf4 hby4.1 (fun d hd e => by
      have := hst3 d ((hby4.2 d).mp hd) _ e; cxx_omega) _ _ (fun M5 hwf5 hn5 hfr5 => ?_)
  have hf5 : ∀ b, b ≠ M2.next → (b < M2.next ∨ M3.next ≤ b) → M5.val b = M4.val b := fun b h1 h2 =>
    hfr5 b h1 (fun d hd e => by
      have := hst3 d ((hby4.2 d).mp hd) b e; have := vectorData_blk_lt hby.1 ((hby4.2 d).mp hd) hwf3 b e; cxx_omega)
  -- `BigInt(converted)` in block `Y = M5.next`.
  rw [wp_alloc, wp_onThrow]
  obtain ⟨w0, w1, hw⟩ := alloc_bigint_read M5
  refine wp_consequence (fun _ M6 h6 => ?_) (fun _ _ h => h.elim)
    (ctor_int_correct M5.next [] (BitVec.ofInt 32 (digitOf c)) _ (Mem.wf_allocate hwf5 _) w0 w1 hw)
  obtain ⟨vs, sv, hbv, hwv, htv, hwf6, hn6, hfr6, hst6, -⟩ := h6
  simp only [Mem.allocate_next] at hn6 hfr6 hst6
  rw [toInt_digitOf] at htv
  have hf6 : ∀ b, b < M5.next → M6.val b = M5.val b := fun b hb => by
    rw [hfr6 b (by cxx_omega) (by cxx_omega), alloc_val _ _ b hb]
  have hdj : 0 ≤ digitOf c ∧ digitOf c < 10 := by simpa [digitOk] using hokc
  have hlv : vs.length ≤ 1 := length_le_of_value_lt_pow16 hwv.1 (by
    rw [value_eq_of_toInt (v := (digitOf c).toNat) (by rw [htv]; cxx_omega)]; cxx_omega)
  have hbz6 := bigint_keep hbz (by rw [hf6 R (by cxx_omega), hf5 R (by cxx_omega) (.inl (by cxx_omega))])
    (fun d b hd hb => by
      have := hzst d b hd hb
      rw [hf6 b (by cxx_omega), hf5 b (by cxx_omega) (.inr this.1)])
  have hVz : value zs = digitsValue 10 (pre ++ (rest.takeWhile notSpace).take j) * 10 := by
    rw [htx, hty'] at htz; exact value_eq_of_toInt (by rw [htz]; push_cast; rfl)
  have hlz : zs.length ≤ j + 2 := length_le_of_value_lt_pow16 hwz.1 (by
    rw [hVz, Nat.pow_succ]; exact Nat.mul_lt_mul_of_lt_of_le hV16 (by cxx_omega) (by cxx_omega))
  -- `result += BigInt(converted)`.
  rw [wp_onThrow]
  refine wp_consequence (fun _ M7 h7 => ?_) (fun _ _ h => h.elim)
    (add_assign_correct R [] M5.next [] zs vs sz sv M6 hwf6 hbz6.1 hbv hwz hwv (by cxx_omega) (by cxx_omega) (by cxx_omega)
      (fun d hd e => by have := hzst d R ((hbz6.2 d).mp hd) e; cxx_omega)
      (fun d hd e => by have := hzst d _ ((hbz6.2 d).mp hd) e; cxx_omega)
      (fun d hd e => by have := hst6 d hd R e; cxx_omega)
      (fun dx dy hdx hdy b hb hb' => by
        have := hzst dx b ((hbz6.2 dx).mp hdx) hb; have := hst6 dy hdy b hb'; cxx_omega))
  obtain ⟨-, zs', sz', hbz', hwz', htz', hwf7, hn7, hfr7, hst7, -⟩ := h7
  have hzst6 : ∀ d b, vectorData M6 (.loc R ([] ++ [0])) d → d.block = some b → M3.next ≤ b ∧ b < M4.next :=
    fun d b hd hb => hzst d b ((hbz6.2 d).mp hd) hb
  have hf7 : ∀ b, b < M6.next → b ≠ R → (b < M3.next ∨ M4.next ≤ b) → M7.val b = M6.val b :=
    fun b hb hbr hbl => hfr7 b hb hbr (fun d hd e => by have := hzst6 d b hd e; cxx_omega)
  -- `~BigInt()` and the free of the second temporary.
  have hbv7 := bigint_keep hbv (hf7 _ (by cxx_omega) (by cxx_omega) (.inr (by cxx_omega)))
    (fun d b hd hb => hf7 b (vectorData_blk_lt hbv.1 hd hwf6 b hb) (by have := hst6 d hd b hb; cxx_omega)
      (.inr (by have := hst6 d hd b hb; cxx_omega)))
  simp only [wp_free_loc]
  refine dtor_free_temp hwf7 hbv7.1 (fun d hd e => by
      have := hst6 d ((hbv7.2 d).mp hd) _ e; cxx_omega) _ _ (fun M8 hwf8 hn8 hfr8 => ?_)
  have hf8 : ∀ b, b ≠ M5.next → (b < M5.next ∨ M6.next ≤ b) → M8.val b = M7.val b := fun b h1 h2 =>
    hfr8 b h1 (fun d hd e => by
      have := hst6 d ((hbv7.2 d).mp hd) b e; have := vectorData_blk_lt hbv.1 ((hbv7.2 d).mp hd) hwf6 b e; cxx_omega)
  -- The blocks below `m.next`, `F` and `L` are as after `get`.
  have hF8 : ∀ b, (b < m.next ∨ b = F ∨ b = L) → M8.val b = M2.val b := fun b hb => by
    have hb2 : b < M2.next := by cxx_omega
    have hbR : b ≠ R := by cxx_omega
    rw [hf8 b (by cxx_omega) (.inl (by cxx_omega)), hf7 b (by cxx_omega) hbR (.inl (by cxx_omega)), hf6 b (by cxx_omega),
      hf5 b (by cxx_omega) (.inl (by cxx_omega)), hf4 b (by cxx_omega) hbR (by cxx_omega), hf3 b hb2]
  have hs8 : istreamAt M8 (.loc ib ip) cs (j0 + (j + 1)) 0 := by
    rw [← Nat.add_assoc]; exact istreamAt_of_read hs2 (Mem.read_of_val_eq (hF8 ib (.inl hib)))
  have hbz8 := bigint_keep hbz' (hf8 R (by cxx_omega) (.inl (by cxx_omega))) (fun d b hd hb => by
    have hlt := vectorData_blk_lt hbz'.1 hd hwf7 b hb
    by_cases hb6 : b < M6.next
    · have := hzst6 d b (hst7 d b hd hb hb6) hb; exact hf8 b (by cxx_omega) (.inl (by cxx_omega))
    · exact hf8 b (by cxx_omega) (.inr (by cxx_omega)))
  rw [wp_pure]
  refine ⟨⟨j + 1, by cxx_omega, fun x hx => ?_, hs8, ⟨zs', sz', hbz8.1, hwz', ?_, fun d b hd hb => ?_⟩,
    fun b hb => ?_, hwf8, by cxx_omega⟩, ?_⟩
  · rw [hsnoc] at hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hok x hx
    · rw [List.mem_singleton.mp hx]; exact hokc
  · rw [hsnoc, ← List.append_assoc, digitsValue_snoc, htz', htz, htx, hty', htv]
    have := Int.toNat_of_nonneg hdj.1
    push_cast
    cxx_omega
  · have hd7 := (hbz8.2 d).mp hd
    have hlt := vectorData_blk_lt hbz'.1 hd7 hwf7 b hb
    by_cases hb6 : b < M6.next
    · have := hzst6 d b (hst7 d b hd7 hb hb6) hb; cxx_omega
    · cxx_omega
  · rw [hF8 b (by cxx_omega), hM2 b (by cxx_omega), hkeep b hb]
  · rw [getPos_eq hs8, getPos_eq hs']
    cxx_omega

/-! ## The end of `operator>>` -/

/-- `atEnd` is the end of the token. -/
theorem atEnd_iff (L : List (BitVec 8)) : atEnd L = true ↔ L.takeWhile notSpace = [] := by
  cases L with
  | nil => simp [atEnd]
  | cons c t => cases hc : input.isSpace c <;> simp [atEnd, hc, List.takeWhile_cons, notSpace]

/-- The way out of `operator>>` after an exception, as `cxx_vcgen` leaves it: the free of the lambda (`L`), `~BigInt()`
of `result` (`R`), the frees of `R` and `first` (`F`). -/
abbrev unwind (F R L : Nat) (E : Exn → Mem → Prop) (e : Exn) (M : Mem) : Prop :=
  (M.val L).isSome = true ∧ wp (Cpp.yabil.bigint.BigInt.dtor (Ptr.loc R []))
    (fun _ M' => (M'.val R).isSome = true ∧ ((M'.deallocate R).val F).isSome = true ∧
      E e ((M'.deallocate R).deallocate F)) (fun _ _ => False) (M.deallocate L)

/-- `unwind` destroys `result` and frees the three blocks: the blocks below `m.next` keep their values. -/
theorem unwind_intro (m : Mem) (F R L : Nat) (hF : F = m.next) (hR : R = m.next + 1) (hLm : m.next + 2 ≤ L)
    (E : Exn → Mem → Prop) (e : Exn) (M : Mem) (hwf : M.wf) (v : Nat) (hacc : ResultAt m M R L v)
    (hL : (M.val L).isSome = true) (hFs : (M.val F).isSome = true)
    (hE : ∀ M', M'.wf → M.next ≤ M'.next → (∀ b, b < m.next → M'.val b = M.val b) → E e M') :
    unwind F R L E e M := by
  obtain ⟨xs, s, hb, hw, ht, hs⟩ := hacc
  refine ⟨hL, ?_⟩
  obtain ⟨vL, hvL⟩ := Option.isSome_iff_exists.mp hL
  have hLn : L < M.next := Mem.blk_lt_of_val hwf hvL
  have hRn : R < M.next := Mem.blk_lt_of_read hwf hb.2
  have hk := bigint_keep (M' := M.deallocate L) hb (Mem.val_deallocate_ne (by cxx_omega)) (fun d b hd e =>
    Mem.val_deallocate_ne (by have := hs d b hd e; cxx_omega))
  refine bigint_dtor (Mem.wf_deallocate hwf hLn) hk.1 _ _ (fun M1 hwf1 hn1 hf1 => ?_)
  have hM1 : ∀ b, b < m.next + 2 → b ≠ L → M1.val b = M.val b := fun b hb hbL => by
    rw [hf1 b (fun d hd e => by have := hs d b ((hk.2 d).mp hd) e; cxx_omega), Mem.val_deallocate_ne hbL]
  refine ⟨by rw [hM1 R (by cxx_omega) (by cxx_omega)]; exact Mem.val_isSome_of_read hb.2, ?_, ?_⟩
  · rw [Mem.val_deallocate_ne (by cxx_omega), hM1 F (by cxx_omega) (by cxx_omega)]; exact hFs
  · refine hE _ (Mem.wf_deallocate (Mem.wf_deallocate hwf1 (by simp at hn1; cxx_omega)) (by simp at hn1 ⊢; cxx_omega))
      (by simp at hn1 ⊢; cxx_omega) (fun b hb => ?_)
    rw [Mem.val_deallocate_ne (by cxx_omega), Mem.val_deallocate_ne (by cxx_omega), hM1 b (by cxx_omega) (by cxx_omega)]

/-- The loop and the end of `operator>>` as `cxx_vcgen` leaves them: `result.set_sign(sign)`,
`bigint = std::move(result)`, the free of the lambda, `~BigInt()` of `result`, the frees of `result` and `first`. -/
abbrev readTail (nb : Nat) (np : List Nat) (ib : Nat) (ip : List Nat) (F R L : Nat) (sign : BitVec 8)
    (Q : Ptr → Mem → Prop) (E : Exn → Mem → Prop) (M : Mem) : Prop :=
  wp (readLoop ib ip R L)
    (fun _ M4 => wp (Cpp.yabil.bigint.BigInt.set_sign (Ptr.loc R []) sign)
      (fun _ M5 => wp (Cpp.yabil.bigint.BigInt.«operator=(BigInt &&)» (Ptr.loc nb np) (Ptr.loc R []))
        (fun _ M6 => (M6.val L).isSome = true ∧
          wp (Cpp.yabil.bigint.BigInt.dtor (Ptr.loc R []))
            (fun _ M7 => (M7.val R).isSome = true ∧ ((M7.deallocate R).val F).isSome = true ∧
              Q (Ptr.loc ib ip) ((M7.deallocate R).deallocate F))
            (fun e M7 => (M7.val F).isSome = true ∧ E e (M7.deallocate F)) (M6.deallocate L))
        (unwind F R L E) M5)
      (unwind F R L E) M4)
    (unwind F R L E) M

set_option maxHeartbeats 4000000 in
/-- The loop and the end of `operator>>`: with `result` worth the value of `pre`, `bigint` gets the canonical
`BigInt` of `sign` applied to the value of `pre` and the token when its characters are digits, and the stream is at the
white space or the end after the token; otherwise `std::invalid_argument` on the first character of the token that is
not a digit, the stream just after it, after which `result` is destroyed. -/
theorem read_tail (m : Mem) (ib : Nat) (ip : List Nat) (cs rest : List (BitVec 8)) (j0 : Nat)
    (hj0 : cs.drop j0 = rest) (F R L : Nat) (hF : F = m.next) (hR : R = m.next + 1) (hLm : m.next + 2 ≤ L)
    (hib : ib < m.next) (hcc : Cpp.string_literal_82683723CC06759E.memoryBlock < m.next ∧ Cpp.string_literal_82683723CC06759E.memoryBlock ≠ ib)
    (htn : Cpp.string_literal_C0D00CC892FF84B.memoryBlock < m.next ∧ Cpp.string_literal_C0D00CC892FF84B.memoryBlock ≠ ib)
    (nb : Nat) (np : List Nat) (xs : List (BitVec W)) (s : BitVec 8) (hnb : nb < m.next ∧ nb ≠ ib)
    (sign : BitVec 8) (hsign : sign = 0 ∨ sign = 1)
    (pre : List (BitVec 8)) (hpre : pre.length ≤ 1) (hpreok : ∀ c ∈ pre, digitOk 10 c = true)
    (hlen : cs.length < 2 ^ 50) (M : Mem) (hwf : M.wf) (hLM : L < M.next) (h : istreamAt M (.loc ib ip) cs j0 0)
    (hL : M.read (.loc L [0]) = some (.ptr (.loc ib ip))) (hl : ConvLits M) (hFs : (M.val F).isSome = true)
    (hacc : ResultAt m M R L (digitsValue 10 pre)) (hx : bigIntAt M nb np xs s)
    (hxst : ∀ d b, vectorData M (.loc nb (np ++ [0])) d → d.block = some b → b < m.next ∧ b ≠ ib)
    (Q : Ptr → Mem → Prop) (E : Exn → Mem → Prop)
    (hq : (∀ c ∈ rest.takeWhile notSpace, digitOk 10 c = true) → ∀ M', M'.wf → M.next ≤ M'.next →
      istreamAt M' (.loc ib ip) cs (j0 + (rest.takeWhile notSpace).length)
        (if rest.dropWhile notSpace = [] then input.eofBit else 0) →
      (∃ zs sz, bigIntAt M' nb np zs sz ∧ WellFormed zs sz ∧
        toInt zs sz = (if sign = 1 then -1 else 1) * (digitsValue 10 (pre ++ rest.takeWhile notSpace) : Int) ∧
        ∀ d, vectorData M' (.loc nb (np ++ [0])) d → ∀ b, d.block = some b → m.next ≤ b) →
      (∀ b, b < m.next → b ≠ ib → b ≠ nb → (∀ d, vectorData M (.loc nb (np ++ [0])) d → d.block ≠ some b) →
        M'.val b = M.val b) → Q (Ptr.loc ib ip) M')
    (hE : (∃ c ∈ rest.takeWhile notSpace, digitOk 10 c = false) → ∀ e M', e.type = "std::invalid_argument" →
      M'.wf → M.next ≤ M'.next →
      istreamAt M' (.loc ib ip) cs (j0 + ((rest.takeWhile notSpace).takeWhile (digitOk 10)).length + 1) 0 →
      (∀ b, b < m.next → b ≠ ib → M'.val b = M.val b) → E e M') :
    readTail nb np ib ip F R L sign Q E M := by
  refine read_digits m ib ip cs rest j0 hj0 F R L hF hR hLm hib hcc htn pre hpre hpreok hlen M hwf hLM h hL hl hacc
    _ _ (fun hall M4 hwf4 hn4 hs4 hacc4 hkeep4 => ?_) (fun hbad e M4 hty hwf4 hn4 hs4 ⟨v, hacc4⟩ hkeep4 => ?_)
  rotate_left
  · refine unwind_intro m F R L hF hR hLm E e M4 hwf4 v hacc4 ?_ ?_ (fun M' hwf' hn' hfr' => ?_)
    · rw [hkeep4 L (.inr (.inr rfl))]; exact Mem.val_isSome_of_read hL
    · rw [hkeep4 F (.inr (.inl rfl))]; exact hFs
    · exact hE hbad e M' hty hwf' (by cxx_omega) (istreamAt_of_read hs4 (Mem.read_of_val_eq (hfr' ib hib)))
        (fun b hb hbi => by rw [hfr' b hb, hkeep4 b (.inl ⟨hb, hbi⟩)])
  -- `result.set_sign(sign)`.
  obtain ⟨zs, sz, hbz, hwz, htz, hsz⟩ := hacc4
  refine set_sign_correct R [] zs sz M4 hbz hwz hwf4 sign hsign _ _ (fun M5 hb5 hw5 ht5 hwf5 hn5 hf5 hvd5 _ => ?_)
  -- `bigint = std::move(result)`.
  have hx4 := bigint_keep hx (hkeep4 nb (.inl hnb)) (fun d b hd e => hkeep4 b (.inl (hxst d b hd e)))
  have hx5 := bigint_keep hx4.1 (hf5 nb (by cxx_omega))
    (fun d b hd e => hf5 b (by have := hxst d b ((hx4.2 d).mp hd) e; cxx_omega))
  have hvx5 : ∀ d, vectorData M5 (.loc nb (np ++ [0])) d ↔ vectorData M (.loc nb (np ++ [0])) d :=
    fun d => (hx5.2 d).trans (hx4.2 d)
  obtain ⟨d4, hd4⟩ := vectorAt_data hbz.1
  have hsz5 : ∀ d b, vectorData M5 (.loc R ([] ++ [0])) d → d.block = some b → m.next + 2 ≤ b ∧ b ≠ L :=
    fun d b hd e => by rw [vectorData_unique hd (hvd5 d4 hd4)] at e; exact hsz d4 b hd4 e
  refine wp_consequence (fun r M6 h6 => ?_) (fun e M6 h6 => h6.elim)
    (move_assign_correct nb np R [] xs zs s _ M5 hwf5 hx5.1 hb5 (by cxx_omega)
      (fun d hd e => by have := hsz5 d nb hd e; cxx_omega)
      (fun d₀ hd₀ b e => ⟨by have := hxst d₀ b ((hvx5 d₀).mp hd₀) e; cxx_omega, fun d hd e' => by
        have := hxst d₀ b ((hvx5 d₀).mp hd₀) e; have := hsz5 d b hd e'; cxx_omega⟩))
  obtain ⟨-, hb6, hro6, ⟨⟨-, hrs6⟩, -⟩, hvd6, hfr6, hwf6, hn6, -, -⟩ := h6
  have hnotold : ∀ b, (m.next ≤ b ∨ b = ib) → ∀ d₀, vectorData M5 (.loc nb (np ++ [0])) d₀ → d₀.block ≠ some b :=
    fun b hb d₀ hd₀ e => by have := hxst d₀ b ((hvx5 d₀).mp hd₀) e; cxx_omega
  have hM6 : ∀ b, (m.next ≤ b ∨ b = ib) → b ≠ R → M6.val b = M4.val b := fun b hb hbR => by
    rw [hfr6 b (by cxx_omega) hbR (hnotold b hb), hf5 b hbR]
  have hL6 : M6.val L = M.val L := by rw [hM6 L (.inl (by cxx_omega)) (by cxx_omega), hkeep4 L (.inr (.inr rfl))]
  have hLn6 : L < M6.next := by cxx_omega
  refine ⟨by rw [hL6]; exact Mem.val_isSome_of_read hL, ?_⟩
  -- `~BigInt()` of the moved-from `result`, whose vector is empty.
  have hro6' : (M6.deallocate L).read (.loc R ([] ++ [0])) = some (.struct [.ptr .null, .bv 64 0, .bv 64 0]) := by
    rw [Mem.read_of_val_eq (Mem.val_deallocate_ne (by cxx_omega))]; exact hro6
  have hR6 : bigIntAt (M6.deallocate L) R [] ([] : List (BitVec W)) 0 :=
    ⟨by simpa using vectorAt_empty_of_read hro6',
      by rw [Mem.read_of_val_eq (Mem.val_deallocate_ne (by cxx_omega))]; exact hrs6⟩
  refine bigint_dtor (Mem.wf_deallocate hwf6 hLn6) hR6 _ _ (fun M7 hwf7 hn7 hf7 => ?_)
  have hm7 : ∀ b, M7.val b = (M6.deallocate L).val b := fun b => hf7 b (fun d hd e => by
    unfold vectorData at hd; rw [Mem.read_field _ _ _ 0 hro6'] at hd; simp at hd; subst hd; simp [Ptr.block] at e)
  have hR7 : (M7.val R).isSome = true := by
    rw [hm7, Mem.val_deallocate_ne (by cxx_omega)]; exact Mem.val_isSome_of_read hro6
  have hF7 : (M7.val F).isSome = true := by
    rw [hm7, Mem.val_deallocate_ne (by cxx_omega), hM6 F (.inl (by cxx_omega)) (by cxx_omega), hkeep4 F (.inr (.inl rfl))]
    exact hFs
  simp only [Mem.deallocate_next] at hn7
  refine ⟨hR7, by rw [Mem.val_deallocate_ne (by cxx_omega)]; exact hF7, ?_⟩
  have hfin : ∀ b, b ≠ R → b ≠ F → b ≠ L → ((M7.deallocate R).deallocate F).val b = M6.val b :=
    fun b h1 h2 h3 => by rw [Mem.val_deallocate_ne h2, Mem.val_deallocate_ne h1, hm7, Mem.val_deallocate_ne h3]
  have hd6 : vectorData M6 (.loc nb (np ++ [0])) d4 := hvd6 d4 (hvd5 d4 hd4)
  have hst6 : ∀ d b, vectorData M6 (.loc nb (np ++ [0])) d → d.block = some b → m.next + 2 ≤ b ∧ b ≠ L :=
    fun d b hd e => by rw [vectorData_unique hd hd6] at e; exact hsz d4 b hd4 e
  have hbfin := bigint_keep hb6 (hfin nb (by cxx_omega) (by cxx_omega) (by cxx_omega)) (fun d b hd e => by
    have := hst6 d b hd e; exact hfin b (by cxx_omega) (by cxx_omega) this.2)
  have hRn7 : R < M7.next := by cxx_omega
  refine hq hall _ (Mem.wf_deallocate (Mem.wf_deallocate hwf7 hRn7) (by simp; cxx_omega)) (by simp; cxx_omega)
    (istreamAt_of_read hs4 (Mem.read_of_val_eq (by
      rw [hfin ib (by cxx_omega) (by cxx_omega) (by cxx_omega), hM6 ib (.inr rfl) (by cxx_omega)])))
    ⟨zs, _, hbfin.1, hw5, ?_, fun d hd b e => by have := hst6 d b ((hbfin.2 d).mp hd) e; cxx_omega⟩
    (fun b hb hbi hbn hold => ?_)
  · rw [ht5, value_eq_of_toInt htz]; split <;> simp
  · rw [hfin b (by cxx_omega) (by cxx_omega) (by cxx_omega), hfr6 b hbn (by cxx_omega) (fun d hd => hold d ((hvx5 d).mp hd)),
      hf5 b (by cxx_omega), hkeep4 b (.inl ⟨hb, hbi⟩)]

/-- `operator>>` after a sign as `cxx_vcgen` leaves it: `at_number_end()`, then the throw of a lone sign or the
loop and the end. -/
abbrev afterSign (nb : Nat) (np : List Nat) (ib : Nat) (ip : List Nat) (F R L : Nat) (sign : BitVec 8)
    (Q : Ptr → Mem → Prop) (E : Exn → Mem → Prop) (M : Mem) : Prop :=
  wp (Cpp.yabil.bigint.«operator>>».lambda_1.«operator()» (Ptr.loc L []))
    (fun a M3 => (a = true →
        wp (stdexcept.ctor_literal (Ptr.loc M3.next []) (Cpp.string_literal_494275C80F517F59.field 0))
          (fun _ M4 => unwind F R L E (Exn.mk "std::invalid_argument"
            ["std::invalid_argument", "std::logic_error", "std::exception"] (Ptr.loc M3.next [])) M4)
          (unwind F R L E) (M3.allocate CppClass.std.invalid_argument.indeterminate)) ∧
      (¬a = true → readTail nb np ib ip F R L sign Q E M3))
    (unwind F R L E) M

set_option maxHeartbeats 4000000 in
/-- `operator>>` after a sign: `at_number_end()` right after it (a lone sign) throws `std::invalid_argument`, the
stream just after the sign (with `eofbit` at the end); otherwise the loop and the end (`read_tail`, from `result`
zero). -/
theorem after_sign (m : Mem) (ib : Nat) (ip : List Nat) (cs rest : List (BitVec 8)) (j0 : Nat)
    (hj0 : cs.drop j0 = rest) (F R L : Nat) (hF : F = m.next) (hR : R = m.next + 1) (hLm : m.next + 2 ≤ L)
    (hib : ib < m.next) (hcc : Cpp.string_literal_82683723CC06759E.memoryBlock < m.next ∧ Cpp.string_literal_82683723CC06759E.memoryBlock ≠ ib)
    (htn : Cpp.string_literal_C0D00CC892FF84B.memoryBlock < m.next ∧ Cpp.string_literal_C0D00CC892FF84B.memoryBlock ≠ ib)
    (nb : Nat) (np : List Nat) (xs : List (BitVec W)) (s : BitVec 8) (hnb : nb < m.next ∧ nb ≠ ib)
    (sign : BitVec 8) (hsign : sign = 0 ∨ sign = 1)
    (hlen : cs.length < 2 ^ 50) (M : Mem) (hwf : M.wf) (hLM : L < M.next) (h : istreamAt M (.loc ib ip) cs j0 0)
    (hL : M.read (.loc L [0]) = some (.ptr (.loc ib ip))) (hl : ConvLits M) (hFs : (M.val F).isSome = true)
    (hacc : ResultAt m M R L 0) (hx : bigIntAt M nb np xs s)
    (hxst : ∀ d b, vectorData M (.loc nb (np ++ [0])) d → d.block = some b → b < m.next ∧ b ≠ ib)
    (Q : Ptr → Mem → Prop) (E : Exn → Mem → Prop)
    (hq : rest.takeWhile notSpace ≠ [] → (∀ c ∈ rest.takeWhile notSpace, digitOk 10 c = true) →
      ∀ M', M'.wf → M.next ≤ M'.next →
      istreamAt M' (.loc ib ip) cs (j0 + (rest.takeWhile notSpace).length)
        (if rest.dropWhile notSpace = [] then input.eofBit else 0) →
      (∃ zs sz, bigIntAt M' nb np zs sz ∧ WellFormed zs sz ∧
        toInt zs sz = (if sign = 1 then -1 else 1) * (digitsValue 10 (rest.takeWhile notSpace) : Int) ∧
        ∀ d, vectorData M' (.loc nb (np ++ [0])) d → ∀ b, d.block = some b → m.next ≤ b) →
      (∀ b, b < m.next → b ≠ ib → b ≠ nb → (∀ d, vectorData M (.loc nb (np ++ [0])) d → d.block ≠ some b) →
        M'.val b = M.val b) → Q (Ptr.loc ib ip) M')
    (hEsign : rest.takeWhile notSpace = [] → ∀ e M', e.type = "std::invalid_argument" →
      M'.wf → M.next ≤ M'.next → istreamAt M' (.loc ib ip) cs j0 (if rest = [] then input.eofBit else 0) →
      (∀ b, b < m.next → b ≠ ib → M'.val b = M.val b) → E e M')
    (hE : (∃ c ∈ rest.takeWhile notSpace, digitOk 10 c = false) → ∀ e M', e.type = "std::invalid_argument" →
      M'.wf → M.next ≤ M'.next →
      istreamAt M' (.loc ib ip) cs (j0 + ((rest.takeWhile notSpace).takeWhile (digitOk 10)).length + 1) 0 →
      (∀ b, b < m.next → b ≠ ib → M'.val b = M.val b) → E e M') :
    afterSign nb np ib ip F R L sign Q E M := by
  refine at_number_end_correct L _ cs j0 M hL h _ _ (fun M3 hs3 hfr3 hwf3 hn3 => ?_)
  rw [hj0] at hs3 ⊢
  have hwf3 := hwf3 hwf
  have hM3 : ∀ b, b ≠ ib → M3.val b = M.val b := fun b hb => hfr3 b (by simp [Ptr.block]; exact Ne.symm hb)
  refine ⟨fun hend => ?_, fun hnend => ?_⟩
  · -- A lone sign: `throw std::invalid_argument("Invalid number format")`.
    have hT : rest.takeWhile notSpace = [] := (atEnd_iff rest).mp hend
    simp only [stdexcept.ctor_literal, wp_storeVal]
    obtain ⟨M4, hw⟩ := Mem.write_exists (M3.allocate CppClass.std.invalid_argument.indeterminate) M3.next []
      (.struct [.ptr (Cpp.string_literal_494275C80F517F59.field 0)]) _ (by simp [Mem.read_loc, Mem.val_allocate]; rfl)
    refine ⟨M4, hw, ?_⟩
    have hf4 : ∀ b, b < M3.next → M4.val b = M3.val b := fun b hb => by
      rw [Mem.val_write_other _ _ _ _ _ _ hw (by cxx_omega), alloc_val _ _ b hb]
    have hwf4 := Mem.wf_write (Mem.wf_allocate hwf3 _) hw
    have hn4 : M4.next = M3.next + 1 := by rw [Mem.write_next _ _ _ _ hw]; simp
    refine unwind_intro m F R L hF hR hLm E _ M4 hwf4 0
      (resultAt_frame hacc hwf (by cxx_omega) (fun b hb hb' => by rw [hf4 b (by cxx_omega), hM3 b (by cxx_omega)])) ?_ ?_
      (fun M' hwf' hn' hfr' => ?_)
    · rw [hf4 L (by cxx_omega), hM3 L (by cxx_omega)]; exact Mem.val_isSome_of_read hL
    · rw [hf4 F (by cxx_omega), hM3 F (by cxx_omega)]; exact hFs
    · exact hEsign hT _ M' rfl hwf' (by cxx_omega)
        (istreamAt_of_read hs3 (Mem.read_of_val_eq (by rw [hfr' ib hib, hf4 ib (by cxx_omega)])))
        (fun b hb hbi => by rw [hfr' b hb, hf4 b (by cxx_omega), hM3 b hbi])
  -- A digit or more after the sign.
  have hne : rest ≠ [] := by rintro rfl; exact hnend rfl
  have hTne : rest.takeWhile notSpace ≠ [] := fun hT => hnend ((atEnd_iff rest).mpr hT)
  simp only [hne, ite_false] at hs3
  have hx3 := bigint_keep hx (hM3 nb (by cxx_omega)) (fun d b hd e => hM3 b (hxst d b hd e).2)
  refine read_tail m ib ip cs rest j0 hj0 F R L hF hR hLm hib hcc htn nb np xs s hnb sign hsign [] (by simp)
    (by simp) hlen M3 hwf3 (by cxx_omega) hs3 (by rw [Mem.read_of_val_eq (hM3 L (by cxx_omega))]; exact hL)
    (convLits_of_val hl (hM3 _ hcc.2) (hM3 _ htn.2)) (by rw [hM3 F (by cxx_omega)]; exact hFs)
    (resultAt_frame hacc hwf (by cxx_omega) (fun b hb _ => hM3 b (by cxx_omega))) hx3.1
    (fun d b hd e => hxst d b ((hx3.2 d).mp hd) e) Q E
    (fun hall M' hwf' hn' hs' hres hfr' => hq hTne hall M' hwf' (by cxx_omega) hs' (by simpa using hres)
      (fun b hb hbi hbn hold => by
        rw [hfr' b hb hbi hbn (fun d hd => hold d ((hx3.2 d).mp hd)), hM3 b hbi]))
    (fun hbad e M' hty hwf' hn' hs' hfr' => hE hbad e M' hty hwf' (by cxx_omega) hs'
      (fun b hb hbi => by rw [hfr' b hb hbi, hM3 b hbi]))

/-! ## `operator>>` -/

/-- The text after the first character of the token. -/
theorem drop_after_first {cs : List (BitVec 8)} {k : Nat} {first : BitVec 8} {rest : List (BitVec 8)}
    (hk : k ≤ cs.length) (h : (cs.drop k).dropWhile input.isSpace = first :: rest) :
    rest.length < cs.length ∧ cs.drop (cs.length - rest.length) = rest := by
  have hd : cs.drop (k + ((cs.drop k).takeWhile input.isSpace).length) = first :: rest := by
    rw [← List.drop_drop, drop_length_takeWhile, h]
  have hl := congrArg List.length hd
  simp only [List.length_drop, List.length_cons] at hl
  refine ⟨by cxx_omega, ?_⟩
  rw [show cs.length - rest.length = k + ((cs.drop k).takeWhile input.isSpace).length + 1 by cxx_omega,
    ← List.drop_drop, hd]
  rfl

/-- The token and the text after it make up `rest`. -/
theorem length_token (rest : List (BitVec 8)) :
    (rest.takeWhile notSpace).length + (rest.dropWhile notSpace).length = rest.length := by
  have := congrArg List.length (List.takeWhile_append_dropWhile (p := notSpace) (l := rest))
  rw [List.length_append] at this
  exact this

/-- `parseSpec` of a token that starts with a sign. -/
theorem parseSpec_sign {first : BitVec 8} (h : first = 45 ∨ first = 43) (T : List (BitVec 8)) :
    parseSpec 10 (first :: T) = if T = [] then none else if T.all (digitOk 10) then
      some ((if first = 45 then -1 else 1) * (digitsValue 10 T : Int)) else none := by
  simp only [parseSpec, if_pos h]

/-- `parseSpec` of a token that starts with neither sign. -/
theorem parseSpec_digit {first : BitVec 8} (h : ¬(first = 45 ∨ first = 43)) (T : List (BitVec 8)) :
    parseSpec 10 (first :: T) = if (first :: T).all (digitOk 10) then
      some (digitsValue 10 (first :: T) : Int) else none := by
  have h45 : first ≠ 45 := fun e => h (.inl e)
  simp only [parseSpec, if_neg h, if_neg h45, reduceCtorEq, ite_false, Int.one_mul]

/-- What `operator>>(in, bigint)` leaves when it returns, for the stream at `(ib, ip)` with the text `cs` read up to
`k` and `bigint` at `(nb, np)`. With only white space left in `cs.drop k`, the stream fails at the end
(`eofbit | failbit`) and nothing else below `m.next` changes. Otherwise the token after the white space,
`first :: rest.takeWhile notSpace`, is a base-10 number (`parseSpec 10`) that `bigint` holds in canonical form and fresh
storage; the stream is at the white space after the token, or at the end with `eofbit`; below `m.next` only the
stream, `bigint` and its old storage change. -/
def ReadDone (m : Mem) (ib : Nat) (ip : List Nat) (cs : List (BitVec 8)) (k nb : Nat) (np : List Nat) (r : Ptr)
    (m' : Mem) : Prop :=
  r = .loc ib ip ∧ m'.wf ∧ m.next ≤ m'.next ∧
  match (cs.drop k).dropWhile input.isSpace with
  | [] => istreamAt m' (.loc ib ip) cs cs.length (input.eofBit ||| input.failBit) ∧
      ∀ b, b < m.next → b ≠ ib → m'.val b = m.val b
  | first :: rest =>
    ∃ n, parseSpec 10 (first :: rest.takeWhile notSpace) = some n ∧
      istreamAt m' (.loc ib ip) cs (cs.length - (rest.dropWhile notSpace).length)
        (if rest.dropWhile notSpace = [] then input.eofBit else 0) ∧
      ∃ zs sz, bigIntAt m' nb np zs sz ∧ WellFormed zs sz ∧ toInt zs sz = n ∧
        (∀ d, vectorData m' (.loc nb (np ++ [0])) d → ∀ b, d.block = some b → m.next ≤ b) ∧
        ∀ b, b < m.next → b ≠ ib → b ≠ nb → (∀ d, vectorData m (.loc nb (np ++ [0])) d → d.block ≠ some b) →
          m'.val b = m.val b

/-- The throw of `operator>>(in, bigint)`: the token `first :: rest.takeWhile notSpace` after the white space is not
a base-10 number; the exception is a `std::invalid_argument`, and below `m.next` only the stream changes (`bigint`
keeps its value). The stream is left just after the character read last, in the good state but for `eofbit` that
`peek()` sets at the end: after a lone sign (`-` or `+` followed by white space or the end); after the first character
of the token past `first` that is not a digit, when `first` is a sign or a digit; after `first` otherwise. -/
def ReadThrows (m : Mem) (ib : Nat) (ip : List Nat) (cs : List (BitVec 8)) (k : Nat) (e : Exn) (m' : Mem) : Prop :=
  (∃ first rest, (cs.drop k).dropWhile input.isSpace = first :: rest ∧
    parseSpec 10 (first :: rest.takeWhile notSpace) = none ∧
    if (first = 45 ∨ first = 43) ∧ rest.takeWhile notSpace = [] then
      istreamAt m' (.loc ib ip) cs (cs.length - rest.length) (if rest = [] then input.eofBit else 0)
    else if first = 45 ∨ first = 43 ∨ digitOk 10 first = true then
      istreamAt m' (.loc ib ip) cs
        (cs.length - rest.length + ((rest.takeWhile notSpace).takeWhile (digitOk 10)).length + 1) 0
    else istreamAt m' (.loc ib ip) cs (cs.length - rest.length) 0) ∧
  e.type = "std::invalid_argument" ∧ m'.wf ∧ m.next ≤ m'.next ∧ ∀ b, b < m.next → b ≠ ib → m'.val b = m.val b

set_option maxHeartbeats 4000000 in
/-- `operator>>` from `BigInt result;` on, after a sign `first` (`-` or `+`) read as the first character of the token
`first :: rest.takeWhile notSpace`: it returns with `ReadDone` or throws with `ReadThrows`. -/
theorem sign_read (m : Mem) (ib : Nat) (ip : List Nat) (cs : List (BitVec 8)) (k : Nat) (first : BitVec 8)
    (rest : List (BitVec 8)) (hk : k ≤ cs.length) (htok : (cs.drop k).dropWhile input.isSpace = first :: rest)
    (hfirst : first = 45 ∨ first = 43) (hib : ib < m.next) (hcc : Cpp.string_literal_82683723CC06759E.memoryBlock < m.next ∧ Cpp.string_literal_82683723CC06759E.memoryBlock ≠ ib)
    (htn : Cpp.string_literal_C0D00CC892FF84B.memoryBlock < m.next ∧ Cpp.string_literal_C0D00CC892FF84B.memoryBlock ≠ ib) (hl : ConvLits m)
    (nb : Nat) (np : List Nat) (xs : List (BitVec W)) (s : BitVec 8) (hnb : nb < m.next ∧ nb ≠ ib)
    (hx : bigIntAt m nb np xs s)
    (hxst : ∀ d b, vectorData m (.loc nb (np ++ [0])) d → d.block = some b → b < m.next ∧ b ≠ ib)
    (hlen : cs.length < 2 ^ 50) (M1 : Mem) (hwf1 : M1.wf) (hn1 : M1.next = m.next + 1)
    (h1 : istreamAt M1 (.loc ib ip) cs (cs.length - rest.length) 0) (hF1 : (M1.val m.next).isSome = true)
    (hm1 : ∀ b, b < m.next → b ≠ ib → M1.val b = m.val b) (sign : BitVec 8)
    (hsign : sign = if first = 45 then 1 else 0) (E1 : Exn → Mem → Prop) :
    wp (Cpp.yabil.bigint.BigInt.«ctor()» (Ptr.loc M1.next []))
      (fun _ M2 => ∃ M3, (M2.allocate CppClass.yabil.bigint.«operator>>».lambda_1.indeterminate).write
          ((Ptr.loc M2.next []).field 0) (Storable.toVal (Ptr.loc ib ip)) = some M3 ∧
        afterSign nb np ib ip m.next M1.next M2.next sign (ReadDone m ib ip cs k nb np) (ReadThrows m ib ip cs k) M3)
      E1 (M1.allocate CppClass.yabil.bigint.BigInt.indeterminate) := by
  obtain ⟨hrlen, hj0⟩ := drop_after_first hk htok
  obtain ⟨u0, u1, hu⟩ := alloc_bigint_read M1
  refine wp_consequence (fun _ M2 h2 => ?_) (fun _ _ h => h.elim)
    (ctor_default_correct M1.next [] _ (Mem.wf_allocate hwf1 _) u0 u1 hu)
  obtain ⟨hb2, hro2, hwf2, hn2, hf2, -⟩ := h2
  simp only [Mem.allocate_next] at hn2
  have hM2 : ∀ b, b < M1.next → M2.val b = M1.val b := fun b hb => by
    rw [hf2 b (by cxx_omega), alloc_val _ _ b hb]
  obtain ⟨M3, hw3⟩ := Mem.write_exists (M2.allocate CppClass.yabil.bigint.«operator>>».lambda_1.indeterminate)
    M2.next [0] (Storable.toVal (Ptr.loc ib ip)) Val.indeterminate
    (by simp [Mem.read_loc, Mem.val_allocate, CppClass.yabil.bigint.«operator>>».lambda_1.indeterminate])
  refine ⟨M3, hw3, ?_⟩
  have hM3 : ∀ b, b < M2.next → M3.val b = M2.val b := fun b hb => by
    rw [Mem.val_write_other _ _ _ _ _ _ hw3 (by cxx_omega), alloc_val _ _ b hb]
  have hwf3 : M3.wf := Mem.wf_write (Mem.wf_allocate hwf2 _) hw3
  have hn3 : M3.next = M2.next + 1 := by rw [Mem.write_next _ _ _ _ hw3]; simp
  have hMm : ∀ b, b < m.next → b ≠ ib → M3.val b = m.val b := fun b hb hbi => by
    rw [hM3 b (by cxx_omega), hM2 b (by cxx_omega), hm1 b hb hbi]
  have hxM := bigint_keep hx (hMm nb hnb.1 hnb.2) (fun d b hd e => hMm b (hxst d b hd e).1 (hxst d b hd e).2)
  have hs3 : istreamAt M3 (.loc ib ip) cs (cs.length - rest.length) 0 :=
    istreamAt_of_read h1 (Mem.read_of_val_eq (by rw [hM3 ib (by cxx_omega), hM2 ib (by cxx_omega)]))
  have hL3 : M3.read (.loc M2.next [0]) = some (.ptr (.loc ib ip)) := Mem.read_write_same _ _ _ _ _ hw3
  have hacc3 : ResultAt m M3 M1.next M2.next 0 := by
    have hR3 : M3.val M1.next = M2.val M1.next := hM3 _ (by cxx_omega)
    refine ⟨[], 0, ⟨by simpa using vectorAt_empty_of_read (by rw [Mem.read_of_val_eq hR3]; exact hro2),
      by rw [Mem.read_of_val_eq hR3]; exact hb2.2⟩, ⟨by simp [Normalized], fun _ => rfl, .inl rfl⟩,
      by simp [toInt, value], fun d b hd e => ?_⟩
    unfold vectorData at hd
    rw [Mem.read_field _ _ _ 0 (by rw [Mem.read_of_val_eq hR3]; exact hro2)] at hd
    simp at hd; subst hd; simp [Ptr.block] at e
  have h45 : first = 45 → sign = 1 := fun h => by rw [hsign, if_pos h]
  have h43 : first ≠ 45 → sign = 0 := fun h => by rw [hsign, if_neg h]
  refine after_sign m ib ip cs rest _ hj0 m.next M1.next M2.next rfl hn1 (by cxx_omega) hib hcc htn nb np xs s hnb sign
    (by by_cases h : first = 45; exact .inr (h45 h); exact .inl (h43 h)) hlen M3 hwf3 (by cxx_omega) hs3 hL3
    (convLits_of_val hl (hMm _ hcc.1 hcc.2) (hMm _ htn.1 htn.2))
    (by rw [hM3 _ (by cxx_omega), hM2 _ (by cxx_omega)]; exact hF1) hacc3 hxM.1
    (fun d b hd e => hxst d b ((hxM.2 d).mp hd) e) _ _
    (fun hTne hall M' hwf' hn' hs' hres hfr' => ?_) (fun hT e M' hty hwf' hn' hs' hfr' => ?_)
    (fun hbad e M' hty hwf' hn' hs' hfr' => ?_)
  · obtain ⟨zs, sz, hbz, hwz, htz, hst⟩ := hres
    have hlt := length_token rest
    unfold ReadDone
    simp only [htok]
    refine ⟨trivial, hwf', by cxx_omega, toInt zs sz, ?_, ?_, zs, sz, hbz, hwz, rfl, hst, fun b hb hbi hbn hold => ?_⟩
    · rw [parseSpec_sign hfirst, if_neg hTne, if_pos (List.all_eq_true.mpr hall), htz]
      by_cases h : first = 45
      · rw [if_pos h, h45 h, if_pos rfl]
      · rw [if_neg h, h43 h, if_neg (by decide)]
    · rw [show cs.length - (rest.dropWhile notSpace).length = cs.length - rest.length + (rest.takeWhile notSpace).length
        by cxx_omega]
      exact hs'
    · rw [hfr' b hb hbi hbn (fun d hd => hold d ((hxM.2 d).mp hd)), hMm b hb hbi]
  · refine ⟨⟨first, rest, htok, by rw [parseSpec_sign hfirst, if_pos hT], by rw [if_pos ⟨hfirst, hT⟩]; exact hs'⟩,
      hty, hwf', by cxx_omega, fun b hb hbi => by rw [hfr' b hb hbi, hMm b hb hbi]⟩
  · obtain ⟨c, hc, hbadc⟩ := hbad
    have hTne : rest.takeWhile notSpace ≠ [] := by rintro hT; rw [hT] at hc; cases hc
    have : (rest.takeWhile notSpace).all (digitOk 10) = false := by
      rw [Bool.eq_false_iff]; intro hall; rw [List.all_eq_true] at hall; rw [hall c hc] at hbadc; cases hbadc
    refine ⟨⟨first, rest, htok, by rw [parseSpec_sign hfirst, if_neg hTne, this]; rfl, ?_⟩, hty, hwf', by cxx_omega,
      fun b hb hbi => by rw [hfr' b hb hbi, hMm b hb hbi]⟩
    rw [if_neg (fun h => hTne h.2), if_pos (hfirst.elim .inl (fun h => .inr (.inl h)))]
    exact hs'

set_option maxHeartbeats 8000000 in
/-- **`std::istream &operator>>(std::istream &in, BigInt &bigint)`** (`io.cpp:18`), for `in` a string stream
(`std::istringstream`, `std::stringstream`, or a `std::istream &` bound to one) at `(ib, ip)` in the good state, with
the text `cs` (fewer than `2^50` characters) read up to `k`, `bigint` at `(nb, np)` in another block with its storage
outside the stream's, and the literals of `check_conversion` as at the start: it skips the white space of `cs.drop k`,
then reads the token up to the next white space. With only white space left, the read fails (`eofbit | failbit`)
and `bigint` is unchanged. A token that is a base-10 number (`parseSpec 10`: a sign, if any, then digits) becomes the
canonical `bigint`, and the stream is left at the white space after it (at the end, with `eofbit`). Any other token
throws `std::invalid_argument` (`ReadThrows`), the stream just after the character that throws, `bigint` unchanged.
White space is the "C" locale's (`std::isspace`: space, `\t`, `\n`, `\v`, `\f`, `\r`), for `in >> first` and
`at_number_end()` alike. -/
theorem operator_shr_stream_correct (ib : Nat) (ip : List Nat) (cs : List (BitVec 8)) (k : Nat) (nb : Nat)
    (np : List Nat) (xs : List (BitVec W)) (s : BitVec 8) (m : Mem) (hwf : m.wf)
    (h : istreamAt m (.loc ib ip) cs k 0) (hlen : cs.length < 2 ^ 50) (hx : bigIntAt m nb np xs s)
    (hl : ConvLits m) (hnb : nb ≠ ib) (hsep : ∀ d, vectorData m (.loc nb (np ++ [0])) d → d.block ≠ some ib) :
    wp (Cpp.yabil.bigint.«operator>>» (.loc ib ip) (.loc nb np)) (ReadDone m ib ip cs k nb np)
      (ReadThrows m ib ip cs k) m := by
  obtain ⟨_, _, _, _, hr0, hk, _⟩ := id h
  have hib : ib < m.next := Mem.blk_lt_of_read hwf hr0
  have hnbn : nb < m.next := Mem.blk_lt_of_read hwf hx.2
  have hxst : ∀ d b, vectorData m (.loc nb (np ++ [0])) d → d.block = some b → b < m.next ∧ b ≠ ib :=
    fun d b hd e => ⟨vectorData_blk_lt hx.1 hd hwf b e, fun h' => hsep d hd (h' ▸ e)⟩
  have hcc : Cpp.string_literal_82683723CC06759E.memoryBlock < m.next ∧ Cpp.string_literal_82683723CC06759E.memoryBlock ≠ ib :=
    ⟨Mem.blk_lt_of_read hwf hl.1, ne_of_read_struct hl.1 hr0 (fun p => get_bytes_ne_struct _ p _)⟩
  have htn : Cpp.string_literal_C0D00CC892FF84B.memoryBlock < m.next ∧ Cpp.string_literal_C0D00CC892FF84B.memoryBlock ≠ ib :=
    ⟨Mem.blk_lt_of_read hwf hl.2, ne_of_read_struct hl.2 hr0 (fun p => get_bytes_ne_struct _ p _)⟩
  cxx_vcgen [Cpp.yabil.bigint.«operator>>»]
  refine wp_input_char (istreamAt_allocate h hwf _) (Mem.wf_allocate hwf _) (q := .loc m.next []) (old := Val.indeterminate)
    (by simp [Mem.read_loc, Mem.val_allocate]) (by simp [Ptr.block]; cxx_omega) _ _
    (fun m1 h1 hc1 hnone1 hk1 hn1 _ _ => ?_)
  have hfr1 := fun b h1 h2 => hk1.val_of_next_eq (Mem.wf_allocate hwf _) hn1 b ⟨h1, h2⟩
  have hwf1 := hk1.wf
  simp only [Mem.allocate_next] at hn1
  have hm1 : ∀ b, b < m.next → b ≠ ib → m1.val b = m.val b := fun b hb hbi => by
    rw [hfr1 b (by simp [Ptr.block]; exact Ne.symm hbi) (by simp [Ptr.block]; cxx_omega), alloc_val _ _ b hb]
  rw [wp_ios_fail h1]
  cases htok : (cs.drop k).dropWhile input.isSpace with
  | nil =>
    -- Only white space: `in >> first` fails.
    have hce := charEffect_blank hk htok
    simp only [hce] at h1 hnone1 ⊢
    have hfail : (((input.eofBit ||| input.failBit) &&& (input.failBit ||| input.badBit)) != 0) = true := by decide
    simp only [hfail, true_implies, not_true_eq_false, false_implies, and_true]
    have hF1 : m1.read (.loc m.next []) = some Val.indeterminate := by
      rw [hnone1 trivial]; simp [Mem.read_loc, Mem.val_allocate]
    refine ⟨Mem.val_isSome_of_read hF1, ?_⟩
    unfold ReadDone
    simp only [htok]
    exact ⟨trivial, Mem.wf_deallocate hwf1 (by cxx_omega), by simp; cxx_omega,
      istreamAt_of_read h1 (Mem.read_of_val_eq (Mem.val_deallocate_ne (by cxx_omega))),
      fun b hb hbi => by rw [Mem.val_deallocate_ne (by cxx_omega), hm1 b hb hbi]⟩
  | cons first rest =>
    have hce := charEffect_token hk htok
    simp only [hce] at h1 hc1 ⊢
    have hF1 : m1.read (.loc m.next []) = some (Storable.toVal first) := hc1 first rfl
    have hfail : ((0 : BitVec 8) &&& (input.failBit ||| input.badBit) != 0) = false := by decide
    simp only [hfail, Bool.false_eq_true, false_implies, true_and, not_false_eq_true, true_implies]
    obtain ⟨hrlen, hj0⟩ := drop_after_first hk htok
    refine ⟨_, hF1, first, Storable.ofVal_toVal _, _, hF1, first, Storable.ofVal_toVal _, ?_⟩
    simp only [signExtend_45, signExtend_43]
    by_cases h45 : first = 45
    · have hb45 : (first == 45) = true := by simp [h45]
      simp only [hb45, Bool.true_eq_false, false_implies, true_and, not_false_eq_true, true_implies, ↓reduceIte,
        eq_self_iff_true, not_true_eq_false, and_true]
      exact sign_read m ib ip cs k first rest hk htok (.inl h45) hib hcc htn hl nb np xs s ⟨hnbn, hnb⟩ hx hxst hlen
        m1 hwf1 hn1 h1 (Mem.val_isSome_of_read hF1) hm1 _ (by simp [h45]) _
    have hb45 : (first == 45) = false := by simpa using h45
    simp only [hb45, Bool.false_eq_true, false_implies, true_and, not_false_eq_true, true_implies, ↓reduceIte,
      eq_self_iff_true, not_true_eq_false, and_true]
    refine ⟨_, hF1, first, Storable.ofVal_toVal _, ?_⟩
    by_cases h43 : first = 43
    · have hb43 : (first == 43) = true := by simp [h43]
      simp only [hb43, Bool.true_eq_false, false_implies, true_and, not_false_eq_true, true_implies, ↓reduceIte,
        eq_self_iff_true, not_true_eq_false, and_true]
      exact sign_read m ib ip cs k first rest hk htok (.inr h43) hib hcc htn hl nb np xs s ⟨hnbn, hnb⟩ hx hxst hlen
        m1 hwf1 hn1 h1 (Mem.val_isSome_of_read hF1) hm1 _ (by rw [if_neg h45]; rfl) _
    have hb43 : (first == 43) = false := by simpa using h43
    simp only [hb43, Bool.false_eq_true, false_implies, true_and, not_false_eq_true, true_implies, ↓reduceIte,
      eq_self_iff_true, not_true_eq_false, and_true]
    -- A digit first, or another character: `result = BigInt(converted)` after `check_conversion`.
    have hns : ¬(first = 45 ∨ first = 43) := fun h => h.elim h45 h43
    obtain ⟨u0, u1, hu⟩ := alloc_bigint_read m1
    refine wp_consequence (fun _ M2 h2 => ?_) (fun _ _ h => h.elim)
      (ctor_default_correct m1.next [] _ (Mem.wf_allocate hwf1 _) u0 u1 hu)
    obtain ⟨hb2, hro2, hwf2, hn2, hf2, -⟩ := h2
    simp only [Mem.allocate_next] at hn2
    have hM2 : ∀ b, b < m1.next → M2.val b = m1.val b := fun b hb => by rw [hf2 b (by cxx_omega), alloc_val _ _ b hb]
    have hF2 : M2.read (.loc m.next []) = some (Storable.toVal first) := by
      rw [Mem.read_of_val_eq (hM2 _ (by cxx_omega))]; exact hF1
    have hM2m : ∀ b, b < m.next → b ≠ ib → M2.val b = m.val b := fun b hb hbi => by
      rw [hM2 b (by cxx_omega), hm1 b hb hbi]
    have hnul2 : ∀ d, vectorData M2 (.loc m1.next ([] ++ [0])) d → ∀ b, d.block ≠ some b := fun d hd b e => by
      unfold vectorData at hd; rw [Mem.read_field _ _ _ 0 hro2] at hd; simp at hd; subst hd; simp [Ptr.block] at e
    refine ⟨_, hF2, first, Storable.ofVal_toVal _, ?_⟩
    refine wp_consequence (fun r M3 h => ?_) (fun _ _ h => h.elim) (get_digit_value_lower first M2)
    obtain ⟨hM3, rfl⟩ := h
    subst M3
    refine ⟨_, hF2, first, Storable.ofVal_toVal _, ?_⟩
    have hl2 : ConvLits M2 := convLits_of_val hl (hM2m _ hcc.1 hcc.2) (hM2m _ htn.1 htn.2)
    by_cases hbad : digitOk 10 first = false
    · -- Not a digit: `check_conversion` throws, and `result` is destroyed.
      refine check_conversion_throws first (10#32) hbad M2 hwf2 hl2 _ _ (fun e M'' ⟨hty, hwf'', hn'', hfr''⟩ => ?_)
      have hbR : bigIntAt M'' m1.next [] ([] : List (BitVec W)) 0 :=
        bigIntAt_congr hb2 (hfr'' _ (by cxx_omega)) (fun d hd b e => absurd e (hnul2 d hd b))
      refine bigint_dtor hwf'' hbR _ _ (fun M5 hwf5 hn5 hf5 => ?_)
      have hm5 : ∀ b, M5.val b = M''.val b := fun b => hf5 b (fun d hd e => by
        have hd2 : vectorData M2 (.loc m1.next ([] ++ [0])) d :=
          (viewData_of_val (hfr'' _ (by cxx_omega))).mp hd
        exact hnul2 d hd2 b e)
      refine ⟨by rw [hm5, hfr'' _ (by cxx_omega)]; exact Mem.val_isSome_of_read hro2,
        by rw [Mem.val_deallocate_ne (by cxx_omega), hm5, hfr'' _ (by cxx_omega)]; exact Mem.val_isSome_of_read hF2, ?_⟩
      have hnd : ¬(first = 45 ∨ first = 43 ∨ digitOk 10 first = true) := by
        rintro (h | h | h)
        · exact h45 h
        · exact h43 h
        · rw [hbad] at h; cases h
      refine ⟨⟨first, rest, htok, by rw [parseSpec_digit hns, if_neg (by simp [List.all_cons, hbad])], by
          rw [if_neg (fun h => hns h.1), if_neg hnd]
          exact istreamAt_of_read h1 (Mem.read_of_val_eq (by
            rw [Mem.val_deallocate_ne (by cxx_omega), Mem.val_deallocate_ne (by cxx_omega), hm5,
              hfr'' ib (by cxx_omega), hM2 ib (by cxx_omega)]))⟩, hty,
        Mem.wf_deallocate (Mem.wf_deallocate hwf5 (by cxx_omega)) (by simp; cxx_omega), by simp; cxx_omega,
        fun b hb hbi => by
          rw [Mem.val_deallocate_ne (by cxx_omega), Mem.val_deallocate_ne (by cxx_omega), hm5, hfr'' b (by cxx_omega),
            hM2m b hb hbi]⟩
    have hokc : digitOk 10 first = true := by simpa using hbad
    have hdc : 0 ≤ digitOf first := by simp [digitOk] at hokc; cxx_omega
    refine check_conversion_ok first (10#32) hokc _ _ _ ?_
    obtain ⟨w0, w1, hw⟩ := alloc_bigint_read M2
    refine wp_consequence (fun _ M4 h4 => ?_) (fun _ _ h => h.elim)
      (ctor_int_correct M2.next [] (BitVec.ofInt 32 (digitOf first)) _ (Mem.wf_allocate hwf2 _) w0 w1 hw)
    obtain ⟨zs, sz, hz, hwfz, hval, hwf4, hn4, hfr4, hfresh4, -⟩ := h4
    simp only [Mem.allocate_next] at hn4 hfr4 hfresh4
    refine wp_consequence (fun r M5 h5 => ?_) (fun _ _ h => h.elim)
      (assign_tail m1.next [] [] 0 M2 hwf2 hb2 _ M4 zs sz hz hwfz hval hwf4 hn4 hfr4 hfresh4)
    refine wp_consequence (fun _ M6 h6 => ⟨h6.1, ?_⟩) (fun _ _ h => h.elim) h5
    obtain ⟨-, zs', sz', hb7, hw7, ht7, hwf7, hn7, hfr7, hst7, -⟩ := h6.2
    generalize M6.deallocate M2.next = M7 at hb7 hw7 ht7 hwf7 hn7 hfr7 hst7 ⊢
    -- The lambda `at_number_end` in block `L = M7.next`.
    obtain ⟨M8, hw8⟩ := Mem.write_exists (M7.allocate CppClass.yabil.bigint.«operator>>».lambda_1.indeterminate)
      M7.next [0] (Storable.toVal (Ptr.loc ib ip)) Val.indeterminate
      (by simp [Mem.read_loc, Mem.val_allocate, CppClass.yabil.bigint.«operator>>».lambda_1.indeterminate])
    refine ⟨M8, hw8, ?_⟩
    have hM8 : ∀ b, b < M7.next → M8.val b = M7.val b := fun b hb => by
      rw [Mem.val_write_other _ _ _ _ _ _ hw8 (by cxx_omega), alloc_val _ _ b hb]
    have hwf8 : M8.wf := Mem.wf_write (Mem.wf_allocate hwf7 _) hw8
    have hn8 : M8.next = M7.next + 1 := by rw [Mem.write_next _ _ _ _ hw8]; simp
    have hM7 : ∀ b, b < M2.next → b ≠ m1.next → M7.val b = M2.val b := fun b hb hbR =>
      hfr7 b hb hbR (fun d hd => hnul2 d hd b)
    have hM8m : ∀ b, b < m.next → b ≠ ib → M8.val b = m.val b := fun b hb hbi => by
      rw [hM8 b (by cxx_omega), hM7 b (by cxx_omega) (by cxx_omega), hM2m b hb hbi]
    have hxM := bigint_keep hx (hM8m nb hnbn hnb) (fun d b hd e => hM8m b (hxst d b hd e).1 (hxst d b hd e).2)
    have hs8 : istreamAt M8 (.loc ib ip) cs (cs.length - rest.length) 0 :=
      istreamAt_of_read h1 (Mem.read_of_val_eq (by
        rw [hM8 ib (by cxx_omega), hM7 ib (by cxx_omega) (by cxx_omega), hM2 ib (by cxx_omega)]))
    have hacc8 : ResultAt m M8 m1.next M7.next (digitsValue 10 [first]) := by
      have hk8 := bigint_keep hb7 (hM8 _ (by cxx_omega)) (fun d b hd e => hM8 b (vectorData_blk_lt hb7.1 hd hwf7 b e))
      refine ⟨zs', sz', hk8.1, hw7, ?_, fun d b hd e => ?_⟩
      · rw [ht7, toInt_digitOf]; simp [digitsValue]; cxx_omega
      · have hd7 := (hk8.2 d).mp hd
        have := hst7 d hd7 b e
        have := vectorData_blk_lt hb7.1 hd7 hwf7 b e
        cxx_omega
    refine read_tail m ib ip cs rest _ hj0 m.next m1.next M7.next rfl hn1 (by cxx_omega) hib hcc htn nb np xs s
      ⟨hnbn, hnb⟩ 0 (.inl rfl) [first] (by simp) (by simpa using hokc) hlen M8 hwf8 (by cxx_omega) hs8
      (Mem.read_write_same _ _ _ _ _ hw8) (convLits_of_val hl (hM8m _ hcc.1 hcc.2) (hM8m _ htn.1 htn.2))
      (by rw [hM8 _ (by cxx_omega), hM7 _ (by cxx_omega) (by cxx_omega)]; exact Mem.val_isSome_of_read hF2) hacc8 hxM.1
      (fun d b hd e => hxst d b ((hxM.2 d).mp hd) e) _ _
      (fun hall M' hwf' hn' hs' hres hfr' => ?_) (fun hbad e M' hty hwf' hn' hs' hfr' => ?_)
    · obtain ⟨zs, sz, hbz, hwz, htz, hst⟩ := hres
      have hlt := length_token rest
      unfold ReadDone
      simp only [htok]
      have hallc : (first :: rest.takeWhile notSpace).all (digitOk 10) = true := by
        rw [List.all_cons, hokc, List.all_eq_true.mpr hall]; rfl
      refine ⟨trivial, hwf', by cxx_omega, toInt zs sz, ?_, ?_, zs, sz, hbz, hwz, rfl, hst, fun b hb hbi hbn hold => ?_⟩
      · rw [parseSpec_digit hns, if_pos hallc, htz]; simp
      · rw [show cs.length - (rest.dropWhile notSpace).length = cs.length - rest.length + (rest.takeWhile notSpace).length
          by cxx_omega]
        exact hs'
      · rw [hfr' b hb hbi hbn (fun d hd => hold d ((hxM.2 d).mp hd)), hM8m b hb hbi]
    · obtain ⟨c, hc, hbadc⟩ := hbad
      refine ⟨⟨first, rest, htok, by
          rw [parseSpec_digit hns, if_neg (fun hall => by
            rw [List.all_eq_true] at hall; rw [hall c (List.mem_cons_of_mem _ hc)] at hbadc; cases hbadc)],
          by rw [if_neg (fun h => hns h.1), if_pos (.inr (.inr hokc))]; exact hs'⟩,
        hty, hwf', by cxx_omega, fun b hb hbi => by rw [hfr' b hb hbi, hM8m b hb hbi]⟩

/-- **`std::istream &operator>>(std::istream &in, BigInt &bigint)`** (`io.cpp:18`) for `in` a string stream at
`(ib, ip)` that is not in the good state (`st ≠ 0`): `in >> first` reads nothing and sets `failbit`, and `operator>>`
returns `in` at once. The stream keeps its text and position; below `m.next` no other block changes (`bigint` keeps its
value). -/
theorem operator_shr_stream_not_good (ib : Nat) (ip : List Nat) (cs : List (BitVec 8)) (k : Nat) (st : BitVec 8)
    (hst : st ≠ 0) (nb : Nat) (np : List Nat) (m : Mem) (hwf : m.wf) (h : istreamAt m (.loc ib ip) cs k st) :
    wp (Cpp.yabil.bigint.«operator>>» (.loc ib ip) (.loc nb np))
      (fun r m' => r = .loc ib ip ∧ m'.wf ∧ m.next ≤ m'.next ∧
        istreamAt m' (.loc ib ip) cs k (st ||| input.failBit) ∧ ∀ b, b < m.next → b ≠ ib → m'.val b = m.val b)
      (fun _ _ => False) m := by
  obtain ⟨_, _, _, _, hr0, hk, _⟩ := id h
  have hib : ib < m.next := Mem.blk_lt_of_read hwf hr0
  cxx_vcgen [Cpp.yabil.bigint.«operator>>»]
  refine wp_input_char (istreamAt_allocate h hwf _) (Mem.wf_allocate hwf _) (q := .loc m.next []) (old := Val.indeterminate)
    (by simp [Mem.read_loc, Mem.val_allocate]) (by simp [Ptr.block]; cxx_omega) _ _
    (fun m1 h1 hc1 hnone1 hk1 hn1 _ _ => ?_)
  have hfr1 := fun b h1 h2 => hk1.val_of_next_eq (Mem.wf_allocate hwf _) hn1 b ⟨h1, h2⟩
  have hwf1 := hk1.wf
  simp only [Mem.allocate_next] at hn1
  have hm1 : ∀ b, b < m.next → b ≠ ib → m1.val b = m.val b := fun b hb hbi => by
    rw [hfr1 b (by simp [Ptr.block]; exact Ne.symm hbi) (by simp [Ptr.block]; cxx_omega), alloc_val _ _ b hb]
  have hst' : (st != 0) = true := by simpa using hst
  have hce : input.charEffect cs k st = (none, k, st ||| input.failBit) := by
    simp only [input.charEffect, input.sentryEffect, hst', ite_true]
  rw [wp_ios_fail h1]
  simp only [hce] at h1 hnone1 ⊢
  have hfail : ∀ x : BitVec 8, (((x ||| input.failBit) &&& (input.failBit ||| input.badBit)) != 0) = true := by
    decide
  simp only [hfail st, true_implies, not_true_eq_false, false_implies, and_true]
  have hF1 : m1.read (.loc m.next []) = some Val.indeterminate := by
    rw [hnone1 trivial]; simp [Mem.read_loc, Mem.val_allocate]
  exact ⟨Mem.val_isSome_of_read hF1, Mem.wf_deallocate hwf1 (by cxx_omega), by simp; cxx_omega,
    istreamAt_of_read h1 (Mem.read_of_val_eq (Mem.val_deallocate_ne (by cxx_omega))),
    fun b hb hbi => by rw [Mem.val_deallocate_ne (by cxx_omega), hm1 b hb hbi]⟩

end StreamReadProofs
