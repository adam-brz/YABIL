# Formal verification of YABIL

The theorems here are about the library's own C++ code. [cxxproof](https://github.com/adam-brz/cxxproof)
translates the sources of `libs/bigint` and `libs/math` to Lean 4 on every run, and the Lean proofs in
`proofs/` are about those translations: when the C++ changes, the model changes with it and a proof that no
longer holds fails. A few proofs restate a piece of generated code in Lean, to name its parameters or split it
into steps: `fromString10`, `fromStringPow2` and `fromStringAny` (the parsers of `from_string`), `bezoutStep`
(the extended Euclid's step, ExtGcdProofs) and `mulModStep` (the modular power's step, PowModProofs). Each is
tied to the generated code by lemmas proved by `rfl` or `simp` (`from_string_2_eq`, `from_string_16_eq`,
`from_string_10_eq`, `from_string_any_eq`, `bezoutStep_seq`, `mulModStep_seq`), so a
change of the C++ breaks that lemma instead of leaving the restatement behind. Nothing else here is a
hand-written copy of the C++.

Everything is checked twice, once for each limb type the library can be built with: `bigint_base_t` = `uint64_t`
(configuration `limb64`) and `uint32_t` (`limb32`). The same proofs serve both; they talk about a limb width `W`
that is 64 or 32.

Last run (cxxproof `27bce673`, macOS arm64, libc++): for each configuration, 822 theorems checked (axioms: only Lean's
standard `propext`, `Classical.choice` and `Quot.sound`), 32231 differential-test outcomes agree and 0 disagree,
SAW verified 18 functions and optimization levels; `cxxproof check verification` exited 0.

## The project

| Path | What it is |
|---|---|
| [`cxxproof.yaml`](cxxproof.yaml) | The project: the library's CMake targets (`bigint`, `math`), from which cxxproof takes the sources, include directories and defines, the functions to model (`yabil::bigint::*`, `yabil::math::*`, `yabil::verification::*`), the two configurations (the CMake option `YABIL_CONFIG_BIGINT_BASE_T` = `uint64_t` or `uint32_t`), the assumptions the proofs may rely on, and the settings of the differential test. |
| [`instances.cpp`](instances.cpp) | Explicit instances of the templates `BigInt(T)`, `to<T>()` and `is<T>()` for every integer type, so that each one is translated and proved. |
| [`client.cpp`](client.cpp) | Two functions that use the library as a client would: `round_trip` (a number to text and back) and `shown` (the text the differential test compares). |
| [`proofs/`](proofs) | 49 Lean files: the theorems, and the facts about limb arrays and `BigInt` objects they share (`Limbs.lean`, `BigIntBasics.lean`, `Strings.lean`). |

## Running it

`cxxproof doctor` lists the tools a check needs: Lean and lake (they come with cxxproof), CMake (cxxproof configures
the library's build with it, without building anything), a C++ compiler for the differential test, and optionally SAW.
From the repository's root:

```sh
cxxproof check verification                                 # both configurations
cxxproof check verification --variant limb32-default-host   # one of them
cxxproof prove verification --variant limb64-default-host   # only the Lean proofs
cxxproof status verification                                # what changed since the last check
```

`check` translates the code, builds the proofs, audits each theorem's axioms, runs the differential test and (when
SAW is installed) the SAW check, and writes `build/cxxproof/<variant>/TRUST.md`: every theorem with the
functions it is about and the axioms it uses, the modeled functions with the hash of their source, and what is
trusted. On the Mac it last ran on, a cold Lean build of one configuration took about 9 minutes (peak 13 GB, in
`DivRecursiveProofs`), and `check` after a `prove` about 2 minutes per configuration; `prove` alone skips the
differential test and SAW.

The workflow [`.github/workflows/proofs.yml`](../.github/workflows/proofs.yml) does the same on GitHub: it builds
cxxproof's Docker image at a pinned commit (`CXXPROOF_COMMIT`), runs `cxxproof check` for each configuration on
ubuntu-24.04, and keeps `TRUST.md` and the logs as artifacts. It pins cxxproof `fb46724`, the version the proofs
use, and has not run yet. On Linux the code goes through libstdc++ instead of libc++.

## How a proof reads

`BigInt::is_even` (`libs/bigint/src/BigInt.cpp`):

```cpp
bool BigInt::is_even() const
{
    return is_zero() || ((data.front() & 0x01) == 0);
}
```

cxxproof translates it to the Lean function `Cpp.yabil.bigint.BigInt.is_even`, which runs on a model of the C++
memory. The theorem ([`SignParityProofs.lean`](proofs/SignParityProofs.lean)):

```lean
/-- **`x.is_even()`**: whether the value is even. -/
theorem is_even_correct (tb : Nat) (tp : List Nat) (xs : List (BitVec W)) (s : BitVec 8) (m : Mem)
    (h : bigIntAt m tb tp xs s) (Q : Bool → Mem → Prop) (E : Exn → Mem → Prop)
    (hq : Q (decide (toInt xs s % 2 = 0)) m) :
    wp (Cpp.yabil.bigint.BigInt.is_even (.loc tb tp)) Q E m
```

Read it as: if the object at `(tb, tp)` is a `BigInt` with limbs `xs` and sign byte `s` (`bigIntAt`), then `is_even()`
returns whether the integer it stands for (`toInt xs s`) is even, and leaves the memory as it was (`Q` holds of the
result and the same `m`). `wp f Q E m` is total correctness: running `f` in `m` ends, does nothing undefined, and
returns a result and memory satisfying `Q` or throws an exception satisfying `E`. The proof steps through the model:
the call to `is_zero()` by its own theorem, `data.front()` by the specification of `std::vector::front`, and the
arithmetic on the limb.

Most theorems have this shape: the arguments are described by what they stand for (`bigIntAt`, `WellFormed`: no
zero top limb, zero is `Sign::Plus`), and the result by its value, the storage it lives in, and which memory it
leaves unchanged: cxxproof's `Keeps m m'` for a call that changes only memory it allocates, and
`KeepsExcept S m m'` for a call that writes into its caller's storage (a return slot, `this`, an output array),
where `S` names exactly the blocks it may change. `cxx_kept` proves these frames and chains them from call to call.
These frames work per block. The theorems of the constructors and of the functions that return or assign a `BigInt`
(or a pair or triple of them, as `extended_gcd`) also state that the rest of the result's block, the paths disjoint
from the object's own (the other members of a struct, the other elements of an array), reads as before. The internal
helpers that return a limb vector, a pair of them or a parsed string (`add_unsigned`, `sub_unsigned`,
`shift_digits_left`, the `div_unsigned` functions, `extract_sign_and_check_digits`) do not: every caller passes
them a whole new block.
A function that throws has a theorem saying when and with which exception type.

## What is proved

Each configuration checks 822 theorems; the table lists the 223 headline ones.
Each row is the headline theorem about one C++ function (or one case of it); the other theorems are
the steps they share. The text of each theorem's doc says exactly what it states.

#### Limb arrays

| C++ | Theorem | File |
|---|---|---|
| `arithmetic::add_arrays_with_carry(a, a_size, b, b_size, r, carry)` | `ArrayAddSubProofs.add_arrays_with_carry_correct` | [ArrayAddSubProofs.lean](proofs/ArrayAddSubProofs.lean#L70) |
| `add_arrays(a, a_size, b, b_size, r)` | `ArrayAddSubProofs.add_arrays_correct` | [ArrayAddSubProofs.lean](proofs/ArrayAddSubProofs.lean#L223) |
| `sub_arrays_with_borrow(a, a_size, b, b_size, r, borrow)` | `ArrayAddSubProofs.sub_arrays_with_borrow_wrap_correct` | [ArrayAddSubProofs.lean](proofs/ArrayAddSubProofs.lean#L270) |
| `sub_arrays_with_borrow(a, a_size, b, b_size, r, borrow)` | `ArrayAddSubProofs.sub_arrays_with_borrow_correct` | [ArrayAddSubProofs.lean](proofs/ArrayAddSubProofs.lean#L384) |
| `sub_arrays(a, a_size, b, b_size, r)` | `ArrayAddSubProofs.sub_arrays_correct` | [ArrayAddSubProofs.lean](proofs/ArrayAddSubProofs.lean#L412) |
| `sub_arrays(a, a_size, b, b_size, r)` | `ArrayAddSubProofs.sub_arrays_wrap_correct` | [ArrayAddSubProofs.lean](proofs/ArrayAddSubProofs.lean#L431) |
| `add_arrays_with_carry(a, a_size, b, b_size, a, carry)` | `ArrayAddSubProofs.add_arrays_with_carry_inplace_correct` | [ArrayAddSubProofs.lean](proofs/ArrayAddSubProofs.lean#L485) |
| `sub_arrays_with_borrow(a, a_size, b, b_size, a, borrow)` | `ArrayAddSubProofs.sub_arrays_with_borrow_inplace_left_correct` | [ArrayAddSubProofs.lean](proofs/ArrayAddSubProofs.lean#L619) |
| `sub_arrays_with_borrow(a, n, b, n, b, borrow)` | `ArrayAddSubProofs.sub_arrays_with_borrow_inplace_right_correct` | [ArrayAddSubProofs.lean](proofs/ArrayAddSubProofs.lean#L753) |
| `add_arrays(a, a_size, b, b_size, a)` | `ArrayAddSubProofs.add_arrays_inplace_correct` | [ArrayAddSubProofs.lean](proofs/ArrayAddSubProofs.lean#L852) |
| `sub_arrays(a, a_size, b, b_size, a)` | `ArrayAddSubProofs.sub_arrays_inplace_left_correct` | [ArrayAddSubProofs.lean](proofs/ArrayAddSubProofs.lean#L869) |
| `sub_arrays(a, n, b, n, b)` | `ArrayAddSubProofs.sub_arrays_inplace_right_correct` | [ArrayAddSubProofs.lean](proofs/ArrayAddSubProofs.lean#L885) |
| `sub_arrays(L, |L|, S, |S|, d)` | `ArrayAddSubProofs.sub_arrays_over_correct` | [ArrayAddSubProofs.lean](proofs/ArrayAddSubProofs.lean#L901) |
| `add_arrays_with_carry(a, n, a, n, a, carry)` (one array for all three) | `InplaceProofs.add_arrays_with_carry_self_correct` | [InplaceProofs.lean](proofs/InplaceProofs.lean#L68) |
| `add_arrays(a, n, a, n, a)` | `InplaceProofs.add_arrays_self_correct` | [InplaceProofs.lean](proofs/InplaceProofs.lean#L158) |
| `sub_arrays_with_borrow(a, n, a, n, a, 0)` (one array for all three) | `InplaceProofs.sub_arrays_with_borrow_self_correct` | [InplaceProofs.lean](proofs/InplaceProofs.lean#L184) |
| `sub_arrays(a, n, a, n, a)` | `InplaceProofs.sub_arrays_self_correct` | [InplaceProofs.lean](proofs/InplaceProofs.lean#L275) |
| `impl::inplace_plain_add(a, b)`, `b` apart from `a` or over `a`'s own storage | `InplaceProofs.inplace_plain_add_or_self_correct` | [InplaceProofs.lean](proofs/InplaceProofs.lean#L318) |
| `impl::inplace_plain_add(a, b)` | `InplaceProofs.inplace_plain_add_correct` | [InplaceProofs.lean](proofs/InplaceProofs.lean#L400) |
| `impl::inplace_plain_sub(a, b, a_sign, b_sign)` | `InplaceProofs.inplace_plain_sub_correct` | [InplaceProofs.lean](proofs/InplaceProofs.lean#L436) |
| `arithmetic::mul_unsigned_basecase(a, b)` | `MulProofs.mul_unsigned_basecase_correct` | [MulProofs.lean](proofs/MulProofs.lean#L96) |
| `mul_unsigned_karatsuba` | `KaratsubaProofs.mul_unsigned_karatsuba_correct` | [KaratsubaProofs.lean](proofs/KaratsubaProofs.lean#L421) |
| `impl::shift_digits_left(data, shift)` | `DivHelpersProofs.shift_digits_left_correct` | [DivHelpersProofs.lean](proofs/DivHelpersProofs.lean#L14) |
| `arithmetic::decrement_unsigned(n)` | `DivHelpersProofs.decrement_unsigned_correct` | [DivHelpersProofs.lean](proofs/DivHelpersProofs.lean#L152) |
| `arithmetic::div_unsigned(a, b)` | `DivHelpersProofs.div_unsigned_small_correct` | [DivHelpersProofs.lean](proofs/DivHelpersProofs.lean#L313) |
| `BigInt(double_width_t<bigint_base_t> number, Sign sign)` | `DivBasecaseProofs.ctor_dw_correct` | [DivBasecaseProofs.lean](proofs/DivBasecaseProofs.lean#L169) |
| `div_unsigned_basecase(a, b)` | `DivBasecaseProofs.div_unsigned_basecase_correct` | [DivBasecaseProofs.lean](proofs/DivBasecaseProofs.lean#L512) |
| `div_unsigned_recursive(a, b)` | `DivRecursiveProofs.div_unsigned_recursive_correct` | [DivRecursiveProofs.lean](proofs/DivRecursiveProofs.lean#L461) |
| `div_unsigned_unbalanced(a, b)` | `DivUnbalancedProofs.div_unsigned_unbalanced_correct` | [DivUnbalancedProofs.lean](proofs/DivUnbalancedProofs.lean#L114) |
| `div_unsigned(a, b)` | `DivUnbalancedProofs.div_unsigned_correct` | [DivUnbalancedProofs.lean](proofs/DivUnbalancedProofs.lean#L1149) |

#### Construction, conversion, sign

| C++ | Theorem | File |
|---|---|---|
| `BigInt(unsigned int number, Sign sign)` | `CtorProofs.ctor_unsigned_correct` | [CtorProofs.lean](proofs/CtorProofs.lean#L198) |
| `BigInt(int number)` | `CtorProofs.ctor_int_correct` | [CtorProofs.lean](proofs/CtorProofs.lean#L242) |
| `BigInt(unsigned long number, Sign sign)` and `BigInt(unsigned long long number, Sign sign)` (`uint64_t` is one of them) | `CtorProofs.ctor_uint64_correct` | [CtorProofs.lean](proofs/CtorProofs.lean#L301) |
| `BigInt(long number)` and `BigInt(long long number)` (`int64_t` is one of them) | `CtorProofs.ctor_int64_correct` | [CtorProofs.lean](proofs/CtorProofs.lean#L373) |
| `BigInt(const BigInt &other)` | `CtorProofs.ctor_copy_paths` | [CtorProofs.lean](proofs/CtorProofs.lean#L439) |
| `BigInt(BigInt &&other)` | `CtorProofs.ctor_move_paths` | [CtorProofs.lean](proofs/CtorProofs.lean#L488) |
| `BigInt()` | `CtorProofs.ctor_default_correct` | [CtorProofs.lean](proofs/CtorProofs.lean#L592) |
| `BigInt::operator=(BigInt &&other)` | `CtorProofs.move_assign_correct` | [CtorProofs.lean](proofs/CtorProofs.lean#L641) |
| `BigInt::operator=(BigInt &&other)` into itself (`x = std::move(x)`) | `CtorProofs.move_assign_self_correct` | [CtorProofs.lean](proofs/CtorProofs.lean#L712) |
| `BigInt(uint8_t number, Sign sign)` | `IntegerInstancesProofs.ctor_uint8_correct` | [IntegerInstancesProofs.lean](proofs/IntegerInstancesProofs.lean#L95) |
| `BigInt(uint16_t number, Sign sign)` | `IntegerInstancesProofs.ctor_uint16_correct` | [IntegerInstancesProofs.lean](proofs/IntegerInstancesProofs.lean#L104) |
| `BigInt(bool number, Sign sign)` | `IntegerInstancesProofs.ctor_bool_correct` | [IntegerInstancesProofs.lean](proofs/IntegerInstancesProofs.lean#L113) |
| `BigInt(int8_t number)` | `IntegerInstancesProofs.ctor_int8_correct` | [IntegerInstancesProofs.lean](proofs/IntegerInstancesProofs.lean#L226) |
| `BigInt(int16_t number)` | `IntegerInstancesProofs.ctor_int16_correct` | [IntegerInstancesProofs.lean](proofs/IntegerInstancesProofs.lean#L235) |
| `x.to<uint8_t>()` | `IntegerInstancesProofs.to_uint8_correct` | [IntegerInstancesProofs.lean](proofs/IntegerInstancesProofs.lean#L311) |
| `x.to<uint16_t>()` | `IntegerInstancesProofs.to_uint16_correct` | [IntegerInstancesProofs.lean](proofs/IntegerInstancesProofs.lean#L318) |
| `x.to<int8_t>()` | `IntegerInstancesProofs.to_int8_correct` | [IntegerInstancesProofs.lean](proofs/IntegerInstancesProofs.lean#L325) |
| `x.to<int16_t>()` | `IntegerInstancesProofs.to_int16_correct` | [IntegerInstancesProofs.lean](proofs/IntegerInstancesProofs.lean#L332) |
| `x.to<bool>()` | `IntegerInstancesProofs.to_bool_instance_correct` | [IntegerInstancesProofs.lean](proofs/IntegerInstancesProofs.lean#L339) |
| `x.is<int8_t>()` | `IntegerInstancesProofs.is_int8_correct` | [IntegerInstancesProofs.lean](proofs/IntegerInstancesProofs.lean#L520) |
| `x.is<int16_t>()` | `IntegerInstancesProofs.is_int16_correct` | [IntegerInstancesProofs.lean](proofs/IntegerInstancesProofs.lean#L529) |
| `x.is<int32_t>()` | `IntegerInstancesProofs.is_int32_correct` | [IntegerInstancesProofs.lean](proofs/IntegerInstancesProofs.lean#L538) |
| `x.is<uint8_t>()` | `IntegerInstancesProofs.is_uint8_correct` | [IntegerInstancesProofs.lean](proofs/IntegerInstancesProofs.lean#L547) |
| `x.is<uint16_t>()` | `IntegerInstancesProofs.is_uint16_correct` | [IntegerInstancesProofs.lean](proofs/IntegerInstancesProofs.lean#L555) |
| `x.is<uint32_t>()` | `IntegerInstancesProofs.is_uint32_correct` | [IntegerInstancesProofs.lean](proofs/IntegerInstancesProofs.lean#L563) |
| `x.is<unsigned long>()` and `x.is<unsigned long long>()` | `IntegerInstancesProofs.is_uint64_correct` | [IntegerInstancesProofs.lean](proofs/IntegerInstancesProofs.lean#L571) |
| `x.is<bool>()` | `IntegerInstancesProofs.is_bool_correct` | [IntegerInstancesProofs.lean](proofs/IntegerInstancesProofs.lean#L594) |
| `BigInt(const std::span<const bigint_base_t> &raw_data, Sign sign)` | `AbsNegProofs.ctor_span_correct` | [AbsNegProofs.lean](proofs/AbsNegProofs.lean#L67) |
| `BigInt::abs()` | `AbsNegProofs.abs_correct` | [AbsNegProofs.lean](proofs/AbsNegProofs.lean#L225) |
| `BigInt::operator-() const` | `AbsNegProofs.neg_correct` | [AbsNegProofs.lean](proofs/AbsNegProofs.lean#L276) |
| `x.get_bit(n)` | `ConversionProofs.get_bit_correct` | [ConversionProofs.lean](proofs/ConversionProofs.lean#L48) |
| `x.is_power_of_2()` | `ConversionProofs.is_power_of_2_correct` | [ConversionProofs.lean](proofs/ConversionProofs.lean#L186) |
| `x.to<unsigned long>()` and `x.to<unsigned long long>()` | `ConversionProofs.to_uint64_correct` | [ConversionProofs.lean](proofs/ConversionProofs.lean#L324) |
| `x.to<unsigned int>()` | `ConversionProofs.to_uint32_correct` | [ConversionProofs.lean](proofs/ConversionProofs.lean#L412) |
| `x.to<int>()` | `ConversionProofs.to_int32_correct` | [ConversionProofs.lean](proofs/ConversionProofs.lean#L452) |
| `x.to<long>()` and `x.to<long long>()` | `ConversionProofs.to_int64_correct` | [ConversionProofs.lean](proofs/ConversionProofs.lean#L465) |
| `x.is_zero()` | `ConversionProofs.is_zero_iff_correct` | [ConversionProofs.lean](proofs/ConversionProofs.lean#L482) |
| `explicit operator bool()` | `ConversionProofs.to_bool_correct` | [ConversionProofs.lean](proofs/ConversionProofs.lean#L493) |
| `x.is_zero()` | `BigIntMembers.is_zero_correct` | [BigIntMembers.lean](proofs/BigIntMembers.lean#L15) |
| `x.is_negative()` | `BigIntMembers.is_negative_correct` | [BigIntMembers.lean](proofs/BigIntMembers.lean#L36) |
| `x.set_sign(new_sign)` | `SignParityProofs.set_sign_correct` | [SignParityProofs.lean](proofs/SignParityProofs.lean#L14) |
| `x.is_even()` | `SignParityProofs.is_even_correct` | [SignParityProofs.lean](proofs/SignParityProofs.lean#L66) |
| `impl::abs_lower(a, b)` | `BigIntBasics.impl_abs_lower_correct` | [BigIntBasics.lean](proofs/BigIntBasics.lean#L143) |
| `BigInt::abs_lower(other)` | `BigIntBasics.abs_lower_correct` | [BigIntBasics.lean](proofs/BigIntBasics.lean#L279) |

#### Comparison

| C++ | Theorem | File |
|---|---|---|
| `BigInt::operator==` | `CompareProofs.operator_eq_correct` | [CompareProofs.lean](proofs/CompareProofs.lean#L62) |
| `BigInt::abs_lower(other)` | `CompareProofs.abs_lower_iff` | [CompareProofs.lean](proofs/CompareProofs.lean#L92) |
| `impl::abs_greater(a, b)` | `CompareProofs.impl_abs_greater_correct` | [CompareProofs.lean](proofs/CompareProofs.lean#L102) |
| `BigInt::abs_greater(other)` | `CompareProofs.abs_greater_correct` | [CompareProofs.lean](proofs/CompareProofs.lean#L109) |
| `BigInt::abs_greater(other)` | `CompareProofs.abs_greater_iff` | [CompareProofs.lean](proofs/CompareProofs.lean#L120) |
| `BigInt::operator<` | `CompareProofs.operator_lt_correct` | [CompareProofs.lean](proofs/CompareProofs.lean#L132) |
| `BigInt::operator>` | `CompareProofs.operator_gt_correct` | [CompareProofs.lean](proofs/CompareProofs.lean#L158) |
| `BigInt::operator<=` | `CompareProofs.operator_le_correct` | [CompareProofs.lean](proofs/CompareProofs.lean#L216) |
| `BigInt::operator>=` | `CompareProofs.operator_ge_correct` | [CompareProofs.lean](proofs/CompareProofs.lean#L228) |
| `BigInt::operator!=` | `CompareProofs.operator_ne_correct` | [CompareProofs.lean](proofs/CompareProofs.lean#L240) |

#### Addition, subtraction, increment

| C++ | Theorem | File |
|---|---|---|
| `sub_unsigned(a, b)` | `OperatorPlusProofs.sub_unsigned_correct` | [OperatorPlusProofs.lean](proofs/OperatorPlusProofs.lean#L18) |
| `get_longer_shorter(&a, &b)` | `OperatorPlusProofs.get_longer_shorter_spans` | [OperatorPlusProofs.lean](proofs/OperatorPlusProofs.lean#L76) |
| `add_unsigned(a, b)` | `OperatorPlusProofs.add_unsigned_correct` | [OperatorPlusProofs.lean](proofs/OperatorPlusProofs.lean#L113) |
| `impl::remove_trailing_zeros(data)` | `OperatorPlusProofs.remove_trailing_zeros_correct` | [OperatorPlusProofs.lean](proofs/OperatorPlusProofs.lean#L268) |
| `normalize()` | `OperatorPlusProofs.normalize_paths` | [OperatorPlusProofs.lean](proofs/OperatorPlusProofs.lean#L351) |
| `BigInt(std::vector<bigint_base_t> &&raw_data, Sign sign)` | `OperatorPlusProofs.ctor_vector_sign_paths` | [OperatorPlusProofs.lean](proofs/OperatorPlusProofs.lean#L403) |
| `BigInt(std::vector<bigint_base_t> &&raw_data, Sign sign)` | `OperatorPlusProofs.ctor_vector_sign_correct` | [OperatorPlusProofs.lean](proofs/OperatorPlusProofs.lean#L459) |
| `impl::get_greater_lower_unsigned(a, b)` | `OperatorPlusProofs.get_greater_lower_unsigned_correct` | [OperatorPlusProofs.lean](proofs/OperatorPlusProofs.lean#L481) |
| `BigInt::operator+` | `OperatorPlusProofs.operator_plus_correct` | [OperatorPlusProofs.lean](proofs/OperatorPlusProofs.lean#L883) |
| `BigInt::operator-` | `OperatorPlusProofs.operator_minus_correct` | [OperatorPlusProofs.lean](proofs/OperatorPlusProofs.lean#L926) |
| `BigInt::operator+=(other)` | `AddAssignProofs.add_assign_correct` | [AddAssignProofs.lean](proofs/AddAssignProofs.lean#L404) |
| `BigInt::operator-=(other)` | `AddAssignProofs.sub_assign_correct` | [AddAssignProofs.lean](proofs/AddAssignProofs.lean#L450) |
| `BigInt::operator+=(other)` with `other` the object itself (`x += x`) | `AddAssignProofs.add_assign_self_correct` | [AddAssignProofs.lean](proofs/AddAssignProofs.lean#L501) |
| `BigInt::operator-=(other)` with `other` the object itself (`x -= x`) | `AddAssignProofs.sub_assign_self_correct` | [AddAssignProofs.lean](proofs/AddAssignProofs.lean#L663) |
| `arithmetic::increment_unsigned(n)` | `IncDecProofs.increment_unsigned_correct` | [IncDecProofs.lean](proofs/IncDecProofs.lean#L68) |
| `BigInt::operator++()` | `IncDecProofs.preIncrement_correct` | [IncDecProofs.lean](proofs/IncDecProofs.lean#L435) |
| `BigInt::operator--()` | `IncDecProofs.preDecrement_correct` | [IncDecProofs.lean](proofs/IncDecProofs.lean#L512) |
| `BigInt::operator++(int)` | `IncDecProofs.postIncrement_correct` | [IncDecProofs.lean](proofs/IncDecProofs.lean#L565) |
| `BigInt::operator--(int)` | `IncDecProofs.postDecrement_correct` | [IncDecProofs.lean](proofs/IncDecProofs.lean#L585) |

#### Multiplication

| C++ | Theorem | File |
|---|---|---|
| `BigInt::operator*` | `OperatorMulProofs.operator_mul_correct` | [OperatorMulProofs.lean](proofs/OperatorMulProofs.lean#L24) |
| `BigInt::operator*=` | `OperatorMulProofs.mulAssign_correct` | [OperatorMulProofs.lean](proofs/OperatorMulProofs.lean#L283) |

#### Division and remainder

| C++ | Theorem | File |
|---|---|---|
| `x.byte_size()` | `DivideProofs.byte_size_correct` | [DivideProofs.lean](proofs/DivideProofs.lean#L15) |
| `x.is<long>()` and `x.is<long long>()` | `DivideProofs.is_int64_correct` | [DivideProofs.lean](proofs/DivideProofs.lean#L196) |
| `fits_int64_division(dividend, divisor)` | `DivideProofs.fits_correct` | [DivideProofs.lean](proofs/DivideProofs.lean#L295) |
| `is_normalized_for_division(n)` | `DivideProofs.is_normalized_correct` | [DivideProofs.lean](proofs/DivideProofs.lean#L369) |
| `x.divide(y)` for a normalized divisor | `DivideProofs.divide_normalized_correct` | [DivideProofs.lean](proofs/DivideProofs.lean#L1258) |
| `x.divide(y)` | `DivideProofs.divide_correct` | [DivideProofs.lean](proofs/DivideProofs.lean#L1265) |
| `x / y` | `DivOperatorProofs.div_correct` | [DivOperatorProofs.lean](proofs/DivOperatorProofs.lean#L125) |
| `BigInt(bigint_base_t number, Sign sign)` | `DivOperatorProofs.ctor_digit_correct` | [DivOperatorProofs.lean](proofs/DivOperatorProofs.lean#L164) |
| `x % y` | `DivOperatorProofs.mod_correct` | [DivOperatorProofs.lean](proofs/DivOperatorProofs.lean#L191) |
| `x /= y` | `DivAssignProofs.divAssign_correct` | [DivAssignProofs.lean](proofs/DivAssignProofs.lean#L27) |
| `x %= y` | `DivAssignProofs.modAssign_correct` | [DivAssignProofs.lean](proofs/DivAssignProofs.lean#L45) |
| `x.divide(y)` for `y == 0` | `DivAssignProofs.divide_throws_zero` | [DivAssignProofs.lean](proofs/DivAssignProofs.lean#L67) |
| `x / y` for `y == 0` | `DivAssignProofs.div_throws_zero` | [DivAssignProofs.lean](proofs/DivAssignProofs.lean#L77) |
| `x /= y` for `y == 0` | `DivAssignProofs.divAssign_throws_zero` | [DivAssignProofs.lean](proofs/DivAssignProofs.lean#L99) |
| `x %= y` for `y == 0` | `DivAssignProofs.modAssign_throws_zero` | [DivAssignProofs.lean](proofs/DivAssignProofs.lean#L113) |
| `x % other` for a limb `other` (`operator%(bigint_base_t)`: the remainder of the absolute value) | `ModDigitProofs.mod_digit_correct` | [ModDigitProofs.lean](proofs/ModDigitProofs.lean#L169) |
| `x % other` | `ModDigitProofs.mod_digit_throws_zero` | [ModDigitProofs.lean](proofs/ModDigitProofs.lean#L317) |

#### Bitwise operators and shifts

| C++ | Theorem | File |
|---|---|---|
| `impl::get_longer_shorter(a, b)` | `BitwiseProofs.get_longer_shorter_objects` | [BitwiseProofs.lean](proofs/BitwiseProofs.lean#L471) |
| `BigInt::operator&` | `BitwiseProofs.and_correct` | [BitwiseProofs.lean](proofs/BitwiseProofs.lean#L760) |
| `BigInt::operator|` | `BitwiseProofs.or_correct` | [BitwiseProofs.lean](proofs/BitwiseProofs.lean#L933) |
| `BigInt::operator^` | `BitwiseProofs.xor_correct` | [BitwiseProofs.lean](proofs/BitwiseProofs.lean#L975) |
| `BigInt::operator~` | `BitwiseProofs.not_correct` | [BitwiseProofs.lean](proofs/BitwiseProofs.lean#L1050) |
| `BigInt::operator&=` | `BitwiseProofs.andAssign_correct` | [BitwiseProofs.lean](proofs/BitwiseProofs.lean#L1545) |
| `BigInt::operator|=` | `BitwiseProofs.orAssign_correct` | [BitwiseProofs.lean](proofs/BitwiseProofs.lean#L1617) |
| `BigInt::operator^=` | `BitwiseProofs.xorAssign_correct` | [BitwiseProofs.lean](proofs/BitwiseProofs.lean#L1675) |
| `BigInt::operator&=` with `other` the object itself (`x &= x`) | `BitwiseProofs.andAssign_self_correct` | [BitwiseProofs.lean](proofs/BitwiseProofs.lean#L1929) |
| `BigInt::operator|=` with `other` the object itself (`x |= x`) | `BitwiseProofs.orAssign_self_correct` | [BitwiseProofs.lean](proofs/BitwiseProofs.lean#L1983) |
| `BigInt::operator^=` with `other` the object itself (`x ^= x`) | `BitwiseProofs.xorAssign_self_correct` | [BitwiseProofs.lean](proofs/BitwiseProofs.lean#L2031) |
| `BigInt::set_bit(n, bit_value)` | `BitwiseProofs.setBit_correct` | [BitwiseProofs.lean](proofs/BitwiseProofs.lean#L2157) |
| `BigInt::operator<<(uint64_t shift) const` | `ShiftProofs.shl_correct` | [ShiftProofs.lean](proofs/ShiftProofs.lean#L214) |
| `operator>>` | `ShiftProofs.shr_correct` | [ShiftProofs.lean](proofs/ShiftProofs.lean#L570) |
| `operator<<=` | `ShiftProofs.shlAssign_correct` | [ShiftProofs.lean](proofs/ShiftProofs.lean#L1142) |
| `operator>>=` | `ShiftProofs.shrAssign_correct` | [ShiftProofs.lean](proofs/ShiftProofs.lean#L1502) |

#### Strings and streams

| C++ | Theorem | File |
|---|---|---|
| `get_digit_value(digit)` | `StrUtilsProofs.get_digit_value_correct` | [StrUtilsProofs.lean](proofs/StrUtilsProofs.lean#L11) |
| `get_digit_char(digit)` | `StrUtilsProofs.get_digit_char_correct` | [StrUtilsProofs.lean](proofs/StrUtilsProofs.lean#L20) |
| `check_base(base)` | `CheckBaseProofs.check_base_throws` | [CheckBaseProofs.lean](proofs/CheckBaseProofs.lean#L34) |
| The literals of `check_base`'s message (`BaseLits`) at the start of the program | `CheckBaseProofs.baseLits_initial` | [CheckBaseProofs.lean](proofs/CheckBaseProofs.lean#L29) |
| `to_string(number, base)` | `CheckBaseProofs.to_string_throws_base` | [CheckBaseProofs.lean](proofs/CheckBaseProofs.lean#L167) |
| `number.to_str(base)` | `CheckBaseProofs.to_str_throws_base` | [CheckBaseProofs.lean](proofs/CheckBaseProofs.lean#L174) |
| `from_string(str, base)` | `CheckBaseProofs.from_string_throws_base` | [CheckBaseProofs.lean](proofs/CheckBaseProofs.lean#L181) |
| `BigInt(str, base)` | `CheckBaseProofs.ctor_string_throws_base` | [CheckBaseProofs.lean](proofs/CheckBaseProofs.lean#L188) |
| `get_digit_value(std::tolower(c))` | `FromStringProofs.get_digit_value_lower` | [FromStringProofs.lean](proofs/FromStringProofs.lean#L103) |
| `check_conversion(c, converted, base)` | `FromStringProofs.check_conversion_ok` | [FromStringProofs.lean](proofs/FromStringProofs.lean#L127) |
| `check_conversion(c, digitOf c, base)` | `FromStringProofs.check_conversion_throws` | [FromStringProofs.lean](proofs/FromStringProofs.lean#L180) |
| The literals of `check_conversion`'s message (`ConvLits`) at the start of the program | `FromStringProofs.convLits_initial` | [FromStringProofs.lean](proofs/FromStringProofs.lean#L98) |
| `extract_sign_and_check_digits(str, base)` | `FromStringProofs.extract_sign_and_check_digits_correct` | [FromStringProofs.lean](proofs/FromStringProofs.lean#L471) |
| `fromStringPow2` | `FromStringProofs.fromStringPow2_correct` | [FromStringProofs.lean](proofs/FromStringProofs.lean#L811) |
| `from_string_2(str)` | `FromStringProofs.from_string_2_correct` | [FromStringProofs.lean](proofs/FromStringProofs.lean#L1268) |
| `from_string_16(str)` | `FromStringProofs.from_string_16_correct` | [FromStringProofs.lean](proofs/FromStringProofs.lean#L1283) |
| `fromStringAny` | `FromStringProofs.fromStringAny_correct` | [FromStringProofs.lean](proofs/FromStringProofs.lean#L1770) |
| `from_string_any(str, base)` | `FromStringProofs.from_string_any_correct` | [FromStringProofs.lean](proofs/FromStringProofs.lean#L2042) |
| `from_string_8(str)` | `FromStringBaseProofs.from_string_8_correct` | [FromStringBaseProofs.lean](proofs/FromStringBaseProofs.lean#L25) |
| `fromString10` | `FromStringBaseProofs.fromString10_correct` | [FromStringBaseProofs.lean](proofs/FromStringBaseProofs.lean#L547) |
| `from_string_10(str)` | `FromStringBaseProofs.from_string_10_correct` | [FromStringBaseProofs.lean](proofs/FromStringBaseProofs.lean#L1095) |
| `impl::from_string(str, base)` | `FromStringBaseProofs.from_string_correct` | [FromStringBaseProofs.lean](proofs/FromStringBaseProofs.lean#L1115) |
| `impl::from_string(str, base)` | `FromStringBaseProofs.from_string_spec` | [FromStringBaseProofs.lean](proofs/FromStringBaseProofs.lean#L1166) |
| `BigInt(str, base)` | `FromStringBaseProofs.ctor_string_correct` | [FromStringBaseProofs.lean](proofs/FromStringBaseProofs.lean#L1181) |
| `to_string_10(number)` | `ToString10Proofs.to_string_10_correct` | [ToString10Proofs.lean](proofs/ToString10Proofs.lean#L588) |
| `to_string(number, 10)` | `ToString10Proofs.to_string_base10_correct` | [ToString10Proofs.lean](proofs/ToString10Proofs.lean#L1186) |
| The literal `"0"` of `to_string` (`hlit`) at the start of the program | `ToString10Proofs.zero_literal_initial` | [ToString10Proofs.lean](proofs/ToString10Proofs.lean#L1179) |
| The loop of `to_string_any` | `ToStringAnyProofs.any_loop_correct` | [ToStringAnyProofs.lean](proofs/ToStringAnyProofs.lean#L74) |
| `to_string_any(number, base)` | `ToStringAnyProofs.to_string_any_correct` | [ToStringAnyProofs.lean](proofs/ToStringAnyProofs.lean#L390) |
| `to_string(number, base)` | `ToStringAnyProofs.to_string_other_base_correct` | [ToStringAnyProofs.lean](proofs/ToStringAnyProofs.lean#L503) |
| `merge_converted_parts(result_parts, K, sign)` | `ToStringPow2Proofs.merge_correct` | [ToStringPow2Proofs.lean](proofs/ToStringPow2Proofs.lean#L427) |
| `to_string_8(number)` | `ToStringPow2Proofs.to_string_8_correct` | [ToStringPow2Proofs.lean](proofs/ToStringPow2Proofs.lean#L714) |
| `to_string(number, 8)` | `ToStringPow2Proofs.to_string_base8_correct` | [ToStringPow2Proofs.lean](proofs/ToStringPow2Proofs.lean#L925) |
| `to_string_2(number)` | `ToStringPow2Proofs.to_string_2_correct` | [ToStringPow2Proofs.lean](proofs/ToStringPow2Proofs.lean#L1090) |
| `to_string_16(number)` | `ToStringPow2Proofs.to_string_16_correct` | [ToStringPow2Proofs.lean](proofs/ToStringPow2Proofs.lean#L1227) |
| `to_string(number, 2)` | `ToStringPow2Proofs.to_string_base2_correct` | [ToStringPow2Proofs.lean](proofs/ToStringPow2Proofs.lean#L1432) |
| `to_string(number, 16)` | `ToStringPow2Proofs.to_string_base16_correct` | [ToStringPow2Proofs.lean](proofs/ToStringPow2Proofs.lean#L1471) |
| `to_string(number, base)` | `ToStringPow2Proofs.to_string_correct` | [ToStringPow2Proofs.lean](proofs/ToStringPow2Proofs.lean#L1528) |
| `number.to_str(base)` | `ToStringPow2Proofs.to_str_correct` | [ToStringPow2Proofs.lean](proofs/ToStringPow2Proofs.lean#L1554) |
| The characters of `to_str(b)` parse back | `StringRoundTripProofs.parseSpec_toText` | [StringRoundTripProofs.lean](proofs/StringRoundTripProofs.lean#L57) |
| `BigInt(str, b)` of the characters `to_str(b)` writes is the number again | `StringRoundTripProofs.ctor_to_text_correct` | [StringRoundTripProofs.lean](proofs/StringRoundTripProofs.lean#L76) |
| `yabil::verification::round_trip(number, base)` | `StringRoundTripProofs.round_trip_correct` | [StringRoundTripProofs.lean](proofs/StringRoundTripProofs.lean#L113) |
| `operator<<(std::ostream &out, const BigInt &bigint)` on string streams; width/fill | `StreamProofs.operator_shl_stream_correct` | [StreamProofs.lean](proofs/StreamProofs.lean#L14) |
| `at_number_end()` | `StreamReadProofs.at_number_end_correct` | [StreamReadProofs.lean](proofs/StreamReadProofs.lean#L104) |
| `std::istream &operator>>(std::istream &in, BigInt &bigint)` on string streams; skipws | `StreamReadProofs.operator_shr_stream_correct` | [StreamReadProofs.lean](proofs/StreamReadProofs.lean#L810) |
| `std::istream &operator>>(std::istream &in, BigInt &bigint)` on string streams, for `in` not in the good state | `StreamReadProofs.operator_shr_stream_not_good` | [StreamReadProofs.lean](proofs/StreamReadProofs.lean#L997) |

#### `libs/math`

| C++ | Theorem | File |
|---|---|---|
| `math::log2_int(number)` | `MathProofs.log2_int_correct` | [MathProofs.lean](proofs/MathProofs.lean#L52) |
| `double math::log2(const BigInt &number)` | `Log2Proofs.log2_correct` | [Log2Proofs.lean](proofs/Log2Proofs.lean#L163) |
| `double math::log(const BigInt &number, const BigInt &base)` | `Log2Proofs.log_bigint_correct` | [Log2Proofs.lean](proofs/Log2Proofs.lean#L429) |
| `double math::log(const BigInt &number, double base)` | `Log2Proofs.log_double_correct` | [Log2Proofs.lean](proofs/Log2Proofs.lean#L459) |
| The argument of `std::log2` in `math::log2`: `v / 2^⌊log₂ v⌋` truncated to 52 fraction bits, in `[1, 2)` | `Log2Proofs.log2Fraction_value` | [Log2Proofs.lean](proofs/Log2Proofs.lean#L544) |
| `double math::log2(const BigInt &number)`: `L ≤ result ≤ L + 1` for `L = ⌊log₂ number⌋`, exactly `k` for `number = 2^k` (fewer than `2^53` bits), for a math library meeting `Log2Bounded` | `Log2Proofs.log2_bounds` | [Log2Proofs.lean](proofs/Log2Proofs.lean#L722) |
| `double math::log(const BigInt &number, const BigInt &base)`: sign, for a math library meeting `Log2Bounded` | `Log2Proofs.log_bigint_bounds` | [Log2Proofs.lean](proofs/Log2Proofs.lean#L737) |
| `math::factorial(n)` | `FactorialProofs.factorial_correct` | [FactorialProofs.lean](proofs/FactorialProofs.lean#L44) |
| The trailing-zero loop of `gcd` | `GcdProofs.tz_loop_correct` | [GcdProofs.lean](proofs/GcdProofs.lean#L66) |
| `x = x.abs()` | `GcdProofs.abs_assign_correct` | [GcdProofs.lean](proofs/GcdProofs.lean#L181) |
| The Euclid loop of `gcd` | `GcdProofs.euclid_loop_correct` | [GcdProofs.lean](proofs/GcdProofs.lean#L257) |
| `math::gcd(number, other)` | `GcdProofs.gcd_correct` | [GcdProofs.lean](proofs/GcdProofs.lean#L558) |
| One Bezout statement | `ExtGcdProofs.bezout_step_correct` | [ExtGcdProofs.lean](proofs/ExtGcdProofs.lean#L218) |
| The loop of `extended_gcd` | `ExtGcdProofs.ext_loop_correct` | [ExtGcdProofs.lean](proofs/ExtGcdProofs.lean#L657) |
| `x = -x;` | `ExtGcdProofs.neg_step_correct` | [ExtGcdProofs.lean](proofs/ExtGcdProofs.lean#L783) |
| `math::extended_gcd(a, b)` | `ExtGcdProofs.extended_gcd_correct` | [ExtGcdProofs.lean](proofs/ExtGcdProofs.lean#L1128) |
| `math::mod_inverse(a, n)` | `ModInverseProofs.mod_inverse_spec` | [ModInverseProofs.lean](proofs/ModInverseProofs.lean#L34) |
| `math::mod_inverse(a, n)` | `ModInverseProofs.mod_inverse_correct` | [ModInverseProofs.lean](proofs/ModInverseProofs.lean#L414) |
| `math::mod_inverse(a, n)` | `ModInverseProofs.mod_inverse_throws` | [ModInverseProofs.lean](proofs/ModInverseProofs.lean#L428) |
| `math::mod_inverse(a, n)` for `n ≤ 0` | `ModInverseProofs.mod_inverse_throws_nonpos` | [ModInverseProofs.lean](proofs/ModInverseProofs.lean#L444) |
| The literals `mod_inverse` reads when it throws (`Lits`) at the start of the program | `ModInverseProofs.lits_initial` | [ModInverseProofs.lean](proofs/ModInverseProofs.lean#L26) |
| `pow_recursive(number, n)` | `PowProofs.pow_recursive_correct` | [PowProofs.lean](proofs/PowProofs.lean#L63) |
| `math::pow(number, n)` | `PowProofs.pow_correct` | [PowProofs.lean](proofs/PowProofs.lean#L325) |
| `math::pow(number, n)` for `n < 0` | `PowProofs.pow_throws_neg` | [PowProofs.lean](proofs/PowProofs.lean#L384) |
| `x = (x * y) % mod;` | `PowModProofs.mulModStep_correct` | [PowModProofs.lean](proofs/PowModProofs.lean#L67) |
| The loop of `pow(number, n, mod)` | `PowModProofs.pow_mod_loop_correct` | [PowModProofs.lean](proofs/PowModProofs.lean#L192) |
| `math::pow(number, n, mod)` | `PowModProofs.pow_mod_correct` | [PowModProofs.lean](proofs/PowModProofs.lean#L375) |
| `math::pow(number, n, mod)` with a negative argument | `PowModProofs.pow_mod_throws_neg` | [PowModProofs.lean](proofs/PowModProofs.lean#L602) |
| `x % other` for `other == 0` | `PowModProofs.mod_throws_zero` | [PowModProofs.lean](proofs/PowModProofs.lean#L624) |
| `math::pow(number, n, mod)` for `mod == 0` | `PowModProofs.pow_mod_throws_zero` | [PowModProofs.lean](proofs/PowModProofs.lean#L636) |
| `BigInt::operator=(const BigInt &other)` | `SqrtProofs.copy_assign_correct` | [SqrtProofs.lean](proofs/SqrtProofs.lean#L49) |
| The loop of `sqrt` | `SqrtProofs.sqrt_loop_correct` | [SqrtProofs.lean](proofs/SqrtProofs.lean#L145) |
| `math::sqrt(n)` | `SqrtProofs.sqrt_correct` | [SqrtProofs.lean](proofs/SqrtProofs.lean#L375) |
| `math::sqrt(n)` | `SqrtProofs.sqrt_throws_neg` | [SqrtProofs.lean](proofs/SqrtProofs.lean#L505) |
| The loop of `root` | `RootProofs.root_loop_correct` | [RootProofs.lean](proofs/RootProofs.lean#L129) |
| `math::root(n, k)` | `RootProofs.root_correct` | [RootProofs.lean](proofs/RootProofs.lean#L686) |
| `math::root(n, k)` for `n < 0` | `RootProofs.root_throws_neg` | [RootProofs.lean](proofs/RootProofs.lean#L910) |
| `math::root(n, k)` for `n ≥ 0` and `k ≤ 0` | `RootProofs.root_throws_knonpos` | [RootProofs.lean](proofs/RootProofs.lean#L922) |
| `math::root(0, k)` for `k > 0` | `RootProofs.root_zero_correct` | [RootProofs.lean](proofs/RootProofs.lean#L942) |

## The compiled code

The theorems are about the C++ source. Two checks tie the model to the compiled code:

- **Differential test** (part of `cxxproof check`): every modeled function the test can call is run on the same
  random inputs in the Lean model and as compiled code, and the outcomes are compared. A `BigInt` input is made
  from limbs and a sign (`make`), a `BigInt` result is compared by its text (`shown`, in `client.cpp`); the ranges
  in `cxxproof.yaml` keep the inputs inside each function's preconditions and small enough for the model to finish.
  The last run: 32400 inputs of 126 functions, 32231 outcomes compared, 0 disagree, 169 inputs skipped because the
  model has undefined behavior on them (86 of `sub_unsigned` with `a < b`, outside its precondition `a ≥ b`; 83 of
  `add_carry`, `add_carry_simple`, `sub_borrow` and `sub_borrow_simple` with an invalid result pointer), 0 inputs the
  model did not finish. Not tested directly: constructors, destructors and lambdas (tested through their callers);
  the private `normalize`; functions that return a reference (`raw_data`, `increment_unsigned`,
  `decrement_unsigned`, `inplace_plain_add`) or a pair of pointers or references (`get_greater_lower_unsigned`,
  `get_longer_shorter`, `inplace_plain_sub`); functions taking a `std::vector<std::string>` or pointers to spans
  (`merge_converted_parts`, the span overload of `get_longer_shorter`); and the stream operators `<<` and `>>`.
- **SAW, through cxxproof** (part of `cxxproof check` when SAW is installed): for `add_arrays`,
  `add_arrays_with_carry`, `sub_arrays`, `sub_arrays_with_borrow`, `get_digit_char` and `get_digit_value`, SAW proves
  that the function compiled by Clang at `-O1`, `-O2` and `-O3` returns what a Cryptol translation of cxxproof's IR of
  it returns, for every input without undefined behavior, with arrays of up to 8 elements (`saw:` in `cxxproof.yaml`);
  for the four array functions, only for sizes with the first array at least as long as the second (their
  precondition; TRUST.md lists the 36 excluded size pairs). The other functions are outside the fragment this check
  handles yet (members, `std::vector`).

## What is still trusted

From `TRUST.md`:

- The Lean kernel and the axioms the theorems use: only Lean's standard `propext`, `Classical.choice` and
  `Quot.sound` (each theorem's axioms are listed in `TRUST.md`; no `sorry`, no project axiom).
- Clang as the C++ front end: parsing, name lookup, overload resolution, template instantiation and the implicit
  conversions it inserts.
- cxxproof's translation of the Clang AST, its Lean emitter and its C++ semantics (`CxxSem`), compared with the
  compiled code where the differential test ran.
- The models of the standard library in cxxproof's `CxxStd` that the code uses (`algorithm`, `bit`, `bitset`,
  `ctype`, `exception`, `ios`, `istream`, `math`, `numeric`, `ostream`, `span`, `sstream`, `string`, `string_view`,
  `tuple`, `vector`, ...), compared with the real library where the differential test ran.
- The compiler back end, the linker and the hardware.
- Memory allocation succeeds.

And the assumptions about the C++ semantics the project allows (`allowed_assumptions` in `cxxproof.yaml`; `TRUST.md`
lists every place each one is used):

| Assumption | What it means here |
|---|---|
| `evaluation_order` | Call arguments and the operands of a built-in operator are evaluated left to right, as Clang does (C++ leaves the order unspecified). Used where two arguments allocate, e.g. `operator+`, `div_unsigned_recursive`, `math::gcd`. |
| `vector_end` | Growing a `std::vector` within its capacity keeps a pointer to the old end valid in the model, which C++ invalidates. Every `resize`/`push_back` site was checked: none uses such a pointer afterwards. |
| `constant_evaluation` | Clang's constant evaluation of `constexpr` expressions (the thresholds, `GlobalInstance`). |
| `c_locale` | `<cctype>` and `std::stoull` work in the "C" locale: the program does not change the locale. |
| `iec559` | `double` follows IEEE 754 (`math::log2` and `math::log`). |
| `math_library` | `std::log2` of `double` comes from the implementation's math library: the `log2`/`log` theorems hold for every library that meets the hypotheses they state: none for the computation theorems; `Log2Bounded` (`log2(+1) = +0`, `0 ≤ log2(x) ≤ 1` on the `double`s of `[1, 2)`) for `log2_bounds` and `log_bigint_bounds`, met by `Log2Proofs.chordLibrary`. |
| `string_end` | A `std::string`'s iterators are pointers to its characters in the model, so dereferencing `end()` would read the terminating zero, which C++ leaves undefined. Used by `merge_converted_parts` (`insert` at `result.end()` of each part's `[begin, end)`) and `to_string_any` (`std::reverse(begin, end)`): neither dereferences `end()` or writes the terminating zero. |

## What is not proved

- **`libs/parallel`** (`parallel::add`, `parallel::mul`, the thread pool and the TBB version): cxxproof does not
  model threads, so these are not part of the project.
- **The AVX2 and AVX-512 versions of `add_arrays`/`sub_arrays`** (`libs/bigint/src/add_sub/AddSubAVX*Impl.cpp`): CMake
  builds one of them instead of the portable `AddSubCppImpl.cpp` when the machine has the instructions. The proofs are
  about the portable one (the one built on arm64 and on machines without AVX2).
- **`libs/random`**.
- **Sizes beyond the theorems' bounds.** Theorems that allocate state an upper bound on the number of limbs (for
  example fewer than `2^40` for the round trip through text) so that sizes cannot overflow `std::size_t`; each
  bound is in the theorem's statement.
- **Run-time thresholds.** Only the default configuration is proved, where `YABIL_CONFIG_CONSTEVAL_THRESHOLDS=1`
  makes both thresholds compile-time constants: `karatsuba_threshold` (64 limbs) and `recursive_div_threshold`
  (1200 limbs). The configuration with run-time thresholds (`YABIL_CONFIG_CONSTEVAL_THRESHOLDS=0`, set through
  `BigIntGlobalConfig`) is not translated or checked. For it, `mul_unsigned_karatsuba_correct` does not cover other
  values: its induction uses 64. Raising the Karatsuba threshold to at least 4 (B33) makes every recursive call
  shorter, but that is argued, not proved. For the division, `div_unsigned_unbalanced` and `div_unsigned_basecase`
  are proved for all sizes, so another `recursive_div_threshold` would only select between proved algorithms; that
  too is argued, not proved.
- **Streams other than string streams.** The stream theorems hold for cxxproof's model of a string stream
  (`sstreamAt`, `istreamAt`: its text, position, state, base, fill and width), so for `std::ostringstream`,
  `std::istringstream`, `std::stringstream` or a `std::ostream &`/`std::istream &` bound to one. Not proved:
  `std::cout`, `std::cin`, file streams and other stream buffers; the flags `std::left`, `std::internal`,
  `std::showpos` and `std::noskipws` (the output is padded on the left, the input skips white space); locales other
  than "C".
- **The compiled code** beyond the differential test's inputs and the SAW check (above).
- **The accuracy of `math::log2` and `math::log`** beyond `L ≤ log2(number) ≤ L + 1` (`L = ⌊log₂ number⌋`) and
  `log2(2^k) = k`: how close the result is to `log₂ number` depends on the library's `log2`, which `Log2Bounded` only
  bounds by `[0, 1]` on `[1, 2)`. `log2_bounds` needs fewer than `2^53` bits (beyond, `L` does not convert exactly to
  `double`); for `math::log(number, base)` only the sign is proved. Nothing is proved about
  `math::log(number, double base)` beyond the computation: it divides by the library's `log2(base)`, of a `double` the
  caller chooses.
- **The copy assignment into itself** (`x = x`): the implicit `BigInt::operator=(const BigInt &)` copies the vector
  with `std::vector::operator=` (cxxproof's `wp_vector_assign_copy_self`: nothing changes), then stores the sign it
  already holds; that this store leaves the memory unchanged needs a memory lemma cxxproof lacks.
  `copyAssignmentToItselfKeepsValue` tests the case.

## Bugs found

The proofs found these bugs in the library; each was fixed, and each fix is covered by a unit test that fails on the
original code (where a test is practical). B20 and B27 are in `libs/parallel`, which is no longer checked (see
above).

### Division

The `INT64_MIN % -1` test fails only under UBSan, since arm64 does not trap.

| | Bug | Fix | Tests |
|---|---|---|---|
| B1 | `div_unsigned_basecase` read `A`'s digits `n + i` and `n + i - 1` past the end of `A` once `A` had lost its leading zeros (out-of-range read, aborts in hardened libc++) | treat missing digits as 0 (commit `f48e197`) | `BigIntDivOperator.divideDivisorTimesBaseByDivisor` |
| B2 | `is<int64_t>()` accepted negative numbers down to `-(2^64 - 1)`, so the `int64_t` shortcut divided a truncated value | the only 64-bit negative that fits is `-2^63` (`BigIntImpl.h`) | `BigIntConversion.int64MinIsInt64`, `numberBelowInt64MinIsNotInt64`, `BigIntDivOperator.divideNumberBelowInt64MinByOne` |
| B3 | `INT64_MIN / -1` and `INT64_MIN % -1` in the `int64_t` shortcut are undefined behaviour (quotient `2^63` does not fit) | `fits_int64_division` leaves that pair to the general algorithm | `divideInt64MinByMinusOne`, `divideOperatorInt64MinByMinusOne`, `moduloOperatorInt64MinByMinusOne` |
| B4 | `div_unsigned_recursive` split `A'` at `k` digits when `A'` had fewer, giving a span of negative size (aborts in hardened libc++) | split with `utils::safe_advance` | `divideExactMultipleRecursively` |
| B5 | `div_unsigned_unbalanced` split `A` at `m - n` digits the same way | split with `utils::safe_advance` | `divideExactMultipleUnbalanced` |
| B6 | `operator%(bigint_base_t)` overflowed `ret << 32` for divisors above `2^32` and returned a wrong remainder | double-width loop for those divisors | `fastModuloByDigitAboveHalfDigitWidth` |
| B7 | the small-divisor shortcut of `operator%` dropped the dividend's sign beyond `int64_t` (`-2^64 % 3` gave `1`) | keep the dividend's sign | `moduloOperatorKeepsSignOfDividendBeyondInt64` |

### The rest of the library

| | Bug | Fix | Tests |
|---|---|---|---|
| B9 | unary `-` of zero gave a negative zero (`-BigInt() < BigInt()` was true) | `operator-` goes through `set_sign` | `BigIntSubOperator_tests.negatedZeroIsNotNegative` |
| B10 | `set_sign` on zero gave a negative zero, reached by `BigInt("-0")` in bases 2, 8, 10, 16, `operator>>` and `math::pow` | `set_sign` keeps zero `Sign::Plus` (as `get_sign`'s documentation already promised) | `zeroKeepsPlusSignAfterSetSign`, `minusZeroStringIsNotNegative` |
| B11 | the digit check accepted a digit equal to the base (`BigInt("3", 3)` was 3) and the characters `:;<=>?@` as digits 10 to 16 | `>=` instead of `>`; non-digits map to -1 | `digitEqualToBaseThrows`, `punctuationBetweenDigitsAndLettersThrows` |
| B12 | bases 2, 8, 10, 16 passed each chunk to `std::stoull`, which also accepts leading spaces, a sign and a `0x` prefix (`" 5"`, `"++5"`, `"0x1f"` were accepted; `"1-00000000000000001"` parsed to garbage) | every digit is checked before the chunks are parsed | `spaceBeforeDigitsThrows`, `secondSignThrows`, `hexPrefixThrows` |
| B13 | the other bases rejected `"+0"` and `"-0"` | throw only for a lone sign | `signedZeroInBase3IsZero` |
| B14 | `operator>>` read up to the end of the stream, so `"123\n"` threw; a lone `-` gave a negative zero; an empty stream left `first` uninitialised | stop at white space (left in the stream), throw for a lone sign, return when nothing can be read | `numberEndsAtNewLine`, `signWithoutDigitsThrows`, `emptyStreamLeavesNumberUnchanged` |
| B15 | `math::pow` with a negative exponent returned garbage (`pow(2, -3)` was 8), and `root(n, k)` for `k ≤ 0` with it | throws `std::invalid_argument` | `negativeExponentThrows` |
| B16 | `math::pow(x, 0, 1)` returned 1 instead of 0 | `BigInt(1) % mod` | `modularPowerZeroModuloOneIsZero` |
| B17 | `math::gcd` could return a negative number (`gcd(0, -5)` was -5), and called `std::gcd(INT64_MIN, …)`, which is undefined behaviour | work on the absolute values | `gcdOfZeroAndNegativeIsPositive`, `gcdOfLargeNegativeAndPositiveIsPositive`, `gcdOfInt64MinAndThreeIsOne` (UBSan only) |
| B18 | `math::mod_inverse(-1, 3)` returned 1 (the gcd came out as -1) | reduce `a` into `[0, n)` first | `modInverseForMinus1And3Equals2` |
| B19 | `math::log2` read the last limb of zero (an empty vector), and shifted a 64-bit value by 64 when the top limb is 1 (`log2(1)`, undefined behaviour) | check through `log2_int` first; shift in two steps | `log2OfZeroShouldThrowException`; `log2OfOneIsZero` under UBSan |
| B20 | TBB `parallel_add_unsigned` divided by zero on a machine with one hardware thread (`min(min_s, hc) - 1` chunks) | at least one chunk | none: needs a one-thread machine; `parallel_tests` pass with TBB |
| B29 | `math::root(0, k)` returned 0 for every `k`, also for `k ≤ 0`, for which `root(n, k)` with `n > 0` throws | check `k ≤ 0` (throw `std::invalid_argument`) before `n == 0` | `nonPositiveDegreeRootOfZeroShouldThrow`; `zeroDegreeRootShouldThrow` called `root(1, 0)` in every step of its loop |
| B30 | `math::extended_gcd` returned the gcd with the sign it came out with (`extended_gcd(-4, 0)` gave -4, `extended_gcd(4, -6)` gave -2), although a gcd is not negative | when the gcd is negative, negate it and both Bezout coefficients (`a x + b y = g` still holds) | `extendedGCDWithNegativeArgumentIsPositive` |
| B31 | `math::mod_inverse(a, n)` for `n < 0` returned wrong results (`mod_inverse(3, -5)` was -7, `mod_inverse(2, -4)` returned 1 although `gcd(2, -4) = 2`), and for `n = 0` threw from `%` | throw `std::invalid_argument` for `n ≤ 0` first | `modInverseForNegativeModulusThrows`, `modInverseForZeroModulusThrowsModulusMustBePositive` |
| B32 | the implicit move constructor and move assignment left a moved-from negative number with no limbs and `Sign::Minus`, a negative zero (`is_negative()` was true, it was not equal to `BigInt()`, `++` on it did not give 1); `x = std::move(x)` emptied `x` and kept its sign | user-defined move constructor and move assignment leave the source 0 (empty vector, `Sign::Plus`); the move assignment skips a self-move | `moveConstructionLeavesNegativeSourceZero`, `incrementOfNegativeSourceAfterMoveConstructionIsOne`, `moveAssignmentLeavesNegativeSourceZero`, `incrementOfNegativeSourceAfterMoveAssignmentIsOne`, `moveAssignmentToItselfKeepsValue` |
| B33 | with run-time thresholds (`YABIL_CONFIG_CONSTEVAL_THRESHOLDS=0`) and `karatsuba_threshold` set to 0 or 1, `mul_unsigned_karatsuba` split a 1-limb operand into an empty low half and the operand itself and called itself on the same operands until the stack overflowed (with 0 also for a zero operand) | the threshold is raised to at least 4: with both operands that long, the longer operand of each recursive call is shorter | `mulWithKaratsubaThresholdBelowFourGivesProduct`, `divideWithSmallRecursionAndKaratsubaThresholdsGivesQuotientAndRemainder` (skipped in `consteval` builds; both crash without the fix) |
| B34 | `math::root(n, k)` started its Newton iteration at `n`, so the first step computed `pow(n, k - 1)`, of about `k - 1` times the bits of `n`, and the iteration took about `k` steps to halve its value: `root(2^64, 2^40)`, which is 1, needed a power of about `2^46` bits. `root_correct` assumed `n^(2(k-1))` fits in memory, which hid it | return 1 for `k > ⌊log₂ n⌋` (then `n < 2^k`); otherwise start at `2^(⌊⌊log₂ n⌋ / k⌋ + 1)`, at or above the root (`n < 2^(⌊log₂ n⌋ + 1) ≤ 2^(k(⌊⌊log₂ n⌋ / k⌋ + 1))`), so the powers stay below `2^(⌊log₂ n⌋ + k)`; `root_correct` now needs only fewer than `2^50` limbs in `n` | `rootOfDegreeAboveBitLengthIsOne`, `rootOfPowerAndItsNeighboursIsFloorOfRoot` (not run on the original code, which would need far too much time and memory) |
| - | `std::tolower(char)` is undefined for negative `char` values (bytes above 127) | `static_cast<unsigned char>` first | - |
| - | `math::sqrt`/`root` were documented as returning the ceiling; they return the floor | documentation | - |

### Found by checking the hand-written models

Before cxxproof, the proofs were about hand-written Lean copies of the C++. A second pass compared every function
of those copies with the C++ code line by line, looking for places where the copy computes exactly but the code
does not, and ran probe programs on each suspect.

| | Bug | Fix | Tests |
|---|---|---|---|
| B21 | `is<T>()` computed the bit count as `static_cast<int>(byte_size() * 8)`, which wraps from `2^25` limbs (256 MiB) on: huge numbers passed `is<int64_t>()`, so `x / 1` gave 0, `x % 3` a wrong remainder and `5 / x` divided by zero | count in `uint64_t` | `numberWithMoreBitsThanIntMaxIsNotInt64`, `numberWithMoreBitsThanIntMaxIsNotUint64` |
| B22 | `bool` is an unsigned integral type, but `is<bool>()` accepted values up to 255 and `to<bool>()` looked only at the lowest limb (`to<bool>()` of `2^64` was `false`) | `is<bool>()` uses `std::numeric_limits<T>::digits`; `to<bool>()` is `!is_zero()` | `twoIsNotBool`, `nonZeroNumberWithZeroLowestDigitConvertsToTrue` |
| B23 | `BigInt(std::span, Sign::Minus)` of zero limbs gave a negative zero, both `== 0` and `< 0` | the constructor goes through `set_sign` | `zeroSpanWithMinusSignIsNotNegative` |
| B24 | in bases 2, 8, 10 and 16, a string of `2^31` characters or more parsed to 0 (`int window_end`) | `std::size_t` windows | none: needs 2 GiB strings; a probe parses `2^31` digits correctly |
| B25 | `to_str` and the string constructor did not check the base: base 1 looped until memory ran out, bases above 16 printed digits the parser rejects (`g`, then `A`, punctuation and bytes above 127), and bases above 16 parsed only `0`-`f` | throw `std::invalid_argument` outside 2 to 16 | `toStrInBase17Throws`, `base17Throws` |
| B26 | `math::factorial(UINT64_MAX)` never ended (`i <= n` with `++i` wraps) | count `i < n` and multiply by `i + 1` | none: the loop would take forever either way |
| B27 | the thread-pool `parallel_add_unsigned` divided by zero when `parallel_add_threshold` is set to 0 (non-`consteval` builds) and an operand is empty | at least one chunk; chunks taken with `subspan` | `addWithZeroThresholdAddsZeroAndNonZero` (skipped in `consteval` builds; fails under UBSan without the fix) |
| B28 | sizes held in `int` overflowed from `2^31` limbs (16 GiB) on: shifts, the Karatsuba split, division, the parallel chunks, `utils::safe_advance` and `math::log2` | `std::size_t` / `std::ptrdiff_t` | none: needs 16 GiB operands |
| - | the exported `div_unsigned_*` functions read out of range or looped forever when called directly with a divisor whose top bit is clear, an empty divisor, or (recursive) a dividend more than twice as long | preconditions documented in `Div.h` and asserted | - |
