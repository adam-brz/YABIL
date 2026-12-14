/-
Proofs about the digit helpers of the string conversions (libs/bigint/src/StringConversionUtils.cpp), for 64- and 32-bit
limbs: `get_digit_value` and `get_digit_char`.
-/
import Gen.Bigint
import CxxTactic

open Cxx
namespace StrUtilsProofs

/-- **`get_digit_value(digit)`** for a character code `c` (what `std::tolower` returns for an `unsigned char`): `c - 'a' +
10` for `'a'..'f'`, `c - '0'` for `'0'..'9'`, else -1. -/
theorem get_digit_value_correct (c : Nat) (hc : c < 256) (m : Mem) :
    wpOk (Cpp.yabil.bigint.get_digit_value (BitVec.ofNat 32 c)) (fun r _ =>
      r.toInt = if 97 ≤ c ∧ c ≤ 102 then (c : Int) - 97 + 10 else if 48 ≤ c ∧ c ≤ 57 then (c : Int) - 48 else -1) m := by
  cxx_vcgen [Cpp.yabil.bigint.get_digit_value]
  revert c
  decide +kernel

/-- **`get_digit_char(digit)`** for a digit value `d ≤ 16` (a remainder modulo a base from 2 to 16): `'a' + (d - 10)` from
10 on, `'0' + d` below; the memory is unchanged. -/
theorem get_digit_char_correct (d : Nat) (hd : d ≤ 16) (m : Mem) :
    wpOk (Cpp.yabil.bigint.get_digit_char (BitVec.ofNat 32 d)) (fun r m' =>
      m' = m ∧ r.toNat = if 10 ≤ d ∧ d ≤ 16 then d + 97 - 10 else d + 48) m := by
  cxx_vcgen [Cpp.yabil.bigint.get_digit_char]
  revert d
  decide +kernel

end StrUtilsProofs
