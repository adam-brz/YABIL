#pragma once

#include <yabil/bigint/BigIntBase.h>
#include <yabil/bigint/bigint_export.h>

#include <span>
#include <utility>
#include <vector>

namespace yabil::bigint::arithmetic
{

// The division of magnitudes, as little-endian limb arrays, that BigInt::divide uses. The preconditions of these
// functions are checked only by assert (in debug builds); a release build gives wrong results without them.
// Each function returns {quotient, remainder} with a == quotient * b + remainder and remainder < b. The quotient has
// no leading zero limbs; the remainder may have some (it has at most b.size() limbs).

/// @brief Divide \p a by \p b, recursively (div_unsigned_unbalanced) when both are longer than
/// BigIntGlobalConfig::recursive_div_threshold limbs, otherwise by div_unsigned_basecase.
/// @param a dividend
/// @param b divisor: not empty, and its most significant limb has its top bit set (normalized for division)
/// @return pair of quotient and remainder
YABIL_BIGINT_EXPORT std::pair<std::vector<bigint_base_t>, std::vector<bigint_base_t>> div_unsigned(
    const std::span<const bigint_base_t> &a, const std::span<const bigint_base_t> &b);

/// @brief Divide \p a by \p b by schoolbook long division.
/// @param a dividend
/// @param b divisor: not empty, and its most significant limb has its top bit set
/// @return pair of quotient and remainder
YABIL_BIGINT_EXPORT std::pair<std::vector<bigint_base_t>, std::vector<bigint_base_t>> div_unsigned_basecase(
    const std::span<const bigint_base_t> &a, const std::span<const bigint_base_t> &b);

/// @brief Divide \p a by \p b by div_unsigned_recursive on blocks of b.size() limbs of \p a.
/// @param a dividend
/// @param b divisor: not empty, and its most significant limb has its top bit set
/// @return pair of quotient and remainder
YABIL_BIGINT_EXPORT std::pair<std::vector<bigint_base_t>, std::vector<bigint_base_t>> div_unsigned_unbalanced(
    const std::span<const bigint_base_t> &a, const std::span<const bigint_base_t> &b);

/// @brief Divide \p a by \p b by recursive division.
/// @param a dividend: at most 2 * b.size() limbs
/// @param b divisor: not empty, and its most significant limb has its top bit set
/// @return pair of quotient and remainder
YABIL_BIGINT_EXPORT std::pair<std::vector<bigint_base_t>, std::vector<bigint_base_t>> div_unsigned_recursive(
    const std::span<const bigint_base_t> &a, const std::span<const bigint_base_t> &b);

}  // namespace yabil::bigint::arithmetic
