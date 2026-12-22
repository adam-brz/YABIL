#pragma once

#include <yabil/bigint/BigInt.h>
#include <yabil/math/math_export.h>

#include <cstdint>
#include <utility>

namespace yabil::math
{

/// @brief Perform exponentiation.
/// @details Raise number to the power of n.
/// @param number Number
/// @param n Exponent
/// @return \p BigInt result of the exponentiation
YABIL_MATH_EXPORT yabil::bigint::BigInt pow(const yabil::bigint::BigInt &number, const yabil::bigint::BigInt &n);

/// @brief Perform efficient exponentiation in modular arithmetics.
/// @details Perform: number**n % mod.
/// @param number Number
/// @param n Exponent
/// @param mod Modulus
/// @return \p BigInt result of the exponentiation
YABIL_MATH_EXPORT yabil::bigint::BigInt pow(const yabil::bigint::BigInt &number, const yabil::bigint::BigInt &n,
                                            const yabil::bigint::BigInt &mod);

/// @brief Calculate factorial of the number n.
/// @param n Number to calculate factorial for
/// @return \p BigInt Factorial of n
YABIL_MATH_EXPORT yabil::bigint::BigInt factorial(uint64_t n);

/// @brief Calculate integer part of binary logarithm of specified number.
/// @details Algorithms computes logarithm in constant time: O(1).
/// @param number \p BigInt Number to calculate logarithm for
/// @return Integer part of binary logarithm result
YABIL_MATH_EXPORT uint64_t log2_int(const yabil::bigint::BigInt &number);

/// @brief Calculate binary logarithm of specified number.
/// @details Algorithms computes logarithm in constant time: O(1).
/// @param number \p BigInt Number to calculate logarithm for
/// @return Binary logarithm result
YABIL_MATH_EXPORT double log2(const yabil::bigint::BigInt &number);

/// @brief Calculate logarithm for specified number and logarithm base.
/// @details Algorithms computes logarithm in constant time: O(1).
/// @param number Number to calculate logarithm for
/// @param base Base of the logarithm
/// @return Logarithm result
YABIL_MATH_EXPORT double log(const yabil::bigint::BigInt &number, const yabil::bigint::BigInt &base);

/// @copydoc yabil::math::log(const yabil::bigint::BigInt &, const yabil::bigint::BigInt &)
YABIL_MATH_EXPORT double log(const yabil::bigint::BigInt &number, double base = 10);

/// @brief Calculate greatest common divisor of two big integers
/// @param number First \p BigInt number
/// @param other Second \p BigInt number
/// @return Greatest common divisor
YABIL_MATH_EXPORT yabil::bigint::BigInt gcd(yabil::bigint::BigInt number, yabil::bigint::BigInt other);

/// @brief Calculate extended gcd for two big integers
/// @param a First \p BigInt number
/// @param b Second \p BigInt number
/// @return Greatest common divisor (non-negative) and Bezout coefficients x, y with a * x + b * y equal to it
YABIL_MATH_EXPORT auto extended_gcd(const yabil::bigint::BigInt &a, const yabil::bigint::BigInt &b)
    -> std::pair<yabil::bigint::BigInt, std::pair<yabil::bigint::BigInt, yabil::bigint::BigInt>>;

/// @brief Calculate multiplicative inverse of a for modulo n
/// @param a First \p BigInt number
/// @param n \p BigInt Modulus
/// @return \p BigInt Result of the inversion, in [0, n)
/// @throws std::invalid_argument if \p n is not positive
/// @throws std::runtime_error if \p a is not invertible modulo \p n
YABIL_MATH_EXPORT yabil::bigint::BigInt mod_inverse(const yabil::bigint::BigInt &a, const yabil::bigint::BigInt &n);

/// @brief Calculate square root of given \p BigInt
/// @param n Number to calculate square root of
/// @return Floor of square root from input number
YABIL_MATH_EXPORT yabil::bigint::BigInt sqrt(const yabil::bigint::BigInt &n);

/// @brief Calculate k-th root of given \p BigInt
/// @param n Number to calculate root of
/// @param k Degree of root to calculate
/// @return Floor of k-th root from input number
/// @throws std::invalid_argument if \p n is negative or \p k is not positive
YABIL_MATH_EXPORT yabil::bigint::BigInt root(const yabil::bigint::BigInt &n, const yabil::bigint::BigInt &k);

}  // namespace yabil::math
