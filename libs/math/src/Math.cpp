#include <yabil/bigint/BigIntBase.h>
#include <yabil/math/Math.h>

#include <bit>
#include <cmath>
#include <cstddef>
#include <numeric>
#include <stdexcept>
#include <tuple>

namespace yabil::math
{

namespace
{

yabil::bigint::BigInt pow_recursive(const yabil::bigint::BigInt &number, const yabil::bigint::BigInt &n)
{
    yabil::bigint::BigInt one_const(1);
    if (n.is_zero()) return one_const;
    if (n == one_const) return number;
    if (n.is_even()) return pow_recursive(number * number, n >> 1);
    return pow_recursive(number * number, n >> 1) * number;
}

}  // namespace

yabil::bigint::BigInt pow(const yabil::bigint::BigInt &number, const yabil::bigint::BigInt &n)
{
    if (n.is_negative())
    {
        throw std::invalid_argument("Cannot calculate power with negative exponent");
    }

    const auto new_sign = (number.get_sign() == yabil::bigint::Sign::Minus && !n.is_even()) ? yabil::bigint::Sign::Minus
                                                                                            : yabil::bigint::Sign::Plus;
    yabil::bigint::BigInt result = pow_recursive(number, n);
    result.set_sign(new_sign);
    return result;
}

yabil::bigint::BigInt pow(const yabil::bigint::BigInt &number, const yabil::bigint::BigInt &n,
                          const yabil::bigint::BigInt &mod)
{
    if (number.is_negative() || n.is_negative() || mod.is_negative())
    {
        throw std::invalid_argument("Cannot calculate power in modular arithmetic for negative number");
    }

    if (n.is_zero())
    {
        return yabil::bigint::BigInt(1) % mod;
    }

    yabil::bigint::BigInt result(1);
    yabil::bigint::BigInt base(number % mod);
    yabil::bigint::BigInt exponent(n);

    if (base.is_zero())
    {
        return yabil::bigint::BigInt();
    }

    while (!exponent.is_zero())
    {
        if (!exponent.is_even())
        {
            result = (result * base) % mod;
        }
        exponent >>= 1;
        base = (base * base) % mod;
    }
    return result;
}

yabil::bigint::BigInt factorial(uint64_t n)
{
    yabil::bigint::BigInt result(1U);
    for (uint64_t i = 0; i < n; ++i)
    {
        result *= yabil::bigint::BigInt(i + 1);
    }
    return result;
}

uint64_t log2_int(const yabil::bigint::BigInt &number)
{
    if (number.is_negative() || number.is_zero())
    {
        throw std::invalid_argument("Logarithm argument must be greater than 0");
    }

    constexpr auto item_size_bits = sizeof(number.raw_data().front()) * 8;
    const auto bit_size = (number.raw_data().size() - 1) * item_size_bits;
    const auto last_item = number.raw_data().back();
    const auto last_one_pos = item_size_bits - std::countl_zero(last_item);
    return bit_size + last_one_pos - 1;
}

double log2(const yabil::bigint::BigInt &number)
{
    const auto integer_part = log2_int(number);
    constexpr auto item_size_bits = sizeof(yabil::bigint::bigint_base_t) * 8;
    constexpr std::size_t result_iter_count = 64 / item_size_bits;

    const auto bit_shift_quotient_removal = std::countl_zero(number.raw_data().back()) + 1;
    uint64_t raw_fraction = 0;

    std::size_t i = 0;
    for (; i < result_iter_count && i < number.raw_data().size(); ++i)
    {
        const uint64_t fraction_part = (static_cast<uint64_t>(number.raw_data()[number.raw_data().size() - 1 - i])
                                        << static_cast<uint64_t>(bit_shift_quotient_removal - 1))
                                       << uint64_t{1};
        raw_fraction |= fraction_part << (64 - (i + 1) * item_size_bits);
    }

    if (i < number.raw_data().size())
    {
        raw_fraction |= static_cast<uint64_t>(number.raw_data()[number.raw_data().size() - 1 - i]) >>
                        (item_size_bits - bit_shift_quotient_removal);
    }

    raw_fraction = (raw_fraction >> 12) | 0x3ff0000000000000;
    const double remaining_part = std::bit_cast<double, uint64_t>(raw_fraction);
    return static_cast<double>(integer_part) + std::log2(remaining_part);
}

double log(const yabil::bigint::BigInt &number, const yabil::bigint::BigInt &base)
{
    return log2(number) / log2(base);
}

double log(const yabil::bigint::BigInt &number, double base)
{
    return log2(number) / std::log2(base);
}

yabil::bigint::BigInt gcd(yabil::bigint::BigInt number, yabil::bigint::BigInt other)
{
    number = number.abs();
    other = other.abs();

    if (number.is_zero()) return other;
    if (other.is_zero()) return number;

    uint64_t power_of_two_divisor_number = 0;
    uint64_t power_of_two_divisor_other = 0;

    for (const auto &digit : number.raw_data())
    {
        const uint64_t counted_zeroes = std::countr_zero(digit);
        power_of_two_divisor_number += counted_zeroes;
        if (counted_zeroes != sizeof(bigint::bigint_base_t) * 8) break;
    }

    for (const auto &digit : other.raw_data())
    {
        const uint64_t counted_zeroes = std::countr_zero(digit);
        power_of_two_divisor_other += counted_zeroes;
        if (counted_zeroes != sizeof(bigint::bigint_base_t) * 8) break;
    }

    uint64_t common_power_of_2 = std::min(power_of_two_divisor_number, power_of_two_divisor_other);
    number >>= common_power_of_2;
    other >>= common_power_of_2;

    if (number.is<int64_t>() && other.is<int64_t>())
    {
        return yabil::bigint::BigInt(std::gcd(number.to<int64_t>(), other.to<int64_t>())) << common_power_of_2;
    }

    while (!other.is_zero())
    {
        std::tie(number, other) = std::make_pair(other, number % other);
    }

    return number << common_power_of_2;
}

std::pair<yabil::bigint::BigInt, std::pair<yabil::bigint::BigInt, yabil::bigint::BigInt>> extended_gcd(
    const yabil::bigint::BigInt &a, const yabil::bigint::BigInt &b)
{
    using BezoutCoefficients = std::pair<yabil::bigint::BigInt, yabil::bigint::BigInt>;
    yabil::bigint::BigInt old_r{a}, r{b}, old_s{1}, s{0}, old_t{0}, t{1};

    while (!r.is_zero())
    {
        const auto quotient = old_r / r;
        std::tie(old_r, r) = BezoutCoefficients{r, old_r - (quotient * r)};
        std::tie(old_s, s) = BezoutCoefficients{s, old_s - (quotient * s)};
        std::tie(old_t, t) = BezoutCoefficients{t, old_t - (quotient * t)};
    }

    if (old_r.is_negative())
    {
        old_r = -old_r;
        old_s = -old_s;
        old_t = -old_t;
    }

    return {old_r, {old_s, old_t}};
}

yabil::bigint::BigInt mod_inverse(const yabil::bigint::BigInt &a, const yabil::bigint::BigInt &n)
{
    if (n.is_negative() || n.is_zero())
    {
        throw std::invalid_argument("Modulus must be positive");
    }

    const auto result = extended_gcd((a % n + n) % n, n);
    if (result.first > yabil::bigint::BigInt(1))
    {
        throw std::runtime_error("number: " + a.to_str() + " is not invertible");
    }
    const auto &x = result.second.first;
    return x.is_negative() ? x + n : x;
}

yabil::bigint::BigInt sqrt(const yabil::bigint::BigInt &n)
{
    yabil::bigint::BigInt tmp = n;
    yabil::bigint::BigInt result;

    if (n.is_zero())
    {
        return bigint::BigInt();
    }

    if (n.is_negative())
    {
        throw std::invalid_argument("Cannot calculate square root for negative integer");
    }

    do
    {
        result = tmp;
        tmp = (result + n / result) >> 1;
    } while (tmp < result);
    return result;
}

yabil::bigint::BigInt root(const yabil::bigint::BigInt &n, const yabil::bigint::BigInt &k)
{
    if (n.is_negative())
    {
        throw std::invalid_argument("Cannot calculate root of negative integer");
    }

    if (k.is_negative() || k.is_zero())
    {
        throw std::invalid_argument("Root degree must be positive");
    }

    if (n.is_zero())
    {
        return bigint::BigInt();
    }

    // n < 2^(log2_n + 1): for k > log2_n the root is 1. Otherwise n < 2^(k (log2_n / k + 1)), so the iteration,
    // which decreases from any start at or above the root, starts at 2^(log2_n / k + 1), and pow(result, k - 1)
    // stays below 2^(log2_n + k).
    const uint64_t log2_n = log2_int(n);
    if (k > bigint::BigInt(log2_n))
    {
        return bigint::BigInt(1);
    }

    bigint::BigInt tmp = bigint::BigInt(1) << (log2_n / k.to<uint64_t>() + 1);
    bigint::BigInt result;
    const bigint::BigInt one(1);

    do
    {
        result = tmp;
        tmp = ((k - one) * result + n / pow(result, k - one)) / k;
    } while (tmp < result);
    return result;
}

}  // namespace yabil::math
