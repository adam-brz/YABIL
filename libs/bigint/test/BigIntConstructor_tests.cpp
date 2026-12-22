#include <gtest/gtest.h>
#include <yabil/bigint/BigInt.h>
#include <yabil/bigint/BigIntBase.h>

#include <cstdint>
#include <limits>
#include <span>
#include <stdexcept>
#include <utility>
#include <vector>

using namespace yabil::bigint;

class BigIntConstructorTest : public ::testing::Test
{
};

TEST_F(BigIntConstructorTest, canConstructBigIntFromRawData)
{
    [[maybe_unused]] const BigInt big_int1(std::vector<bigint_base_t>({0xff, 0xff}));
    [[maybe_unused]] const BigInt big_int2(std::vector<bigint_base_t>({0x02, 0x01}), Sign::Minus);
}

TEST_F(BigIntConstructorTest, canConstructBigIntFromSpan)
{
    const std::vector<bigint_base_t> data({0xff, 0xff});
    std::span<const bigint_base_t> data_view(data);
    [[maybe_unused]] const BigInt big_int1(data_view);
}

TEST_F(BigIntConstructorTest, canConstructBigIntFromUnsignedNumber)
{
    [[maybe_unused]] const BigInt big_int1(0xffff0abcULL);
}

TEST_F(BigIntConstructorTest, canConstructBigIntFromSignedNumber)
{
    [[maybe_unused]] const BigInt big_int1(-192931829LL);
}

TEST_F(BigIntConstructorTest, emptyStringCreatesNUmberZero)
{
    const BigInt big_int1("");
    EXPECT_EQ(0, big_int1.to<int64_t>());
}

TEST_F(BigIntConstructorTest, stringToBigInt)
{
    const BigInt big_int1("14241");
    EXPECT_EQ(14241, big_int1.to<int64_t>());
}

TEST_F(BigIntConstructorTest, stringToBigIntWithSign)
{
    const BigInt big_int1("-14241");
    EXPECT_EQ(-14241, big_int1.to<int64_t>());
}

TEST_F(BigIntConstructorTest, invalidStringShouldThrowException)
{
    ASSERT_THROW(BigInt("-129+1"), std::invalid_argument);
}

TEST_F(BigIntConstructorTest, invalidStringShouldThrowException_2)
{
    ASSERT_THROW(BigInt("Z1291"), std::invalid_argument);
}

TEST_F(BigIntConstructorTest, longStringToBigIntWithSign)
{
    if constexpr (sizeof(bigint_base_t) == 4)
    {
        const BigInt big_int1("-1424112908491024712973012389");
        const std::vector<bigint_base_t> expected = {static_cast<bigint_base_t>(0b10100101011000011100110110100101),
                                                     static_cast<bigint_base_t>(0b01110110011010000110110111110110),
                                                     static_cast<bigint_base_t>(0b100100110011111111110100011)};
        EXPECT_EQ(Sign::Minus, big_int1.get_sign());
        EXPECT_EQ(expected, big_int1.raw_data());
    }

    if constexpr (sizeof(bigint_base_t) == 8)
    {
        const BigInt big_int1("-1424112908491024712973012389");
        const std::vector<bigint_base_t> expected = {static_cast<bigint_base_t>(8532190400157437349ULL),
                                                     static_cast<bigint_base_t>(77201315ULL)};
        EXPECT_EQ(Sign::Minus, big_int1.get_sign());
        EXPECT_EQ(expected, big_int1.raw_data());
    }
}

TEST_F(BigIntConstructorTest, longStringInBase2ToBigIntWithSign)
{
    if constexpr (sizeof(bigint_base_t) == 4)
    {
        const BigInt big_int1("-101010110111100101110101010101010101010", 2);
        const std::vector<bigint_base_t> expected = {static_cast<bigint_base_t>(0b10111100101110101010101010101010),
                                                     static_cast<bigint_base_t>(0b1010101)};
        EXPECT_EQ(Sign::Minus, big_int1.get_sign());
        EXPECT_EQ(expected, big_int1.raw_data());
    }

    if constexpr (sizeof(bigint_base_t) == 8)
    {
        const BigInt big_int1("-101010110111100101110101010101010101010");
        const std::vector<bigint_base_t> expected = {static_cast<bigint_base_t>(10617269109349872402ULL),
                                                     static_cast<bigint_base_t>(5475769041272737363ULL)};
        EXPECT_EQ(Sign::Minus, big_int1.get_sign());
        EXPECT_EQ(expected, big_int1.raw_data());
    }
}

TEST_F(BigIntConstructorTest, longStringInBase16ToBigIntWithSign)
{
    if constexpr (sizeof(bigint_base_t) == 4)
    {
        const BigInt big_int1("+abcd18782172918aafffbab", 16);
        const std::vector<bigint_base_t> expected = {static_cast<bigint_base_t>(0xaafffbabULL),
                                                     static_cast<bigint_base_t>(0x82172918ULL),
                                                     static_cast<bigint_base_t>(0xabcd187ULL)};
        EXPECT_EQ(Sign::Plus, big_int1.get_sign());
        EXPECT_EQ(expected, big_int1.raw_data());
    }

    if constexpr (sizeof(bigint_base_t) == 8)
    {
        const BigInt big_int1("+abcd18782172918aafffbab", 16);
        const std::vector<bigint_base_t> expected = {static_cast<bigint_base_t>(9374006335319833515ULL),
                                                     static_cast<bigint_base_t>(180146567ULL)};
        EXPECT_EQ(Sign::Plus, big_int1.get_sign());
        EXPECT_EQ(expected, big_int1.raw_data());
    }
}

TEST_F(BigIntConstructorTest, longStringInBase8ToBigIntWithSign)
{
    {
        const BigInt number("+4671212321431210512412136123213712312312312313543712357012316", 8);
        EXPECT_EQ(Sign::Plus, number.get_sign());
        EXPECT_EQ(number.to_str(), "7450772815782842376790467456618731586860747368351667406");
    }
    {
        const BigInt number("-4671212321431210512412136123213712312312312313543712357012316", 8);
        EXPECT_EQ(Sign::Minus, number.get_sign());
        EXPECT_EQ(number.to_str(), "-7450772815782842376790467456618731586860747368351667406");
    }
}

TEST_F(BigIntConstructorTest, zeroKeepsPlusSignAfterSetSign)
{
    BigInt zero;
    zero.set_sign(Sign::Minus);
    EXPECT_EQ(Sign::Plus, zero.get_sign());
}

TEST_F(BigIntConstructorTest, minusZeroStringIsNotNegative)
{
    EXPECT_EQ(Sign::Plus, BigInt("-0").get_sign());
}

TEST_F(BigIntConstructorTest, digitEqualToBaseThrows)
{
    EXPECT_THROW(BigInt("3", 3), std::invalid_argument);
}

TEST_F(BigIntConstructorTest, punctuationBetweenDigitsAndLettersThrows)
{
    EXPECT_THROW(BigInt(":", 12), std::invalid_argument);
}

TEST_F(BigIntConstructorTest, spaceBeforeDigitsThrows)
{
    EXPECT_THROW(BigInt(" 5"), std::invalid_argument);
}

TEST_F(BigIntConstructorTest, secondSignThrows)
{
    EXPECT_THROW(BigInt("++5"), std::invalid_argument);
}

TEST_F(BigIntConstructorTest, hexPrefixThrows)
{
    EXPECT_THROW(BigInt("0x1f", 16), std::invalid_argument);
}

TEST_F(BigIntConstructorTest, signedZeroInBase3IsZero)
{
    EXPECT_EQ(BigInt(), BigInt("+0", 3));
}

TEST_F(BigIntConstructorTest, zeroSpanWithMinusSignIsNotNegative)
{
    const std::vector<bigint_base_t> zero_digits{0, 0};
    EXPECT_FALSE(BigInt(std::span<const bigint_base_t>{zero_digits}, Sign::Minus).is_negative());
}

TEST_F(BigIntConstructorTest, base17Throws)
{
    EXPECT_THROW(BigInt("10", 17), std::invalid_argument);
}

TEST_F(BigIntConstructorTest, moveConstructionTakesValueOfNegativeNumber)
{
    BigInt source(-5);
    const BigInt target(std::move(source));
    EXPECT_EQ(BigInt(-5), target);
}

TEST_F(BigIntConstructorTest, moveConstructionLeavesNegativeSourceZero)
{
    BigInt source(-5);
    [[maybe_unused]] const BigInt target(std::move(source));
    EXPECT_TRUE(source.is_zero());
    EXPECT_FALSE(source.is_negative());
    EXPECT_EQ(Sign::Plus, source.get_sign());
    EXPECT_EQ(BigInt(), source);
}

TEST_F(BigIntConstructorTest, incrementOfNegativeSourceAfterMoveConstructionIsOne)
{
    BigInt source(-5);
    [[maybe_unused]] const BigInt target(std::move(source));
    EXPECT_EQ(BigInt(1), ++source);
}

TEST_F(BigIntConstructorTest, moveAssignmentTakesValueOfNegativeNumber)
{
    BigInt source(-5);
    BigInt target(7);
    target = std::move(source);
    EXPECT_EQ(BigInt(-5), target);
}

TEST_F(BigIntConstructorTest, moveAssignmentLeavesNegativeSourceZero)
{
    BigInt source(-5);
    BigInt target(7);
    target = std::move(source);
    EXPECT_TRUE(source.is_zero());
    EXPECT_FALSE(source.is_negative());
    EXPECT_EQ(Sign::Plus, source.get_sign());
    EXPECT_EQ(BigInt(), source);
}

TEST_F(BigIntConstructorTest, incrementOfNegativeSourceAfterMoveAssignmentIsOne)
{
    BigInt source(-5);
    BigInt target(7);
    target = std::move(source);
    EXPECT_EQ(BigInt(1), ++source);
}

TEST_F(BigIntConstructorTest, moveAssignmentToItselfKeepsValue)
{
    BigInt number(-5);
    BigInt &same_number = number;
    number = std::move(same_number);
    EXPECT_EQ(BigInt(-5), number);
}

#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wself-assign-overloaded"

TEST_F(BigIntConstructorTest, copyAssignmentToItselfKeepsValue)
{
    BigInt number("-92189714721838901283901285812749812672186437824612894729837");
    number = number;
    EXPECT_EQ(BigInt("-92189714721838901283901285812749812672186437824612894729837"), number);
}

#pragma GCC diagnostic pop
