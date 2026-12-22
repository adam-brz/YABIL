#include <gtest/gtest.h>
#include <yabil/bigint/BigInt.h>
#include <yabil/math/Math.h>

#include <cmath>
#include <stdexcept>

using namespace yabil::math;
using namespace yabil::bigint;

class MathRoot_tests : public ::testing::Test
{
};

TEST_F(MathRoot_tests, anyRootOfZeroIsZero)
{
    for (int k = 2; k < 30; ++k)
    {
        EXPECT_EQ(BigInt(0), root(BigInt(0), BigInt(k)));
    }
}

TEST_F(MathRoot_tests, anyRootOfOneIsOne)
{
    for (int k = 2; k < 30; ++k)
    {
        EXPECT_EQ(BigInt(1), root(BigInt(1), BigInt(k)));
    }
}

TEST_F(MathRoot_tests, anyRootOfNegativeShouldThrow)
{
    for (int k = 2; k < 30; ++k)
    {
        ASSERT_THROW({ root(BigInt(-1), BigInt(k)); }, std::invalid_argument);
    }
}

TEST_F(MathRoot_tests, zeroDegreeRootShouldThrow)
{
    for (int n = 1; n < 30; ++n)
    {
        ASSERT_THROW({ root(BigInt(n), BigInt(0)); }, std::invalid_argument);
    }
}

TEST_F(MathRoot_tests, negativeDegreeRootShouldThrow)
{
    for (int k = -30; k < 0; ++k)
    {
        ASSERT_THROW({ root(BigInt(5), BigInt(k)); }, std::invalid_argument);
    }
}

TEST_F(MathRoot_tests, nonPositiveDegreeRootOfZeroShouldThrow)
{
    ASSERT_THROW({ root(BigInt(0), BigInt(0)); }, std::invalid_argument);
    ASSERT_THROW({ root(BigInt(0), BigInt(-1)); }, std::invalid_argument);
}

TEST_F(MathRoot_tests, rootOf1Degree)
{
    for (int n = 2; n < 30; ++n)
    {
        EXPECT_EQ(BigInt(n), root(BigInt(n), BigInt(1)));
    }
}

TEST_F(MathRoot_tests, rootAcceptanceTests)
{
    EXPECT_EQ(BigInt(3), root(BigInt(27), BigInt(3)));
    EXPECT_EQ(BigInt(3), root(BigInt(10000), BigInt(8)));
    EXPECT_EQ(BigInt(3), root(BigInt(2000000), BigInt(11)));
    EXPECT_EQ(BigInt(41), root(BigInt(123456789), BigInt(5)));
    EXPECT_EQ(BigInt(1), root(BigInt(5), BigInt(5)));
    EXPECT_EQ(BigInt(7), root(BigInt(99999999), BigInt(9)));
}

TEST_F(MathRoot_tests, rootOfDegreeAboveBitLengthIsOne)
{
    const BigInt n = BigInt(1) << 64;
    EXPECT_EQ(BigInt(1), root(n, BigInt(1) << 20));
    EXPECT_EQ(BigInt(1), root(n, BigInt(1) << 40));
    EXPECT_EQ(BigInt(1), root(n, BigInt(1) << 100));
    EXPECT_EQ(BigInt(1), root(n, BigInt(65)));
    EXPECT_EQ(BigInt(1), root(n - BigInt(1), BigInt(64)));
    EXPECT_EQ(BigInt(2), root(n, BigInt(64)));
}

TEST_F(MathRoot_tests, rootOfPowerAndItsNeighboursIsFloorOfRoot)
{
    const BigInt one(1);
    for (const int k : {2, 3, 5, 7, 13, 64, 100})
    {
        for (const auto &base : {BigInt(2), BigInt(3), BigInt(10), BigInt(12345), (BigInt(1) << 40) + BigInt(3),
                                 BigInt("1000000000000000000000000000007")})
        {
            const auto power = pow(base, BigInt(k));
            EXPECT_EQ(base, root(power, BigInt(k)));
            EXPECT_EQ(base - one, root(power - one, BigInt(k)));
            EXPECT_EQ(base, root(power + one, BigInt(k)));
        }
    }
}
