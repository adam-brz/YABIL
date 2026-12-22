#include <gtest/gtest.h>
#include <yabil/bigint/BigInt.h>
#include <yabil/math/Math.h>

#include <cmath>
#include <stdexcept>

using namespace yabil::math;
using namespace yabil::bigint;

class MathModInverse_tests : public ::testing::Test
{
};

TEST_F(MathModInverse_tests, modInverseFor3And7Equals5)
{
    EXPECT_EQ(BigInt(5), mod_inverse(BigInt(3), BigInt(7)));
}

TEST_F(MathModInverse_tests, modInverseFor2And6DoesNotExist)
{
    ASSERT_THROW({ mod_inverse(BigInt(2), BigInt(6)); }, std::runtime_error);
}

TEST_F(MathModInverse_tests, modInverseForMinus1And3Equals2)
{
    EXPECT_EQ(BigInt(2), mod_inverse(BigInt(-1), BigInt(3)));
}

TEST_F(MathModInverse_tests, modInverseForNegativeModulusThrows)
{
    ASSERT_THROW({ mod_inverse(BigInt(3), BigInt(-5)); }, std::invalid_argument);
    ASSERT_THROW({ mod_inverse(BigInt(2), BigInt(-4)); }, std::invalid_argument);
}

TEST_F(MathModInverse_tests, modInverseForZeroModulusThrowsModulusMustBePositive)
{
    try
    {
        mod_inverse(BigInt(2), BigInt(0));
        FAIL() << "mod_inverse(2, 0) did not throw";
    }
    catch (const std::invalid_argument &e)
    {
        EXPECT_STREQ("Modulus must be positive", e.what());
    }
}
