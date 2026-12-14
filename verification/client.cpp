// Code that uses the library the way a client does, for the proofs and the differential test.

#include <yabil/bigint/BigInt.h>

#include <string>

namespace yabil::verification
{

using bigint::BigInt;

// What the differential test compares of a BigInt (difftest.objects in cxxproof.yaml): its
// value as text, the sign included.
std::string shown(const BigInt &number)
{
    return number.to_str(16);
}

// The text of a number in a base, read back in the same base.
BigInt round_trip(const BigInt &number, const unsigned base)
{
    return BigInt(number.to_str(base), base);
}

}  // namespace yabil::verification
