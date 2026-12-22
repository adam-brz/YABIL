// The integer templates of BigInt (BigInt(T), to<T>, is<T>, in impl/BigIntImpl.h) for each
// standard integer type and bool. The library itself instantiates only some of them; this file
// makes cxxproof model all of them, so that the proofs cover every instance.
//
// The instances are for the standard integer types, not the <cstdint> aliases: each type is listed
// once, so no instance is explicitly instantiated twice, and the 64-bit aliases are one of two types
// that depend on the standard library (std::int64_t is long long with libc++, long with libstdc++).
// Both are instantiated on every LP64 platform; the static_asserts check that every alias is among them.

#include <yabil/bigint/BigInt.h>

#include <cstdint>
#include <type_traits>

namespace yabil::bigint
{

static_assert(std::is_same_v<std::int8_t, signed char>);
static_assert(std::is_same_v<std::int16_t, short>);
static_assert(std::is_same_v<std::int32_t, int>);
static_assert(std::is_same_v<std::int64_t, long> || std::is_same_v<std::int64_t, long long>);
static_assert(std::is_same_v<std::uint8_t, unsigned char>);
static_assert(std::is_same_v<std::uint16_t, unsigned short>);
static_assert(std::is_same_v<std::uint32_t, unsigned int>);
static_assert(std::is_same_v<std::uint64_t, unsigned long> || std::is_same_v<std::uint64_t, unsigned long long>);
// The proofs state the instances for long and unsigned long at 64 bits (LP64).
static_assert(sizeof(long) == 8 && sizeof(long long) == 8);

template BigInt::BigInt(signed char);
template BigInt::BigInt(short);
template BigInt::BigInt(int);
template BigInt::BigInt(long);
template BigInt::BigInt(long long);
template BigInt::BigInt(unsigned char, Sign);
template BigInt::BigInt(unsigned short, Sign);
template BigInt::BigInt(unsigned int, Sign);
template BigInt::BigInt(unsigned long, Sign);
template BigInt::BigInt(unsigned long long, Sign);
template BigInt::BigInt(bool, Sign);

template signed char BigInt::to<signed char>() const;
template short BigInt::to<short>() const;
template int BigInt::to<int>() const;
template long BigInt::to<long>() const;
template long long BigInt::to<long long>() const;
template unsigned char BigInt::to<unsigned char>() const;
template unsigned short BigInt::to<unsigned short>() const;
template unsigned int BigInt::to<unsigned int>() const;
template unsigned long BigInt::to<unsigned long>() const;
template unsigned long long BigInt::to<unsigned long long>() const;
template bool BigInt::to<bool>() const;

template bool BigInt::is<signed char>() const;
template bool BigInt::is<short>() const;
template bool BigInt::is<int>() const;
template bool BigInt::is<long>() const;
template bool BigInt::is<long long>() const;
template bool BigInt::is<unsigned char>() const;
template bool BigInt::is<unsigned short>() const;
template bool BigInt::is<unsigned int>() const;
template bool BigInt::is<unsigned long>() const;
template bool BigInt::is<unsigned long long>() const;
template bool BigInt::is<bool>() const;

}  // namespace yabil::bigint
