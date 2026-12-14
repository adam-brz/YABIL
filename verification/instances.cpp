// The integer templates of BigInt (BigInt(T), to<T>, is<T>, in impl/BigIntImpl.h) for each
// fixed-width integer type and bool. The library itself instantiates only some of them; this
// file makes cxxproof model all of them, so that the proofs cover every instance.

#include <yabil/bigint/BigInt.h>

#include <cstdint>

namespace yabil::bigint
{

template BigInt::BigInt(std::int8_t);
template BigInt::BigInt(std::int16_t);
template BigInt::BigInt(std::int32_t);
template BigInt::BigInt(std::int64_t);
template BigInt::BigInt(std::uint8_t, Sign);
template BigInt::BigInt(std::uint16_t, Sign);
template BigInt::BigInt(std::uint32_t, Sign);
template BigInt::BigInt(std::uint64_t, Sign);
template BigInt::BigInt(bool, Sign);

template std::int8_t BigInt::to<std::int8_t>() const;
template std::int16_t BigInt::to<std::int16_t>() const;
template std::int32_t BigInt::to<std::int32_t>() const;
template std::int64_t BigInt::to<std::int64_t>() const;
template std::uint8_t BigInt::to<std::uint8_t>() const;
template std::uint16_t BigInt::to<std::uint16_t>() const;
template std::uint32_t BigInt::to<std::uint32_t>() const;
template std::uint64_t BigInt::to<std::uint64_t>() const;
template bool BigInt::to<bool>() const;

template bool BigInt::is<std::int8_t>() const;
template bool BigInt::is<std::int16_t>() const;
template bool BigInt::is<std::int32_t>() const;
template bool BigInt::is<std::int64_t>() const;
template bool BigInt::is<std::uint8_t>() const;
template bool BigInt::is<std::uint16_t>() const;
template bool BigInt::is<std::uint32_t>() const;
template bool BigInt::is<std::uint64_t>() const;
template bool BigInt::is<bool>() const;

}  // namespace yabil::bigint
