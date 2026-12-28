#include <stdint.h>
#include <stdio.h>
#include <inttypes.h>

#define C1 0x69696969u
#define C2 0xF0F0F0F0u

int main(void) {
    uint64_t max8v = 0, maxz = 0, max_res = 0;
    uint64_t wrap_count = 0, seed_res_max = 0;
    uint32_t arg_max8v = 0, arg_res = 0, arg_seed = 0;
    for (uint64_t du = 0x80000000ull; du < 0x100000000ull; du++) {
        uint32_t d = (uint32_t)du;
        uint32_t z = C1 - (uint32_t)(((uint64_t)C2 * d) >> 32);
        /* seed residual |d*z - 2^63| */
        uint64_t dz = (uint64_t)d * z;
        uint64_t sr = dz > (1ull << 63) ? dz - (1ull << 63) : (1ull << 63) - dz;
        if (sr > seed_res_max) { seed_res_max = sr; arg_seed = d; }
        uint32_t t = (uint32_t)(((uint64_t)d * z) >> 32);
        uint32_t w = (uint32_t)(((uint64_t)z * (uint32_t)(0u - t)) >> 32);
        uint32_t t2 = (uint32_t)(((uint64_t)d * w) >> 32);
        uint32_t v = (uint32_t)(((uint64_t)w * (uint32_t)(0x80000000u - t2)) >> 32);
        uint64_t v8 = (uint64_t)v * 8u;
        if (v8 > max8v) { max8v = v8; arg_max8v = d; }
        if (v8 >= (1ull << 32)) { wrap_count++; }
        uint32_t zn = (uint32_t)v8;
        uint64_t dzn = (uint64_t)d * zn;
        uint64_t res = dzn > (1ull << 63) ? dzn - (1ull << 63) : (1ull << 63) - dzn;
        if (res > max_res) { max_res = res; arg_res = d; }
        if (zn > maxz) maxz = zn;
    }
    printf("domain=2^31 inputs wrap_count=%" PRIu64 "\n", wrap_count);
    printf("max 8v=%" PRIu64 " %s 2^32 (arg d=0x%08x)\n",
           max8v, max8v < (1ull << 32) ? "<" : ">=", arg_max8v);
    printf("max seed residual=%" PRIu64 " (2^59=%" PRIu64 ", arg d=0x%08x)\n",
           seed_res_max, 1ull << 59, arg_seed);
    printf("max stage residual=%" PRIu64 " (2^50=%" PRIu64 ", arg d=0x%08x)\n",
           max_res, 1ull << 50, arg_res);
    return wrap_count != 0 || max_res >= (1ull << 50);
}
