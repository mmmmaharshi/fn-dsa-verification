#include <stdio.h>
#include <stdint.h>
#include <immintrin.h>
#include "kgen_inner.h"
int main(void) {
    __m256i x = _mm256_setr_epi64x(
        (int64_t)0x7fffffffffffffffLL, -1, -2, 1);
    __m256i y = fxr_half_x4(x);
    uint64_t out[4];
    _mm256_storeu_si256((__m256i *)out, y);
    uint64_t expect[4] = {
        0x4000000000000000ULL, 0ULL,
        0xffffffffffffffffULL, 1ULL
    };
    for (int i = 0; i < 4; i ++) {
        if (out[i] != expect[i]) {
            printf("FAIL lane %d got %llx expected %llx\n",
                i, (unsigned long long)out[i],
                (unsigned long long)expect[i]);
            return 1;
        }
    }
    printf("fxr_half_x4 boundary/sign test: OK\n");
    return 0;
}
