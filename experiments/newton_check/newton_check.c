#include <stdlib.h>
/* Bit-level interface harness: read raw Q64 96-bit inputs (24 hex digits,
 * low limb first in our protocol? use big-endian hex value) and print
 * fpr_inv and fpr_sqrt raw outputs as 24-hex-digit values. */
#include <stdio.h>
#include <stdint.h>
#include <string.h>
#include "sign_inner.h"

void fndsa_fxp96_recip_x(uint32_t *m, uint32_t *k, const uint32_t *x);
void fndsa_fxp96_mul_recip(uint32_t *z, const uint32_t *a,
    const uint32_t *m, uint32_t k);

static int parse_hex96(const char *s, uint32_t w[3])
{
    uint32_t hi = 0, mid = 0, lo = 0;
    if (strlen(s) != 24) return 0;
    char part[9];
    memcpy(part, s, 8); part[8] = 0;
    hi = (uint32_t)strtoul(part, NULL, 16);
    memcpy(part, s + 8, 8); part[8] = 0;
    mid = (uint32_t)strtoul(part, NULL, 16);
    memcpy(part, s + 16, 8); part[8] = 0;
    lo = (uint32_t)strtoul(part, NULL, 16);
    w[0] = lo; w[1] = mid; w[2] = hi;
    return 1;
}

static void print_fpr(fpr x)
{
    printf("%08x%08x%08x", x.w[2], x.w[1], x.w[0]);
}

int main(void)
{
    char sa[64], sx[64];
    while (scanf("%63s", sa) == 1) {
        if (strcmp(sa, "END") == 0) break;
        if (scanf("%63s", sx) != 1) {
            fprintf(stderr, "missing second operand\n");
            return 2;
        }
        uint32_t wa[3], wx[3];
        if (!parse_hex96(sa, wa) || !parse_hex96(sx, wx)) {
            fprintf(stderr, "bad input: %s %s\n", sa, sx);
            return 2;
        }
        fpr x = {{ wx[0], wx[1], wx[2] }};
        fpr a = {{ wa[0], wa[1], wa[2] }};
        fpr inv = fpr_inv(x);
        fpr sq = fpr_sqrt(x);
        uint32_t m[7], k = 0;
        fpr z;
        fndsa_fxp96_recip_x(m, &k, x.w);
        memset(&z, 0, sizeof z);
        fndsa_fxp96_mul_recip(z.w, a.w, m, k);
        print_fpr(inv);
        printf(" ");
        print_fpr(sq);
        printf(" ");
        print_fpr(z);
        printf("\n");
        fflush(stdout);
    }
    return 0;
}
