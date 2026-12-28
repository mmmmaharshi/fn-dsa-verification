/*
 * Gamma-validation gap experiment for fixed-point FN-DSA (FIPS 206).
 *
 * Build the Falcon-FxP-M4 tree with -DFNDSA_KGEN_GAMMA=0 so that keygen
 * samples keys without the four gamma checks. This harness then runs the
 * four checks after the fact, using copies of the check routines from
 * kgen_ntru.c, and reports how many unfiltered keys would be rejected.
 *
 * It also builds G from the encoded private key and verifies the NTRU
 * equation f*G - g*F = q, matching the keypair integrity check used by the
 * generator tests and the kind of algebraic validation described in
 * ePrint 2026/954.
 */

#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>

#include "inner.h"
#include "kgen_inner.h"

/* ---- copies of the gamma checks from kgen_ntru.c (GAMMA=1 build) ---- */

typedef struct {
	fxr fg_sqr, FG_sqr, root_sqr, hyb_lo, hyb_hi;
} gamma_set_exp;

static const gamma_set_exp GAMMA_512_EXP = {
	FXR((uint64_t)65025 << 32),
	FXR((uint64_t)12250000 << 32),
	FXR((uint64_t)576 << 32),
	FXR((uint64_t)12289 << 28),
	FXR((uint64_t)(16 * 12289) << 32),
};

static const gamma_set_exp GAMMA_1024_EXP = {
	FXR((uint64_t)65536 << 32),
	FXR((uint64_t)54243225 << 32),
	FXR((uint64_t)1024 << 32),
	FXR(((uint64_t)12289 * 12289) << 13),
	FXR((uint64_t)1 << 51),
};

static inline const gamma_set_exp *
gammas_exp(unsigned logn)
{
	return logn >= 10 ? &GAMMA_1024_EXP : &GAMMA_512_EXP;
}

static int
check_x_norm_exp(unsigned logn, const fxr *x, fxr gamma_sqr)
{
	size_t hn = (size_t)1 << (logn - 1);
	for (size_t i = 0; i < hn; i ++) {
		fxr r = fxr_add(fxr_sqr(x[i]), fxr_sqr(x[i + hn]));
		if (!fxr_lt(r, gamma_sqr)) {
			return 0;
		}
	}
	return 1;
}

static int
check_fg_norm_exp(unsigned logn, const int8_t *f, const int8_t *g, fxr *tmp)
{
	fxr fg_sqr = gammas_exp(logn)->fg_sqr;
	vect_set(logn, tmp, f);
	vect_FFT(logn, tmp);
	if (!check_x_norm_exp(logn, tmp, fg_sqr)) {
		return 0;
	}
	vect_set(logn, tmp, g);
	vect_FFT(logn, tmp);
	return check_x_norm_exp(logn, tmp, fg_sqr);
}

static int
check_alpha_hybrid_exp(unsigned logn, const int8_t *f, const int8_t *g, fxr *tmp)
{
	size_t n = (size_t)1 << logn;
	size_t hn = n >> 1;
	fxr *rt1 = tmp;
	fxr *rt2 = rt1 + n;
	fxr *rt3 = rt2 + n;
	vect_set(logn, rt1, f);
	vect_set(logn, rt2, g);
	vect_FFT(logn, rt1);
	vect_FFT(logn, rt2);
	vect_norm_fft(logn, rt3, rt1, rt2);
	const gamma_set_exp *gs = gammas_exp(logn);
	for (size_t i = 0; i < hn; i ++) {
		if (!fxr_lt(gs->hyb_lo, rt3[i])
			|| !fxr_lt(rt3[i], gs->hyb_hi))
		{
			return 0;
		}
	}
	return 1;
}

static void
check_FG_norm_parts(unsigned logn, const int8_t *f, const int8_t *g,
	const int8_t *F, const int8_t *G, uint32_t *tmp,
	int *ok_FG, int *ok_root)
{
	size_t n = (size_t)1 << logn;
	const gamma_set_exp *gs = gammas_exp(logn);
	fxr *rt1 = (fxr *)tmp;
	fxr *rt2 = rt1 + n;
	fxr *rt3 = rt2 + n;
	*ok_FG = 0;
	*ok_root = 0;
	vect_set(logn, rt1, f);
	vect_set(logn, rt2, g);
	vect_FFT(logn, rt1);
	vect_FFT(logn, rt2);
	vect_norm_fft(logn, rt3, rt1, rt2);
	vect_adj_fft(logn, rt1);
	vect_adj_fft(logn, rt2);
	vect_div_selfadj_fft(logn, rt1, rt3);
	vect_div_selfadj_fft(logn, rt2, rt3);
	vect_set(logn, rt3, F);
	vect_FFT(logn, rt3);
	if (!check_x_norm_exp(logn, rt3, gs->FG_sqr)) {
		return;
	}
	vect_mul_fft(logn, rt1, rt3);
	vect_set(logn, rt3, G);
	vect_FFT(logn, rt3);
	if (!check_x_norm_exp(logn, rt3, gs->FG_sqr)) {
		return;
	}
	*ok_FG = 1;
	vect_mul_fft(logn, rt2, rt3);
	vect_add(logn, rt1, rt2);
	*ok_root = check_x_norm_exp(logn, rt1, gs->root_sqr);
}


static double
fxr_to_double(fxr x)
{
	return (double)(int64_t)x.v / 4294967296.0;
}

static double
max_fft_norm(unsigned logn, const int8_t *a, fxr *tmp)
{
	size_t n = (size_t)1 << logn;
	size_t hn = n >> 1;
	vect_set(logn, tmp, a);
	vect_FFT(logn, tmp);
	fxr mx = fxr_zero;
	for (size_t i = 0; i < hn; i ++) {
		fxr r = fxr_add(fxr_sqr(tmp[i]), fxr_sqr(tmp[i + hn]));
		if (fxr_lt(mx, r)) {
			mx = r;
		}
	}
	double v = fxr_to_double(mx);
	return v > 0 ? sqrt(v) : 0.0;
}

static double
max_alpha_ratio(unsigned logn, const int8_t *f, const int8_t *g, fxr *tmp)
{
	size_t n = (size_t)1 << logn;
	size_t hn = n >> 1;
	fxr *rt1 = tmp;
	fxr *rt2 = rt1 + n;
	fxr *rt3 = rt2 + n;
	vect_set(logn, rt1, f);
	vect_set(logn, rt2, g);
	vect_FFT(logn, rt1);
	vect_FFT(logn, rt2);
	vect_norm_fft(logn, rt3, rt1, rt2);
	double maxratio = 0.0;
	for (size_t i = 0; i < hn; i ++) {
		double r = fxr_to_double(rt3[i]) / 12289.0;
		double ratio = r > 1.0 / r ? r : 1.0 / r;
		if (ratio > maxratio) {
			maxratio = ratio;
		}
	}
	return maxratio;
}

static void
fg_root_metrics(unsigned logn, const int8_t *f, const int8_t *g,
	const int8_t *F, const int8_t *G, uint32_t *tmp,
	double *max_FG, double *max_root)
{
	size_t n = (size_t)1 << logn;
	size_t hn = n >> 1;
	fxr *rt1 = (fxr *)tmp;
	fxr *rt2 = rt1 + n;
	fxr *rt3 = rt2 + n;
	vect_set(logn, rt1, f);
	vect_set(logn, rt2, g);
	vect_FFT(logn, rt1);
	vect_FFT(logn, rt2);
	vect_norm_fft(logn, rt3, rt1, rt2);
	vect_adj_fft(logn, rt1);
	vect_adj_fft(logn, rt2);
	vect_div_selfadj_fft(logn, rt1, rt3);
	vect_div_selfadj_fft(logn, rt2, rt3);
	double mF = 0.0, mG = 0.0;
	vect_set(logn, rt3, F);
	vect_FFT(logn, rt3);
	for (size_t i = 0; i < hn; i ++) {
		double r = fxr_to_double(fxr_add(fxr_sqr(rt3[i]), fxr_sqr(rt3[i + hn])));
		double v = r > 0 ? sqrt(r) : 0.0;
		if (v > mF) mF = v;
	}
	vect_mul_fft(logn, rt1, rt3);
	vect_set(logn, rt3, G);
	vect_FFT(logn, rt3);
	for (size_t i = 0; i < hn; i ++) {
		double r = fxr_to_double(fxr_add(fxr_sqr(rt3[i]), fxr_sqr(rt3[i + hn])));
		double v = r > 0 ? sqrt(r) : 0.0;
		if (v > mG) mG = v;
	}
	vect_mul_fft(logn, rt2, rt3);
	vect_add(logn, rt1, rt2);
	double mk = 0.0;
	for (size_t i = 0; i < hn; i ++) {
		double r = fxr_to_double(fxr_add(fxr_sqr(rt1[i]), fxr_sqr(rt1[i + hn])));
		double v = r > 0 ? sqrt(r) : 0.0;
		if (v > mk) mk = v;
	}
	*max_FG = mF > mG ? mF : mG;
	*max_root = mk;
}

static int
max_abs_fg(size_t n, const int8_t *F, const int8_t *G)
{
	int mx = 0;
	for (size_t i = 0; i < n; i ++) {
		int a = F[i] < 0 ? -F[i] : F[i];
		int b = G[i] < 0 ? -G[i] : G[i];
		if (a > mx) mx = a;
		if (b > mx) mx = b;
	}
	return mx;
}

static int
check_ntru_eq(unsigned logn, const int8_t *f, const int8_t *g,
	const int8_t *F, const int8_t *G)
{
	size_t n = (size_t)1 << logn;
	for (size_t i = 0; i < n; i ++) {
		int32_t s = 0;
		for (size_t j = 0; j <= i; j ++) {
			s += f[j] * G[i - j];
			s -= g[j] * F[i - j];
		}
		for (size_t j = i + 1; j < n; j ++) {
			s -= f[j] * G[n + i - j];
			s += g[j] * F[n + i - j];
		}
		if ((i == 0 && s != 12289) || (i != 0 && s != 0)) {
			return 0;
		}
	}
	return 1;
}

int main(int argc, char **argv)
{
	int logn = argc > 1 ? atoi(argv[1]) : 9;
	int count = argc > 2 ? atoi(argv[2]) : 20;
	int offset = argc > 3 ? atoi(argv[3]) : 0;
	size_t n = (size_t)1 << logn;
	int nbits = logn <= 5 ? 8 : logn <= 7 ? 7 : logn <= 9 ? 6 : 5;
	size_t sk_len = FNDSA_SIGN_KEY_SIZE(logn);
	size_t vk_len = FNDSA_VRFY_KEY_SIZE(logn);
	uint8_t *sk = malloc(sk_len);
	uint8_t *vk = malloc(vk_len);
	void *tmp = malloc(40 * n + 4096);
	int8_t *f = malloc(n);
	int8_t *g = malloc(n);
	int8_t *F = malloc(n);
	int8_t *G = malloc(n);
	uint16_t *h = malloc(n * sizeof *h);
	uint16_t *tmpq = malloc(n * sizeof *tmpq);
	fxr *ftmp = malloc(4 * n * sizeof *ftmp);
	size_t sig_max = FNDSA_SIGNATURE_SIZE(logn);
	uint8_t *sig = malloc(sig_max);
	if (!sk || !vk || !tmp || !f || !g || !F || !G || !h || !tmpq || !ftmp || !sig) {
		fprintf(stderr, "allocation error\n");
		return 2;
	}

	printf("seed,pass_fg,pass_alpha,pass_FG,pass_root,all_pass,ntru_eq,"
		"max_fg,alpha_ratio,max_FG,max_root,max_absFG,sig_len,verify_ok\n");
	int n_total = 0, n_all = 0;
	int n_fg = 0, n_alpha = 0, n_FG = 0, n_root = 0;
	for (int s = 0; s < count; s ++) {
		char seed[32];
		snprintf(seed, sizeof seed, "gap-%d-%d", logn, s + offset);
		if (!fndsa_keygen_seeded_temp(logn, seed, strlen(seed), sk, vk, tmp,
			40 * n + 4096))
		{
			fprintf(stderr, "keygen failed for seed %s\n", seed);
			return 3;
		}
		size_t off = 1;
		off += trim_i8_decode(logn, sk + off, f, nbits);
		off += trim_i8_decode(logn, sk + off, g, nbits);
		off += trim_i8_decode(logn, sk + off, F, 8);
		/* Recover G from h and F, as in check_keypair in test_fndsa.c. */
		mqpoly_div_small(logn, g, f, h, tmpq);
		mqpoly_ext_to_int(logn, h);
		mqpoly_int_to_ntt(logn, h);
		mqpoly_small_to_int(logn, F, tmpq);
		mqpoly_int_to_ntt(logn, tmpq);
		mqpoly_mul_ntt(logn, tmpq, h);
		mqpoly_ntt_to_int(logn, tmpq);
		if (!mqpoly_int_to_small(logn, tmpq, G)) {
			fprintf(stderr, "G out of range for seed %s\n", seed);
			return 4;
		}
		int ok_fg = check_fg_norm_exp(logn, f, g, ftmp);
		int ok_alpha = check_alpha_hybrid_exp(logn, f, g, ftmp);
		int ok_FG = 0, ok_root = 0;
		check_FG_norm_parts(logn, f, g, F, G, (uint32_t *)ftmp,
			&ok_FG, &ok_root);
		int eq = check_ntru_eq(logn, f, g, F, G);
		int all = ok_fg && ok_alpha && ok_FG && ok_root;
		double mfg = max_fft_norm(logn, f, ftmp);
		double mg = max_fft_norm(logn, g, ftmp);
		if (mg > mfg) mfg = mg;
		double aratio = max_alpha_ratio(logn, f, g, ftmp);
		double mFG = 0.0, mroot = 0.0;
		fg_root_metrics(logn, f, g, F, G, (uint32_t *)ftmp, &mFG, &mroot);
		int maxabs = max_abs_fg(n, F, G);
		const char *msg = "gamma-gap experiment";
		const char *sseed = "signing-seed-for-gap";
		size_t sig_len = fndsa_sign_seeded(sk, sk_len,
			NULL, 0, FNDSA_HASH_ID_RAW, msg, strlen(msg),
			sseed, strlen(sseed), sig, sig_max);
		int vok = 0;
		if (sig_len > 0) {
			vok = fndsa_verify(sig, sig_len, vk, vk_len,
				NULL, 0, FNDSA_HASH_ID_RAW, msg, strlen(msg));
		}
		printf("%s,%d,%d,%d,%d,%d,%d,%.6f,%.6f,%.6f,%.6f,%d,%zu,%d\n",
			seed, ok_fg, ok_alpha, ok_FG, ok_root, all, eq,
			mfg, aratio, mFG, mroot, maxabs, sig_len, vok);
		n_total ++;
		n_fg += ok_fg;
		n_alpha += ok_alpha;
		n_FG += ok_FG;
		n_all += all;
	}
	fprintf(stderr,
		"n=%zu logn=%d total=%d: fg=%d alpha=%d FG+root=%d all4=%d\n",
		n, logn, n_total, n_fg, n_alpha, n_FG, n_all);
	free(sk); free(vk); free(tmp); free(f); free(g); free(F); free(G);
	free(h); free(tmpq); free(ftmp); free(sig);
	return 0;
}
