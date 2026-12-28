# Certified fixed-point precision and format equivalence for FN-DSA (FIPS 206)

**Working paper / technical report (first draft, 2026-12-24)**

*Solo research, low-resource setting. All code and proof scripts are in the project
repository; all claims below are reproducible with the commands in `Makefile`.*

## Abstract

NIST's upcoming FIPS 206 (FN-DSA, derived from Falcon) is moving to fixed-point
arithmetic. We study what must be *certified* for this move to be sound:
(1) every intermediate in the pinned operation chain must fit its integer
budget for every accepted key, not only for a sample; (2) narrow formats
such as 32.64 must make exactly the same rounding decisions as 64.64;
(3) the approximation/centre error must stay inside the Rényi-divergence
budget; and (4) key-validation procedures must enforce the key-generation
checks on which these guarantees depend.

We contribute the beginning of a machine-checked account: exact-integer
reproduction of the 2026 precision bounds of ePrint 2026/3113, exact
reproduction of the key-check and target-order integer budgets of ePrint
2026/2431, a Lean 4 development of ties-up fixed-point multiplication error
and 32.64/64.64 format equivalence, and the identification of a gap between
the coarse precision analysis (requiring 93 fractional bits at n=512) and
the fine 64.64 machine-checked analysis of ePrint 2026/2902 (retaining
126.28 bits). We pin down the source of this gap as an open research
question and outline a certificate-based range analyzer to close the
validation gap.

## 1. Introduction

Falcon/FN-DSA was selected for NIST standardization and is planned to become
FIPS 206. On 28 September 2026 the NIST FIPS 206 team proposed a fixed-point
only standard: 32.32 key generation and 64.64 signing, with 32.64 allowed
if it produces identical KATs. No draft has been published as of 24 December
2026.

Fixed-point Falcon is harder to get right than lattice schemes such as
ML-DSA:

- Absolute errors do not scale with the magnitude of the value. Small
  quantities such as `1/q`, `1/sigma` and tree reciprocals lose significant
  bits, while large values can overflow a narrow integer range silently.
- Signing is an FFT-domain recursion whose intermediates depend on the key,
  the message and previously sampled values.
- Key generation must reject keys whose norm/tree parameters would violate
  the bounds; the 2026 papers add four gamma checks for this purpose.
- Known-answer tests cannot test precision: a 32.64 implementation with
  too little precision can still match KATs while losing security bits,
  and two different arithmetics can diverge on rare boundary cases.

This paper is a work-in-progress towards an auditable, machine-checked
chain from the pinned algorithm to a compiled implementation. It focuses on
the first two requirements (range safety and format equivalence) and
records exact findings about the 2026 literature.

## 2. Background and the 2026 fixed-point results

### 2.1 Formats and rounding

A Type 1 format `i.f` stores `X = round(x * 2^f)` in a signed `(i+f)`-bit
word. Addition and subtraction are exact on `X`. Multiplication forms the
exact `2f`-bit integer `XY` and rounds once to `f` bits. Halmans et al.
(ePrint 2026/2431) use round-to-nearest, ties-up:

  `roundTiesUp_f(n) = floor((n + 2^(f-1)) / 2^f)`.

A value has budget `m` if `|x| < 2^m`. A Type 1 format needs `m+1` integer
bits (including sign) to hold values of budget `m`: 32.64 has 31 integer
bits and 64.64 has 63 integer bits, both with `f = 64` fraction bits.

### 2.2 The three 2026 analyses

- **De Almeida Braga, Fouque, Lachguel, Prest (ePrint 2026/1531, CRYPTO
  2026)** propose fixed-point Falcon with four key-generation rejection
  checks (gamma thresholds), prove a Rényi-divergence bound conditional on
  intermediate error bounds, and provide fixed-point C and Python
  prototypes. Their precision analysis is explicitly "partly empirical".
- **Garg (ePrint 2026/3113)** composes all approximation steps into a
  single Rényi bound, finds that Falcon's BerExp acceptance bit admits no
  relative error bound (unbounded one-sided error when the shift saturates),
  proposes a bounded-relative-error sampler, and derives worst-case stored
  precision requirements. For `n=512, Q_s=2^64`, Lemma 9 gives a centre
  error budget `delta_c <= 2^-42.5`, leading to 93 fractional bits on
  twiddle factors. Error propagation in key generation and side channels
  are outside its scope.
- **Hwang (ePrint 2026/2902)** gives a 781-page machine-checked (CryptoLine
  + Lean) Rényi bound for a 64.64 fixed-point signer on the tail-cut event,
  obtaining 126.28 bits at `n=512` and 248.78 at `n=1024` (plain centre)
  under four undischarged code-alignment hypotheses. The compiled
  Cortex-A72 build has compiler-induced key-dependent branches in key
  generation; the analysis verifies the Apple M1 object instead and calls
  a branchless assembly reference future work.
- **Halmans, Kumar, Gueneysu (ePrint 2026/2431)** implement a constant-time
  32.64 Cortex-M4 signer, give precise operations and measured precision
  (recommended configuration supports `Q_s = 2^99.7 / 2^96.7` signatures per
  key), provide Falcon-1024 gamma thresholds (tuple B accepts 72.3% of keys
  versus 8.5% with Falcon-512 thresholds), and show that 32.64 and 64.64
  agree if the operation order is pinned and nothing overflows.
- **Bros, Celi, Ciadoux, Perlner (ePrint 2026/954)** propose black-box
  validation of Falcon key generation that accepts correct numerical
  variation but checks the NTRU equation, Gram-Schmidt norm,
  `||(F,G)||_inf <= 127`, seed regeneration and NTRUSolve agreement.

## 3. Exact reproduction of the coarse bound and the 93 vs 64.64 gap

Lemma 9 of 2026/3113 bounds the centre error handed to SamplerZ:

  `delta_c <= c_t delta_t + c_z delta_zeta + c_l delta_ell`,

where `c_t = (1+gamma_root) 2^(k-1)`, `c_z = ((1+3 gamma_root)/6) n^2 M_z
+ n M_t`, `c_l = (38/7) n^3`, with `gamma_root=24`, `M_z=363n^2`,
`M_t=358.17n^2`, `k=log2 n`.

Our exact-arithmetic script (`src/precision_audit.py`) verifies that Table 4
of 2026/3113 is obtained by splitting `delta_c` equally among the three
terms. Example at `n=512, Q_s=2^64`, `delta_c=2^-42.5`:

- required `delta_t` = 2^-56.7, `delta_zeta` = 2^-92.2, `delta_ell` = 2^-73.5
  (matching Table 4 to 0.1 bit).

Using the same inequality with uniform 64.64 storage
(`delta_t=delta_zeta=delta_ell=2^-64`) gives only
`delta_c <= 2^-15.891` at `n=512` and `2^-11.891` at `n=1024`, far short of
the stated budget. Yet Hwang's machine-checked 64.64 signer retains
126.28 / 248.78 bits. The coarse bound is over 26 bits loose at n=512 and
over 32 bits loose at n=1024 compared with the fine analysis.

This is a substantive open problem: the two analyses use different
quantities (absolute centre error vs leaf-weighted Rényi perturbation with
checked thresholds `M_n, D_n, B_n`). A bridge theorem is needed to explain
the exact role of the key and tail checks and to give a portable proof for
the FIPS 206 parameter set.

## 4. Range budgets: exact reproduction and what they imply

`src/range_audit.py` reproduces the integer budgets of 2026/2431 with exact
rationals, and `src/bridge_numbers.py` computes the coarse-vs-checked
numerical bridge (at n=512 the checked W_tail implies |Delta_i| <= 2^-35.72,
6.78 bits above Garg's 2^-42.5 centre budget, while the coarse 64.64 Lemma 9
prediction is 26.61 bits below that budget). With Falcon-512 thresholds `(gamma_fg, gamma_hybrid, gamma_FG,
gamma_root) = (255, 4, 3500, 24)`:

- `f,g`: m=8; `F,G`: m=12; root `G00`: m=17 (aligned 18); root `G10`: m=21;
  root `L10`: m=5; `D_jj`: m=18.

For the three target-computation orders:

| Order | n=512 (gamma_FG=3500) | n=1024, tuple B (gamma_FG=7365) |
|---|---:|---:|
| multiply-first `-(c_hat * F_hat)/q` | 35 (overflows 32.64) | 37 (overflows) |
| scale-first `(-c_hat/q) * F_hat` | 23 | 24 |
| coefficient-domain `FFT(-c/q) * F_hat` | 21 | 23 |

The difference between scale-first and coefficient-domain is explained by
the materialised intermediate `c_hat` of magnitude `<= n(q-1)` (m=23/24),
which coefficient-domain never forms. Multiply-first overflows the 31
integer bits of 32.64 at both degrees. These exact budgets are the first
built-in certificates of our planned analyzer.

## 5. A Lean 4 foundation for format equivalence

`lean/FixedPoint/Basic.lean` (core Lean 4.36, no Mathlib) defines ties-up
rounding, scaling, signed-width wrapping and representability, and proves:

1. `roundTiesUp_error`: rounding of a product has integer error at most
   `2^(f-1)` (at most 1/2 ULP).
2. `mulQ_error_64`: for the Q*.64 format, `|mulQ X Y * 2^64 - X*Y| <= 2^63`.
3. `toSigned_of_representable`: if `x` lies in `[-2^(w-1), 2^(w-1))`, the
   `w`-bit signed reading of `x mod 2^w` is `x`.
4. `mulQ_agree_width` / `fn_dsa_32_64_vs_64_64`: if the rounded product is
   representable both in 96-bit 32.64 and 128-bit 64.64, both formats output
   the same integer as unbounded arithmetic.

`FixedPoint/Ops.lean` adds the single-rounding fused complex-multiply error
bounds (`cmulRe_error`, `cmulIm_error`) and a width-agreement lemma for
same-format addition. `FixedPoint/Target.lean` proves the exact
multiply-first overflow and scale-first/coefficient-domain fit facts for
the target computation. `FixedPoint/FFT.lean` adds a radix-2 butterfly
model, its fused twiddle error bound, and output width-independence.
`FixedPoint/Sampler.lean` proves the SamplerZ support bound `-18..19` and
integer-output width-independence. The certifying analyzer
(`src/certifying_range.py`, `src/certifying_components.py`) emits
independently checked JSON certificates for target orders, one FFT
butterfly stage, LDL reciprocal/square-root envelopes, and SamplerZ integer
output. The next steps are to cover the remaining Newton kernels and the
complete tree/target/sampler chain in one certificate, and to connect the
formal bounds to a concrete compiled build.

## 6. Key validation gap

ePrint 2026/2431 notes that the FIPS 206 plan's black-box key-generation
validator (ePrint 2026/954) does not check the gamma thresholds, while the
32.64 integer bounds rely on them. A generator that skips gamma checks
therefore passes validation yet can violate the range/precision assumptions
of the signer.

Experiment (`experiments/gamma_gap/`, built from `Falcon-FxP-M4` with
`FNDSA_KGEN_GAMMA=0`): we generated unfiltered keys, then evaluated the four
gamma checks after the fact and checked the NTRU equation, signing and
verification with the 32.64 implementation.

- **Falcon-512 (10,000 keys):** 3,302 keys (33.02%) fail at least one gamma
  check, yet all 10,000 pass the NTRU equation and produce verified
  signatures. Observed extremes: f/g FFT norm 336.86 (threshold 255),
  alpha_hybrid^2 ratio 46.28 (threshold 16), F/G FFT norm 5,017.10
  (threshold 3,500), root norm 24.03 (threshold 24),
  ||(F,G)||_inf = 127. The 66.98% all-pass rate matches the 66.0% reported
  in 2026/2431.
- **Falcon-1024 (2,000 keys):** 541 keys (27.05%) fail at least one check,
  yet all 2,000 pass NTRU and verify. All-pass 72.95% matches the reported
  72.3%. Observed extremes: f/g FFT norm 386.12, alpha_hybrid^2 ratio
  75.10, F/G FFT norm 7,042.48, root norm 35.02.
- The public NIST `falcon-validation` Python code contains no
  gamma/alpha_hybrid threshold checks.
- **Nuance:** these violations do not produce a 32.64 wrap in the sampled
  keys: 32.64 has 10 bits of integer headroom above the tight gamma budgets
  (m ~21-23 versus 31 integer bits). Across all 12,000 keys the largest
  conservative raw intermediate envelope was 2^86.78 (Falcon-1024 target),
  leaving 8.22 bits below the signed 96-bit boundary 2^95. The gap is a
  conformance/assurance gap: a validator cannot rely on gamma without
  checking it, and the formal range proof must either require it or account
  for actual thresholds. An overflow-triggering key is still open.

## 7. Status and next steps

- Completed: literature audit; exact reproduction of Table 4 and range
  budgets; Lean 4 library with rounding error, width equivalence, target
  budgets, FFT butterfly and SamplerZ lemmas; certifying interval analyzer
  for target orders and component envelopes; gamma-gap experiment on 12,000
  unfiltered keys; successful builds and self-tests of the public C
  implementations.
- Full-chain certificate (`src/certifying_full_chain.py`) now includes
  Newton reciprocal/sqrt/mul-recip operation contracts, the recursive
  root-to-leaf tree invariant contract, FFT butterfly, target orders and
  SamplerZ output. Its self-check passes: component stages fit, recommended
  target orders fit, multiply-first overflows. Tree recursion holds at every
  level (depth 9 at n=512, depth 10 at n=1024) and leaf standard deviations
  fit 32.64.
- Gamma-gap experiment expanded to 10,000 Falcon-512 and 2,000 Falcon-1024
  keys. No sampled key caused an actual 32.64 wrap. The largest conservative
  raw intermediate envelope was 2^86.78, leaving 8.22 bits below 2^95.
- Next: turn the bridge numbers into a theorem; define an adversarial key
  construction that forces a 32.64 wrap; replace Newton envelopes with
  bit-level kernel proofs; finalize the paper and artifact.
