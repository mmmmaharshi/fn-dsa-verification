# Certified Precision, Range, and Validation for Fixed-Point FN-DSA

Bounded-contribution research draft (v7.22, 2026-12-26). Solo,
low-resource research. All claims below have reproducible artifacts in this
repository. The formal contracts A1-A3, complete-chain theorem, range
certificates, and limitations below define the scope of the claims. The
draft does not claim a full key-generation precision proof or a built-in
core-Lean real/complex library; a concrete cyclotomic-tower complex-number
CRing instance is provided, and the validator Gram-Schmidt/Djj implication is
formalized over an ordered-field model of the root terms.

## Abstract

NIST plans to specify FN-DSA (FIPS 206, based on Falcon) using fixed-point
arithmetic: 32.32 for key generation and 64.64 for signing, with 32.64
permitted when it produces identical outputs. We study the assurance needed
for this move. We give:

1. exact reproductions of the 2026 fixed-point precision and integer-budget
   analyses, including the 93-fractional-bit coarse requirement of ePrint
   2026/3113 and the 64.64 checked-key analysis of ePrint 2026/2902, and a
   numerical account of their 26.6-bit gap;
2. a Lean 4 formal library (core only, no Mathlib) proving ties-up rounding
   error, signed-width representability, 32.64/64.64 width independence for
   multiplication, fused complex multiplication, a radix-2 FFT butterfly, a
   Newton reciprocal step, SamplerZ support and output bounds, and a generic
   pinned-chain width-equivalence theorem;
3. a certifying interval analyzer for the target computation, FFT butterfly,
   recursive LDL-tree invariant, Newton reciprocal/square-root contracts, and
   SamplerZ output, with an independent JSON certificate checker;
4. a 60,000-key gamma-validation experiment showing that a generator that
   skips the gamma checks passes NTRU and signing tests while about 27-33% of
   its keys violate the formal gamma assumptions, but no sampled key produces
   a 32.64 wrap because the format has about 10 bits of range headroom; and
5. a 14,145-input reciprocal/sqrt and 241,158-pair fused multiply-reciprocal
   exact-integer check, with concrete counterexample analysis correcting the
   A1 domain and A3 absolute-error envelope.

The main open item is Safe5 for target/Newton pairs outside the extended
parameterized frontier with `0 <= D <= 2^64`, `12*D + 1 <= 2^62`
(instantiated to `D = 2^58`). The FIPS-degree core-Lean instances
`rooted512RootRealModel` and `rooted1024RootRealModel` now inhabit the
ordered-field interface for the root terms. `NTRUSolveAVX2NTT.lean`
models an eight-lane AVX2 radix-2 NTT block layer, and
`NTRUSolveFxrBounds.lean` discharges the denominator-fit hypothesis of
`innerFxrDivFromFxr_eq_model` and the FFT rounding quotient-range
hypotheses under proved input bounds. `NTRUSolveAVX2Tail.lean` formalizes
the fused eight-word forward `mp_NTT8` tail as a three-layer network and
proves its congruence. `NTRUSolveAVX2InvTail.lean` formalizes the fused
eight-word inverse `mp_iNTT8` tail and proves its congruence under the
reduced-input hypothesis of the inverse butterfly. `NTRUSolveAVX2FFT.lean`
models the four-lane FFT helpers and the six AVX2 vector FFT kernels at
semantic lane level, proving pointwise equality with the scalar fallback
loops and the division-rounding bridge. `NTRUSolveAVX2Reg.lean` models
256-bit registers (`Fin 4 -> Nat`) and the add/sub and lane-permutation
intrinsics (`regAddEpi64`, `regSubEpi64`, `regPermute2x128_20/31`,
`regUnpackLoEpi64`, `regUnpackHiEpi64`, `regPermute4x64D8`), proving
raw-word pointwise equalities with the semantic lane operations.
`NTRUSolveAVX2Mul.lean` models the signed-32-bit multiply/compare/shift/and
intrinsics and the literal `fxr_mul_x4` sequence (`fxrMulX4Word`), proves
`fxrMulX4Word_eq_raw` against `fxrMulLimbs`, and lifts the result to
`Reg256` and semantic `avx2FxrMulX4` (`raw_avx2FxrMulX4`). Remaining
other bridge hypotheses remain open; `fxr_sqr_x4` is proved equal to
`fxrSqrLimbs` in `NTRUSolveAVX2Sqr.lean`, `fxc_mul_x4` is proved at
register level in `NTRUSolveAVX2FxcMul.lean`, `fxr_half_x4` is proved
equal to `fxrHalf` under an explicit boundary condition with a boundary
counterexample in `NTRUSolveAVX2Half.lean`, and the
`avx2_fxr_div_x4` word sequence is proved equal to `innerFxrDivModel`
modulo `B64`. For the
target order, the validator's infinity-norm check `||(F,G)||_inf <= 127`
implies `|F_hat| <= 127n`, so the scale-first/coefficient-domain envelope fits
32.64 for both degrees. The FFT coefficient-to-component bound is formalized
and connected to the raw target theorem; the FFT-domain root value also fits
32.64 under the validator checks and NTRU determinant identity. The validator
Gram-Schmidt average bounds every root term by `n*16823`, so raw Djj is below
`n*16823*2^64 < 2^95` at both degrees without reducedness or the
gamma_hybrid lower check; this list-sum implication is formalized in
`ValidatorDjjGS.lean`. The earlier infinity-norm-only Djj bound still exceeds
`2^95`, and a sharper reducedness-based bound gives `||b2||^2 <= 21029` and
raw Djj below `2^95`. The polynomial-to-FFT NTRU evaluation identity is proved
ring-generically, with concrete Gaussian-integer, prime-field, and
FIPS-degree complex-number instances.

## 1. Introduction

Falcon/FN-DSA uses an FFT-domain Gaussian sampler over real numbers. Fixed-point
implementation introduces two risk classes:

- Range risk: a two's-complement word wraps silently when an intermediate
  exceeds its integer budget.
- Precision risk: absolute rounding errors do not scale with value magnitude.
  Small quantities such as `1/q`, tree reciprocals, and `1/sigma` lose
  significant bits. KATs cannot check precision.

Three 2026 results frame the problem:

- De Almeida Braga, Fouque, Lachguel, Prest (ePrint 2026/1531, CRYPTO 2026)
  add four key-generation gamma checks, prove fixed-point Falcon security
  conditional on intermediate error bounds, and provide C and Python
  prototypes. Their precision analysis is partly empirical.
- Garg (ePrint 2026/3113) composes all approximation steps into one
  Rényi-divergence bound, finds that Falcon's BerExp acceptance bit has
  unbounded one-sided relative error at saturation, and derives coarse
  worst-case precision requirements (93 fractional bits at n=512 for a
  specified centre budget).
- Hwang (ePrint 2026/2902) gives a 781-page machine-checked analysis of a
  64.64 signer with checked keys, obtaining 126.28/248.78 bits at plain
  centres, conditional on four code-alignment hypotheses and leaving compiler
  timing side channels and branchless code as open work.

Our work focuses on the assurance chain that connects these results to a
pinned implementation and to NIST validation.

## 2. Reproducing the coarse precision bound and the 93 vs 64.64 gap

`src/precision_audit.py` implements Lemma 9 of ePrint 2026/3113 in exact
rational arithmetic. With `gamma_root=24`, `M_z=363n^2`, `M_t=358.17n^2`,
`k=log2 n`:

```
delta_c <= c_t delta_t + c_z delta_zeta + c_l delta_ell
c_t = (1+gamma_root) 2^(k-1)
c_z = ((1+3 gamma_root)/6) n^2 M_z + n M_t
c_l = (38/7) n^3
```

At n=512: `c_t=6400` (log2 12.644), `c_z=3.035e14` (log2 48.109),
`c_l=7.286e8` (log2 29.441).

Splitting the centre budget equally between the three terms reproduces Table
4 of 2026/3113 to 0.1 bit. At n=512, Qs=2^64, delta_c=2^-42.5:

- required stored errors: delta_t=2^-56.7, delta_zeta=2^-92.2,
  delta_ell=2^-73.5.

With uniform 64.64 storage (all errors 2^-64), the same inequality predicts
delta_c <= 2^-15.891 at n=512 and 2^-11.891 at n=1024. Yet Hwang's 64.64
signer retains 126.28/248.78 bits. The coarse bound is over 26 bits loose at
n=512 and over 32 bits loose at n=1024.

The reason lies in Hwang's extra checks and leaf-weighted analysis. Hwang's
checked keys also satisfy three signing-time tail checks on tree/leaf
perturbations (thresholds M_n=2^-112.85, D_n=2^-57.95, B_n=2^-73.16 at
n=512, plus the fractional-centre values). `src/bridge_numbers.py` computes
that the plain-centre `W_tail` bound of 2^-73.16 implies a leaf-centre shift
bound `|Delta_i| <= sigma_max sqrt(W) <= 2^-35.72`, which is 6.78 bits looser
than Garg's 2^-42.5 budget, while the coarse Lemma 9 prediction at 64.64 is
26.61 bits above it. A formal bridge theorem is left open.

## 3. Exact range budgets and the certifying analyzer

`src/range_audit.py` reproduces Table 1/Table 2 and Section 3.1 of ePrint
2026/2431 in exact rationals. For Falcon-512 thresholds
`(255, 4, 3500, 24)`:

- f/g norm budget m=8; F/G m=12; root G00 m=17 aligned to 18; root G10 m=21;
  root L10 m=5; Djj m=18.

Target-order intermediate budgets:

| Order | n=512, gamma_FG=3500 | n=1024, tuple B gamma_FG=7365 |
|---|---:|---:|
| multiply-first `-(c_hat * F_hat)/q` | 35 | 37 |
| scale-first `(-c_hat/q) * F_hat` | 23 | 24 |
| coefficient-domain `FFT(-c/q) * F_hat` | 21 | 23 |

Scale-first materialises `c_hat` of magnitude up to `n(q-1)` (m=23/24);
coefficient-domain avoids it. Multiply-first overflows the signed 96-bit
32.64 word (31 magnitude bits).

`src/certifying_range.py` carries exact integer intervals through a small
operation language: add/sub, Q64 mul, division by q with the stored 77-bit
constant `INV_Q_Q77`, and fused complex multiply. Its independent checker
re-evaluates every node and verifies the verdicts. Certificate results:

- n=512: multiply-first needs 101 bits (overflow); scale-first and
  coefficient-domain need 87 bits (fit).
- n=1024: multiply-first needs 103 bits; scale-first and coefficient-domain
  need 89 bits.

`src/certifying_components.py` and `src/certifying_full_chain.py` extend the
certificate to:

- one radix-2 FFT butterfly at m=23 inputs: fits 32.64;
- LDL diagonal reciprocal and square-root envelopes for both gamma_hybrid
  domains: fit (recip 56/57 bits, sqrt 74/75 bits);
- tree recursion invariant: depth 9 at n=512 and depth 10 at n=1024, all
  levels pass, leaf standard deviations fit (root L10 division envelope
  77/79 bits);
- SamplerZ integer output: `z in [-18,19]` plus `|floor(u)| <= 2^23` fits
  signed 32.

The full certificate is `artifacts/range_certificate_full.json` with
`checker_ok: true`.

## 4. Lean 4 formal library

`lean/` uses core Lean 4.36 only (no Mathlib). All modules build: 18 jobs.

- `FixedPoint/Basic.lean`: ties-up rounding `floor((n+2^(f-1))/2^f)`;
  `roundTiesUp_error` proves integer error at most 2^(f-1) (1/2 ULP);
  `mulQ_error_64`; `toSigned_of_representable`; `toSigned_width_independent`;
  `mulQ_agree_width`; `fn_dsa_32_64_vs_64_64`.
- `FixedPoint/Ops.lean`: same-format addition and fused complex-multiply error
  bounds and width agreement.
- `FixedPoint/Target.lean`: exact integer-budget facts for multiply-first
  overflow and scale-first/coefficient-domain fit.
- `FixedPoint/FFT.lean`: radix-2 butterfly model, fused twiddle error, output
  width independence.
- `FixedPoint/Sampler.lean`: Falcon base sampler signed support `[-18,19]`,
  integer output range, and width independence.
- `FixedPoint/Recip.lean`: raw Q64 Newton reciprocal step model and width
  independence.
- `FixedPoint/Trace.lean`: generic pinned-chain theorem. A chain is a list of
  integer operations. `Safe w x steps` states every raw intermediate is in
  signed w-bit range. Theorems: `runWrapped_eq_exact` (safe wrapped chain
  equals unbounded execution) and `runWrapped_width_independent` (a chain
  safe in two widths gives identical wrapped outputs).
- `FixedPoint/Chain.lean`: instantiates the theorem for concrete operation
  lists: raw division by q with `INV_Q_Q77`, scale-first target steps,
  coefficient-domain target step, Newton reciprocal step, leaf
  sqrt-then-inverse-sigma step (with an abstract sqrt contract function),
  a concatenated `pinnedSigningFragmentSteps` list with its own
  width-equivalence theorem, and a five-lane `State5` chain
  `completePinnedChainSteps` including target, FFT butterfly, Newton
  reciprocal, leaf sqrt/sigma, and SamplerZ integer output. The theorem
  `completePinnedChain_width_independent` proves 32.64/64.64 equality for
  this complete chain whenever all five lanes are Safe in both widths.

The last theorem gives the pinned-chain equivalence schema: once every
intermediate of the pinned target/tree/FFT/sampler chain is representable,
32.64 and 64.64 produce identical raw states and therefore identical outputs.
The remaining work is to instantiate the full chain and close the operation
contracts below.

## 5. Explicit assumptions and Newton contracts

The range certificates use conservative envelopes for the Newton kernels.
The full certificate lists them as explicit assumptions:

- A1 Newton reciprocal: for raw x in [2^64, 2^95) (real [1, 2^31)), the
  kernel's rounded reciprocal is within 1 raw Q64 ULP of 2^128/x_raw.
  Source: `fpr/fxp32.64/ops_c.c` (`fxp_recip_fast`, `fndsa_fxp96_recip_x`).
  Status: the final correction stage is formally modeled and proved in
  `FixedPoint/InvCorrection.lean`: `fprInvCorrection_preserves_contract`
  proves that any pre-correction value satisfying the 1-ULP A1 inequality
  remains 1-ULP correct after the correction. `FixedPoint/NewtonRecip.lean`
  further proves the exact residual-squaring identity
  `1 - x*y_{n+1} = (1 - x*y_n)^2` for the integer Newton iteration
  (`recipNewtonIter_residual`) and that a residual of magnitude at most 1
  stays bounded under every iterate (`recipNewtonIter_residual_stays`).
  It also proves `newtonRecipStep_round_decomp`: for the rounded
  fixed-point step `w = newtonRecipStep x y`, the two rounding errors
  `r1 = mulQ 64 x y * P - x*y` and `r2 = w*P - y*(2P - mulQ 64 x y)`
  satisfy `|r1|,|r2| <= 2^63` and
  `P^2*(P^2 - x*w) = (P^2 - x*y)^2 + x*y*r1 - x*P*r2`, with explicit
  one-step residual bounds in `newtonRecipStep_residual_bounds`.
  `newtonRecipIter_residual_bound` gives the multi-step result for the
  rounded iterate: on `x in [2^64, 2^95)` with non-negative starting `y`
  and initial residual in `[-2^127, 2^127]`, every iterate stays in that
  interval, stays non-negative, and obeys any enclosing bound `[-m, m]`
  with `m >= 2^97`. The one-step lemmas
  `newtonRecipStep_contracts_pos/neg` give strict residual decrease above
  the `2^97` floor, and `newtonRecipStep_small` keeps small residuals
  inside it. `FixedPoint/RecipSchedule.lean` models the compiled
  `fxp_recip_fast` variable-precision schedule and proves the final-stage
  scaled residual identity `T^2 - d*(r*2^94) = (T - d*y)^2 +
  d*(y*rem1 + rem2*2^32)` at `T=2^158`, with remainder bounds
  `0 <= rem1 < 2^32`, `0 <= rem2 < 2^62`, final truncation error bounded
  by `2^96 + 2^94`, and intermediate word-range lemmas.
  `FixedPoint/SeedBound.lean` proves the normalized seed identity
  `recipSeed31_eq_affine` and `|d * recipSeed31 d - 2^63| <= 2^59`.
  `FixedPoint/BitStep32.lean` proves `step32W_residual_decomp` and first
  update contraction `|d*w - 2^62| <= 2^55`.
  `FixedPoint/BitStep32Second.lean` proves second update contraction
  `|d*v - 2^60| <= 2^47`, their composition, the exact word-level bridge
  `recipStage32_eq_step32Z`, and the conditional exact-stage residual bound
  `<= 2^50` when the final 8x shift does not wrap. An exhaustive check over
  all `2^31` normalized 32-bit divisors found zero wraps, max `8v =
  4,294,915,872 < 2^32` (margin 51,424), and max stage residual
  `110,464,389,148,352 < 2^50` (`artifacts/exhaustive_stage32.log`).
  Tightened Lean bounds prove seed error `<= 31*2^54`, first update
  residual `<= 2^54`, second update residual `<= 2^45`, and an analytic
  no-wrap theorem `recipStage32_shift_no_wrap_high` for
  `d >= 2^31 + 2^17`, yielding `recipStage32_residual_bound_high`
  (`<= 2^50`). For the lower window, negative residual bounds `-2^58`
  (seed), `-2^51` (first update), and `-2^37` (second update) prove
  `recipStage32_shift_no_wrap_low`. Together these give
  `recipStage32_shift_no_wrap` for every normalized divisor and
  `recipStage32_residual_bound_exact`:
  `|d * recipStage32 d - 2^63| <= 2^50` with no remaining hypothesis.
  `FixedPoint/Stage64Prop.lean` propagates this through the 64-bit stage:
  `recipStage64_input_residual` bounds the 64-bit input residual by
  `2^115`, `recipStage64_output_residual` and
  `recipStage64_after_stage32_residual` bound
  `|d64 * recipStage64 d64 y - 2^126| <= 2^103`, and
  `recipStageFinal_input_residual` bounds the full 96-bit stage input
  residual `|d96 * y3 - 2^158| <= 2^136`.
  Tighter variants prove `recipStage32_residual_bound_48` (`<= 2^48`),
  `recipStage64_input_residual_tight` (`<= 2^113`),
  `recipStage64_output_residual_tight` (`<= 2^99`), and
  `recipStageFinal_input_residual_tight` (`<= 2^132`). A second tightening
  uses non-power constants: `recipStage64_input_residual_tight2`
  (`<= 2^112 + 2^96`), `recipStage64_output_residual_tight2`
  (`<= 2^96 + 2^83`), and `recipStageFinal_input_residual_tight2`
  (`<= 2^128 + 2^116`). A third tightening proves
  `recipStage32_residual_bound_47` (`<= 2^47`), 64-bit input
  `2^111 + 2^96`, 64-bit output `2^94 + 2^83`, and 96-bit input
  `2^126 + 2^116` (`recipStageFinal_input_residual_tight3`).
  `recipStageFinal_residual_bound` proves the final contraction residual
  `|T^2 - d*(r*2^94)| <= 2^252 + 2^243 + 2^232 + 2^192 + 2^190` for
  `T = 2^158`. The `2^243` term exceeds the `2^252` target, so that bound
  is about `2.004` Q64 ULPs. A fourth tightening proves 64-bit input
  `15*2^107 + 2^96`, 64-bit output `225*2^86 + 31*2^75`, and 96-bit input
  `225*2^118 + 32*2^107`. `recipStageFinal_residual_bound_closed` then
  gives final residual `<= 50633*2^236`, and
  `recipStageFinal_residual_below_252` proves it is below `2^252`.
  A later tightening sharpens the seed residual to `1928*2^48`, proves
  `recipStage32_residual_bound_13x43`, tightens the 64-bit input/output
  bounds to `13*2^107 + 2^96` and `170*2^86`, and sharpens the 96-bit
  input residual to `171*2^118`, yielding
  `recipStageFinal_residual_below_251` (`<= 2^251`).
  `FixedPoint/FprInvModel.lean` models `u192_shr_rn96_ct` as
  `roundShiftEven`, proves `roundShiftEven_error` and
  `fprInvCorrection_contract_of_bound` (a pre-correction error within
  `1.5` raw ULPs becomes the 1-ULP contract after correction). The theorem
  `fprInvModel_contract` links the `2^252` final residual, normalized
  relation `d96 = x * 2^k` (`1 <= k <= 31`), rounding shift, and correction
  to the A1 contract. Matching this model to the compiled limb-level
  implementation of `u192_shr_rn96_ct` and `u192_mul96` remains open.
  For A2, `FixedPoint/SqrtCore.lean` proves the reciprocal-square-root
  identity `4 - m*(y*(3-m*y^2))^2 = (1 - m*y^2)^2 * (4 - m*y^2)` and
  contraction/range theorems for the exact `y*(3-m*y^2)/2` update.
  `FixedPoint/A2Bridge.lean` proves the exact compiled
  `u192_mul96` plus `u192_shr_rn96_ct` tail of `fpr_sqrt` equals
  `splitLow96` of the modeled rounded product in both rounding
  configurations. `A2Scaling.lean` proves `sqrt_scaling_square` for the
  normalization scaling under exact pre-stage `m*y^2 = 2^284`.
  `A2RsqrtModel.lean` defines `rsqrtSeed31`, `rsqrtStage32`,
  `rsqrtStage64`, and `rsqrtFinal96`, proves stage width bounds, the Q94
  rounding decomposition, `rsqrtFinal96_decomp` (exact floor remainder
  equations), seed/remainder range bounds, the scaled numerator identity
  `rsqrtFinal96_scaled_eq`, the homogeneous Newton identity
  `rsqrtHomogeneous_residual`, `rsqrtFinal96_residual_decomp`,
  `rsqrtFinal96_scaled_residual`, the explicit remainder-correction
  bound `rsqrtFinal96_E_bounds`, `rsqrtFinal96_N_bound` under the
  pre-stage contract `RsqrtPreBound`, `mulhi64_decomp`, and
  `rsqrtStage64_decomp`, `rsqrtStage64_scaled_eq`,
  `rsqrtStage64_residual_decomp`, `rsqrtStage64_scaled_residual`, and
  `rsqrtStage64_E_bounds` for the compiled 64-bit stage. Establishing
  `RsqrtPreBound`, the numeric Q94 error bound, and the final
  `SqrtContract` link remain open.
  `A2ErrorBound.lean` bounds the pre-stage term by `2^584` and the full
  scaled residual by `2^584 + 2^577` under the corrected `RsqrtPreBound`
  (`|m*y^2 - 2^220| <= 2^181 + 2^160`), and proves
  `rsqrtStage64_output_bound`: `Rsqrt64InputBound` implies the 64-bit
  output residual bound `2^149`, which yields `RsqrtPreBound` through
  `rsqrtPreBound_of_rsqrt64`. `A2Stage32.lean` proves the exact affine
  seed form, seed bounds `789*2^84 <= m*z^2 <= 39*2^89`, the generic
  one-step residual transfer, and its concrete three-step instantiation
  including the no-wrap proofs for the `u32` scalings. It proves
  `|m*rsqrtStage32(m)^2 - 2^94| <= 3*2^73`,
  `Rsqrt64InputBound_of_stage32`, `rsqrtPreBound_of_normalized`, and
  `rsqrtFinal96_scaled_error_bound_normalized` and
  `rsqrtFinal96_Q94_error_bound_normalized`, which gives the explicit Q94
  residual bound `2^206 + 2^199`. `A2SqrtContract.lean` proves
  `fprSqrtModel_satisfies_contract : SqrtContract fprSqrtModel` and
  `fprSqrtModel_eq_postModel`, matching the model to the rounded tail
  `fprSqrtPostModel` covered by `fprSqrt_post_u192_eq`.
  `A2CompiledSqrt.lean` reconstructs the three-limb output and proves
  `fprSqrt_compiled_tail_value_eq_model` and
  `fprSqrtCompiledModel_satisfies_contract : SqrtContract
  fprSqrtCompiledModel`, and proves `fprSqrtNormT_eq` for the C
  bit-length and parity-adjusted normalization shift. Linking the
  literal C left-shift and limb-level rsqrt routines to these models
  remains open. It defines the literal mask-selecting left-shift
  `fxpShl96Lt96C`, proves `fxpShl96Lt96C_eq_lt32`, and derives the
  explicit component formulas `fxpShl96Lt96C_formula_lt32` for shifts
  below 32 bits, and proves the assembled value equality
  `fxpShl96Lt96C_value`: for `X < 2^96`, `n < 32`, and `X * 2^n < 2^96`,
  the output limb value is `X * 2^n`. `FixedPoint/A2CompiledRsqrt.lean`
  adds limb-level models and value theorems for the 96x64 multiply
  (`umul96_64_limbs_value`), the literal 160-bit right shift
  (`u160Shr96C_value_62`, `u160Shr96C_value_63`), the two's-complement
  subtraction (`fxpSubThreeQ94C_value`), and the full 96-bit Newton
  step (`fxpRsqrtStepFull96C_value`, matching `rsqrtFinal96`). It then
  derives the full96 bounds from `RsqrtPreBound` and the residual theorem
  (`fxpRsqrtStepFull96C_value_of_pre`), models the stage32/stage64 path
  as `fxpRsqrtFastC`, proves `fxpRsqrtFastC_eq_splitLow96`, and models
  the full positive-domain compiled entry path as `fprSqrtEntryC`
  including bit length, normalization shift, limb rsqrt, and the
  multiply/shift tail. `fprSqrtEntryC_eq_model` links the entry value to
  `fprSqrtModel x`, and `fprSqrtEntryModel_satisfies_contract` proves
  `SqrtContract` for the compiled entry model. Negative-input masking
  and out-of-domain paths remain outside this theorem.
  `FixedPoint/LimbOps.lean` proves the 32-bit multiply-add carry identity
  `limbCarryStep_value`, its limb bounds, the inner-row valuation theorem
  `rowStep_value`, and `mul96_value_explicit`: the six limbs of
  `mul96Model` equal the exact product
  `(a0 + a1*2^32 + a2*2^64) * (b0 + b1*2^32 + b2*2^64)`.
  The bit-level `u192_shr_rn96_ct` path remains open.
  Sampled bit-level check: 14,145 inputs with 0 failures. Domain correction:
  the initial 0 < x < 2^95 contract was refuted by raw x=1 (real 2^-64),
  where `fpr_inv` returns 0 instead of 2^128; the C domain is real [1,2^31).
- A2 Newton rsqrt/sqrt: for x>=0, output within 2 raw ULPs of
  sqrt(x_raw)*2^32. Source: `fxp_rsqrt_fast`, `fpr_sqrt`. Status: contract,
  sampled bit-level check on 14,142 inputs with 0 failures; universal proof
  open.

Bit-level check details: `experiments/newton_check/check_newton.py` drives
the compiled Falcon-FxP-M4 `fpr_inv`/`fpr_sqrt` on inputs drawn from both
checked diagonal domains, wider positive inputs in [4, 2^31), and power-of-two
boundary neighborhoods. Exact Python integer tests checked the reciprocal
inequality `(out-1)*x <= 2^128 <= (out+1)*x`, the sqrt contract
`(out-2)^2 <= x*2^64 <= (out+2)^2`, and the fused multiply-reciprocal
contract on 241,158 `(a,x)` pairs; all passed. A separate targeted boundary
sweep tested 512,431 pairs around both domain endpoints, every power of two
in the domain, and 100k random interior points; reciprocal, sqrt, and fused
failures were all 0 (`artifacts/newton_sweep.log`). A separate outside-domain
test at raw x=1 refuted the earlier broader reciprocal contract and fixed
the domain to [2^64, 2^95). A concrete large-quotient sample (a=2^80,
x=2^64) refuted a plain 1-ULP absolute envelope for A3: raw error was
24,844 ULP while the relative 2^-63 contract held. This produced the
current A3 relative-error statement. A2 showed no counterexample on the
tested domain; a boundary sample at x=2^64 returns sqrt raw 2^64. The fused check initially
failed for large quotient magnitudes because 1 raw ULP is too strong there.
This produced the corrected relative-error contract for A3.
- A3 fused multiply by reciprocal: relative error at most 2^-63 (conservative
  vs the paper's 2^-65.3) plus one rounding ULP; for quotient magnitude below
  1 this is within 1 raw ULP of a_raw*2^64/x_raw. Source:
  `fndsa_fxp96_mul_recip`. Status: sampled bit-level check on
  241,158 (a,x) pairs with 0 failures, and formal proof in
  `FixedPoint/A3MulRecip.lean`: `mulRecipModel_contract_pointwise`,
  `fxpMulRecip_normalized_contract`, and
  `fxpMulRecipCompiledModel_satisfies_A3` prove
  `FusedMulRecipContract fxpMulRecipCompiledModel`, using the tightened
  reciprocal residual `recipStageFinal_residual_below_251`.
  The bit-level test corrected the contract: a plain 1-ULP absolute envelope
  is valid only for quotient magnitude below 1; root quotients up to 24 need
  the relative margin of about 2*|quotient| raw units.
- A4 multi-stage FFT bound: taken from the checked-key analysis of ePrint
  2026/2431; only one butterfly stage is certified independently.
- A5 tree diagonal invariant `q/gamma_hybrid^2 <= D_jj <= q*gamma_hybrid^2`
  from ePrint 2026/1531 Eq. (2).

The Lean file `FixedPoint/Contracts.lean` states A1-A3 as explicit universal
Prop contracts with exact integer inequalities. The compiled positive-domain
`fpr_sqrt` entry path is proved in `A2CompiledSqrt.lean` and
`A2CompiledRsqrt.lean` (`fprSqrtEntryModel_satisfies_contract`). The A3 fused
multiply-reciprocal model is proved in `A3MulRecip.lean`
(`fxpMulRecipCompiledModel_satisfies_A3`), using the tightened residual chain
ending in `recipStageFinal_residual_below_251`. `notes/universal-assumptions.md`
records each obligation. The complete-chain theorem is unconditional given
its Safe5 hypotheses. The compiled A1 normalization/residual wrapper is
proved in `A1CompiledFinal.lean` (`fprInvCompiledModel_satisfies_A1`).
Remaining gaps are discharging the Safe5 range hypotheses outside the
proved parameter family.
`A3CompiledMulRecip.lean` proves the literal 4-limb multiply row, the
128x128 limb product value (`mul128Model_value`), the signed left-shift
operand value (`amLimbsC_value`), the sign-correction loop value
(`corrHighC_all_value`), the corrected 8-limb product value modulo
`2^256` (`mulRecipProdC_value`), and the literal 158-bit rounding limb
value (`round158C_value`). `A3CompiledFinal.lean` adds the
two's-complement translation `roundShiftEven_add_mul_pow256`, the signed
product relation `mulRecipProdC_signed_relation`, the low-96-bit value
theorem `fxpMulRecipC_value`, and the signed-output equality
`fxpMulRecipC_signed_eq_mulRecipModel` under `Representable 96`.
`A3CompiledRange.lean` proves
`fxpMulRecipCompiledModel_representable` for the compiled ties-even model
on raw x in [2^64, 2^95) and signed 96-bit a. `A3CompiledTiesUp.lean`
models the ties-up configuration and proves `round158UpC_value`,
`fxpMulRecipUpC_value`, and
`fxpMulRecipUpC_signed_eq_mulRecipHalfUp` under `Representable 96`, and
`fxpMulRecipCompiledModelHalfUp_representable` for the compiled ties-up
model. `A3CompiledEntry.lean` composes those range bounds with the
limb-level signed equalities and proves
`fxpMulRecipCompiledEntry_signed_eq` and
`fxpMulRecipCompiledEntryHalfUp_signed_eq`, removing the `Representable 96`
hypothesis at the compiled entry. `GeneralTrace.lean` proves the
parameterized Safe5 family
`general_trace_safe5_96`, `general_trace_safe5_128`, and
`general_trace_width_independent` for F = f * 2^64 with 0 <= f and
3*f <= 2^62 and arbitrary sampler branch b, covering the three concrete
traces. `GeneralTraceArbitrary.lean` extends this to arbitrary non-negative
F satisfying `mulQ64 3 F <= 2^62`
(`arbitrary_trace_safe5_96/128`, `arbitrary_trace_width_independent`).
`GeneralTraceParams.lean` further allows arbitrary `invSigma` with
`0 <= invSigma <= 2^58`, arbitrary sampler `z0` in [0, 18], and arbitrary
sampler branch `b` (`param_trace_safe5_96/128`,
`param_trace_width_independent`). `GeneralTraceTwiddle.lean` further
allows arbitrary butterfly twiddle `(wr, wi)` with `|wr| <= 2^64` and
`|wi| <= 2^64` (`twiddle_trace_safe5_96/128`,
`twiddle_trace_width_independent`). `GeneralTraceNewton.lean` further
allows the Newton base `x` in `[2^64, 2^67 + 1]`
(`newton_trace_safe5_96/128`, `newton_trace_width_independent`).
`GeneralTraceWide.lean` widens the target bound to `mulQ64 3 F <= 2^63`
with Newton base in `[2^64, 2^66]` (`wide_trace_safe5_96/128`,
`wide_trace_width_independent`). `GeneralTraceMax.lean` widens it to
`mulQ64 3 F <= 2^64` with Newton base in `[2^64, 2^65]`
(`max_trace_safe5_96/128`, `max_trace_width_independent`), with exact
threshold lemma `mulQ64_x_pow2_64_le_twoRaw_iff` (`x <= 2^65`).
`GeneralTraceMax2.lean` reaches the maximum target bound
`mulQ64 3 F <= 2^65` with Newton base fixed at `x = 2^64`
(`max2_trace_safe5_96/128`, `max2_trace_width_independent`).
`GeneralTraceFrontier.lean` packages the parameterized frontier: for any
`Xmax, Ymax` with `mulQ64 Xmax Ymax <= twoRaw`, `0 <= Ymax < 2^95`,
target `mulQ64 3 F <= Ymax`, and Newton base `x in [2^64, Xmax]`, it proves
`frontier_trace_safe5_96/128` and `frontier_trace_width_independent`.
`newtonRecipStep_neg_of_overflow` shows the frontier condition is sharp for
nonnegative Newton output: if `mulQ64 x y > twoRaw` with `y >= 2^64`, then
`newtonRecipStep x y < 0`. `GeneralTraceExt.lean` extends the window to
`mulQ64 Xmax Ymax <= twoRaw + 2^19` by allowing Newton output down to
`-2^20`; `GeneralTraceExtWide.lean` widens it to
`mulQ64 Xmax Ymax <= twoRaw + 2^31` with Newton output down to `-2^32`:
`sqrtNewtonModel_bounds_ext_wide` maps `[-2^32, 2^69]` into `[0, 2^70]`,
and `extWide_trace_safe5_96/128`, `extWide_trace_width_independent` give
Safe5 and width independence for the `+2^31` window.
`extWide_frontier_strict_example` proves `Xmax = 2^64 + 2^20`,
`Ymax = 2^65` lies outside the `+2^19` window but inside the `+2^31` one.
`GeneralTraceExtParam.lean` parameterizes the extension for any `D` with
`0 <= D <= 2^64` and `12*D + 1 <= 2^62`: `newtonRecipStep_bounds_param`
gives Newton output at least `-3*D`, `sqrtNewtonModel_bounds_param` maps
`[-3*D, 2^69]` into `[0, 2^70]`, and `trace_paramD_safe5` gives Safe5 for
`mulQ64 Xmax Ymax <= twoRaw + D`. The instance `D = 2^58` yields
`param58_trace_safe5_96/128`, `param58_trace_width_independent`, and
`extParam58_strict_example` for `Xmax = 2^64 + 2^55`, `Ymax = 2^65`.
`GammaBoundary.lean` proves the exact target-scale gamma boundary:
`gamma_target_boundary_fits_iff` gives scale-first/coefficient-domain fit
iff `n * gamma_FG <= 2^31 - 1`, and
`gamma_multiply_first_overflows_iff` gives multiply-first overflow iff
`n * 12288 * gamma_FG > 2^31`. It also proves the key-level validator
consequence: `||(F,G)||_inf <= 127` implies `|F_hat| <= 127n`, so
`n * |F_hat| <= 127n^2` fits signed 32.64 for both Falcon degrees
(`validator_Fhat_target_fits_512/1024`,
`validator_Fhat_target_representable_512/1024`), while multiply-first still
overflows (`validator_multiply_first_overflows_512/1024`).
`FFTBound.lean` proves the integer-scaled FFT coefficient-to-component
bound (`dotList_natAbs_le`, `fft_component_natAbs_le`,
`fft_Fhat_bound_512/1024`), and `GammaBoundary.lean` connects it to the raw
target theorem via `rawFhat_target_fits_512/1024`,
`fft_Fhat_target_fits_512/1024`, and their representability variants.
`ValidatorRootBound.lean` proves 4D Cauchy-Schwarz (`cauchy_schwarz_4`),
the NTRU determinant inequality (`ntru_det_bound`), and
`validator_root_fits_512/1024` for the FFT-domain root value;
`validator_djj_bound_exceeds_512/1024` show that the infinity-norm-only Djj
upper bound still exceeds `2^95`. `ValidatorDjjGS.lean` then shows the
validator Gram-Schmidt average itself bounds every root term by `n*16823`
and raw Djj below `n*16823*2^64 < 2^95` (`validator_gs_512/1024_implies_djj`,
`validator_djj_fits_from_gs_512/1024`). `ValidatorDjjReduced.lean` proves the
sharper reducedness-based Djj bound (`reduced_b2_norm_bound`,
`djj_bound_from_reduced_sFG`, `reduced_djj_bound_512/1024`) and derives
the projection bound from a nearest-integer Reduce step
(`reduceInner_projection_bound`, `reduceQuot_zero_projection_bound`,
`reduce_agreement_projection_bound`, `reduced_b2_norm_bound_of_reduce`),
`ValidatorReduceVec.lean` lifts the Reduce loop and projection bound to
coefficient vectors (`dot_vecSubMul`, `reduceVecStep_projection_bound`,
`reduceVecLoop_stop_projection_bound`, `reduceVecLoop_is_reduction`), and
`ValidatorNTRUVec.lean`
connects it to actual polynomial coefficient lists `f,g,F,G`
(`dot_b1_b2`, `dot_b1_b1`, `reduceFGStep_projection_bound`), and
`ValidatorReduceAgreement.lean` proves NTRU-equation preservation under
the Reduce step in any ring evaluation (`ringEval_vecSubMul`,
`ringEval_ntru_preserved`), including the full fueled coefficient-pair
loop (`reduceFGLoop_is_reduction`, `reduceFGLoop_ntru_preserved`,
`reduceFGLoop_stop_projection_bound`, `reduceFGLoop_reduced_norm_bound`),
and `ValidatorOrthDecomp.lean` derives the orthogonal decomposition and
the loop-level `||b2||^2 <= 21029` bound from coefficient-list algebra
(`orthVec_decomp`, `reduced_b2_norm_bound_orth`,
`reduceFGLoop_orth_norm_bound`), with the exact validator threshold
`1.17^2 * 12289 < 16823` connected by
`scaled_gs_bound_of_validator_threshold`,
`reduceFGLoop_validator_orth_norm_bound`, and
`reduceFGLoop_validator_djj_bound_512/1024`, `FFTCauchy.lean`
derives the coefficient/FFT Cauchy-Schwarz bounds (`dotList_cauchy`,
`fft_component_sq_le`, `fft_complex_norm_bound`, `fft_sFG_bound`), and
`reduceFGLoop_validator_djj_bound_components` composes them with the
Reduce loop output. `ValidatorDjjGS.lean` removes the reducedness assumption
from the validator Gram-Schmidt argument: the average
`T = (1/n) sum_k q^2/rt3_k <= 16823` implies every term is at most
`n*16823`, so raw Djj is at most `n*16823*2^64 < 2^95` at both degrees
(`rat_le_of_sum_le`, `validator_gs_each_512/1024`,
`validator_gs_512/1024_implies_djj`, `validator_djj_fits_from_gs_512/1024`).
Adding the gamma_hybrid lower check gives the sharper bound
`validator_djj_fits_with_gamma_512/1024` under `16*rt3 >= q*2^128`
(Falcon-512) or `49*rt3 >= q*2^128` (Falcon-1024, since `6.53 < 7`).
`NTRUFFTIdentity.lean` formalizes the
polynomial-to-FFT evaluation identity in a Gaussian-integer complex model:
`cpxEval_polyMul`, `cpxEval_xn_add_one`, and `ntru_eval_eq` show that the
coefficient-domain equation `f*G - g*F = q + (x^n+1)*h` maps to
`f(z)G(z) - g(z)F(z) = q` whenever `z^n = -1`. `NTRUFFTRing.lean` proves
the ring-generic version (`ring_ntru_eval_eq`) for any commutative ring
with an integer embedding and an element `z` satisfying `z^n = -1`; exact
complex roots are an instance of this statement. The concrete
Gaussian-integer instance `cpxCRing` and `ntru_eval_eq_gaussian_i` discharge
the identity at `z = i` for `n = 2`, and `FinFieldRoot.lean` constructs a
concrete FIPS-degree exact root-of-unity model in the prime field
`F_18433` (`zpCRing`, `ntru_eval_eq_fp512/1024`), and
`CyclotomicTower.lean` builds a concrete FIPS-degree complex-number
instance by a quadratic-extension tower from Gaussian integers
(`rooted512`, `rooted1024`, `ntru_eval_eq_complex512/1024`).
`CyclotomicConj.lean` defines exact conjugation on this tower and proves it
is an involutive ring automorphism fixing integer constants with
`conj(root) = root^(2n-1)`.  `CyclotomicParseval.lean` proves the exact
root-level Parseval identity: `rootAt_pow_n` shows each `rootAt k` is a root
of `x^n+1`, `rootAt_mul_conj` shows unit norm, `geomSum_zero_aux` proves
nonzero power sums vanish, and `parseval_eval_aux` plus
`parseval_pair512/1024` yield
`sum_k (|f(zeta_k)|^2+|g(zeta_k)|^2) = n * (sum_i f_i^2 + sum_i g_i^2)`
for degree-below-n integer polynomials inside the cyclotomic ring.
`ValidatorGSRootLink.lean` defines the explicit ordered-field interface
`OrderedField` and `RootRealModel` with a valuation on conjugation-fixed
tower elements, harmonic terms `harmonicTerm`, the average `harmonicSum`,
and wrapper theorems `validator_check_ortho_512_djj_fits/1024_djj_fits`
proving that the validator average bound implies each reciprocal term bound
and the Djj raw bound below `2^95` through the interface.
`RatOrderedReal.lean` supplies a concrete `OrderedField` on `Rat`
(`ratOrderedField`) and a concrete `RootRealModel rootedBaseConj`
(`baseRootRealModel`) on the Gaussian-integer base ring, valuing fixed
elements by their integer real part. The FIPS-degree instances are
`rooted512RootRealModel` and `rooted1024RootRealModel` in
`TowerRealBridgeStep.lean`.

`NTRUSolveRecursion.lean` models the algebraic degree-doubling NTRUSolve
output-generation recursion: `NTRULevel` carries an involutive ring
automorphism, `LiftDatum` supplies a ring-homomorphic embedding of the
folded level with fold identities `f*conj f = embed f_src` and
`g*conj g = embed g_src`, `lift_preserves` proves the concrete lift
`F = conj(g)*embed F'`, `G = conj(f)*embed G'` preserves the NTRU equation,
`reduce_preserves` proves `(F,G) -> (F + k f, G + k g)` preserves it,
`step_preserves` composes lift and Reduce, and `SolveChain.ntru_solution`
proves by induction that any finite stack of lifted and reduced levels
starting from a deepest solution yields a top-level solution satisfying
`f G - g F = 12289`. The compiled fixed-point Babai and limb-value path is
still not modeled.

`NTRUSolveTower.lean` instantiates that recursion on the concrete
FIPS-degree cyclotomic tower: `FlippedTower` carries the x -> -x involution
that fixes the lower-level ring pointwise and negates the top quadratic
coefficient; `foldQuadCoord` and `mul_flipQuad_eq_embed_fold` identify the
folded ring with the fixed subring via `qEmbed`; `liftDatumOfFlipped`
constructs a concrete `LiftDatum`; and `tower512_two_level_preserves` /
`tower512_two_level_output` prove that a deepest solution at the 128-level
propagates through concrete lift-and-reduce steps at the 256 and 512 levels
to a 512-level solution of `f G - g F = 12289`. `flipLevel0` through
`flipLevel8` and `tower512_full_chain` extend this to the full eight-step
chain from base n=2 to FIPS-512 n=512 with arbitrary polynomial Reduce
multipliers k1..k8. The compiled fixed-point Babai and limb-value path is
still not modeled.

`NTRUSolveCompiled.lean` formalizes compiled depth-0 arithmetic pieces:
polynomial Reduce on coefficient lists preserves the NTRU evaluation
equation (`ringEval_polyReduce_ntru_preserved`), the depth-0 modulus is
`p0 = 2147473409`, `depth0_coeff_bound_512` bounds the reduced coefficients
of `fG - gF` by `33032192 < p0` with generic `depth0_coeff_bound`, and
`depth0_integer_recovery_512/1024` proves that coefficient-wise congruence
to `12289` modulo `p0` lifts to equality over `Int` at both FIPS degrees. Fixed-point FFT Babai quotient rounding and the limb-by-limb
value path remain separate.

`NTRUSolveFXR.lean` models the compiled fixed-point rounding primitives:
`fxrRoundModel_error` bounds `fxr_round` by `2^31` raw Q32 ULPs, and
`fxrDivModel_contract` bounds `fxr_div` by `|d|` raw units for nonzero
denominators; `fxrRoundDivModel_contract` composes them into
`|(k*d-n)*2^32| <= |d|*(2^31+1)`. Exact ties use toward-+infinity rather
than the C away-from-zero convention, a 1-LSB difference.
`ringEval_recomputeG_eq` proves the compiled recomputation identity
`f*G' = q + g*F'` for the reduced pair. `fxrRoundDivList` applies the FXR
quotient model coefficientwise, `fxrRoundDivList_contract` gives the
pointwise bound, and `fxrBabaiReduce_ntru_preserved` /
`fxrBabaiReduce_recomputeG` compose it with polynomial Reduce and
recomputed-G preservation. Wiring the NTT transform that produces the
numerator and denominator lists remains open.

`NTRUSolveNTT.lean` models the frequency-domain numerator and denominator
used by the compiled depth-0 NTT Babai quotient:
`nttNumHat = F*adj(f)+G*adj(g)`, `nttDenHat = f*adj(f)+g*adj(g)`, and
`ntt_num_den_identity` proves the exact cross-multiplied quotient identity
`f(z)*num = F(z)*den + q*adj(g)`. The concrete FIPS-degree instances
`ntt_num_den_identity_rooted512/1024` instantiate it on the cyclotomic
tower. The literal modular NTT butterfly and limb array computation remain
separate.

`NTRUSolvePipeline.lean` composes the pieces: `fxrBabaiReduced` applies the
FXR-rounded quotient list through polynomial Reduce;
`fxrBabaiReduced_ntru_eval`, `fxrBabaiReduced_recomputeG`, and
`fxrBabaiReduced_ntt_identity` preserve the NTRU equation, recomputed-G
identity, and frequency numerator/denominator identity; and
`fxrBabaiReduced_depth0_recovery_512/1024` connect the reduced pair to
depth-0 modular-to-integer recovery at both FIPS degrees. The literal
modular NTT butterfly and limb array computation remain separate.

`NTRUSolveModular.lean` formalizes modular pieces of the compiled
NTRUSolve path: `butterfly_inverse_congruence` proves invertibility of a
radix-2 butterfly modulo `p` when `2` and the twiddle are invertible modulo
`p`, and `recomputedG_mod_congruence` proves that modular recomputation
`G' = (q + g*F') * inv(f)` gives `f*G' - g*F' == q (mod p)`. The literal
recursive NTT butterfly schedule and limb-array implementation remain
separate.

`NTRUSolveNTTArray.lean` formalizes a recursive modular radix-2 butterfly
network on array pairs: `bflyForward` with a twiddle list, `bflyInverse`
with inverse twiddles and `2^-1`, coefficientwise congruence `PairCong`,
`bflyForward_inverse_cong` for one recursive stage, and
`network_inverse_cong` proving the forward-then-inverse round trip is the
identity modulo `p` for arbitrary stage lists. The literal Montgomery/NTT
word arithmetic and limb arrays remain separate.

`NTRUSolveWordArith.lean` models literal 31-bit modular word operations
from `kgen_inner.h`: `mpSetModel`, `mpAddModel`, `mpSubModel`,
`mpHalfModel`, and `mpMmulModel` (Montgomery multiplication), with range and
congruence theorems modulo `p` (`mpMmul_range`, `mpMmul_congruence`).
`NTRUSolveWordDiv.lean` models the 62-iteration binary extended-GCD
`mp_div` loop with an invariant on ranges, oddness, and the cross
congruences `a*x == u*y` and `b*x == v*y (mod p)`, and proves range and
inverse congruence (`mpDivModel_range`, `mpDivModel_congruence`) when the
final gcd word is 1. The limb arrays remain separate.

`NTRUSolveWordStage.lean` connects these word primitives to the abstract
radix-2 butterfly network. `wordBflyForward` and `wordBflyInverse` use
`mp_add`, `mp_sub`, `mp_mmul`, and `mp_half`; under the Montgomery twiddle
relation `p | 2^32 * w - s` they agree modulo `p` with
`bflyForward`/`bflyInverse` and preserve `[0, p)`. A word forward stage
followed by a word inverse stage recovers the input modulo `p` for every
stage list (`wordStage_roundtrip_cong`), instantiated at
`p0 = 2147473409` with `p0i = 2042615807`.

`NTRUSolveWordG.lean` models the literal word-level recomputation of `G`
from `solve_NTRU_depth0`: `wordMf`, `wordMg`, `wordFp`, `wordNum`,
`wordG`, and `wordRecomputeStep` use `R2_0 = 419348484` and `Q0 = 12289`.
Under the `mp_div` gcd condition, `word_recomputeG_congruence_p0` proves
`p0 | tf*G' - tg*F' - Q0`, matching the modular recomputed-G contract in
`NTRUSolveModular.lean`. The multi-limb `fxr` arrays remain separate.

`NTRUSolveTwiddleGen.lean` models the literal twiddle recurrences from
`mp_mkgm`, `mp_mkigm`, and `mp_mkgmigm`: repeated squaring
(`montSqLoop`, `plainSqLoop`), the initial `mp_R`/`mp_hR` values
(`mpRModel`, `mpHModel`), and the Montgomery sequence (`montSeq`,
`powList`). It proves the plain forward/inverse lists satisfy
`TwiddleInv` (`p0Plain_twiddle_inv`), the generated Montgomery lists
satisfy `TwiddleMont` and `TwiddleInvMont` (`p0TwiddlesForward_mont`,
`p0TwiddlesInverse_mont`), generated twiddles stay in `[0, p0)`
(`p0TwiddlesForward_range`), and the concrete generated lists meet
`wordStage_roundtrip_cong_p0` (`p0GeneratedTwiddles_roundtrip`) using
`p0GPlain = 383167813`, `p0IGPlain = 1083842360`, and
`p0Inv2 = 1073736705`.

`NTRUSolveRevNTT.lean` models the literal `REV10` scatter and the fused
radix-4 butterfly of `mp_NTT`: `revBits` satisfies
`revBits_lt_two_pow`, `revBits_testBit`, and `revBits_involutive`;
`revArray` scatters a twiddle sequence into bit-reversed positions and is
self-inverse (`revArray_involutive`, `revArray_write`). The 4-point block
`fused4Plain`/`fused4Word` uses `mp_add`, `mp_sub`, and `mp_mmul`, and
`fused4Word_cong` proves congruence modulo `p` with the plain block under
the Montgomery twiddle relations. `fusedStagePlain`/`fusedStageWord` lift
this to an `m`-block, four-quarter stage (`fusedStageWord_cong`), and
`fusedStagePlain_eq_layers` identifies the fused block with two radix-2
layers (`layerA`, then `layerB`). The full `logn`-indexed outer loop with
its odd initial stage and final stage reshape, plus AVX2 paths, remain
separate.

`NTRUSolveNTTSchedule.lean` closes the outer-loop schedule gap. It views a
length `m0 * 4^S` buffer as `Arr m d = Fin m -> Fin 4 -> DigitIdx d -> Int`,
where `DigitIdx d` is a tuple of remaining base-4 digits. A fused stage
`fusedStageArrPlain`/`fusedStageArrWord` preserves `(m, d)`;
`reshapeArr` merges the old block index and quarter digit into the next
block index (`m -> 4*m`, `d -> d-1`) using division only by the constant
4; and `runPlain`/`runWord` apply the full `d+1`-stage schedule ending at
the final `d = 0` stage. `run_cong` proves congruence modulo `p` from the
stage-twiddle Montgomery relations. For odd `logn`, `oddInitialPlain` and
`oddInitialWord` model the literal half-buffer radix-2 stage and
`oddInitial_cong` proves its congruence. `mpNTT_even_cong` and
`mpNTT_odd_cong` instantiate the schedule for `logn = 2*S` and
`logn = 2*S+1`. `NTRUSolveNTTConcrete.lean` connects the schedule to the literal twiddle
scatter and flat buffer. `flatIdx`/`decodeIdx` implement the flat-buffer
isomorphism between `Arr m d` and the `uint32_t *a` layout
`FlatArr m d = Fin (m * 4^(d+1)) -> Int`, with both round trips
(`decodeIdx_flatIdx`, `flatIdx_decodeIdx`) and `toArr`/`fromArr`
inverses. `p0ScatteredForward`/`p0ScatteredPlain` apply `revArray` to the
generated twiddle lists, with `p0Scattered_relation`; `p0TwWord`/
`p0TwPlain` extract `gm[i+m]`, `gm[2(i+m)]`, `gm[2(i+m)+1]` and satisfy
`nttTw_relation`. `p0_mpNTT_even_cong`, `p0_mpNTT_odd_cong`, and the flat
versions `p0_mpNTT_even_flat_cong`/`p0_mpNTT_odd_flat_cong` instantiate
the full schedule on concrete twiddles and flat buffers.
`nttTw_indices_lt` bounds all three `gm` lookups for any stage with
`m*4^(d+1)=n`; `RunStagesInRange`, `runStagesInRange_of_invariant`,
`p0_even_stages_in_range`, and `p0_odd_stages_in_range` show every stage
reached from the schedule satisfies the bounds, and
`p0TwWord_eq_scattered`/`p0TwPlain_eq_scattered` remove the zero fallback
at valid stages. The special `logn = 1` two-point path is modeled by
`ntt1Plain`/`ntt1Word`, `ntt1FlatPlain`/`ntt1FlatWord`, and
`p0_mpNTT_log1_cong`.

`NTRUSolveFxrLimbs.lean` models the two-limb (32+32 bit) representation
of the compiled 64-bit `fxr` type: `Fxr`, `raw`, `signedRaw`, `fxrOfNat`,
wrapping scalar operations (`fxrAdd`, `fxrSub`, `fxrNeg`, `fxrDouble`,
`fxrMul2e`) with signed-value theorems, `fxrRoundLimbs_eq_model` tying the
compiled add-and-shift round to `fxrRoundModel`, and the depth-0
downscale conversion `depth0DownscaleArray` (`fxr_of_scaled32` after a
left shift by 22) with signed value `t3[i]*2^22`. Fixed-size array views
(`FxrArray n = Fin n -> Fxr`) model `vectAdd`, `vectNeg`, `vectMul2e`,
`vectAdj`, `fxrRoundArray`, and `fxrRoundDivArray`;
`arrayToList_roundDiv` proves the array quotient map equals
`fxrRoundDivList` on `List.ofFn`, and `fxrRoundDivArray_contract` gives
the pointwise contract matching `fxrBabaiK`. `NTRUSolveFxrMulDiv.lean` formalizes the literal limb-level `fxr_mul`
and 64-step bit-loop `inner_fxr_div`: `fxrMulLimbs` uses the 32-bit-limb
formula and `signedRaw_fxrMulLimbs` proves it computes
`fdiv (x*y) 2^32` under the no-overflow bound; `innerDivRawLoop` models
the literal restoring division loop with `innerDivRawLoop_final` giving
`floor(x*2^32/y)` and the doubled remainder, `innerFxrDivLoopSigned`
matches `innerFxrDivModel`, `innerFxrDivModel_contract` gives the
rounding bound, and `innerFxrRoundDivModel_contract`/
`innerFxrRoundDivArray_contract` connect it to the inner array quotient
path. `NTRUSolveFFTLimbs.lean` models the fused fixed-point FFT arrays:
`fxrOfSigned` re-encodes signed raw values into `Fxr`
(`signedRaw_fxrOfSigned`), `fxrHalf` models `fxr_div2e(_,1)`, `Fxc`
implements Karatsuba `fxcMul` with limb `fxr_mul`, and
`fftButterflyForward`/`fftButterflyInverse` implement the fused
butterflies. `FFTArr`, `fftStageForward`/`fftStageInverse`,
`reshapeFFT`, and `runFFTForward`/`runFFTInverse` model the complete
iterative block schedules. `fxrDivFxr`, `vectDivSelfadj`, `fxcRoundReal`,
`fxcRoundImag`, and `fxcRoundReal_div_eq_innerRoundDiv`/
`fxcRoundImag_div_eq_innerRoundDiv` connect frequency division and
component rounding to `innerFxrRoundDivArray`. `NTRUSolveFFTTable.lean` transcribes the literal 1024-entry `GM_TAB`
fixed-point twiddle table from `kgen_fxp.c` into `gmTabRaw`/`gmTabList`
and instantiates `fftTwForward`, `fftTwInverse`, `fft512Forward`,
`fft512Inverse`, `fft1024Forward`, and `fft1024Inverse`. `NTRUSolveFxrWrap.lean` removes overflow assumptions from the raw
encodings: `wrapSigned64` is the signed interpretation of low 64 bits;
`signedRaw_fxrOfSigned_wrap`, `signedRaw_fxrMulLimbs_wrap`, and
`signedRaw_fxrDivFxr_wrap` prove the wrapped semantics unconditionally;
and `fxcRoundReal_div_eq_innerRoundDiv'`/
`fxcRoundImag_div_eq_innerRoundDiv'` reduce the FFT division/rounding
bridge from four range hypotheses to two quotient-range bounds.

`RatSqrt2Field.lean` begins the concrete quadratic real-field
construction: `Q2 = Rat × Rat` with `q2Mul`, norm `a^2 - 2b^2`, and
inverse from the norm; `rat_sqrt2_irrational` proves 2 is not a rational
square, `q2Norm_ne_zero` and `q2Inv_mul_cancel` give the inverse field
law, and `q2CRing` gives the commutative ring. `RatSqrt2Order.lean` adds the positive-cone predicate `q2Nonneg`, its
first/second-quadrant constructors, `q2Nonneg_zero`, `q2Nonneg_one`,
rational square facts, totality `q2Nonneg_neg_or`, and
`q2Nonneg_ofInt_iff`. `RatSqrt2Closure.lean` adds quadratic-order helper lemmas, full
addition closure `q2Nonneg_add`, the norm identity `q2Norm_mul`, the
sign characterization `q2Nonneg_iff_sign`, multiplication closure
`q2Nonneg_mul`, inverse positivity `q2Inv_nonneg`, and assembles the
concrete `q2OrderedField : OrderedField`. `RatSqrt2Tower.lean` maps
first-tower fixed elements `((a,0),(b,-b))` to `a + b*sqrt(2)` and
constructs `firstTowerRootRealModel : RootRealModel firstTowerConj`.
`RatSqrt2TowerSecond.lean` starts the next tower step: it characterizes
fixed elements of `secondTowerConj = extendRootedConj firstTowerConj`,
decomposes every fixed element as `a + b*s2` with `a,b` fixed in the
first tower, and proves `secondTowerS2_sq` (`s2^2 = 2 + s1`) plus
`firstTowerVal_S1` (`s1` maps to `sqrt(2)`). `OrderedQuadField.lean` and
`QuadOrderedGeneric.lean` construct generic ordered quadratic extensions,
and `OrderedQuadQ2.lean` instantiates `secondOrderedField : OrderedField`
and `secondLinearOrderedField : LinearOrderedField` over
`q2OrderedField` at `a2 = 2 + sqrt(2)` (with `a2_pos`,
`a2_nonsquare_QLF`, and `e2Norm_mul_QLF`); generic antisymmetry
(`linearOrderedField`) and unconditional norm multiplicativity
(`norm_mul_generic`, proved via quadratic conjugation) yield
`linearOrderedFieldAuto`, so further tower extensions need only
positivity and nonsquareness of the radicand. `ThirdTowerField.lean`
proves `a3_pos` and `a3_nonsquare` for `a3 = 2 + s2` over
`secondLinearOrderedField` and instantiates `thirdLinearOrderedField`
and `thirdOrderedField`. It also proves `secondTowerS2_val`,
`a3_eq_two_add_S2`, and defines `thirdTowerConj` with order 16, plus
the concrete fixed generator `thirdTowerS3` satisfying
`thirdTowerS3_fixed` and `thirdTowerS3_sq` (`s3^2 = 2 + s2`).
`ThirdTowerCoords.lean` defines `thirdImagFactor` and proves
`thirdTower_fixed_decomp_explicit`, decomposing every fixed third-tower
element as `a + b*s3` with `a` and `b` fixed in the second tower.
`ThirdTowerRealModel.lean` defines the third valuation and proves its
zero, one, addition, integer, and multiplicative laws, including
`thirdTowerRawVal_embed_decomp`, `thirdTowerRawVal_mul`, and
`thirdTowerVal_mul`, and constructs
`thirdTowerRootRealModel : RootRealModel thirdTowerConj` over
`thirdOrderedField`. `TowerStepGeneric.lean` begins the tower induction
by proving for arbitrary `RootedConj b` that `towerStepS` is fixed
under `extendRootedConj b` and satisfies `towerStepS_sq`
(`s_new^2 = 2 + s_old`). It also proves `towerQ_conj_mul` and that
multiplication by `1 - q` maps fixed elements into the twisted subspace
`v = -conj(v)*q` (`towerOneMinusQ_mul_fixed_twisted`). It also defines
`HasTwistedFactor`, proves `fixed_decomp_of_factor`, proves the
concrete base factor lemma `rootedBase_twisted_factor`, packages it as
`rootedBase_hasFactor : HasTwistedFactor rootedBaseConj`, defines
`HasPlusFactor`, proves `rootedBase_hasPlusFactor`, and packages both as
`rootedBase_hasTowerFactors`. It proves propagation under
`extendRootedConj` (`extend_hasTwistedFactor`, `extend_hasPlusFactor`,
`extend_hasTowerFactors`), iterates it to obtain
`rooted512Conj_hasTowerFactors` and `rooted1024Conj_hasTowerFactors`.
`OrderedTowerInduction.lean` proves the generic ordered-field step
`towerFieldStep` on `TowerFieldState`, carrying generator inequalities
and `2+s`/`2-s` nonsquareness by the quadratic norm identity, and
iterates it over `Rat` through `towerFieldStateIterate`.
`TowerRealBridge.lean` defines `TowerRealBridge b`, with earlier valuation
laws, generator image, positivity/nonsquareness, canonical factor and
plus-factor maps, and fixed-element cancellation of `1±q`; it proves
additivity and fixed-multiplicativity laws for the factor maps.
`TowerRealBridgeStep.lean` proves the successor bridge, its valuation
laws, builds the base bridge over `Rat`, and iterates it to construct
`rooted512RootRealModel : RootRealModel rooted512Conj` and
`rooted1024RootRealModel : RootRealModel rooted1024Conj`.
`SecondTowerRealModel.lean`
defines `secondTowerVal` and constructs
`secondTowerRootRealModel : RootRealModel secondTowerConj`, proving
val_zero, val_one, val_add, val_mul, and val_ofInt. The
`NTRUSolveAVX2NTT.lean` models an eight-lane AVX2 radix-2 NTT block
stage (`avx2StageForward`/`avx2StageInverse`) with lane-wise scalar
equivalence, range preservation, and modular congruence, including `p0`
corollaries. `NTRUSolveFxrBounds.lean` adds input-bound versions of the
Fxr division/rounding bridges (`innerFxrDivFromFxr_eq_model_of_den_ge`,
`fxcRoundReal_div_eq_innerRoundDiv_of_bound`,
`fxcRoundImag_div_eq_innerRoundDiv_of_bound`). `NTRUSolveAVX2Tail.lean`
models the fused forward `mp_NTT8` three-layer tail and proves
`mpNTT8TailWord_cong_p0`. `NTRUSolveAVX2InvTail.lean` models the fused
inverse `mp_iNTT8` three-layer tail and proves `mpINTT8TailWord_cong_p0`
under reduced inputs and in-range twiddles. `NTRUSolveAVX2FFT.lean`
models the four-lane helpers `fxr_mul_x4`, `fxr_sqr_x4`, `fxr_half_x4`,
`fxc_mul_x4`, and `avx2_fxr_div_x4` as `Vec4` operations and all six
AVX2 vector kernels (`avx2VectMulFFT`, `avx2VectAdjFFT`,
`avx2VectMulSelfadjFFT`, `avx2VectDivSelfadjFFT`, `avx2VectNormFFT`,
`avx2VectInvnormFFT`) as block-of-four loops over the paired half arrays.
It proves pointwise equality with the scalar reference loops, signed-raw
lemmas for the lane helpers, and the division-rounding bridge to
`innerFxrRoundDivArray`. `NTRUSolveAVX2FFT4.lean` models the fused
eight-word `fxp_FFT4`/`fxp_iFFT4` lane kernels and proves pointwise
equality with the scalar two-stage reference (`fxpFFT4_eq_scalar`,
`fxpIFFT4_eq_scalar`). `NTRUSolveAVX2FFTFull.lean` formalizes the complete
AVX2 forward/inverse FFT schedules on the flat complex array, with the
four-lane stages, fused tail/head, and `logn < 4` scalar fallback, proving
stage (`flatVectorStageForward_eq_stage`,
`flatVectorStageInverse_eq_stage`), fused-tail/head
(`flatFusedFFT4Tail_eq_stages`, `flatFusedIFFT4Head_eq_stages`), and full
schedule equalities (`avx2VectFFT_eq_scalarFlatFFTForward`,
`avx2VectIFFT_eq_scalarFlatFFTInverse`). `NTRUSolveAVX2Reg.lean` supplies
a register-level 256-bit word model for the add/sub and lane-permutation
intrinsics (`regAddEpi64`, `regSubEpi64`, `regPermute2x128_20`,
`regPermute2x128_31`, `regUnpackLoEpi64`, `regUnpackHiEpi64`,
`regPermute4x64D8`) and proves raw-word pointwise equalities with
`vec4AddC`, `vec4SubC`, `permLo128`, `permHi128`, `unpackLo64`,
`unpackHi64`, and `perm4x64D8`. `NTRUSolveAVX2Mul.lean` models the
signed-32-bit multiply/compare/shift/and intrinsics used by `fxr_mul_x4`
and proves the register-level word sequence `fxrMulX4Word` equals
`fxrMulLimbs` on raw lanes, lifting to `raw_avx2FxrMulX4`. Other
register-level intrinsic sequences remain separate.

For the shift/round limb path, `FixedPoint/ShrRn96.lean` models the
low-96-bit limb output, proves `splitLow96_value` (`limbVal` is
`x mod 2^96`), and proves `shrRn96Model_matches`: the limb-list output
equals `roundShiftEven` applied to the 192-bit limb value modulo
`2^96`. `cRoundIncrement_eq_branch` proves the C round-bit, sticky-bit,
and ties-to-even increment matches the `roundShiftEven` branch logic, and
`roundShiftEven_nat_eq` proves `roundShiftEven n A` equals
`A / 2^n + cRoundIncrement n A` for non-negative integer `A`.
`FixedPoint/ShrRn96Exact.lean` models the exact 32-bit mask and shift
path. `maskSelect_1`, `maskSelect_2`, and `maskSelect_3` prove mask
selection, and `cQ_list_eq_splitLow96` proves the three C quotient limbs
equal `splitLow96 (A / 2^(32*w + bsh))` for `w` in 1, 2, 3.
`cRbExact_eq_bit` and `cStickyExact_eq_indicator` prove the exact C
round-bit and sticky-bit extraction. `cIncExact_eq_roundIncrement`
proves the exact increment equals `cRoundIncrement`, and
`cRoundCarry_eq_splitLow96` proves the carry path equals `splitLow96`
of the quotient plus increment. `u192ShrRn96Ct_eq` composes these
results for 63 <= n <= 110 in the ties-to-even configuration
(`FNDSA_FXP_TIES_UP = 0`). `cIncExactTiesUp_eq` and
`u192ShrRn96CtTiesUp_eq` prove the ties-up configuration
(`FNDSA_FXP_TIES_UP = 1`) for the same range.
`u192ShrRn96Ct_roundShiftEven` and `u192ShrRn96CtTiesUp_roundShiftUp`
connect the exact C routines to the modeled rounded quotients.
`mul96Model_bounds` proves the six multiply output limbs stay below
`2^32`, and `u192MulShrRn96Ct_eq` and `u192MulShrRn96CtTiesUp_eq`
compose multiply with exact rounded shift.
`recipStageFinal_bounds128` proves `0 <= recipStageFinal d y < 2^128`
from the residual and `y` bounds. `fprInvPre_u192_eq` links the compiled
shift output to `fprInvPre`, and `fprInvModel_contract_via_u192` gives
the A1 contract with no extra range hypotheses.
`FixedPoint/CorrectionFlags.lean` proves the compiled branch-update
`d + (up - dn)` equals `fprInvCorrection`; the limb-by-limb borrow loop
for `up` and `dn` remains open.
`FixedPoint/CorrectionScan.lean` proves addition/subtraction scan
invariants and `corrLimbFlags_eq_flags`. `CorrectionLoop.lean` proves
`doubleLimbs_value`, the interleaved loop state invariants, and
`corrLoop_flags_eq` and `corrLoop_mul96_flags_eq` specialized to the
concrete `mul96Model` limbs. `DoubleC.lean` proves `doubleLimbs_eq_C`,
the literal C shift/OR doubling equality. `corrRange_of_bounds` derives the loop range hypotheses from
`X,D < 2^95` and `1 <= D`; `A1Bounds.lean` proves `fprInvPre_bounds` and
`fprInv_corrRange_bounds`, deriving them from the normalized A1 shift
assumptions. `CorrectionClosed.lean` completes the limb decomposition
and proves `fprInv_compiled_correction_flags` and
`fprInv_compiled_correction_value` for the compiled correction loop.
`A1Compiled.lean` composes these with the exact shift equality into
`fprInv_compiled_A1_contract`.

## 6. Key validation gap and 60,000-key experiment

ePrint 2026/2431 notes that the FIPS 206 black-box key-generation validator
(ePrint 2026/954) does not check the gamma thresholds. We built a
Falcon-FxP-M4 tree with `BACKEND=fxp32.64 GAMMA=0` and harness
`experiments/gamma_gap/gamma_gap.c`, which generates unfiltered keys, runs
the four gamma checks post hoc, verifies the NTRU equation, and signs and
verifies a message with the 32.64 implementation.

Results (`artifacts/gamma_gap_summary.json`):

| Parameter set | Keys | All gamma pass | Any fail | NTRU fail | Verify fail |
|---|---:|---:|---:|---:|---:|
| Falcon-512 | 50,000 | 66.01% | 16,995 | 0 | 0 |
| Falcon-1024 tuple B | 10,000 | 71.94% | 2,806 | 0 | 0 |

Failure counts:

- Falcon-512: gamma_fg 6,688; alpha_hybrid 11,299; gamma_FG 694; gamma_root 12.
- Falcon-1024: gamma_fg 2,714; alpha_hybrid 98; gamma_FG 4; gamma_root 29.

Maxima and conservative raw envelopes:

| Metric | Falcon-512 max | Falcon-1024 max |
|---|---:|---:|
| max f/g FFT norm | 347.35 (threshold 255) | 388.03 (threshold 256) |
| max alpha_hybrid^2 ratio | 54.46 (threshold 16) | 75.10 (threshold 42.64) |
| max F/G FFT norm | 5,576.99 (threshold 3,500) | 8,263.19 (threshold 7,365) |
| max root norm | 25.50 (threshold 24) | 36.31 (threshold 32) |
| max raw envelope log2 | 85.62 (G10) | 87.01 (target) |
| margin below 2^95 | 9.38 bits | 7.99 bits |

Observed maximum budgets are only m=9 (fg), m=20 (Djj), m=13 (FG), m=5-6
(root). All observed keys fit 32.64. The public NIST `falcon-validation`
Python code contains no gamma checks. Thus the gap is a conformance and
assurance gap: validation does not enforce the gamma hypothesis, and a
proof that relies on gamma cannot assume validation. We did not observe an
actual 32.64 wrap. All 60,000 keys satisfy the validator infinity-norm
check `||(F,G)||_inf <= 127`; `FixedPoint/GammaBoundary.lean` proves that
this check gives `|F_hat| <= 127n`, so the scale-first/coefficient-domain
target envelope is at most `127n^2` (33,292,288 for n=512; 133,169,152 for
n=1024), below `2^31`, hence representable in 32.64. The multiply-first
order still overflows under the same validator bound
(`validator_multiply_first_overflows_512/1024`). For the FFT-domain root
value, `ValidatorRootBound.lean` uses the NTRU determinant identity
`q^2 <= (|f_hat|^2+|g_hat|^2)(|F_hat|^2+|G_hat|^2)` to prove the root raw
value stays below `2^95` under the validator checks
(`validator_root_fits_512/1024`). The infinity-norm-only determinant argument
gives only the Djj upper bound `Djj <= |F_hat|^2+|G_hat|^2 <= 4*(127n)^2`,
whose raw value exceeds `2^95` at both degrees
(`validator_djj_bound_exceeds_512/1024`). The validator Gram-Schmidt check is
stronger: the average `T = (1/n) sum_k q^2/rt3_k <= 16823`, computed from
`(f,g)` by `check_ortho_norm`, forces each term to be at most `n*16823`, so
raw Djj is below `n*16823*2^64` (about `2^87.04` for n=512 and `2^88.04`
for n=1024), leaving at least 7.96 and 6.96 bits below `2^95` without
reducedness or a gamma_hybrid lower check. This ordered-field implication is
formalized in `ValidatorDjjGS.lean` (`validator_gs_512_implies_djj`,
`validator_gs_1024_implies_djj`, and scaled integer corollaries), and
`artifacts/djj_gs_bound_check.json` verifies the validator average formula
on a real Falcon-512 key (`15151.68 <= 16823`, max term `103689.63 <=
8613376`, raw Djj bound `2^87.04`). `ValidatorDjjReduced.lean` still supplies
a sharper coefficient-orthogonal argument under the reducedness projection
bound
`2*|<b2,b1>| <= ||b1||^2`: `reduced_b2_norm_bound` proves
`||b2||^2 <= 21029`, and `reduced_djj_bound_512/1024` show raw Djj below
`2^95` at both degrees. `nonreduced_norm_compatible_witness` and
`nonreduced_polynomial_witness` show the other norm checks do not imply
reducedness: the constant NTRU solution `f=-88, g=-87, F=119, G=-22` has
determinant 12289, `||b1||^2=15313`, infinity norm at most 127, and
`||b2^*||^2 <=16823`, but projection inner product `-8558` violates the
reducedness bound; the degree-1 polynomial solution
`f=[-74,-73], g=[-73], F=[69,-98], G=[-98]` has exact NTRU equation,
infinity norm 98, `||b1||^2=16134`, and projection inner product `9202`.
Both witnesses have large `rt3` and do not themselves overflow Djj.
`experiments/djj_witness/search.py` found an explicit n=512 coefficient
pair with `f=(x-1)^8`, `g=1+(x-1)q mod (x^n+1)` (seed 8),
`b1sq=13115` in the Gram-Schmidt range, and `rt3=4.63e-4` below the
overflow threshold `q^2/2^31=0.0703`; its Djj upper bound is about
`2^102.3` raw. A lattice check (fpylll LLL plus a QR orthogonal-projection
bound) shows this seed-8 pair has minimum solution Euclidean norm at least
`1.17e16`, far above the maximum `4064` for coefficients at most 127, so
it has no small NTRU solution. `artifacts/djj_witness_nearmiss.json`
records a stronger near-miss: `f=(x-1)^6`, sparse `g`, `b1sq=11573`,
`rt3=0.069875` just below the overflow threshold `0.070323`, and an
actual LLL/Babai NTRU solution `(F,G)` with `max|F|=251`, `max|G|=81`,
exact NTRU equation, and solution norm about 3072. It fails the validator
infinity-norm check `<=127`, and its validator Gram-Schmidt average is
`9.20e6 > 16823` (`artifacts/djj_gs_bound_check.json`), so it is not a
validator-accepted overflow witness. Because the Gram-Schmidt check forces
every root term at least `q^2/(n*16823)`, a validator-accepted Djj overflow
witness cannot exist. The exact root evaluation and coefficient Parseval
sum are formalized in `CyclotomicParseval.lean`, and the harmonic
reciprocal/order implication is formalized through the explicit
`RootRealModel` interface in `ValidatorGSRootLink.lean`; only a concrete
core-Lean instance of that interface remains open. The nearest-integer Reduce projection step is
modeled by `reduceQuot` and `reduceInner`, and
`reduceInner_projection_bound` proves the projection bound; the Reduce
termination condition `k = 0` is formalized by
`reduceQuot_zero_projection_bound`, and `reduce_agreement_projection_bound`
packages both branches. `ValidatorReduceVec.lean` models the fueled Reduce
loop on coefficient vectors (`dot`, `vecSubMul`, `reduceVecStep`,
`reduceVecLoop`) and proves the projection bound at the vector and loop
level (`dot_vecSubMul`, `reduceVecStep_projection_bound`,
`reduceVecLoop_stop_projection_bound`, `reduceVecLoop_is_reduction`), so
every fueled loop output is a sequence of subtractions `vecSubMul k b1 b2`.
`ValidatorNTRUVec.lean` connects
this to actual polynomial coefficient lists `f,g,F,G`: `b1Vec`, `b2Vec`,
`dot_b1_b2`, `dot_b1_b1`, and `reduceFGStep_projection_bound` prove the
projection bound for the coefficient-level Reduce step `F' = F - k f`,
`G' = G - k g`. `ValidatorReduceAgreement.lean` proves that this Reduce
step preserves the NTRU equation in any ring evaluation model:
`ringEval_vecSubMul` and `ringEval_ntru_preserved` show
`f.G' - g.F' = f.G - g.F`. The full fueled coefficient-pair Reduce loop is
defined by `reduceFGQuot`, `reduceFGStep`, and `reduceFGLoop`;
`reduceFGLoop_is_reduction` proves its output is `(F - k f, G - k g)` for
some integer `k`, `reduceFGLoop_ntru_preserved` proves the loop preserves
the NTRU equation in any ring evaluation, and
`reduceFGLoop_stop_projection_bound` connects the loop stopping condition
back to the Djj projection bound, and
`reduceFGLoop_reduced_norm_bound` composes the stop condition with the
Gram-Schmidt bounds and orthogonal decomposition to prove
`||b2||^2 <= 21029` at the loop output. `ValidatorOrthDecomp.lean` derives
the orthogonal decomposition from coefficient-list algebra:
`orthVec b1 b2 = ||b1||^2 b2 - <b2,b1> b1`, `orthVec_decomp` proves
`||b1||^4 ||b2||^2 = ||b1||^2 <b2,b1>^2 + ||w||^2`,
`reduced_b2_norm_bound_orth` proves `||b2||^2 <= 21029` from the scaled
Gram-Schmidt bound, and `reduceFGLoop_orth_norm_bound` applies it to the
fueled Reduce loop output. The exact validator threshold
`1.17^2 * 12289 < 16823` is formalized by `validator_gs_threshold`,
`scaled_gs_bound_of_validator_threshold` derives the rounded scaled bound
from it, and `reduceFGLoop_validator_orth_norm_bound` applies the
exact-threshold version directly to the loop output. The end-to-end
bounds `reduceFGLoop_validator_djj_bound_512/1024` compose the exact
validator threshold, loop stop condition, FFT bound hypothesis, and NTRU
determinant to conclude raw Djj below `2^95` for both degrees.
`FFTCauchy.lean` derives coefficient/FFT Cauchy-Schwarz bounds from
integer list algebra (`dotList_cauchy`, `sumAbs_sq_le`,
`fft_component_sq_le`, `fft_complex_norm_bound`, `fft_sFG_bound`),
`reduceFGLoop_validator_djj_bound_factor2_512/1024` still keep raw Djj
below `2^95` with the factor-2 complex norm bound, and
`reduceFGLoop_validator_djj_bound_components` discharges the FFT bound
hypothesis directly from component-list bounds on the loop output, and
`fft_sFG_bound_512/1024` instantiates the factor-2 bound at both FIPS
degrees. Independently, the validator Gram-Schmidt average directly implies
pointwise Djj safety (`ValidatorDjjGS.lean`,
`validator_gs_512_implies_djj`, `validator_gs_1024_implies_djj`), so no
NTRUSolve agreement alignment is needed for the Djj range bound.

## 7. Limitations and open problems

1. A1 compiled entry, A2 positive-domain entry, the A3 limb-level bridges, and the compiled A3 entry equalities for both rounding configurations are proved; the standalone limb-level signed theorems still carry a `Representable 96` hypothesis, which the compiled entry theorems discharge.
2. Multi-stage FFT certificate beyond one stage and the quoted bound A4.
3. Full-chain `Safe5` for target/Newton pairs outside the proved
   parameterized frontier (`0 <= D <= 2^64`, `12*D + 1 <= 2^62`,
   instantiated to `D = 2^58`), or other Newton bases, and composition with
   key generation and tree stages.
4. Concrete core-Lean instance of the ordered-field interface for the
   harmonic validator average. `CyclotomicConj.lean` and
   `CyclotomicParseval.lean` formalize exact tower conjugation, roots of
   `x^n+1`, unit root norms, vanishment of nonzero power sums, and the exact
   Parseval identity `sum_k (|f(zeta_k)|^2+|g(zeta_k)|^2) =
   n * (sum f_i^2 + sum g_i^2)` at n=512/1024.
   `ValidatorGSRootLink.lean` defines `OrderedField`, `RootRealModel`,
   `harmonicTerm`, `harmonicSum`, and proves
   `validator_check_ortho_512/1024_djj_fits` through that interface;
   the concrete base, first-tower, and second-tower instances are
   `baseRootRealModel`, `firstTowerRootRealModel`, and
   `secondTowerRootRealModel`; concrete FIPS-degree instances are
   `rooted512RootRealModel` and `rooted1024RootRealModel`. For NTRUSolve, `NTRUSolveRecursion.lean` formalizes the
   algebraic degree-doubling lift and Reduce recursion
   (`lift_preserves`, `reduce_preserves`, `SolveChain.ntru_solution`) and
   instantiates the 128 -> 256 -> 512 recursion on the concrete cyclotomic
   tower (`NTRUSolveTower.lean`, `tower512_two_level_output`,
   `tower512_full_chain`), and `NTRUSolveCompiled.lean` covers depth-0
   polynomial Reduce, modulus `p0`, coefficient bounds, and
   congruence-to-integer recovery at 512 and 1024; `NTRUSolveFXR.lean` supplies the
   `fxr_round` and `fxr_div` rounding contracts, including the composed
   rounded-quotient bound, coefficientwise quotient list, and recomputed-G
   identity; `NTRUSolveNTT.lean` supplies the frequency-domain
   numerator/denominator identity at 512 and 1024;
   `NTRUSolvePipeline.lean` composes these with FXR quotient Reduce and
   depth-0 recovery, and `NTRUSolveModular.lean` proves modular butterfly
   invertibility and recomputed-G congruence; `NTRUSolveNTTArray.lean`
   formalizes the recursive modular butterfly stage and network round trip;
   `NTRUSolveWordArith.lean` covers literal `mp_set`, `mp_add`, `mp_sub`,
   `mp_half`, Montgomery `mp_mmul`, and the 62-step bit-loop `mp_div`;
   `NTRUSolveWordStage.lean` links word butterflies to the abstract NTT
   stage, `NTRUSolveWordG.lean` proves the literal word recomputed-G
   congruence at `p0`, and `NTRUSolveTwiddleGen.lean` models the literal
   repeated-squaring and Montgomery twiddle recurrences at `p0`;
   `NTRUSolveFxrLimbs.lean` models the two-limb `fxr` representation,
   wrapping scalar operations, round, depth-0 downscale conversion, and
   fixed-size array views linked to `fxrRoundDivList`;
   `NTRUSolveRevNTT.lean` models the `revBits`/`revArray` scatter and the
   fused 4-point word block plus two-layer stage congruence. The full
   `logn` outer-loop schedule is modeled in `NTRUSolveNTTSchedule.lean`
   (`run_cong`, `mpNTT_even_cong`, `mpNTT_odd_cong`);
   `NTRUSolveNTTConcrete.lean` supplies the concrete `revArray` twiddle
   lookup, `gm[i+m]` stage extraction, and flat-buffer isomorphism
   (`p0_mpNTT_even_flat_cong`, `p0_mpNTT_odd_flat_cong`), stage-index
   bounds and no-fallback valid stages (`runStagesInRange_of_invariant`,
   `p0TwWord_eq_scattered`), and the `logn = 1` path
   (`p0_mpNTT_log1_cong`); `NTRUSolveFxrMulDiv.lean` supplies the literal
   limb `fxr_mul` and bit-loop `inner_fxr_div` models connected to the
   inner array quotient path (`signedRaw_fxrMulLimbs`,
   `innerDivRawLoop_final`, `innerFxrRoundDivArray_contract`);
   `NTRUSolveFFTLimbs.lean` supplies Karatsuba `fxcMul`, fused forward/
   inverse FFT arrays, full iterative schedules, and frequency-division
   rounding to `innerFxrRoundDivArray`; `NTRUSolveFFTTable.lean`
   instantiates the literal 1024-entry `GM_TAB` table and the 512/1024
   FFT forward/inverse schedules; `NTRUSolveFxrWrap.lean` proves
   unconditional wrapping for `fxrOfSigned`/`fxrDivFxr` and reduces the
   FFT division/rounding bridge to two quotient-range bounds;
   `RatSqrt2Field.lean` supplies the concrete field arithmetic of
   `Q(sqrt(2))` with the irrationality of sqrt(2);
   `RatSqrt2Order.lean` supplies the positive cone, totality, and integer
   positivity; `RatSqrt2Closure.lean` supplies additive/multiplicative
   closure, inverse positivity, and the concrete `q2OrderedField`;
   `RatSqrt2Tower.lean` maps first-tower fixed elements into Q(sqrt(2))
   as `firstTowerRootRealModel`; `RatSqrt2TowerSecond.lean` characterizes
   second-tower fixed coordinates and proves `s2^2 = 2 + s1`;
   `OrderedQuadField.lean`, `QuadOrderedGeneric.lean`, and
   `OrderedQuadQ2.lean` construct the concrete `secondOrderedField` and
   `secondLinearOrderedField` over `q2OrderedField`;
   `SecondTowerRealModel.lean` constructs
   `secondTowerRootRealModel : RootRealModel secondTowerConj`; the third
   tower fixed coordinates and valuation are modeled, and
   `rooted512RootRealModel`/`rooted1024RootRealModel` give the FIPS-degree
   instances. The full semantic `avx2_vect_FFT` and `avx2_vect_iFFT`
   schedules are proved equal to the scalar flat schedules in
   `NTRUSolveAVX2FFTFull.lean`, and the add/sub and lane-permutation
   register intrinsics are linked to the semantic lane operations in
   `NTRUSolveAVX2Reg.lean`, plus the `fxr_mul_x4` signed-32-bit
   multiply/compare/shift path in `NTRUSolveAVX2Mul.lean`; remaining
   `fxr_sqr_x4` is proved equal to `fxrSqrLimbs`, `fxc_mul_x4` is proved
   at register level, `fxr_half_x4` is proved equal to `fxrHalf` with an
   explicit boundary condition; `avx2_fxr_div_x4` is proved equal to
   `innerFxrDivModel` modulo `B64`. The target order and FFT-domain root value are proved
   safe under the validator infinity-norm check, and the FFT
   coefficient-to-component bound is formalized and connected to the raw
   target theorem. The validator Gram-Schmidt average is formalized over an
   ordered-field model of the root terms in `ValidatorDjjGS.lean`: it forces
   every term below `n*16823` and raw Djj below `n*16823*2^64 < 2^95`
   (`validator_gs_512/1024_implies_djj`), so no reducedness assumption or
   gamma lower check is needed for Djj range safety.
   `artifacts/djj_gs_bound_check.json` verifies the `check_ortho_norm`
   average on a real Falcon-512 key. Adding the gamma_hybrid lower check
   gives the sharper bound (`validator_djj_fits_with_gamma_512/1024`), and
   the Gram-Schmidt/reducedness bound gives `||b2||^2 <= 21029` and raw Djj
   below `2^95` (`reduced_djj_bound_512/1024`); concrete non-reduced
   constant and degree-1 polynomial NTRU solutions
   (`nonreduced_norm_compatible_witness`, `nonreduced_polynomial_witness`)
   show the other norm checks do not imply the projection bound.
   `artifacts/djj_witness_candidate.json` and
   `artifacts/djj_witness_nearmiss.json` record small-`rt3` coefficient pairs
   found by lattice search; the near-miss has `rt3=0.069875`,
   `max|F|=251`, `max|G|=81` and validator Gram-Schmidt average `9.20e6`,
   so it fails the validator checks. The coefficient-pair Reduce loop preserves
   the NTRU equation and yields `||b2||^2 <= 21029` at a zero-quotient stop
   (`reduceFGLoop_is_reduction`, `reduceFGLoop_ntru_preserved`,
   `reduceFGLoop_validator_djj_bound_components`), and `FFTCauchy.lean`
   derives the coefficient/FFT Cauchy-Schwarz bounds. The polynomial-to-FFT NTRU
   evaluation identity is formalized ring-generically (`ring_ntru_eval_eq`)
   and in a Gaussian-integer model (`ntru_eval_eq`), with a concrete
   Gaussian-integer instance `ntru_eval_eq_gaussian_i` at `z = i` (`n = 2`)
   a concrete FIPS-degree prime-field root instance
   `ntru_eval_eq_fp512/1024` in `F_18433`, and a concrete FIPS-degree
   complex-number instance via the cyclotomic tower
   `ntru_eval_eq_complex512/1024`. The exact target-scale boundary
   (`n * gamma_FG <= 2^31 - 1`
   for scale-first/coefficient-domain fit, `n * 12288 * gamma_FG > 2^31`
   for multiply-first overflow) is formalized.
5. Bridge theorem between Garg's absolute centre error and Hwang's
   tail-checked leaf perturbations.
6. Compiler-induced timing side channels and branchless assembly (explicitly
   open in ePrint 2026/2902).

## 8. Complete-chain theorem statement (summary)

In `FixedPoint/Chain.lean`, a `State5` holds five raw Q64-intended lanes.
`completePinnedChainSteps F x invSigma wr wi z0 b` is the concrete list:
scale-first target steps (`divQRaw`, multiply by F), FFT butterfly with
twiddle `(wr,wi)`, Newton reciprocal step with x, concrete two-step
`sqrtNewtonModel`, multiply by `invSigma`, and SamplerZ integer output.
`Safe5 w s steps` means every intermediate state has all five lanes in the
signed w-bit range. The proved theorem is:

```
theorem completePinnedChain_width_independent
  (hs96  : Safe5 96  s (completePinnedChainSteps ...))
  (hs128 : Safe5 128 s (completePinnedChainSteps ...)) :
  runWrapped5 96  (completePinnedChainSteps ...) s =
  runWrapped5 128 (completePinnedChainSteps ...) s
```

The certificate establishes range representability for the component
envelopes (target, tree, butterfly, sampler). Three continuous box traces
now discharge `Safe5` symbolically:

- `IntervalBridge.lean`: F=2^64, b=false, input c0 in [20000,40000],
  `full_chain_step_safe5_96/128` and `full_chain_box_width_independent`.
- `SecondTrace.lean`: F=3500*2^64, b=false, same input box,
  `second_trace_safe5_96/128` and `second_trace_width_independent`.
- `ThirdTrace.lean`: F=7365*2^64 (Falcon-1024), b=true, same input box,
  target intermediate [14730,22095], sampler output c0 in
  [2^56+19,2^64+19], with `third_trace_safe5_96/128` and
  `third_trace_width_independent`.

`GeneralTrace.lean` extends this to `general_trace_safe5_96/128` and
`general_trace_width_independent` for every F = f * 2^64 with 0 <= f and
3*f <= 2^62 and every sampler branch b. `GeneralTraceArbitrary.lean`
further proves `arbitrary_trace_safe5_96/128` and
`arbitrary_trace_width_independent` for arbitrary non-negative F with
`mulQ64 3 F <= 2^62`. `GeneralTraceParams.lean` further proves
`param_trace_safe5_96/128` and `param_trace_width_independent` for
arbitrary `invSigma` with `0 <= invSigma <= 2^58`, arbitrary sampler `z0`
in [0, 18], and arbitrary sampler branch `b`. `GeneralTraceTwiddle.lean`
also allows arbitrary butterfly twiddle `(wr, wi)` with `|wr| <= 2^64` and
`|wi| <= 2^64`, and `GeneralTraceNewton.lean` allows the Newton base `x`
in `[2^64, 2^67 + 1]`, `GeneralTraceWide.lean` widens the target bound to
`mulQ64 3 F <= 2^63` with Newton base in `[2^64, 2^66]`, and
`GeneralTraceMax.lean` widens it to `mulQ64 3 F <= 2^64` with Newton base in
`[2^64, 2^65]`, `GeneralTraceMax2.lean` reaches
`mulQ64 3 F <= 2^65` at `x = 2^64`, `GeneralTraceFrontier.lean` packages
the parameterized frontier `mulQ64 Xmax Ymax <= twoRaw`, and
`GeneralTraceExt.lean` extends it to `mulQ64 Xmax Ymax <= twoRaw + 2^19`,
`GeneralTraceExtWide.lean` to `mulQ64 Xmax Ymax <= twoRaw + 2^31`, and
`GeneralTraceExtParam.lean` parameterizes `D` with `0 <= D <= 2^64` and
`12*D + 1 <= 2^62`, instantiated to `D = 2^58`.
`GammaBoundary.lean`
proves the exact target-scale gamma boundary and the validator target
bound; `ValidatorRootBound.lean` proves the validator root bound and the
conditional Djj bound under the gamma_hybrid lower check; and
`NTRUFFTRing.lean` proves the ring-generic polynomial-to-FFT NTRU
evaluation identity. Linking the general certificate envelopes to `Safe5`
for parameters outside these bounds remains open.

## 9. Reproducibility

```sh
cd ~/Desktop/fn-dsa-verification
make audit      # precision, range, bridge, certificates, gamma summary
make lean       # 210-job Lean build
make visualize  # refresh progress.html
make test-c     # C self-tests for fixed-point-c, c-fn-dsa-fx32.64, Falcon-FxP-M4
```

Key artifacts: `artifacts/precision_audit.json`,
`artifacts/range_audit.json`, `artifacts/bridge_numbers.json`,
`artifacts/range_certificate_target.json`,
`artifacts/range_certificate_components.json`,
`artifacts/range_certificate_full.json`,
`artifacts/gamma_gap_summary.json`, `artifacts/lean_build.log`.

## References

- ePrint 2026/1531: De Almeida Braga, Fouque, Lachguel, Prest, Towards a
  Secure Fixed-Point Implementation of the Falcon Signature Scheme.
- ePrint 2026/2902: Hwang, Bounds of Falcon's Fast Fourier Sampler with
  Fixed-Point Arithmetic.
- ePrint 2026/3113: Garg, It Works in Practice, But Does It Work in Theory?
  An Audit of Lattice-Based Signatures.
- ePrint 2026/2431: Halmans, Kumar, Gueneysu, Flying, Not Floating: Precise
  Fixed-Point Falcon on Embedded Processors.
- ePrint 2026/954: Bros, Celi, Ciadoux, Perlner, Black-box validation of
  Falcon key generation under numerical instability.
- NIST pqc-forum, New plan for FN-DSA, 28 Sep 2026.
