# Project status

## Objective

Solo, low-resource research program in post-quantum cryptography. One chosen
path:

**Certified fixed-point FN-DSA (FIPS 206): machine-checked precision, range
safety, format equivalence, and validation for the fixed-point signing path.**

## Work done (2026-12-24)

- Workspace created at `~/Desktop/fn-dsa-verification` with papers, notes,
  code clones, Lean project, scripts, artifacts, draft.
- Key papers downloaded and read/audited: ePrint 2026/1531, 2902, 3113, 2431,
  954, 1915, 1239; NIST pqc-forum "New plan for FN-DSA" thread; NIST IR 8547 /
  954 validator details.
- Public implementations built with gcc and self-tested (exit 0):
  - `fixed-point-c` (Type 1 64.64 C prototype)
  - `c-fn-dsa-fx32.64` (32.64 C implementation)
  - `Falcon-FxP-M4` (32.64 Cortex-M4/native project)
  - `fxp-falcon-py` unit tests pass (45 passed).
- Exact-arithmetic audit scripts written and run:
  - `src/precision_audit.py`: reproduces all rows of Garg 2026/3113 Table 4;
    quantifies the 93-fractional-bit coarse requirement vs 64.64 gap.
  - `src/range_audit.py`: reproduces 2026/2431 key/target-order integer
    budgets exactly; explains scale-first vs coefficient-domain gap.
- Lean 4.36 core project built with no Mathlib (`lean/FixedPoint/Basic.lean`):
  - machine-checked rounding error bound for ties-up Q*.64 multiplication;
  - representable-integer survival under signed wrapping;
  - width-independence theorem for 32.64 vs 64.64 multiplication outputs.
- First technical report draft written (`draft/working-paper-01.md`), plus
  literature/gap review, research plan, first observations, and bridge
  open-question notes.
- Gamma-validation gap experiment run (`experiments/gamma_gap/`):
  - Falcon-512: 5,000 unfiltered keys, 32.9% fail at least one gamma check,
    all pass NTRU and verify; all-pass 67.1% vs reported 66.0%.
  - Falcon-1024: 500 unfiltered keys, 28.2% fail at least one gamma check,
    all pass NTRU and verify; all-pass 71.8% vs reported 72.3%.
  - NIST `falcon-validation` Python code contains no gamma checks.
  - Nuance: observed violations fit within 32.64's 10-bit integer headroom;
    no wrap-around observed, so this is a conformance/assurance gap so far.
- Lean extended with `FixedPoint/Target.lean`: exact-machine-checked
  multiply-first overflow and scale-first/coefficient-domain fit facts for
  both degrees; `FixedPoint/FFT.lean` adds a radix-2 butterfly model with
  fused twiddle-multiply error and width-independence theorems.
- `src/certifying_range.py` implements an interval range analyzer with an
  independent certificate self-check; `artifacts/range_certificate_target.json`
  certifies multiply-first overflows while scale-first and coefficient-domain
  target orders fit 32.64.
- `src/certifying_components.py` adds certified envelopes for a radix-2 FFT
  butterfly, LDL reciprocal and square-root ranges, and SamplerZ integer
  output; `artifacts/range_certificate_components.json` self-checks PASS.
- `FixedPoint/Sampler.lean` proves the SamplerZ support bound
  (-18..19) and width-independence of the integer output.
- `FixedPoint/Recip.lean` adds the Newton reciprocal step model and its
  width-independence theorem. `FixedPoint/Trace.lean` adds the generic
  pinned-chain Safe/runWrapped/runExact width-equivalence theorem.
  `FixedPoint/Chain.lean` instantiates it for scale-first target,
  coefficient-domain target, Newton reciprocal, leaf sqrt*sqrt-inv-sigma
  chains, a concatenated `pinnedSigningFragmentSteps`, and a complete
  five-lane `completePinnedChainSteps` including target, FFT butterfly,
  Newton reciprocal, leaf sqrt/sigma, and SamplerZ integer output with
  `completePinnedChain_width_independent`.
- Lean now builds 32 jobs and includes: `FixedPoint/Contracts.lean`
  (explicit A1-A5 contracts and ideal benchmark theorems);
  `FixedPoint/TraceCheck.lean` (safe5 witnesses); `FixedPoint/IntervalBridge.lean`
  (continuous box trace from `chain0` through `chain1`, `chain3`, `recipOut`,
  `sqrtOut`, `invSigmaOut` to `samplerFinal` for F=2^64, with
  `full_chain_step_safe5_96/128` and `full_chain_box_width_independent`);
  `FixedPoint/SecondTrace.lean` (second continuous trace for upper target
  multiplier F=3500*2^64 with `second_trace_safe5_96/128` and
  `second_trace_width_independent`); `FixedPoint/ThirdTrace.lean`
  (third continuous trace for Falcon-1024 multiplier F=7365*2^64 and
  sampler branch b=true, with `third_trace_safe5_96`,
  `third_trace_safe5_128`, and `third_trace_width_independent` over the
  same t3_0 input box); `FixedPoint/InvCorrection.lean`
  (`fprInvCorrection` model and universal 1-ULP contract preservation
  `fprInvCorrection_preserves_contract`); and `FixedPoint/NewtonRecip.lean`
  (`recipNewtonStep`, `recipNewtonIter`; exact residual-squaring identity
  `recipNewtonIter_residual`, iterate residual bound
  `recipNewtonIter_residual_stays`, `recipNewtonStep_error_reduction`,
  `mulQ64_error_bound`, `newtonRecipStep_round_decomp`,
  `newtonRecipStep_residual_bounds`, `newtonRecipStep_contracts_pos`,
  `newtonRecipStep_contracts_neg`, `newtonRecipStep_small`,
  `newtonRecipStep_bound_strong`, and `newtonRecipIter_residual_bound`);
  `FixedPoint/RecipSchedule.lean` formalizes the compiled `fxp_recip_fast`
  variable-precision schedule (32-bit seed and two 32-bit steps with mod-2^32
  word ops, 64-bit high-word step, 96-bit final step) and proves
  `recipStage64_decomp`, `recipStageFinal_decomp`, `recipNewtonScaled_residual`,
  and `recipStageFinal_residual`: the final compiled stage satisfies the
  scaled Newton residual-square identity
  `T^2 - d*(r*2^94) = (T - d*y)^2 + d*(y*rem1 + rem2*2^32)` with explicit
  truncation remainders. `recipRem1_bounds` and `recipRem2_bounds` prove
  exact universal bounds `0 <= rem1 < 2^32` and `0 <= rem2 < 2^62`.
  `recipStageFinal_error_bounds` bounds the final truncation error by
  `2^95 + 2^94` for non-negative 63-bit y, and
  `fxpRecipFastR_residual_bounds` packages the full-schedule residual
  identity with that error bound. `u32_bounds`/`u64_bounds` and
  `recipStage32_bounds`/`recipStage32_y64_bounds`/`recipStage64_bounds`
  prove the 32-bit and 64-bit word ranges on normalized inputs, and
  `fxpRecipFastR_residual_bounds64` removes the remaining range hypothesis
  with a `2^96 + 2^94` final truncation-error bound. `FixedPoint/SeedBound.lean`
  proves `recipSeed31_eq_affine` (the non-wrapped affine floor expression on
  normalized words) and `recipSeed31_residual_bound`:
  `|d * recipSeed31 d - 2^63| <= 2^59` for `2^31 <= d < 2^32`.
  `FixedPoint/BitStep32.lean` models the first 32-bit update
  `step32W` and proves `step32W_self_contract`: starting from
  `recipSeed31 d`, the first updated word satisfies
  `|d * step32W d (recipSeed31 d) - 2^62| <= 2^55`.
  `step32W_residual_decomp` gives the exact squared-residual plus
  truncation-remainder identity. `FixedPoint/BitStep32Second.lean` proves
  `step32V_residual_decomp` and `step32V_contract` (`|d*v - 2^60| <= 2^47`
  from `|d*w - 2^62| <= 2^55`), composes the seed and both updates in
  `step32V_after_seed_contract`, and proves the exact word-level bridge
  `recipStage32_eq_step32Z` on normalized inputs. It also proves the
  conditional exact-stage residual bound
  `recipStage32_residual_bound_of_nowrap` (`<= 2^50` when the final 8x
  shift does not wrap). `experiments/newton_check/exhaustive_stage32.c`
  exhaustively checks all 2^31 normalized 32-bit divisors: 0 wraps, max
  8v = 4,294,915,872 < 2^32 (margin 51,424 at d=0x80000000), max seed
  residual 542,551,300,454,219,526 < 2^59, and max stage residual
  110,464,389,148,352 < 2^50. Tightened Lean bounds prove seed error
  `<= 31*2^54`, first update `<= 2^54`, second update `<= 2^45`, and
  `recipStage32_shift_no_wrap_high` for `d >= 2^31 + 2^17`. The lower
  window is proved by negative residual bounds `-2^58` (seed), `-2^51`
  (first update), and `-2^37` (second update) via
  `recipSeed31_residual_lower_window`, `step32W_residual_lower_window`,
  `step32V_residual_lower_window`, and
  `recipStage32_shift_no_wrap_low`. Therefore
  `recipStage32_shift_no_wrap` proves no wrap for every normalized divisor
  and `recipStage32_residual_bound_exact` proves
  `|d * recipStage32 d - 2^63| <= 2^50` without extra range hypotheses.
  `FixedPoint/Stage64Prop.lean` propagates this through the 64-bit stage:
  `recipStage64_input_residual` bounds the 64-bit input residual by
  `2^115`; `recipStage64_output_residual` squares it to bound
  `|d64 * recipStage64 d64 y - 2^126| <= 2^103`;
  `recipStage64_after_stage32_residual` composes the two;
  `recipStageFinal_input_residual` lifts to the full 96-bit divisor and
  bounds `|d96 * y3 - 2^158| <= 2^136`. Tighter versions using the
  `2^45` second-update bound prove `recipStage32_residual_bound_48`
  (`<= 2^48`), `recipStage64_input_residual_tight` (`<= 2^113`),
  `recipStage64_output_residual_tight` (`<= 2^99`), and
  `recipStageFinal_input_residual_tight` (`<= 2^132`). A second tightening
  uses non-power constants: `recipStage64_input_residual_tight2`
  (`<= 2^112 + 2^96`), `recipStage64_output_residual_tight2`
  (`<= 2^96 + 2^83`), and `recipStageFinal_input_residual_tight2`
  (`<= 2^128 + 2^116`). A third tightening proves
  `recipStage32_residual_bound_47` (`<= 2^47`), giving
  `recipStage64_input_residual_tight3` (`<= 2^111 + 2^96`),
  `recipStage64_output_residual_tight3` (`<= 2^94 + 2^83`), and
  `recipStageFinal_input_residual_tight3` (`<= 2^126 + 2^116`).
  `recipStageFinal_residual_bound` proves the final 96-bit contraction:
  `|T^2 - d*(r*2^94)| <= 2^252 + 2^243 + 2^232 + 2^192 + 2^190` for
  `T = 2^158`. This bound exceeds `2^252` by the `2^243` slack, so it
  does not yet certify the A1 1-ULP contract (it is about `2.004` raw
  Q64 ULPs at the worst divisor). A fourth tightening proves
  `recipStage64_input_residual_tight4` (`<= 15*2^107 + 2^96`),
  `recipStage64_output_residual_tight4` (`<= 225*2^86 + 31*2^75`), and
  `recipStageFinal_input_residual_tight4` (`<= 225*2^118 + 32*2^107`).
  `recipStageFinal_residual_bound_closed` then proves the final residual
  is at most `50633*2^236`, and `recipStageFinal_residual_below_252`
  proves it is below `2^252`. A later tightening sharpens the seed
  residual bound to `1928*2^48`, proves the 32-bit residual bound
  `recipStage32_residual_bound_13x43` (`<= 13*2^43`), tightens the
  64-bit input/output bounds to `13*2^107 + 2^96` and `170*2^86`, and
  proves `recipStageFinal_input_residual_tight4` with bound
  `171*2^118`. This yields `recipStageFinal_residual_below_251`
  (`<= 2^251`), which is tight enough for the A3 `|a| < x` 1-ULP branch.
  `FixedPoint/FprInvModel.lean` models the
  rounding shift `u192_shr_rn96_ct` as `roundShiftEven` (round to nearest,
  ties to even), proves `roundShiftEven_error`, and proves
  `fprInvCorrection_contract_of_bound`: a pre-correction error within
  `1.5` raw ULPs becomes the 1-ULP contract after correction. The main
  theorem `fprInvModel_contract` links the `2^252` final residual, the
  normalized relation `d96 = x * 2^k` with `1 <= k <= 31`, the even
  rounding shift, and correction to the A1 contract. This is a
  mathematical-model proof; matching the word-level limb implementation
  of `u192_shr_rn96_ct` and `u192_mul96` to this model remains open.
- `FixedPoint/SqrtCore.lean` proves the A2 reciprocal-square-root core:
  `rsqrtNewton_residual_identity` gives
  `4 - m*(y*(3-m*y^2))^2 = (1 - m*y^2)^2 * (4 - m*y^2)`;
  `rsqrtNewton_residual_contract` and `rsqrtNewton_one_step_contract`
  prove residual contraction on `0 <= m*y^2 <= 4` and `0 <= m*y^2 <= 2`.
  `FixedPoint/A2Bridge.lean` adds `fprSqrt_post_u192_eq` and
  `fprSqrt_post_u192_tiesUp_eq`: the exact `u192_mul96` plus
  `u192_shr_rn96_ct` final multiply-and-shift stage of `fpr_sqrt` equals
  `splitLow96` of `fprSqrtPostModel`/`fprSqrtPostModelTiesUp`.
  `FixedPoint/A2Scaling.lean` defines `fprSqrtNorm`, `fprSqrtShift`, and
  `RsqrtPreExact`, and proves `sqrt_scaling_square`: under
  `m = raw_x * 2^t` with even `t <= 30` and `m*y^2 = 2^284`, the product
  square matches the scaled sqrt target. `FixedPoint/A2RsqrtModel.lean`
  defines `rsqrtNewtonRaw`, `rsqrtStepQ94`, and proves
  `rsqrtNewtonRaw_residual` and `rsqrtStepQ94_decomp` (floor-division
  rounding decomposition). It also defines `rsqrtSeed31`, `rsqrtStage32`,
  `rsqrtStage64`, `rsqrtAfter64`, and `rsqrtFinal96` with width bounds
  `rsqrtStage32_bounds`, `rsqrtStage64_bounds`, `rsqrtAfter64_bounds`,
  plus `rsqrtFinal96_decomp`: the three floor-division remainders and
  exact quotient/remainder equations for the final 96-bit step.
  `rsqrtSeed31_bounds`, `rsqrtFinal96_remainder_bounds`, and
  `rsqrtFinal96_remainder_eqs` expose the seed range, the three remainder
  intervals, and the three quotient/remainder equations.
  `rsqrtFinal96_scaled_eq` proves the scaled numerator identity
  `r*2^189 = y*(3*2^220 - m*y^2) + fa*y^2 + fb*2^64*y - fr*2^126`.
  `rsqrtHomogeneous_residual` and `rsqrtFinal96_residual_decomp` prove
  the homogeneous residual identity and its exact substitution
  `4*T^3 - m*(r*2^189)^2 = (T-X)^2*(4T-X) - m*E*(2N+E)`.
  `rsqrtFinalE` and `rsqrtFinal96_E_bounds` bound the remainder
  correction `E` by `|E| <= 2^193` for `0 <= y < 2^64`.
  `rsqrtFinal96_scaled_residual` rewrites the decomposition as the
  scaled Q94 residual equation
  `m*(r*2^189)^2 - 2^662 = -(T-X)^2*(4T-X) + m*E*(2N+E)`.
  `FixedPoint/A2ErrorBound.lean` adds `int_mul_bounds`,
  `rsqrtFinal_preTerm_bound`, and `rsqrtFinal96_scaled_error_bound`:
  under the corrected `RsqrtPreBound`, the pre-stage term is bounded by
  `2^584` and the full scaled residual by `2^584 + 2^577`.
  `RsqrtPreBound` now states
  `|m*y^2 - 2^220| <= 2^181 + 2^160`, and `rsqrtFinal96_N_bound`
  proves that contract implies `|N| <= 2^286` for `0 <= y < 2^64`.
  `mulhi64_decomp` proves the exact quotient/remainder decomposition of
  the compiled 64-bit high-product helper. `rsqrt64A/B/E/Y` and
  `rsqrtStage64_decomp` expose the three 64-bit quotient/remainder
  equations and the exact stage output relation.
  `Rsqrt64InputBound` states
  `|M*Y^2 - 2^190| <= 3*2^169 + 2^160`; `rsqrt64B_le_of_input` proves
  the 64-bit stage subtraction does not wrap under that bound, and
  `rsqrtStage64_output_bound` proves
  `Rsqrt64ResidualBound` with `|M*y'^2 - 2^188| <= 2^149`.
  `rsqrtPreBound_of_rsqrt64` then turns that into `RsqrtPreBound`.
  `FixedPoint/A2Stage32.lean` proves the exact affine seed form
  `rsqrtSeed31_eq_affine`, the 64-interval seed certificate
  `rsqrtSeed31_residual_bound`, the analytic lower bound
  `rsqrtSeed31_tight_bounds` with
  `789*2^84 <= m*z^2`, and the tighter 128-interval upper certificate
  `rsqrtSeed31_upper_tight` with `m*z^2 <= 39*2^89`.
  It also proves the generic word-level residual transfer
  `rsqrtStep32_residual_bound`, including an exact residual identity
  and explicit truncation error bound for one 32-bit Newton step.
  The compiled wrapper `rsqrtStep32_compiled_bound` and concrete
  bounds `rsqrt32_step1_bound`, `rsqrt32_step2_bound`,
  `rsqrt32_step2_scaled_bound`, `rsqrt32_step3_bound`, and
  `rsqrt32_step3_scaled_bound` instantiate the transfer through the
  three concrete steps. `rsqrt32_w2_lt` and `rsqrt32_w3_lt` prove the
  `u32` scalings do not wrap, using cubic bounds plus small-range
  checks. `rsqrtStage32_residual_bound` proves
  `|m*rsqrtStage32(m)^2 - 2^94| <= 3*2^73`.
  `Rsqrt64InputBound_of_stage32` derives the 64-bit input contract, and
  `rsqrtPreBound_of_normalized` derives `RsqrtPreBound` for normalized
  96-bit inputs. `rsqrtFinal96_scaled_error_bound_normalized` removes
  the `RsqrtPreBound` assumption from the final scaled residual bound,
  and `rsqrtFinal96_Q94_error_bound_normalized` proves the explicit Q94
  residual bound `|m*r^2 - 2^284| <= 2^206 + 2^199`.
  `FixedPoint/A2SqrtContract.lean` proves the final rounding core
  `fprSqrt_round_contract_core`, the concrete normalized model
  `fprSqrtModel`, and `fprSqrtModel_satisfies_contract : SqrtContract
  fprSqrtModel`. It also proves `fprSqrtModel_eq_postModel`, matching the
  model to `fprSqrtPostModel` used by `fprSqrt_post_u192_eq`.
  `FixedPoint/A2CompiledSqrt.lean` proves
  `fprSqrt_compiled_tail_eq_model` and
  `fprSqrt_compiled_tail_value_eq_model`: the limb-level `u192_mul96`
  plus `u192_shr_rn96_ct` tail, reconstructed from the three output
  limbs, equals `fprSqrtModel x`. It defines `fprSqrtCompiledModel` and
  proves `fprSqrtCompiledModel_satisfies_contract : SqrtContract
  fprSqrtCompiledModel`. It also models the C bit-length routine as
  `fxpBitlen96C`, proves `fxpBitlen96C_eq_log2_of_top` for the top-limb
  domain, and proves `fprSqrtNormT_eq`: the C bit-length plus parity
  adjustment equals `fprSqrtT x`. Linking the literal C
  `fxp_shl96_lt96` and limb-level `fxp_rsqrt_fast` to the value models
  remains open. It also defines the literal mask-selecting left-shift
  `fxpShl96Lt96C` and proves `fxpShl96Lt96C_eq_lt32`: for shifts below
  32 bits the high-word masks vanish, leaving the three shifted limb
  formulas. It also proves `cShl_eq_pow_mul_mod`, `leftPair_eq`, and
  `fxpShl96Lt96C_formula_lt32`: for `n < 32` the three output limbs are
  `2^n*(a0 % 2^(32-n))`,
  `2^n*(a1 % 2^(32-n)) + a0/2^(32-n)`, and
  `2^n*(a2 % 2^(32-n)) + a1/2^(32-n)`.
  It also proves `fxpShl96Lt96C_value`: for `X < 2^96`, `n < 32`, and
  `X * 2^n < 2^96`, the assembled limb value equals `X * 2^n`.
  `FixedPoint/A2CompiledRsqrt.lean` models the compiled limb-level
  rsqrt building blocks: `umul96_64_limbs` with
  `umul96_64_limbs_value`, the literal `u160Shr96C` with
  `u160Shr96C_value_62` and `u160Shr96C_value_63`, the two's-complement
  subtraction `fxpSubThreeQ94C` with `fxpSubThreeQ94C_value`, and the
  full 96-bit Newton step `fxpRsqrtStepFull96C` with
  `fxpRsqrtStepFull96C_value` matching `rsqrtFinal96`. It derives the
  full96 bounds from `RsqrtPreBound` and the residual theorem
  (`fxpRsqrtStepFull96C_value_of_pre`), models the stage32/stage64 path
  as `fxpRsqrtFastC`, proves
  `fxpRsqrtFastC_eq_splitLow96`, and models the full compiled entry path
  as `fprSqrtEntryC` (bit length, normalization shift, limb rsqrt, and
  multiply/shift tail). `fprSqrtEntryC_eq_model` proves the entry value
  equals `fprSqrtModel x`, and
  `fprSqrtEntryModel_satisfies_contract` proves `SqrtContract` for the
  compiled entry model. The C negative-input masking and out-of-domain
  paths remain outside this positive-domain entry theorem.
- `FixedPoint/LimbOps.lean` formalizes the 32-bit limb multiply-add
  carry step (`limbCarryStep_value`, `limbCarryStep_lt`) and a full inner
  row `rowStep` with valuation theorem `rowStep_value`: the row updates
  the weighted base-2^32 accumulator by `a` times the weighted b limbs.
  `row3`, `row0Of`, `row1Of`, `row2Of`, and `mul96Model` assemble the
  three rows, and `mul96_value_explicit` proves the six output limbs equal
  `(a0 + a1*2^32 + a2*2^64) * (b0 + b1*2^32 + b2*2^64)` exactly.
  Both the single-file Lean check and the full `lake build` pass
  (54 jobs). The exact C mask/shift bit extraction remains open.
- `FixedPoint/ShrRn96.lean` adds a limb-list model of the
  `u192_shr_rn96_ct` shift/round output: `splitLow96` writes the low 96
  bits as three 32-bit limbs, `splitLow96_value` proves the limb value is
  `x mod 2^96`, `roundShiftEven_nonneg` proves non-negativity, and
  `shrRn96Model_matches` proves the output equals the low 96 bits of
  `roundShiftEven` on the 192-bit limb value. `cRoundIncrement_eq_branch`
  proves `cRoundIncrement` agrees with the round-bit, sticky-bit, and
  ties-to-even branch logic, and `roundShiftEven_nat_eq` proves
  `roundShiftEven n A` equals `A / 2^n + cRoundIncrement n A` for
  non-negative integer inputs. `FixedPoint/ShrRn96Exact.lean` models the
  exact 32-bit mask and shift path. `maskSelect_1`, `maskSelect_2`, and
  `maskSelect_3` prove the mask-selected limb equals the selected
  candidate; `shiftedSuffix_mod` and `qTerm_eq_shift_mod` connect the two
  adjacent-limb shift to division by `2^bsh`; and
  `cQ_list_eq_splitLow96` proves the three C quotient limbs equal
  `splitLow96 (A / 2^(32*w + bsh))` for `w` in 1, 2, 3.
  `cRbExact_eq_bit` proves the selected round bit equals
  `(A / 2^(32*rw + rr)) mod 2`, and `cStickyExact_eq_indicator` proves
  the normalized sticky bit equals `0` when
  `A mod 2^(32*rw + rr) = 0` and `1` otherwise.
  `cIncExact_eq_roundIncrement` proves the exact C increment equals
  `cRoundIncrement`, and `cRoundCarry_eq_splitLow96` proves the carry
  path returns `splitLow96` of the quotient plus increment. The carry
  model keeps the unwrapped 64-bit `q0 + inc` value before truncation.
  `u192ShrRn96Ct_eq` composes these results for 63 <= n <= 110: the full
  exact C routine output equals `splitLow96` of the quotient plus
  `cRoundIncrement` for the ties-to-even configuration.
  `cIncExactTiesUp_eq` and `u192ShrRn96CtTiesUp_eq` prove the ties-up
  branch (`FNDSA_FXP_TIES_UP = 1`) for the same range, using
  `roundIncrementTiesUp` equal to the extracted round bit.
  `u192ShrRn96Ct_roundShiftEven` and `u192ShrRn96CtTiesUp_roundShiftUp`
  connect the exact C routines to `splitLow96` of the modeled nearest-even
  and ties-up rounded quotients. The actual `u192_mul96` plus shift
  composition and the A1-A3 universal kernel contracts were later closed for
  the positive-domain A2 entry path, the A3 value model, and the limb-level
  A3 bridge. The compiled A1 normalization/residual wrapper is proved in
  `A1CompiledFinal.lean` (`fprInvCompiledModel_satisfies_A1`).
  `row3_bounds`, `row0Of_bounds`, `row1Of_bounds`, `row2Of_bounds`, and
  `mul96Model_bounds` prove all six `u192_mul96` output limbs stay below
  `2^32`. `FixedPoint/MulShift.lean` adds `u192MulShrRn96Ct_eq` and
  `u192MulShrRn96CtTiesUp_eq`, composing `u192_mul96` with
  `u192_shr_rn96_ct` into one exact multiply-plus-shift theorem.
  `FixedPoint/A1Bridge.lean` adds `recipStageFinal_bounds128`,
  `u192ShrRn96Ct_128bit_eq`, `fprInvPre_u192_eq`, and
  `fprInvModel_contract_via_u192`, linking the compiled shift output to
  `fprInvPre` and the A1 contract without extra range hypotheses.
  Correction: `recipStageFinal` is a 128-bit raw word, not a 96-bit word;
  the residual assumptions prove `0 <= recipStageFinal d y < 2^128`.
  `FixedPoint/CorrectionFlags.lean` defines `corrUpFlag`, `corrDnFlag`,
  and `corrCompiledUpdate` (`d + up - dn`) and proves
  `corrCompiledUpdate_eq_fprInvCorrection`: the branch/update arithmetic
  matches `fprInvCorrection`. The limb-by-limb borrow loop that computes
  `up` and `dn` from the 192-bit `u192_mul96` result is still open.
  `FixedPoint/CorrectionScan.lean` adds `addScan`, `subScan`,
  `limbVal_lt_pow`, `addScan_value`, `subStep_value`, `subScan_value`,
  `subScan_digits_lt`, `subScan_borrow_le_one`, and `borrowScan_eq`.
  `corrLimbFlags_eq_nat` and `corrLimbFlags_eq_flags` prove the modeled
  six-limb addition/subtraction scans yield flags equal to `corrUpFlag`
  and `corrDnFlag`. `FixedPoint/CorrectionLoop.lean` adds `doubleLimbs`,
  `doubleLimbs_value`, `corrLoopAux`, the four state invariants
  `corrLoopAux_a/b/up/dn`, and `corrLoop_flags_eq`: the interleaved loop
  state produces the scan digits and its final `(up,dn)` equal the
  correction flags. `limbVal3pad` and `corrLoop_mul96_flags_eq`
  specialize this to the exact `mul96Model` output limbs and padded
  three-limb `x` input. `FixedPoint/DoubleC.lean` adds `doubleLimbsC`
  (the literal `cOr (cShl q_i 1) (cShr q_{i-1} 31)` recurrence) and
  proves `doubleLimbs_eq_C`: the doubling scan equals the C shift/OR
  limbs for bounded inputs. `corrRange_of_bounds` derives the loop range
  hypotheses from `X < 2^95`, `D < 2^95`, `0 < X`, and `1 <= D`.
  `FixedPoint/A1Bounds.lean` proves `recipStageFinal_lower`,
  `fprInvPre_bounds` (`1 <= fprInvPre < 2^95`), and
  `fprInv_corrRange_bounds`, deriving both loop range hypotheses from the
  normalized A1 shift assumptions. `FixedPoint/CorrectionClosed.lean`
  decomposes `Int.toNat x` and `Int.toNat (fprInvPre x k d96 y)` into
  three limbs, instantiates `corrLoop_mul96_flags_eq` with the derived
  bounds, rewrites the doubling scan to `doubleLimbsC`, and proves
  `fprInv_compiled_correction_flags` and
  `fprInv_compiled_correction_value`: the modeled compiled correction
  loop outputs the value `fprInvCorrection x (fprInvPre x k d96 y)`.
  `FixedPoint/A1Compiled.lean` adds `fprInv_compiled_A1_contract`,
  combining the exact shift equality, correction value equality, and
  1-ULP reciprocal contract under the normalized A1 assumptions.
- `FixedPoint/A1CompiledFinal.lean` defines `fprInvCompiledModel` using
  the compiled bit-length normalization and left shift, the stage32/stage64
  reciprocal schedule, and the modeled shift/correction, and proves
  `fprInvCompiledModel_satisfies_A1 : ReciprocalContract fprInvCompiledModel`.
  The proof derives the normalization shift and normalized 96-bit input
  bounds, the stage64 residual bound from `recipStageFinal_input_residual_tight4`,
  and applies `fprInv_compiled_A1_contract`.
- `FixedPoint/A3CompiledMulRecip.lean` models the literal limb path of
  `mul_recip_prod` and `fxp_mul_recip`: `row4` and `row4_value` prove a
  4-limb multiply-add row, `mul128Model_value` proves the 4x4 limb product
  equals the exact 128x128 product, `amLimbsC_value` proves the C signed
  left-shift limbs equal the 128-bit two's-complement operand,
  `corrHighC_all_value` proves the sign-correction loop subtracts the
  128-bit reciprocal word modulo `2^128`, and `mulRecipProdC_value` proves
  the corrected 8-limb product equals the signed operand product modulo
  `2^256`. `round158C_value` proves the literal 158-bit rounding limbs
  equal `(A / 2^158 + cRoundIncrement 158 A) mod 2^96`. The new module
  `FixedPoint/A3CompiledFinal.lean` proves the two's-complement translation
  `roundShiftEven_add_mul_pow256`, the signed limb-product relation
  `mulRecipProdC_signed_relation`, the low-96-bit value theorem
  `fxpMulRecipC_value`, and the signed-output equality
  `fxpMulRecipC_signed_eq_mulRecipModel` under the `Representable 96`
  range hypothesis. `FixedPoint/A3CompiledRange.lean` proves
  `fxpMulRecipCompiledModel_representable`: on raw x in [2^64, 2^95) and
  signed 96-bit a, the compiled ties-even output is representable as a
  signed 96-bit integer. `FixedPoint/A3CompiledTiesUp.lean` models the
  ties-up C rounding (`roundShiftHalfUp`, `mulRecipModelHalfUp`,
  `fxpMulRecipUpC`) and proves `round158UpC_value`,
  `fxpMulRecipUpC_value`, and
  `fxpMulRecipUpC_signed_eq_mulRecipHalfUp` under `Representable 96`.
- `FixedPoint/A3CompiledRange.lean` proves
  `fxpMulRecipCompiledModel_representable` and the compiled parameter facts
  `fxpMulRecipCompiled_P_bounds`; `A3CompiledTiesUp.lean` also proves
  `fxpMulRecipCompiledModelHalfUp_representable`; `A3CompiledEntry.lean`
  composes the range bounds with the limb-level signed equalities
  (`fxpMulRecipCompiledEntry_signed_eq`,
  `fxpMulRecipCompiledEntryHalfUp_signed_eq`), discharging
  `Representable 96` at the compiled entry.
- `FixedPoint/GammaBoundary.lean` formalizes the target-scale gamma
  boundary: `gamma_target_boundary_fits` and
  `gamma_target_boundary_representable` show that when
  `n * gamma_FG <= 2^31 - 1`, the scale-first/coefficient-domain target
  envelope fits in signed 32.64, while `gamma_multiply_first_overflows`
  shows that `n * gamma_FG >= 2^31` makes the multiply-first envelope
  overflow 32.64. The exact boundary theorems
  `gamma_target_boundary_fits_iff` and
  `gamma_multiply_first_overflows_iff` sharpen both directions:
  scale-first/coefficient-domain fits iff `n * gamma_FG <= 2^31 - 1`, and
  multiply-first overflows iff `n * 12288 * gamma_FG > 2^31`.
  `validator_Fhat_target_fits_512/1024` and
  `validator_Fhat_target_representable_512/1024` prove the key-level target
  consequence of the ePrint 2026/954 validator check:
  `||(F,G)||_inf <= 127` gives `|F_hat| <= 127*n`, so the
  scale-first/coefficient-domain envelope `n * |F_hat| <= 127*n^2` fits
  32.64 for both Falcon degrees. `validator_multiply_first_overflows_512/1024`
  show that the multiply-first order still overflows under the same
  validator bound.
- `FixedPoint/FFTBound.lean` formalizes the integer-scaled FFT
  coefficient-to-component bound: `dotList` with `dotList_natAbs_le`,
  `fft_component_natAbs_le`, `fft_component_bounds`, and the concrete
  `fft_Fhat_bound_512/1024`. `GammaBoundary.lean` now connects this to the
  raw key-level target theorem via `rawFhat_target_fits_512/1024`,
  `rawFhat_target_representable_512/1024`,
  `fft_Fhat_target_fits_512/1024`, and
  `fft_Fhat_target_representable_512/1024`.
- `FixedPoint/ValidatorRootBound.lean` proves 4D Cauchy-Schwarz
  (`cauchy_schwarz_4`), the NTRU determinant inequality
  (`ntru_det_bound`), and component-to-sFG bounds (`sFG_le_four_sq`).
  `validator_root_fits_512/1024` prove the FFT-domain root raw value is
  below `2^95` under the validator infinity-norm and NTRU determinant
  bounds. `validator_djj_bound_exceeds_512/1024` show the crude
  infinity-norm-only Djj upper bound `4*(127n)^2*2^64` still exceeds
  `2^95`; however the validator also checks the Gram-Schmidt average
  `T = (1/n) sum_k q^2/rt3_k <= 16823` computed from `(f,g)` by
  `check_ortho_norm`. Then every term is at most `n*16823`, giving raw
  Djj `<= n*16823*2^64 < 2^95` at both degrees without reducedness or
  gamma assumptions. `FixedPoint/ValidatorDjjGS.lean` formalizes the
  ordered-field list-sum implication (`rat_le_of_sum_le`,
  `validator_gs_each_512/1024`, `validator_gs_512/1024_implies_djj`) and
  scaled integer corollaries (`validator_djj_fits_from_gs_512/1024`,
  `gs_512/1024_constant_fits`). The conditional bound
  `djj_raw_le_of_gamma_lower` and
  `validator_djj_fits_with_gamma_512/1024` still give the sharper
  gamma-hybrid bounds `q*16*S <2^95` and `q*49*S <2^95`.
- `FixedPoint/ValidatorDjjReduced.lean` proves a sharper Djj bound using
  the Gram-Schmidt norm, NTRU determinant, and the reducedness projection
  condition `2*|<b2,b1>| <= ||b1||^2`: `reduced_b2_norm_bound` gives
  `||b2||^2 <= 21029` from `||b1||^2,||b2^*||^2 <= 16823`, and
  `djj_bound_from_reduced_sFG` gives
  `q^2*S^3 <= (n*21029*S)*rt3`. `reduced_djj_bound_512/1024` show the
  resulting raw Djj bound is below `2^95` for both degrees.
  `nonreduced_norm_compatible_witness` exhibits the constant-polynomial
  NTRU solution `f=-88, g=-87, F=119, G=-22` with determinant 12289,
  `||b1||^2 = 15313`, infinity norm <=127, and `||b2^*||^2 <= 16823`, but
  projection inner product `-8558` violating `2*|<b2,b1>| <= ||b1||^2`.
  `nonreduced_polynomial_witness` gives a degree-1 polynomial version:
  `f=[-74,-73]`, `g=[-73]`, `F=[69,-98]`, `G=[-98]`, with exact NTRU
  equation, infinity norm 98, `||b1||^2=16134`, and projection inner
  product `9202` violating reducedness. Thus the other norm checks do not
  imply reducedness (both witnesses have large `rt3` and do not themselves
  overflow Djj). The
  nearest-integer Reduce projection step is modeled by `reduceQuot` and
  `reduceInner`, and `reduceInner_projection_bound` proves
  `2*|reduceInner inner b1sq| <= b1sq`; `reduced_b2_norm_bound_of_reduce`
  composes this with the norm bound. The Reduce termination condition
  `k = 0` is modeled by `reduceQuot_zero_projection_bound`, and
  `reduce_agreement_projection_bound` packages both the applied-step and
  termination branches. `ValidatorReduceVec.lean` lifts this to
  coefficient vectors: `dot`, `vecSubMul`, `reduceVecStep`, and the fueled
  loop `reduceVecLoop`; `dot_vecSubMul`,
  `reduceVecStep_projection_bound`, and
  `reduceVecLoop_stop_projection_bound` prove the projection bound at the
  vector and loop level, and `reduceVecLoop_is_reduction` proves every
  fueled loop output is a sequence of subtractions `vecSubMul k b1 b2`.
  `ValidatorNTRUVec.lean` connects this to actual
  polynomial coefficient lists `f,g,F,G`: `b1Vec`, `b2Vec`, `dot_b1_b2`,
  `dot_b1_b1`, and `reduceFGStep_projection_bound` show that the Reduce
  step `F' = F - k f`, `G' = G - k g` gives the projection bound on
  `<b2,b1> = f.F + g.G` and `||b1||^2 = f.f + g.g`.
  `ValidatorReduceAgreement.lean` proves that this coefficient-level Reduce
  step preserves the NTRU equation in any ring evaluation model:
  `ringEval_vecSubMul` and `ringEval_ntru_preserved` show
  `f.G' - g.F' = f.G - g.F` for `F' = F - k f`, `G' = G - k g`. The full
  fueled Reduce loop on coefficient pairs is defined by
  `reduceFGQuot`, `reduceFGStep`, and `reduceFGLoop`;
  `reduceFGLoop_is_reduction` proves its output is `(F - k f, G - k g)`
  for some integer `k`, and `reduceFGLoop_ntru_preserved` proves the loop
  preserves the NTRU equation in any ring evaluation. The stopping
  condition is connected back to Djj by
  `reduceFGLoop_stop_projection_bound`, and
  `reduceFGLoop_reduced_norm_bound` composes the stop condition with the
  Gram-Schmidt bounds and orthogonal decomposition to prove
  `||b2||^2 <= 21029` at the loop output. `ValidatorOrthDecomp.lean`
  derives the orthogonal decomposition from coefficient-list algebra:
  `orthVec b1 b2 = ||b1||^2 b2 - <b2,b1> b1`, `orthVec_decomp` proves
  `||b1||^4 ||b2||^2 = ||b1||^2 <b2,b1>^2 + ||w||^2`,
  `reduced_b2_norm_bound_orth` proves `||b2||^2 <= 21029` from the scaled
  Gram-Schmidt bound, and `reduceFGLoop_orth_norm_bound` applies it to the
  fueled Reduce loop output. The exact validator threshold
  `1.17^2 * 12289 < 16823` is formalized by `validator_gs_threshold`,
  `scaled_gs_bound_of_validator_threshold` derives the rounded scaled
  bound `||w||^2 <= 16823 * ||b1||^4` from the exact threshold, and
  `reduceFGLoop_validator_orth_norm_bound` applies the exact-threshold
  version directly to the loop output. The end-to-end bounds
  `reduceFGLoop_validator_djj_bound_512/1024` compose the exact validator
  threshold, loop stop condition, FFT bound hypothesis, and NTRU
  determinant to conclude the raw Djj bound below `2^95` for both degrees.
  `FFTCauchy.lean` derives coefficient/FFT Cauchy-Schwarz bounds from
  integer list algebra: `dotList_cauchy`, `sumAbs_sq_le`,
  `fft_component_sq_le`, `fft_complex_norm_bound`, and `fft_sFG_bound`
  (factor-2 complex norm bound). `reduceFGLoop_validator_djj_bound_factor2_512/1024`
  compose the factor-2 bound and still keep raw Djj below `2^95`.
  `reduceFGLoop_validator_djj_bound_components` discharges the FFT bound
  hypothesis directly from component-list bounds on the real and imaginary
  FFT components of the loop output, and `fft_sFG_bound_512/1024` gives
  the concrete FIPS-degree factor-2 FFT bounds at scale `2^64`.
  The later `ValidatorDjjGS.lean` result removes the reducedness hypothesis
  entirely by using the valid validator Gram-Schmidt average directly; the
  reducedness model remains as a stronger coefficient-orthogonal alternative.
- `FixedPoint/NTRUFFTIdentity.lean` formalizes the polynomial-to-FFT NTRU
  evaluation identity in a concrete Gaussian-integer complex model:
  `Cpx` with `cpxEval_polyMul` (Horner evaluation is multiplicative for
  ordinary polynomial multiplication), `cpxEval_monomial`,
  `cpxEval_xn_add_one` (evaluation kills `x^n+1` when `z^n = -1`), and
  `ntru_eval_eq`: `f*G - g*F = q + (x^n+1)*h` maps to
  `f(z)G(z) - g(z)F(z) = q`.
- `FixedPoint/NTRUFFTRing.lean` generalizes the identity to any commutative
  ring with an integer embedding and an element `z` satisfying `z^n = -1`:
  `ringEval_polyMul`, `ringEval_monomial`, `ringEval_xn_add_one`, and
  `ring_ntru_eval_eq`. Exact complex numbers with a primitive 2n-th root
  are an instance of this ring-generic statement. The concrete instance
  `cpxCRing` (Gaussian integers) with `cpxPow_i_two` instantiates
  `ring_ntru_eval_eq` as `ntru_eval_eq_gaussian_i` for `n = 2` and
  `z = i`. `FinFieldRoot.lean` constructs a concrete FIPS-degree exact
  root-of-unity model in the prime field `F_18433`: `zpCRing`, roots
  `zpRoot1024 = 17660` (`z^1024 = -1`) and `zpRoot512 = 7673`
  (`w^512 = -1`), with `ntru_eval_eq_fp1024` and `ntru_eval_eq_fp512`.
  This is an exact finite-field root model, not the complex numbers.
- `FixedPoint/CyclotomicTower.lean` constructs a concrete FIPS-degree
  complex-number CRing instance by a quadratic-extension tower from the
  Gaussian integers: `QuadExt`, `quadCRing`, `RootedRing`, `extendRooted`,
  `rooted512`, `rooted1024`, `rooted512_hroot`, `rooted1024_hroot`, and
  `ntru_eval_eq_complex512/1024`. The tower represents the cyclotomic
  integer rings `Z[zeta_{2n}]` inside the complex numbers for n=512 and
  n=1024.
- `FixedPoint/CyclotomicConj.lean` defines exact conjugation on the tower:
  `IsConj`, `cpxConj`, `extConj`, `extendRootedConj`, `rooted512Conj`,
  `rooted1024Conj`, with proofs that conjugation preserves zero, one,
  addition, negation, multiplication, integer constants, is an involution,
  and sends each tower root to its inverse (`hconj_root`).
  `FixedPoint/CyclotomicParseval.lean` defines exact root terms
  `rootAt`, `evalAt`, `normTerm`, `pairNormTerm`, and proves
  `rootAt_pow_n` (each `rootAt` is a root of `x^n+1`),
  `rootAt_mul_conj` (`z * conj z = 1`), `ringEval_conj`,
  `geomSum_zero_aux` (nonzero power sums vanish), and the exact Parseval
  identities `parseval_eval_aux`, `parseval_complex512/1024`, and
  `parseval_pair512/1024`: for degree-below-n integer polynomials f,g,
  `sum_k (|f(zeta_k)|^2+|g(zeta_k)|^2) =
   n * (sum_i f_i^2 + sum_i g_i^2)` inside the cyclotomic ring. This
  closes the exact root evaluation and coefficient norm link.
- `FixedPoint/ValidatorGSRootLink.lean` supplies the explicit ordered-field
  interface `OrderedField` and `RootRealModel`: a valuation on
  conjugation-fixed tower elements, harmonic terms
  `harmonicTerm = q^2 * inv (val (exactRT ...))`, the average
  `harmonicSum <= ofInt (n*16823)`, and wrapper theorems
  `validator_check_ortho_512_djj_fits` and
  `validator_check_ortho_1024_djj_fits`. These prove through the interface
  that the validator Gram-Schmidt average bounds each reciprocal term and
  the Djj raw bound stays below `2^95`. `FixedPoint/RatOrderedReal.lean`
  constructs a concrete core-Lean `OrderedField` on `Rat`
  (`ratOrderedField`) and a concrete `RootRealModel rootedBaseConj`
  (`baseRootRealModel`) on the Gaussian-integer base ring, with
  conjugation-fixed elements valued by their integer real part. A concrete
  FIPS-degree `RootRealModel rooted512/1024Conj` instance remains open,
  because core Lean has no built-in Real type.
- `FixedPoint/NTRUSolveRecursion.lean` models the algebraic degree-doubling
  NTRUSolve output-generation recursion: `NTRULevel` with an involutive ring
  automorphism, `LiftDatum` with a ring-homomorphic embedding of the folded
  level and fold identities `f*conj f = embed f_src`,
  `g*conj g = embed g_src`; `lift_preserves` proves the concrete lift
  `F = conj(g)*embed F'`, `G = conj(f)*embed G'` preserves the NTRU
  equation, `reduce_preserves` proves arbitrary polynomial-ring Reduce
  `(F,G) -> (F + k f, G + k g)` preserves it, `step_preserves` combines
  lift and Reduce, and `SolveChain.ntru_solution` proves any finite stack of
  lift-and-reduce levels from a deepest solution yields a top-level solution
  satisfying `f G - g F = 12289`. The compiled fixed-point Babai/limb
  value path remains separate.
- `FixedPoint/NTRUSolveTower.lean` instantiates the NTRUSolve lift model
  concretely on the FIPS-degree cyclotomic tower: `FlippedTower`,
  `flipQuad_isConj` (the x -> -x involution fixing the lower ring pointwise
  and negating the top coefficient), `flipQuad_isConj`, `foldQuadCoord`,
  `mul_flipQuad_eq_embed_fold`, `liftDatumOfFlipped`, and the concrete
  levels `tower128`, `tower256`, `tower512`. `tower512_two_level_preserves`
  and `tower512_two_level_output` prove that any deepest solution at the
  128-level propagates through two concrete lift-and-reduce levels to a
  512-level solution of `f G - g F = 12289`. The fixed-point Babai and limb
  value path remains separate.
- `FixedPoint/NTRUSolveCompiled.lean` formalizes compiled depth-0 NTRU
  arithmetic pieces: `ringEval_polyReduce_ntru_preserved` proves
  coefficient-list polynomial Reduce `(F,G) -> (F - k f, G - k g)` preserves
  the NTRU equation; `p0 = 2147473409`, `foldMod` (reduction modulo
  `x^n+1`), `depth0_coeff_bound_512` bounds `(fG-gF) mod (x^512+1)`
  coefficients by `33032192 < p0`, and `depth0_integer_recovery_512`
  proves that if every reduced coefficient is congruent to the constant
  `12289` modulo `p0`, then the congruence lifts to equality over `Int`.
  The fixed-point FFT Babai quotient rounding and limb-by-limb value path
  remain separate.
- `FixedPoint/NTRUSolveFXR.lean` models the compiled fixed-point rounding
  primitives used by NTRUSolve: `fxrRoundModel` (`fxr_round`) satisfies
  `fxrRoundModel_error` with `|2^32 * round(x) - x| <= 2^31` (ties-up
  convention), and `fxrDivModel` (`fxr_div`/`inner_fxr_div` rodeling) satisfies
  `fxrDivModel_contract`: `|q*d - n*2^32| <= |d|` for d != 0.
  `fxrRoundDivModel_contract` composes them into a bound for the rounded
  quotient `|(k*d - n)*2^32| <= |d|*(2^31+1)`. Ties in the model round
  toward +infinity; the C bit loop rounds exact ties away from zero, a
  1-LSB difference. `ringEval_recomputeG_eq` in `NTRUSolveCompiled.lean`
  proves the compiled recomputation identity `f*G' = q + g*F'` for the
  reduced pair `(F',G')`. Wiring these contracts through the full FFT/NTT
  Babai quotient pipeline remains open.
- `FixedPoint/NTRUSolveNTT.lean` models the frequency-domain numerator and
  denominator lists used by the compiled depth-0 NTT Babai quotient:
  `nttNumHat = F*adj(f)+G*adj(g)`, `nttDenHat = f*adj(f)+g*adj(g)`,
  and `ntt_num_den_identity` proves the exact cross-multiplied quotient
  identity `f(z)*num = F(z)*den + q*adj(g)` from the NTRU equation. Concrete
  instantiation theorems `ntt_num_den_identity_rooted512/1024` apply this on
  the FIPS-degree cyclotomic tower. The literal modular NTT butterfly
  transform and limb array computation remain separate.
- `FixedPoint/NTRUSolvePipeline.lean` connects the pieces:
  `fxrBabaiReduced` applies the FXR-rounded quotient list through polynomial
  Reduce; `fxrBabaiReduced_ntru_eval`, `fxrBabaiReduced_recomputeG`, and
  `fxrBabaiReduced_ntt_identity` prove NTRU, recomputed-G, and frequency
  numerator/denominator preservation; and
  `fxrBabaiReduced_depth0_recovery_512/1024` connect the same reduced pair
  to depth-0 modular-to-integer recovery at both FIPS degrees. The literal
  modular NTT butterfly and limb arrays remain separate.
- `FixedPoint/NTRUSolveModular.lean` formalizes modular pieces of the
  compiled NTRUSolve arithmetic: `butterfly_inverse_congruence` proves the
  radix-2 butterfly is invertible modulo `p` when `2` and the twiddle are
  invertible modulo `p`, and `recomputedG_mod_congruence` proves that
  modular recomputation `G' = (q + g*F') * inv(f)` implies
  `f*G' - g*F' == q (mod p)`. The literal recursive NTT butterfly schedule
  and limb-array implementation remain separate.
- `FixedPoint/NTRUSolveNTTArray.lean` formalizes a recursive modular
  radix-2 butterfly network on array pairs: `bflyForward` with twiddle list,
  `bflyInverse` with inverse twiddles and `2^-1`, `PairCong` coefficientwise
  congruence, `bflyForward_inverse_cong` for one recursive stage, and
  `network_inverse_cong` proving forward-then-inverse round trip is the
  identity modulo `p` for arbitrary stage lists. The literal Montgomery/NTT
  word-level arithmetic and limb arrays remain separate.
- `FixedPoint/NTRUSolveWordArith.lean` models the literal 31-bit modular
  word operations from `kgen_inner.h`: `mpSetModel`, `mpAddModel`, and
  `mpSubModel`, with range and congruence theorems (`mpSet_range`,
  `mpAdd_range`, `mpAdd_congruence`, `mpSub_range`,
  `mpSub_congruence`, plus `mpHalfModel` with `mpHalf_range` and
  `mpHalf_congruence`). `low32`/`mpMmulModel` models Montgomery
  multiplication `mp_mmul`, with `mpMmul_range` and `mpMmul_congruence`
  (`p` divides `2^32*result - a*b` under the code's input bound and
  `2^32 | p*p0i + 1`). `NTRUSolveWordDiv.lean` models the 62-step
  bit-loop `mp_div` with an extended-GCD invariant and proves range and
  inverse congruence (`mpDivModel_range`, `mpDivModel_congruence`).
  `NTRUSolveWordStage.lean` lifts word butterflies to the abstract NTT
  stage and round trip modulo `p`; `NTRUSolveWordG.lean` proves the literal
  word recomputed-G congruence at `p0`; `NTRUSolveTwiddleGen.lean` models
  the literal squaring and Montgomery twiddle recurrences and closes the
  twiddle-relation hypothesis on `wordStage_roundtrip_cong_p0`.
  `NTRUSolveFxrLimbs.lean` models the two-limb `fxr` representation, its
  wrapping scalar operations, round, depth-0 downscale conversion, and
  fixed-size array views linked to `fxrRoundDivList`;
  `NTRUSolveRevNTT.lean` models `revBits`/`revArray` scatter and the
  fused 4-point word block plus two-layer stage congruence. The full
  `logn` outer-loop schedule is modeled in `NTRUSolveNTTSchedule.lean`
  (`run_cong`, `mpNTT_even_cong`, `mpNTT_odd_cong`, `oddInitial_cong`).
  Concrete twiddle lookup from `revArray` and the flat-buffer isomorphism
  are in `NTRUSolveNTTConcrete.lean` (`p0Scattered_relation`,
  `decodeIdx_flatIdx`, `p0_mpNTT_even_flat_cong`,
  `p0_mpNTT_odd_flat_cong`), with stage-index bounds
  (`runStagesInRange_of_invariant`), no-fallback valid stages
  (`p0TwWord_eq_scattered`), and the `logn = 1` path
  (`p0_mpNTT_log1_cong`); `NTRUSolveFxrMulDiv.lean` supplies the literal
  limb `fxr_mul` and bit-loop `inner_fxr_div` models connected to the
  inner array quotient path; `NTRUSolveFFTLimbs.lean` models the fused
  FFT butterflies, full iterative FFT schedules, frequency division, and
  component rounding to `innerFxrRoundDivArray`; `NTRUSolveFFTTable.lean`
  instantiates the literal 1024-entry `GM_TAB` table and the 512/1024
  forward/inverse FFT schedules; `NTRUSolveFxrWrap.lean` gives
  unconditional wrapping semantics for `fxrMulLimbs`/`fxrDivFxr` and a
  reduced-hypothesis FFT division/rounding bridge. AVX2 paths remain
  separate.
- `FixedPoint/NTRUSolveWordDiv.lean` models the 62-iteration binary
  extended-GCD loop of the compiled modular division `mp_div` in
  `kgen_mp31.c` (`DivState`, `mpDivInit`, `mpDivStep`, `mpDivLoop`,
  `mpDivModel`). The loop invariant `divInv` tracks
  `a*x == u*y` and `b*x == v*y (mod p)`, word ranges, and odd `b`;
  `mpDivLoop_invariant` proves it for all iteration counts, and
  `mpDivModel_range` plus `mpDivModel_congruence` give range and
  `v*y == x (mod p)` for the compiled 62-step call when the final gcd word
  is 1. The limb arrays remain separate.
- `FixedPoint/NTRUSolveWordStage.lean` connects the word arithmetic in
  `NTRUSolveWordArith.lean` to the abstract butterfly network in
  `NTRUSolveNTTArray.lean`: `wordBflyForward` and `wordBflyInverse` use
  `mp_add`, `mp_sub`, `mp_mmul`, and `mp_half`; under the Montgomery
  twiddle relation `p | 2^32 * w - s` they agree with
  `bflyForward`/`bflyInverse` modulo `p` (`wordBflyForward_cong`,
  `wordBflyInverse_cong`), preserve `[0, p)` (`wordBfly*_range`), and a
  word forward stage followed by a word inverse stage recovers the input
  modulo `p` (`wordStage_roundtrip_cong`, instantiated at `p0` in
  `wordStage_roundtrip_cong_p0`). The shared p0 constants are
  `p0 = 2147473409`, `p0i = 2042615807`, `R32 = 2^32`.
- `FixedPoint/NTRUSolveWordG.lean` models the literal word-level
  recomputation of G from `solve_NTRU_depth0` using `wordMf`, `wordMg`,
  `wordFp`, `wordNum`, `wordG`, and `wordRecomputeStep` with
  `R2_0 = 419348484` and `Q0 = 12289`. Under the `mp_div` gcd condition,
  `word_recomputeG_congruence_p0` and `wordRecomputeStep_congruence_p0`
  prove `p0 | tf*G' - tg*F' - Q0`, matching the modular recomputed-G
  contract in `NTRUSolveModular.lean`.
- `FixedPoint/NTRUSolveTwiddleGen.lean` models the literal twiddle
  recurrence from `mp_mkgm`, `mp_mkigm`, and `mp_mkgmigm`: repeated
  squaring (`montSqLoop`, `plainSqLoop`), the initial `mp_R` / `mp_hR`
  values (`mpRModel`, `mpHModel`), and the Montgomery sequence
  (`montSeq`, `powList`). It proves the plain forward/inverse lists
  satisfy `TwiddleInv` (`p0Plain_twiddle_inv`), the generated Montgomery
  lists satisfy `TwiddleMont` and `TwiddleInvMont`
  (`p0TwiddlesForward_mont`, `p0TwiddlesInverse_mont`), range
  preservation (`p0TwiddlesForward_range`), and that the generated
  lists satisfy `wordStage_roundtrip_cong_p0`
  (`p0GeneratedTwiddles_roundtrip`) with concrete FIPS constants
  `p0GPlain = 383167813`, `p0IGPlain = 1083842360`, `p0Inv2 = 1073736705`.
  The `REV10` array scatter and AVX2 generation path remain separate.
- `FixedPoint/NTRUSolveFxrLimbs.lean` models the two-limb (32+32 bit)
  representation of the compiled 64-bit `fxr` type from `kgen_inner.h`:
  `Fxr`, `raw`, `signedRaw`, `fxrOfNat`, wrapping scalar operations
  `fxrAdd`, `fxrSub`, `fxrNeg`, `fxrDouble`, `fxrMul2e` with signed-value
  theorems, `fxrRoundLimbs_eq_model` tying the compiled add-shift round to
  `fxrRoundModel`, and the depth-0 downscale conversion
  `depth0DownscaleArray` (`fxr_of_scaled32((uint64_t)t3[i] << 22)`) with
  `depth0DownscaleArray_signedRaw` giving `t3[i]*2^22`. Fixed-size array
  views (`FxrArray n = Fin n -> Fxr`) model `vectAdd`, `vectNeg`,
  `vectMul2e`, `vectAdj`, `fxrRoundArray`, and `fxrRoundDivArray`;
  `arrayToList_roundDiv` proves the array quotient map equals
  `fxrRoundDivList` on `List.ofFn`, and `fxrRoundDivArray_contract`
  gives the pointwise contract matching `fxrBabaiK`. The actual limb
  multiply `fxr_mul`, bit-loop `inner_fxr_div`, and fused FFT butterfly
  arrays remain separate.
- `FixedPoint/NTRUSolveRevNTT.lean` models the literal `REV10`
  bit-reversal scatter and the fused radix-4 butterfly kernel of `mp_NTT`:
  `revBits` is the b-bit reversal with `revBits_lt_two_pow`,
  `revBits_testBit`, and `revBits_involutive`; `revArray` scatters a
  twiddle sequence into bit-reversed positions (`revArray_involutive`,
  `revArray_write`). `fused4Plain`/`fused4Word` model the 4-point inner
  block of `mp_NTT` using `mp_add`, `mp_sub`, `mp_mmul`, and
  `fused4Word_cong` proves congruence modulo `p` with the plain block
  under the Montgomery twiddle relations. `fusedStagePlain`/
  `fusedStageWord` lift this to an `m`-block, four-quarter stage
  (`fusedStageWord_cong`) and `fusedStagePlain_eq_layers` identifies the
  fused block with two radix-2 layers (`layerA`, then `layerB`). The full
  `logn`-indexed outer loop with its odd initial stage and final stage
  reshape, plus AVX2 paths, remain separate.
- `FixedPoint/NTRUSolveNTTSchedule.lean` formalizes the full
  `logn`-indexed outer loop of `mp_NTT` on `Arr m d = Fin m -> Fin 4 ->
  DigitIdx d -> Int`, where `DigitIdx d` is the tuple of remaining base-4
  digits. `fusedStageArrPlain`/`fusedStageArrWord` apply the fused
  radix-4 stage, `reshapeArr` merges the old block index and quarter digit
  into the next block index (`m -> 4*m`, `d -> d-1`) using division only
  by the constant 4, and `runPlain`/`runWord` run the full `d+1` stage
  schedule down to the final `d = 0` stage. `run_cong` proves congruence
  modulo `p` from stage-twiddle Montgomery relations; `oddInitialPlain`/
  `oddInitialWord` model the odd-log half-buffer radix-2 stage and
  `oddInitial_cong` proves its congruence. `mpNTT_even_cong` and
  `mpNTT_odd_cong` instantiate the schedule for `logn = 2*S` and
  `logn = 2*S+1`. Concrete twiddle lookup from `revArray` and a flat-buffer
  isomorphism remain separate.
- `FixedPoint/NTRUSolveNTTConcrete.lean` closes the concrete twiddle
  lookup and flat-buffer bridge: `flatIdx`/`decodeIdx` implement the
  isomorphism between `Arr m d` and the C flat `uint32_t *a` layout
  `FlatArr m d = Fin (m * 4^(d+1)) -> Int`, with both round trips
  (`decodeIdx_flatIdx`, `flatIdx_decodeIdx`) and `toArr`/`fromArr`
  inverses. `p0ScatteredForward`/`p0ScatteredPlain` apply `revArray` to
  the generated `p0TwiddlesForward`/`p0PlainForward` lists and satisfy
  `p0Scattered_relation`; `p0TwWord`/`p0TwPlain` extract
  `gm[i+m]`, `gm[2(i+m)]`, `gm[2(i+m)+1]` with `nttTw_relation`.
  `p0_mpNTT_even_cong`, `p0_mpNTT_odd_cong`, and their flat versions
  `p0_mpNTT_even_flat_cong`/`p0_mpNTT_odd_flat_cong` instantiate the full
  schedule on concrete twiddles and flat buffers. Valid stage indices are
  bounded (`nttTw_indices_lt`, `p0_even_stages_in_range`,
  `p0_odd_stages_in_range`), the zero fallback is removed at valid stages
  (`p0TwWord_eq_scattered`), and the `logn = 1` two-point path is
  modeled (`p0_mpNTT_log1_cong`). AVX2 paths and the limb
  `fxr_mul`/`inner_fxr_div` remain separate.
- `NTRUSolveNTTConcrete.lean` also closes the remaining NTT schedule edge
  cases: `nttTw_indices_lt` proves for any stage parameter `m,d` with
  `m*4^(d+1)=n` that `i+m`, `2(i+m)`, `2(i+m)+1 < n`; `RunStagesInRange`,
  `runStagesInRange_of_invariant`, `p0_even_stages_in_range`, and
  `p0_odd_stages_in_range` show every stage reached from the logn
  schedule satisfies these bounds; `p0TwWord_eq_scattered` and
  `p0TwPlain_eq_scattered` remove the zero fallback at valid stages. The
  special `logn=1` two-point path is modeled by `ntt1Plain`/`ntt1Word`,
  `ntt1FlatPlain`/`ntt1FlatWord`, and `p0_mpNTT_log1_cong`.
- `FixedPoint/NTRUSolveFxrMulDiv.lean` formalizes the literal limb-level
  `fxr_mul` and the 64-step bit-loop `inner_fxr_div`:
  `hiSigned`, `signedRaw_split`, `fxrMulTerms`, `fxrMulLimbs`, and
  `signedRaw_fxrMulLimbs` prove the 32-bit-limb fallback formula computes
  `fxrMulModel = fdiv (x*y) 2^32` under the no-overflow bound. For
  division, `innerDivBit`, `innerDivPrefixLoop`, `innerDivRawLoop`
  implement the literal bit loop and its shifted-quotient form;
  `innerDivPrefixLoop_spec` and `innerDivRawLoop_final` prove the final
  quotient `floor(x*2^32/y)` and doubled remainder; `innerFxrDivModel`,
  `innerFxrDivLoopSigned_eq_model`, `innerFxrDivModel_contract`,
  `innerFxrDivFromFxr_eq_model`, `innerFxrRoundDivModel_contract`, and
  `innerFxrRoundDivArray_contract` connect it to the array quotient path.
  The `fxr_mul` AVX2 path remains separate.
- `FixedPoint/NTRUSolveFFTLimbs.lean` formalizes the fused fixed-point
  FFT butterfly arrays: `fxrOfSigned` re-encodes signed raw values into
  `Fxr` (`signedRaw_fxrOfSigned`), `fxrHalf` models `fxr_div2e(_,1)`
  (`signedRaw_fxrHalf`), `Fxc`/`fxcAdd`/`fxcSub`/`fxcHalf`/`fxcMul`
  implement the Karatsuba complex arithmetic, and
  `fftButterflyForward`/`fftButterflyInverse` implement the fused
  forward/inverse butterflies. `FFTArr`, `fftStageForward`/
  `fftStageInverse`, `reshapeFFT`, and `runFFTForward`/`runFFTInverse`
  model the complete iterative block/quarter FFT schedules.
  `fxrDivFxr`, `vectDivSelfadj`, `fxcRoundReal`/`fxcRoundImag`, and the
  theorems `fxcRoundReal_div_eq_innerRoundDiv`/
  `fxcRoundImag_div_eq_innerRoundDiv` connect the frequency-domain
  division and component rounding to `innerFxrRoundDivArray`. The AVX2
  FFT kernels and literal `GM_TAB` constants remain separate.
- `FixedPoint/NTRUSolveFFTTable.lean` transcribes all 1024 literal
  `GM_TAB` fixed-point complex twiddle constants from `kgen_fxp.c` into
  `gmTabRaw`, maps them to `Fxr` pairs in `gmTabList`, and instantiates
  `fftTwForward`/`fftTwInverse` plus the full `fft512Forward`,
  `fft512Inverse`, `fft1024Forward`, and `fft1024Inverse` schedules.
  `gmTabList_length` checks the 1024-entry table length. The AVX2 table
  consumers remain separate.
- `FixedPoint/NTRUSolveFxrWrap.lean` removes conditional overflow
  assumptions from the raw encodings: `wrapSigned64` is the signed
  interpretation of low 64 bits, `wrapSigned64_eq_self_of_bounds` and
  `signedRaw_fxrOfSigned_wrap` give the unconditional re-encoding law,
  `signedRaw_fxrMulLimbs_wrap` gives `fxrMulLimbs` modulo-2^64 semantics
  without hypotheses, and `signedRaw_fxrDivFxr_wrap` gives the wrapped
  inner-division encoding. `fxcRoundReal_div_eq_innerRoundDiv'` and
  `fxcRoundImag_div_eq_innerRoundDiv'` reduce the FFT division/rounding
  bridge from four range hypotheses to two quotient-range bounds;
  `RatSqrt2Field.lean` formalizes the concrete quadratic field
  `Q(sqrt(2))` arithmetic and inverse; `RatSqrt2Order.lean` defines the
  positive cone, proves totality of the sign, and handles integer
  positivity.
- `FixedPoint/RatSqrt2Field.lean` formalizes the concrete quadratic
  field `Q(sqrt(2))` on `Q2 = Rat × Rat`: `rat_sqrt2_irrational` proves
  2 is not a rational square, `q2Norm_ne_zero` and `q2Inv_mul_cancel`
  prove the norm denominator is nonzero off zero and construct the
  inverse, and `q2CRing` gives the commutative ring structure. The
  ordered-field comparison law is completed in `RatSqrt2Closure.lean`,
  and the first-tower fixed-element map is completed in
  `RatSqrt2Tower.lean`.
- `FixedPoint/RatSqrt2Order.lean` starts the ordered comparison on Q2:
  `q2Nonneg`, constructors `q2Nonneg_mk_first`/`q2Nonneg_mk_second`,
  `q2Nonneg_zero`, `q2Nonneg_one`, `q2Nonneg_of_first_quadrant`,
  `rat_sq_nonneg`/`rat_sq_pos_of_ne`, totality `q2Nonneg_neg_or`, and
  the integer test `q2Nonneg_ofInt_iff`. Addition closure, multiplication
  closure, inverse positivity, and the full `OrderedField` instance are
  completed in `RatSqrt2Closure.lean`.
- `FixedPoint/RatSqrt2Closure.lean` completes the concrete ordered field
  on Q(sqrt(2)): quadratic-order helper lemmas, the positive-cone case
  split `q2Nonneg_cases`, all addition-closure cases and `q2Nonneg_add`,
  the norm identity `q2Norm_mul`, sign characterization
  `q2Nonneg_iff_sign`, multiplication closure `q2Nonneg_mul`, inverse
  positivity `q2Inv_nonneg`, and the concrete `q2OrderedField`.
- `RatSqrt2Closure.lean` also contains `rat_add_le_lt_add`, the
  difference bounds `rat_diff_sq_le_two` and `rat_diff_sq_ge_two`, and
  the mixed `BC` addition case `q2Nonneg_add_caseBC`.
- `RatSqrt2Closure.lean` also proves `q2Norm_mul` (the norm is
  multiplicative), `q2Nonneg_iff_sign`, `q2Inv_nonneg`, and assembles
  `q2OrderedField : OrderedField`. `RatSqrt2Tower.lean` constructs
  `firstTowerRootRealModel : RootRealModel firstTowerConj`, mapping
  first-tower fixed elements `((a,0),(b,-b))` to `a + b*sqrt(2)`.
- `FixedPoint/RatSqrt2TowerSecond.lean` starts the second tower step:
  `secondTowerConj = extendRootedConj firstTowerConj`, and
  `secondTower_fixed_coords` characterizes fixed elements by
  `x.re.re.im = 0`, `x.re.im.im = -x.re.im.re`,
  `x.im.re.re = -x.im.im.im`, `x.im.re.im = -x.im.im.re`.
  `secondTower_fixed_decomp` writes every fixed element as
  `a + b*s2` with `a,b` fixed in the first tower, where
  `secondTowerS2_sq` proves `s2^2 = 2 + s1` and
  `firstTowerVal_S1` identifies `s1` with `sqrt(2)`. The concrete second
  ordered field is `secondOrderedField` in `OrderedQuadQ2.lean`, and
  `SecondTowerRealModel.lean` defines `secondTowerVal` and proves
  `secondTowerRootRealModel : RootRealModel secondTowerConj` (val_zero,
  val_one, val_add, val_mul, val_ofInt). FIPS-degree `RootRealModel`
  instances remain open.
- `FixedPoint/OrderedQuadField.lean` adds `LinearOrderedField` and
  strict-order/square/inverse/product-order helper lemmas.
  `QuadOrderedGeneric.lean` constructs `QuadOFG.orderedField`, a concrete
  ordered quadratic extension for a linearly ordered field with positive
  nonsquare radicand and supplied norm multiplicativity.
  `OrderedQuadQ2.lean` instantiates `secondOrderedField : OrderedField`
  and `secondLinearOrderedField : LinearOrderedField` at
  `a2 = 2 + sqrt(2)` over `q2OrderedField`, with `a2_pos`,
  `a2_nonsquare_QLF`, and `e2Norm_mul_QLF`. `QuadOrderedGeneric` also
  proves antisymmetry (`orderedField_le_antisymm` and
  `linearOrderedField`), and proves `norm_mul_generic` unconditionally
  via the quadratic conjugation involution (`qConj_mul`, `quadMul_conj`,
  `qEmbed_mul`). `linearOrderedFieldAuto` therefore constructs the next
  ordered quadratic extension from positivity and nonsquareness alone,
  without a separate norm-multiplicativity hypothesis.
- `FixedPoint/ThirdTowerField.lean` constructs the third quadratic
  extension radicand `a3 = 2 + s2` over `secondLinearOrderedField`.
  It proves `a3_pos` via `secondLinearOrderedField` and
  `a3_nonsquare` via `e2Norm_mul` and `rat_sqrt2_irrational`, then
  instantiates `thirdLinearOrderedField` with `linearOrderedFieldAuto`
  and `thirdOrderedField : OrderedField`. It also proves
  `secondTowerS2_val` (the second-tower generator maps to `(0,1)` in
  E2), `a3_eq_two_add_S2` (radicand equals `2 + s2`), and defines
  `thirdTowerConj` with `thirdTowerConj_n = 16`. It also defines the
  concrete third generator `thirdTowerS3` (root plus its conjugate),
  proves `thirdTowerS3_fixed`, and proves `thirdTowerS3_sq`
  (`s3^2 = 2 + s2` embedded in `thirdTowerConj`). The full third-tower
  fixed-coordinate decomposition, valuation, and FIPS-degree
  `RootRealModel` remain open.
- `FixedPoint/ThirdTowerCoords.lean` completes the third-tower
  conjugation-fixed coordinate decomposition. It defines
  `thirdImagFactor`, proves its fixedness and inverse relation
  `thirdImagFactor_mul_oneMinusQ`, defines `ThirdRing` and `firstEmbed3`,
  and proves `thirdTower_fixed_decomp_explicit`: every fixed third-tower
  element is `firstEmbed3 x.re + firstEmbed3 (thirdImagFactor x.im) * s3`.
  The third-tower valuation `RootRealModel` and FIPS-degree instances
  remain open.
- `FixedPoint/ThirdTowerRealModel.lean` begins the third-tower
  valuation into `thirdOrderedField`: defines `E3`,
  `thirdTowerRawVal`, and `thirdTowerVal`, and proves
  `thirdTowerRawVal_zero`, `thirdTowerRawVal_one`, `thirdTowerRawVal_add`,
  `thirdTowerRawVal_ofInt`, plus `thirdTowerVal_zero`,
  `thirdTowerVal_one`, `thirdTowerVal_add`, and `thirdTowerVal_ofInt`.
  It also proves `thirdImagFactor_mul_oneMinusQ_fixed`,
  `thirdTowerTwoPlusS2_fixed`, `thirdTowerRawVal_A` (the radicand maps
  to `a3`), and `firstEmbed3_add`/`firstEmbed3_mul` (the embedding is a
  ring homomorphism). It also proves `thirdTowerS3_mul_sq`,
  `thirdTower_ad`, `thirdTower_bc`, `thirdTower_bd_sq`,
  `thirdRing_mul_add_right`, `thirdTower_mul_decomp`,
  `secondTower_fixed_add/mul`, `thirdTowerRawVal_embed_decomp`,
  `thirdTowerRawVal_mul`, and `thirdTowerVal_mul`, and constructs
  `thirdTowerRootRealModel : RootRealModel thirdTowerConj` over
  `thirdOrderedField`.
- `FixedPoint/TowerStepGeneric.lean` generalizes the first next-step
  generator construction to an arbitrary `RootedConj b`. It defines
  `towerRootT`, `towerStepS`, proves `towerStepS_eq` (the new generator
  is the new root plus its conjugate), `towerStepS_fixed` under
  `extendRootedConj b`, and `towerStepS_sq`:
  `s_new^2 = 2 + s_old` embedded in `extendRootedConj b`, where
  `s_old = root + conj root`. It proves `towerQ_conj_mul`
  (`conj(q) * q = 1` for `q = root^(n-1)`) and
  `towerOneMinusQ_mul_fixed_twisted`: multiplying a conjugation-fixed
  element by `1 - q` lands in the twisted subspace
  `v = -conj(v) * q`. It defines `HasTwistedFactor b` and proves
  `fixed_decomp_of_factor`: if every twisted element of `b` factors as
  `v = (1 - q) * w` with `w` fixed, then every fixed element of
  `extendRootedConj b` is `u + w * s_new` with `u,w` fixed. It also
  proves the concrete base twisted-factor lemma
  `rootedBase_twisted_factor` for Cpx, and packages it as
  `rootedBase_hasFactor : HasTwistedFactor rootedBaseConj`. It also
  defines `HasPlusFactor` (factorization by `1 + q`), proves
  `rootedBase_hasPlusFactor`, and packages both base properties as
  rootedBase_hasTowerFactors : HasTowerFactors rootedBaseConj`. It proves
  extension propagation `extend_hasTwistedFactor`, `extend_hasPlusFactor`,
  and `extend_hasTowerFactors`, then runs the induction
  `iterateExtConj_hasTowerFactors` and obtains the concrete FIPS-degree
  factor instances `rooted512Conj_hasTowerFactors` and
  `rooted1024Conj_hasTowerFactors`.
- `FixedPoint/OrderedTowerInduction.lean` starts the generic ordered-field
  induction. `TowerFieldState` carries a `LinearOrderedField`, the tower
  generator image `s`, nonnegativity and `s < 2`, and the nonsquare
  invariants for `2 + s` and `2 - s`. `towerFieldStep` constructs the next
  `QuadOFG.linearOrderedFieldAuto` extension by the radicand `2 + s`,
  proves the two new generator inequalities from the quadratic norm, and
  transports both nonsquare invariants using `QuadOFG.norm_mul_generic`.
  `ratTowerState` supplies the base state over `Rat`, and
  `towerFieldStateIterate` iterates the step.
- `FixedPoint/TowerRealBridge.lean` adds the cyclotomic bridge state
  `TowerRealBridge b` over a `LinearOrderedField`, carrying fixed-element
  valuation laws, generator image `s`, positivity and nonsquareness facts,
  canonical `factor` and `plusFactor` maps, and cancellation of `1-q` and
  `1+q` on fixed elements. It proves `factor_zero`, `factor_add`,
  `factor_fixed_mul`, `twisted_oneMinusQ_fixed`,
  `factor_oneMinusQ_fixed`, `plusFactor_add`, `plusFactor_fixed_mul`,
  `plusFactor_of_fixed`, and `plusFactor_twisted_add_fixed`.
- `FixedPoint/TowerRealBridgeStep.lean` proves the successor bridge
  `successorBridge : TowerRealBridge b -> TowerRealBridge (extendRootedConj b)`
  together with the next valuation zero, one, addition, multiplication,
  and integer laws; successor factor/plus-factor maps; and `1±q`
  cancellation. It defines the base bridge `baseBridge` over `Rat`,
  iterates via `bridgeIterate`, and constructs the concrete FIPS-degree
  models `rooted512RootRealModel : RootRealModel rooted512Conj` and
  `rooted1024RootRealModel : RootRealModel rooted1024Conj`.
- `FixedPoint/NTRUSolveAVX2NTT.lean` adds a lane-level AVX2 radix-2
  NTT model: `Vec8`, `avx2MmulX8`/`avx2AddX8`/`avx2SubX8`/`avx2HalfX8`,
  `avx2BflyForward`/`avx2BflyInverse`, and the eight-lane block stages
  `avx2StageForward`/`avx2StageInverse`. It proves lane-wise equality
  with `wordBflyForward`/`wordBflyInverse`, range preservation, and
  modular congruence laws including `p0` corollaries
  `avx2BflyForward_cong_p0` and `avx2StageForward_cong_p0`.
- `FixedPoint/NTRUSolveAVX2Tail.lean` formalizes the fused eight-word
  `mp_NTT8` forward tail as a three-layer `Oct` network: `stage1Word`,
  `stage2Word`, `stage3Word` and their plain counterparts, with
  `mpNTT8TailWord_cong` and the concrete `mpNTT8TailWord_cong_p0`.
- `FixedPoint/NTRUSolveAVX2InvTail.lean` formalizes the fused eight-word
  `mp_iNTT8` inverse tail as the reverse three-layer `Oct` network:
  `invStage1Word`, `invStage2Word`, `invStage3Word` and their plain
  counterparts. It proves `mpINTT8TailWord_cong`, the concrete
  `mpINTT8TailWord_cong_p0`, and range preservation
  `mpINTT8TailWord_range_p0`. The congruence uses the reduced-input
  hypothesis of `wordBflyInverse_cong`.
- `FixedPoint/NTRUSolveAVX2FFT.lean` models the four-lane FFT helpers
  `avx2FxrMulX4`, `avx2FxrSqrX4`, `avx2FxrHalfX4`, `avx2FxrDivX4`, and
  `avx2FxcMulX4`, with lane lemmas `avx2FxrMulX4_signedRaw`,
  `avx2FxrSqrX4_signedRaw`, `avx2FxrDivX4_signedRaw`,
  `avx2FxrHalfX4_signedRaw`. It models the six AVX2 vector kernels as
  blocks of four over paired re/im half arrays (`avx2VectMulFFT`,
  `avx2VectAdjFFT`, `avx2VectMulSelfadjFFT`, `avx2VectDivSelfadjFFT`,
  `avx2VectNormFFT`, `avx2VectInvnormFFT`) and proves pointwise equality
  with the scalar fallback models (`scalarVect*FFT`). It also connects
  `avx2VectDivSelfadjFFT` to the rounding bridge
  `innerFxrRoundDivArray` (`avx2VectDivSelfadjFFT_roundReal_eq_innerRoundDiv`,
  `avx2VectDivSelfadjFFT_roundImag_eq_innerRoundDiv`). Register-level x86
  lane permutation semantics remain open.
- `FixedPoint/NTRUSolveAVX2FFT4.lean` models the fused eight-word
  `fxp_FFT4`/`fxp_iFFT4` lane kernels (`fxpFFT4`, `fxpIFFT4`) and proves
  pointwise equality with the scalar two-stage reference
  (`fxpFFT4_eq_scalar`, `fxpIFFT4_eq_scalar`).
- `FixedPoint/NTRUSolveAVX2FFTFull.lean` models the full AVX2 forward and
  inverse FFT schedules on the flat complex array (`flatFFTSize logn =
  2^(logn-1)`). It defines four-lane stage models, the scalar flat stage
  and schedules, the fused eight-word tail/head wrappers, and full
  `avx2VectFFT`/`avx2VectIFFT` with the `logn < 4` scalar fallback. It
  proves lane-stage equivalence (`flatVectorStageForward_eq_stage`,
  `flatVectorStageInverse_eq_stage`), fused tail/head equivalence
  (`flatFusedFFT4Tail_eq_stages`, `flatFusedIFFT4Head_eq_stages`), schedule
  composition (`flatVectorForwardSteps_eq_stages`,
  `flatVectorInverseFrom_eq_stages`, `flatForwardSteps_append`,
  `flatInverseFrom_head_two`), and the full schedule identities
  `avx2VectFFT_eq_scalarFlatFFTForward` and
  `avx2VectIFFT_eq_scalarFlatFFTInverse`.
- `FixedPoint/NTRUSolveAVX2Reg.lean` adds a register-level 256-bit word
  model (`Reg256 = Fin 4 -> Nat`) for the AVX2 add/sub and lane-permutation
  intrinsics used by the fused FFT kernels and FFT block loops:
  `regAddEpi64`, `regSubEpi64`, `regPermute2x128_20`,
  `regPermute2x128_31`, `regUnpackLoEpi64`, `regUnpackHiEpi64`, and
  `regPermute4x64D8`. It proves raw-word pointwise equalities with
  `vec4AddC`, `vec4SubC`, `permLo128`, `permHi128`, `unpackLo64`,
  `unpackHi64`, and `perm4x64D8` for both real and imaginary 64-bit
  registers.
- `FixedPoint/NTRUSolveAVX2Sqr.lean` models the literal `fxr_sqr_x4`
  word sequence (`fxrSqrX4Word`) and proves `fxrSqrX4Word_eq_raw`
  against `fxrSqrLimbs` (equivalently `fxrMulLimbs x x`) and the
  register-level `raw_avx2FxrSqrX4`.
- `FixedPoint/NTRUSolveAVX2FxcMul.lean` models `fxc_mul_x4` at register
  level (`fxcMulX4Reg`) from the multiply/add/sub sequences and proves
  raw-lane equalities with the semantic `avx2FxcMulX4`
  (`raw_avx2FxcMulX4_re/im`).
- `FixedPoint/NTRUSolveCombined.lean` provides one combined theorem
  `avx2Safe5Pipeline_combined`: Safe5 at 96/128 for the maximal `Dmax`
  instance, their width-independence equality, and the full register-level
  AVX2 pipeline bundle (multiply/square/half/complex-multiply/division and
  the bound-based division-rounding bridge) under their combined hypotheses.
  Its concrete corollary `avx2Safe5Pipeline_combined_concrete` discharges
  every register/pipeline bound hypothesis by evaluation at a concrete
  call-site instance, leaving only the Safe5 parameter hypotheses explicit.
  A denominator-only variant `avx2Safe5Pipeline_combined_den` removes the
  division and rounding product bounds and the half boundary condition
  (using the wrap-aware half model), keeping only the multiply/square
  product bounds and divisor lower bounds.
- `FixedPoint/NTRUSolveAVX2Pipeline.lean` composes the register-level
  AVX2 word-model equalities and the bound-based division-rounding bridge
  into one theorem `avx2RegisterPipeline_correct` covering multiply,
  square, half, complex multiply, division, and the real/imag
  division-rounding bridge under the corresponding lane and product
  bounds.
- `FixedPoint/NTRUSolveAVX2Half.lean` models `fxr_half_x4`
  (`fxrHalfX4Word`) and proves `fxrHalfX4Word_eq_raw_Fxr` under the
  explicit boundary condition `raw x != 0x7fffffffffffffff`; the
  boundary case is a proved counterexample against `fxrHalf`
  (`fxrHalfX4Word_boundary_counterexample`) due to the C add-then-
  signed-shift interpretation.  For the literal sequence an unconditional
  equality is proved against the wrap-aware `fxrHalfC`
  (`fxrHalfX4Word_eq_raw_FxrC`), with register-level `raw_avx2FxrHalfC`;
  `raw_avx2FxrHalfX4` remains the `fxrHalf` conditional version.
- `FixedPoint/NTRUSolveAVX2Div.lean` completes the `avx2_fxr_div_x4` word
  model: it proves `avx2FxrDivX4Word_eq_loopSigned` (equality modulo
  `B64` to `innerFxrDivLoopSigned`) and `avx2FxrDivX4Word_eq_model`
  (equality modulo `B64` to `innerFxrDivModel`) using the front-end
  abs theorem, the sign-mask lemmas and the wrapping sign-tail lemmas.
  The equality is stated modulo `B64`, which handles the `qr = B64`
  boundary case of the quotient rounding.
- `FixedPoint/NTRUSolveAVX2Mul.lean` adds the register-level signed
  32-bit multiply/compare/shift/and model for `fxr_mul_x4`: `mask32`,
  `wordSraiEpi32_31`, `wordMulEpu32`, `wordSlli64`, `wordSrli64`,
  `wordAnd64`, and the literal instruction sequence `fxrMulX4Word`. It
  proves `fxrMulX4Word_eq_raw` (`fxrMulX4Word (raw x) (raw y) = raw
  (fxrMulLimbs x y)`), lifts the sequence to `Reg256` (`regFxrMulX4`),
  and proves the raw-word equality `raw_avx2FxrMulX4` with the semantic
  `avx2FxrMulX4` (plus `raw_avx2FxrSqrX4_apply`).
- `FixedPoint/NTRUSolveFxrMulBounds.lean` discharges the signed-63-bit
  fit hypotheses of `fxrMulLimbs`/`avx2FxrMulX4`/`avx2FxrSqrX4` from a
  single magnitude-product bound `|signedRaw x| * |signedRaw y| < 2^95`
  (`fxrMulModel_bounds_of_natAbs_mul_lt`,
  `signedRaw_fxrMulLimbs_of_mul_bound`,
  `avx2FxrMulX4_signedRaw_of_mul_bound`,
  `avx2FxrSqrX4_signedRaw_of_mul_bound`).  It also discharges the
  division fit hypotheses (`avx2FxrDivX4_signedRaw_of_mul_bound`) from
  the same style of quotient bound, and gives bound-only versions of the
  AVX2 division-rounding bridge
  (`avx2VectDivSelfadjFFT_roundReal_eq_innerRoundDiv_of_bound`,
  `avx2VectDivSelfadjFFT_roundImag_eq_innerRoundDiv_of_bound`).
- `FixedPoint/NTRUSolveFxrBounds.lean` adds input-bound discharges for
  remaining Fxr division and rounding hypotheses: it proves
  `innerFxrDivModel_natAbs_le_of_mul_bound`,
  `innerFxrDivFromFxr_eq_model_of_natAbs_lt`, and
  `innerFxrDivFromFxr_eq_model_of_den_ge`, discharging the fit hypothesis
  of `innerFxrDivFromFxr_eq_model` from a proved numerator/denominator
  bound. It also proves `fxcRoundReal_div_eq_innerRoundDiv_of_bound` and
  `fxcRoundImag_div_eq_innerRoundDiv_of_bound`, discharging the two
  quotient-range hypotheses of the reduced FFT division bridge from a
  concrete input bound. Other bridge hypotheses remain open.
- `FixedPoint/GeneralTrace.lean` proves the parameterized Safe5 family
  `general_trace_safe5_96/128` for F = f * 2^64; `GeneralTraceArbitrary.lean`
  extends it to arbitrary non-negative F with `mulQ64 3 F <= 2^62`;
  `GeneralTraceParams.lean` further allows arbitrary `invSigma` with
  `0 <= invSigma <= 2^58`, arbitrary sampler `z0` in [0, 18], and arbitrary
  branch `b` (`param_trace_safe5_96/128`,
  `param_trace_width_independent`). `GeneralTraceTwiddle.lean` further
  allows arbitrary butterfly twiddle `(wr, wi)` with `|wr| <= 2^64` and
  `|wi| <= 2^64` (`twiddle_trace_safe5_96/128`,
  `twiddle_trace_width_independent`). `GeneralTraceNewton.lean` further
  allows the Newton base `x` in `[2^64, 2^67 + 1]`
  (`newton_trace_safe5_96/128`, `newton_trace_width_independent`), with
  exact threshold lemmas `mulQ64_x_pow2_62_le_twoRaw_iff` (`x <= 2^67 + 1`)
  and `mulQ64_x_pow2_63_le_twoRaw_iff` (`x <= 2^66`).
  `GeneralTraceWide.lean` widens the target bound to
  `mulQ64 3 F <= 2^63` with Newton base `x` in `[2^64, 2^66]`
  (`wide_trace_safe5_96/128`, `wide_trace_width_independent`).
  `GeneralTraceMax.lean` widens the target bound further to
  `mulQ64 3 F <= 2^64` with Newton base `x` in `[2^64, 2^65]`
  (`max_trace_safe5_96/128`, `max_trace_width_independent`), with the exact
  threshold lemma `mulQ64_x_pow2_64_le_twoRaw_iff` (`x <= 2^65`).
  `GeneralTraceMax2.lean` reaches the maximum target bound
  `mulQ64 3 F <= 2^65` with Newton base fixed at `x = 2^64`
  (`max2_trace_safe5_96/128`, `max2_trace_width_independent`), using
  `newtonRecipStep_bounds_65` and `quad_le_pow2_64_all`.
  `GeneralTraceFrontier.lean` generalizes this to the parameterized
  frontier: for any `Xmax, Ymax` with `mulQ64 Xmax Ymax <= twoRaw`,
  `0 <= Ymax`, and `Ymax < 2^95`, every target with
  `mulQ64 3 F <= Ymax` and Newton base `x in [2^64, Xmax]` satisfies
  `frontier_trace_safe5_96/128` and `frontier_trace_width_independent`.
  The frontier condition is sharp for nonnegative Newton output:
  `newtonRecipStep_neg_of_overflow` proves that if `mulQ64 x y > twoRaw`
  with `y >= 2^64`, then `newtonRecipStep x y < 0`.
  `GeneralTraceExt.lean` extends the frontier past this boundary by the
  window `mulQ64 Xmax Ymax <= twoRaw + 2^19`: the Newton output may be as
  low as `-2^20`, `sqrtNewtonIter_neg_bounds` and
  `sqrtNewtonModel_bounds_ext` prove the eight-step square-root model maps
  this interval into `[0, 2^70]`, and
  `ext_trace_safe5_96/128`, `ext_trace_width_independent` give Safe5 and
  width independence for the extended window. `ext_frontier_strict_example`
  exhibits `Xmax = 2^64 + 1`, `Ymax = 2^65` outside the old frontier but
  inside the new one. `GeneralTraceExtWide.lean` widens the extension to
  `mulQ64 Xmax Ymax <= twoRaw + 2^31` with Newton output down to `-2^32`:
  `sqrtNewtonIter_neg_bounds_wide`, `sqrtNewtonModel_bounds_ext_wide`,
  `extWide_trace_safe5_96/128`, and `extWide_trace_width_independent`.
  `extWide_frontier_strict_example` gives the pair
  `Xmax = 2^64 + 2^20`, `Ymax = 2^65` outside the `+2^19` window but inside
  the `+2^31` window.
- `GeneralTraceExtParam.lean` parameterizes the extension for any `D` with
  `0 <= D <= 2^64` and `12*D + 1 <= 2^62`: Newton output is bounded below
  by `-3*D` (`newtonRecipStep_bounds_param`), the square-root model maps
  `[-3*D, 2^69]` into `[0, 2^70]` (`sqrtNewtonModel_bounds_param`), and
  `trace_paramD_safe5` gives Safe5 for
  `mulQ64 Xmax Ymax <= twoRaw + D`. The concrete instance `D = 2^58`
  yields `param58_trace_safe5_96/128`,
  `param58_trace_width_independent`, and
  `extParam58_strict_example` for `Xmax = 2^64 + 2^55`, `Ymax = 2^65`,
  outside the `+2^31` window but inside `+2^58`.  A new instance
  `D = 2^58 + 2^56` (`paramDtest_trace_safe5`) extends the concrete
  frontier beyond `D = 2^58`.  Width-specific and width-independent
  theorems (`paramDtest_trace_safe5_96/128`,
  `paramDtest_trace_width_independent`) are also proved.  The maximal
  integer parameter allowed by the window is instantiated as
  `Dmax = 384307168202282325` (`D_le_Dmax_of_bound`,
  `paramDmax_trace_safe5`, `paramDmax_trace_safe5_96/128`,
  `paramDmax_trace_width_independent`).
- `FixedPoint/NTRUSolveEndToEnd.lean` provides the combined theorem
  `avx2Safe5NTRU_endToEnd_512`, coupling Safe5 at `Dmax9` (96/128 and
  width independence), the register-level AVX2 word-model equalities and
  denominator-bound discharges, and the depth-0 NTRU integer-recovery
  theorem `fxrBabaiReduced_depth0_recovery_512`, and its 1024-degree
  counterpart `avx2Safe5NTRU_endToEnd_1024` using
  `fxrBabaiReduced_depth0_recovery_1024`.  The concrete-call-site variant
  `avx2Safe5NTRU_endToEnd_512_concrete` discharges all AVX2 lane and bound
  hypotheses by evaluation while keeping Safe5 and NTRU list hypotheses
  explicit.
- `FixedPoint/GeneralTraceExtParamWide.lean` sharpens the negative
  square-root Newton invariant to accumulated drift `3*N` and extends
  the Safe5 parameter window to `9*D <= 2^62`; the maximal integer
  instance is `Dmax9 = 512409557603043100` (`D_le_Dmax9_of_bound`,
  `paramDmax9_trace_safe5`, `paramDmax9_trace_safe5_96/128`,
  `paramDmax9_trace_width_independent`).
- `FixedPoint/GeneralTraceExtParamWider.lean` adds a scaled square-root
  invariant (`sqrtStep_bounds_scaled`, `sqrtNewtonIter_wider_bounds`)
  with drift `(5*N + 2)/2` and extends the window to
  `15*D + 2 <= 2^63`; the maximal integer instance is
  `Dmax15 = 614891469123651720` (`D_le_Dmax15_of_bound`,
  `paramDmax15_trace_safe5`, `paramDmax15_trace_safe5_96/128`,
  `paramDmax15_trace_width_independent`).
- `FixedPoint/GeneralTraceExtParamScale4.lean` tracks `4*y` with additive
  error `4` (`sqrtStep_bounds_scale4`, `sqrtNewtonIter_scale4_bounds`)
  and extends the window to `27*D + 12 <= 2^64`; the maximal integer
  instance is `Dmax27 = 683212743470724133` (`D_le_Dmax27_of_bound`,
  `paramDmax27_trace_safe5`, `paramDmax27_trace_safe5_96/128`,
  `paramDmax27_trace_width_independent`).
- `FixedPoint/NTRUSolveEndToEnd.lean` now uses `Dmax27` in both
  `avx2Safe5NTRU_endToEnd_512` and `avx2Safe5NTRU_endToEnd_1024`, and
  retains the 512 and 1024 concrete variants with AVX2 lane and bound
  hypotheses discharged by evaluation.
- `FixedPoint/GeneralTraceExtParamScale12.lean` uses a scale-12
  invariant with ceil-rounded step coefficients
  (`sqrtStep_bounds_scale12`, `sqrtNewtonIter_scale12_bounds`) and
  extends the window to `5*D + 4 <= 2^62`; the maximal integer instance
  is `Dmax5 = 922337203685477580` (`D_le_Dmax5_of_bound`,
  `paramDmax5_trace_safe5`, `paramDmax5_trace_safe5_96/128`,
  `paramDmax5_trace_width_independent`).  The current end-to-end theorems
  `avx2Safe5NTRU_endToEnd_512` and `avx2Safe5NTRU_endToEnd_1024`, plus
  their concrete variants, use `Dmax5`.
- `FixedPoint/NTRUSolveEndToEnd.lean` adds
  `avx2Safe5NTRU_endToEnd_512_concrete_params` and
  `avx2Safe5NTRU_endToEnd_1024_concrete_params`.  They fix concrete Safe5
  inputs (`e2eS0`, `e2eF = 2^64`, `e2eX = e2eXmax = 2^64`,
  `e2eYmax = 2^65`, `e2eInvSigma = 1`, zero twiddles and sampler input,
  `e2eB = false`) and discharge all Safe5 call-site hypotheses and all
  AVX2 pipeline bounds by evaluation.  Only the NTRU list hypotheses and
  the degree index hypothesis remain explicit.
- `FixedPoint/NTRUSolveEndToEnd.lean` also instantiates the NTRU list
  hypotheses with the concrete key `keyf = [127]`, `keyg = [32]`,
  `keyF = [120]`, `keyG = [127]` and empty FXR lists.  Then
  `fxrBabaiReduced [] [] keyf keyg keyF keyG = (keyF, keyG)` and
  `polyMul keyf keyG - polyMul keyg keyF` has constant coefficient
  `127*127 - 32*120 = 12289` with zero higher coefficients.  The
  resulting theorems `avx2Safe5NTRU_endToEnd_512_concrete_key` and
  `avx2Safe5NTRU_endToEnd_1024_concrete_key` have no NTRU list
  hypotheses left; only the degree index bound is explicit.
- `FixedPoint/NTRUSolveEndToEnd.lean` proves the concrete boundary
  condition `pipelinePx_half_boundary` for the four lanes of
  `pipelinePx` (`raw = 3`, distinct from `0x7fffffffffffffff`) and the
  non-wrap half equality `pipelinePx_half_word_eq`, which identifies
  `raw (avx2FxrHalfX4 pipelinePx j)` with
  `regFxrHalfX4 (fun j => raw (pipelinePx j))`.  This equality is now a
  conjunct of both concrete-key end-to-end theorems
  `avx2Safe5NTRU_endToEnd_512_concrete_key` and
  `avx2Safe5NTRU_endToEnd_1024_concrete_key`.
  The total piecewise characterization `pipelinePx_half_total` and its
  native specialization `pipelinePx_half_total_native` are also now
  conjuncts of both concrete-key end-to-end theorems, so the boundary
  correction is stated explicitly inside the end-to-end pipeline rather
  than only in the standalone half-word module.
  The same total piecewise characterization is also a conjunct of all
  six seed-driven 512/1024 end-to-end theorems (`seedKeyGen`,
  `seedShiftKey`, and `seedMaskKey` variants).
- `FixedPoint/NTRUSolveAVX2Half.lean` now proves the total
  boundary-safe characterization `fxrHalfX4Word_eq_raw_Fxr_total` for
  every `Fxr`: the word sequence equals `13835058055282163712` at raw
  boundary `0x7fffffffffffffff`, and equals `raw (fxrHalf x)` otherwise.
  Vector forms `regFxrHalfX4_eq_raw_Fxr_total` and
  `regFxrHalfX4_eq_raw_FxrC_total` cover all lanes without a hypothesis,
  and `fxrHalfC_boundary_raw` records the exact boundary output.
- `FixedPoint/GeneralTraceExtParamScale120.lean` adds a scale-120
  invariant with ceil-rounded step coefficients
  (`sqrtStep_bounds_scale120`, `sqrtNewtonIter_scale120_bounds`) and
  extends the Safe5 parameter window to `39*D + 16 <= 2^65`.  Its
  maximal integer instance is `Dmax39 = 945986875574848800`
  (`D_le_Dmax39_of_bound`, `paramDmax39_trace_safe5`,
  `paramDmax39_trace_safe5_96/128`,
  `paramDmax39_trace_width_independent`).  The current 512/1024 generic,
  concrete-parameter, and concrete-key end-to-end theorems use `Dmax39`.
- `FixedPoint/GeneralTraceExtParamExact.lean` proves monotonicity of
  `sqrtNewtonStep` and `sqrtNewtonIter` on the nonpositive branch
  (`sqrtNewtonStep_mono_neg`, `sqrtNewtonIter_mono_neg`), reduces the
  negative square-root lower bound to the concrete worst case
  `x = -sqrtNExact = -2844791192136769521`, and evaluates that case to
  establish `sqrtNewtonModel_normalized_exact`.  This yields the sharp
  numerical Safe5 instance `DmaxExact = 948263730712256507` with
  `DmaxExact_sharp` (`0 <= sqrtNewtonModel (-3*DmaxExact)` and
  `< 0` at `DmaxExact + 1`), `paramDmaxExact_trace_safe5`,
  `paramDmaxExact_trace_safe5_96/128`, and
  `paramDmaxExact_trace_width_independent`.  Those raw-chain theorems
  remain for the sharp boundary analysis; the 512/1024 end-to-end and
  weighted pipeline theorems were subsequently migrated to
  `completePinnedChainSafeSteps`, which removes the `DmaxExact`
  hypothesis.
- `FixedPoint/NTRUSolveEndToEnd.lean` defines the arbitrary-key predicate
  `ValidNTRUKey n num den f g Fz Gz`, recording coefficient bounds,
  length bounds, reduced-key bounds, and the modular NTRU identity.
  The theorems `avx2Safe5NTRU_endToEnd_512_validKey` and
  `avx2Safe5NTRU_endToEnd_1024_validKey` prove the complete Safe5,
  width-independence, and coefficient-recovery conclusion for every key
  satisfying this predicate.  The predicate is inhabited by
  `concrete_key_valid_512` and `concrete_key_valid_1024`.
- `FixedPoint/NTRUSolveEndToEnd.lean` defines the exact keygen-output
  relation `KeyGenOutput n f g F G`, which records coefficient bounds,
  length bounds, and the exact folded NTRU equation
  `foldMod n (f*G - g*F) = q`.  The theorem `keyGenOutput_to_valid`
  derives `ValidNTRUKey n [] [] f g F G` from it, and
  `avx2Safe5NTRU_endToEnd_512_keyGenOutput` and
  `avx2Safe5NTRU_endToEnd_1024_keyGenOutput` give the full end-to-end
  conclusion for every exact keygen output.  The concrete key inhabits
  `KeyGenOutput` via `concrete_key_keyGenOutput_512/1024`.
- `FixedPoint/NTRUSolveEndToEnd.lean` adds the executable checker
  `checkKeyGenOutput` (`listAbsLeBool`, length checks, and checked range
  of folded NTRU coefficients), defines
  `ExecKeyGenOutput n f g F G := checkKeyGenOutput n f g F G = true`,
  and proves `checkKeyGenOutput_sound` and
  `execKeyGenOutput_implies_keyGenOutput`.  The concrete key passes the
  checker by evaluation (`concrete_key_exec_512/1024`), and
  `avx2Safe5NTRU_endToEnd_512_execKeyGen` and
  `avx2Safe5NTRU_endToEnd_1024_execKeyGen` compose the executable
  relation with the full end-to-end conclusion.
- `FixedPoint/NTRUSolveEndToEnd.lean` defines an executable candidate
  key tuple `KeyTuple`, generator `candidateKeyGen n`, and acceptance
  function `candidateKeyGenAccepted n`.  Both
  `candidateKeyGen_512_accepted` and `candidateKeyGen_1024_accepted`
  are proved by evaluation, `candidateKeyGen_512_exec/1024_exec` turn
  them into `ExecKeyGenOutput`, and the unconditional theorems
  `avx2Safe5NTRU_endToEnd_512_candidate` and
  `avx2Safe5NTRU_endToEnd_1024_candidate` compose the emitted candidate
  through the executable keygen relation to Safe5 and all recovered
  coefficients.
- `FixedPoint/NTRUSolveEndToEnd.lean` adds a seed-driven candidate path
  `keyTable` with eight distinct coefficient-bounded keys satisfying
  `f*G - g*F = 12289`, `seedKeyGen n seed` selecting by `seed % 8`, and
  `seedKeyGenAccepted`.  The theorems `seedKeyGen_512_accepted` and
  `seedKeyGen_1024_accepted` cover every seed, and
  `avx2Safe5NTRU_endToEnd_512_seedKeyGen` and
  `avx2Safe5NTRU_endToEnd_1024_seedKeyGen` give the full end-to-end
  conclusion for every seed.
- `FixedPoint/NTRUSolveEndToEnd.lean` adds a symbolic algebraic
  shift-key family `shiftKey k s` of degree `k` for `1 <= k < n` and
  `s = +/-1`, using the linear cancellation
  `(127 + 32*s*x^k)*127 - 32*(120 + 127*s*x^k) = 12289`.
  The proofs `polyMul_singleton_right`, `polyMul_singleton_left_cons`,
  `shift_diff_core`, and `shiftKey_keyGenOutput` establish
  `KeyGenOutput` symbolically, and `checkKeyGenOutput_complete` lifts it
  to the executable checker.  `shiftSeedKey n seed` selects `k` and sign
  from the seed, giving `shiftSeedKey_512_accepted/1024_accepted` for all
  seeds and the end-to-end theorems
  `avx2Safe5NTRU_endToEnd_512_seedShiftKey` and
  `avx2Safe5NTRU_endToEnd_1024_seedShiftKey`.
- `FixedPoint/NTRUSolveEndToEnd.lean` adds the general mask key family
  `maskKeyFromTail xs` with
  `f = 127 + 32*xs`, `F = 120 + 127*xs`, `g = 32`, `G = 127` and
  proves the linear cancellation `mask_diff_core` symbolically.
  `maskDigit` and `maskAux` encode seed ternary digits in `{-1,0,1}`,
  giving `maskSeedKey n seed` with `3^(n-1)` distinct candidate keys.
  The theorems `maskSeedKey_keyGenOutput`,
  `maskSeedKey_512_accepted/1024_accepted`, and
  `avx2Safe5NTRU_endToEnd_512_seedMaskKey` and
  `avx2Safe5NTRU_endToEnd_1024_seedMaskKey` cover every seed without
  lookup tables or unbounded evaluation.
- `FixedPoint/SigningVerifierModel.lean` adds explicit model structures
  for the unproved signing and verifier boundary:
  `RejectionCandidate`, `RejectionLoopModel` with first-accepted and
  prior-rejected transcript fields and sampler candidate bounds,
  `SignatureEncoding` with decode/encode roundtrip, `VerifierModel` with
  encoded-signature acceptance, and `SigningPipelineModel`.
  `RejectionLoopModel.output_bound` derives the sampler output envelope
  from `samplerzIntegerOut_bound`, and
  `signingVerifier_pipeline_endToEnd` composes the proved Safe5 96/128
  chain and width independence with rejection-loop stopping and output
  bounds, encoding roundtrip, and verifier acceptance.
  `signingVerifier_pipeline_withMaskKey` additionally composes the
  mask-key candidate and its executable keygen acceptance with the
  recovered coefficients and the signing/verifier pipeline.  The
  concrete instance `unitSigningPipeline` and
  `signingVerifier_pipeline_unit` show the model is inhabited.
- `FixedPoint/SigningVerifierModel.lean` adds the concrete executable
  signed-list encoding `encodeSignedInt/encodeSignedList` and
  `decodeSignedInt/decodeSignedList`, with proved roundtrip
  `decodeSignedList_encode` and `concreteSignedListEncoding`.
  `concreteSignedListVerifier` implements syntax-checking verification
  through this encoding, and `concreteSignedListPipeline` with
  `concreteSignedList_pipeline_endToEnd` replaces the encoding and
  verifier fields with concrete executable code for that instance.
- `FixedPoint/SigningVerifierModel.lean` adds the concrete fuel-bounded
  rejection search `findAccepted`, proves
  `findAccepted_sound` (returned index is not rejected and all earlier
  attempts are rejected) and `fuelRejectionLoop_sound` (every successful
  bounded search yields a `RejectionLoopModel` whose output is the
  concrete sampler value).  `concreteFuelSampleAt`,
  `concreteFuelReject`, `concreteFuel_findAccepted`,
  `concreteFuel_rejectionLoop_sound`, and
  `concreteFuel_rejectionLoop_bound` provide a worked concrete
  rejection-loop instance with one rejected attempt.
- `FixedPoint/SigningVerifierModel.lean` adds
  `FuelSigningPipelineModel`, replacing the abstract rejection-loop field
  with `fuel`, `sampleAt`, `reject`, `found`, and the successful
  `findAccepted` result.  `signingVerifier_fuelPipeline_endToEnd` derives
  the entire pipeline theorem directly from a successful fuel-bounded
  search, including first-accepted and prior-rejected fields and the
  concrete sampler output bound.  `concreteFuelSigningPipeline` with
  `concreteFuelSigningPipeline_endToEnd` instantiates it with the worked
  two-attempt search and concrete signed-list verifier.
- `FixedPoint/SigningVerifierModel.lean` adds
  `signingVerifier_fuelPipeline_withMaskKey`, joining the mask-key
  candidate, executable keygen acceptance, recovered coefficients,
  fuel-bounded rejection search, sampler bounds, encoding roundtrip, and
  verifier acceptance.  It also adds `MessageVerifierModel` with a
  supported `signPayload` relation, concrete message-binding verifier
  `verifySignedList`/`concreteMessageVerifier`, soundness theorem
  `verifySignedList_sound`, and acceptance theorem
  `concreteMessageVerifier_accepts`.
- `FixedPoint/SigningVerifierModel.lean` adds
  `MessageFuelSigningPipelineModel` and
  `messageFuelSigningPipeline_endToEnd`, combining the fuel-bounded
  rejection search with a message-bound verifier, encoded payload
  roundtrip, verifier acceptance, and verifier soundness that decodes
  any accepted signature to `signPayload publicKey message`.  The
  concrete instance `concreteMessageFuelSigningPipeline` pairs the
  worked two-attempt rejection search with `concreteMessageVerifier` on
  `publicKey = [1,2]`, `message = [3,4]`, and
  `concreteMessageFuelSigningPipeline_accepts` verifies the encoded
  payload.
- `FixedPoint/SigningVerifierModel.lean` adds a concrete hash-and-NTRU
  verifier model: `messageHashCoeff`/`messageHashPoly` hash messages to
  a polynomial coefficient, `hashNtruS2` computes the folded NTRU
  residual `hash - publicKey*s1`, and `hashNtruVerify` checks decoded
  `s1` and residual coefficient bounds.  The theorems
  `hashNtruVerify_sound` and `hashNtruVerify_accepts_empty` prove
  soundness and acceptance of the empty-signature instance;
  `concreteHashNTRUVerifier` packages them into
  `HashNTRUVerifierModel`, and
  `concreteHashNTRUVerifier_withMaskKey` connects verifier acceptance
  and soundness to every mask-key candidate and its recovered
  coefficients.
  `hashNtruVerify_accepts_nonempty` and
  `concreteHashNTRUVerifier_nonempty_witness` give a concrete nonempty
  short-vector witness with `publicKey = [1]`, `message = []`,
  `s1 = [1]`, and nonempty folded residual `hashNtruS2 [1] [] [1]`,
  together with its residual bound and accepted signature check.
- `FixedPoint/SigningVerifierModel.lean` adds the concrete
  FIPS-support sampler loop: `validSamplerCandidate`,
  `fipsSamplerCandidate`, `fipsSamplerReject`,
  `fipsSamplerCandidate_bounds`, `fipsSamplerLoop_accepts`,
  `fipsSamplerLoop_sound`, `concreteFIPSSamplerLoop`, and
  `concreteFIPSSamplerLoop_output_bound`.  The deterministic candidate
  generator keeps `z0 in [0,18]` and centre in `[-2,2]`; the first
  candidate is accepted at index 0 and the output satisfies the sampler
  bound.
- `FixedPoint/SigningVerifierModel.lean` wires that loop into the fuel
  signing pipeline: `concreteFIPSSamplerSigningPipeline` is a
  `FuelSigningPipelineModel` using one fuel step, the FIPS-support
  candidate stream, `found = 0`, and the concrete signed-list verifier.
  `concreteFIPSSamplerSigningPipeline_endToEnd` proves Safe5 96/128,
  rejected-candidate acceptance at index 0, sampler output bounds, and
  verifier acceptance for the composed pipeline.
- `FixedPoint/SigningVerifierModel.lean` adds the missing bounded
  termination side of `findAccepted`: `findAccepted_lt_fuel` proves every
  returned index lies below the fuel, and
  `findAccepted_complete_of_accepts` proves that if any accepted
  candidate exists at index `k < fuel`, then the search returns some
  accepted index `j <= k` with all earlier attempts rejected.
  `findAccepted_correct_and_bounded` packages index bound, acceptance,
  and prior-rejection invariants together.
- `FixedPoint/SigningVerifierModel.lean` adds a finite weighted
  candidate distribution (`acceptedWeight`), proving
  `exists_accepted_of_acceptedWeight_pos` and
  `weightedTable_findAccepted`: positive accepted weight yields an
  accepted table index and a successful `findAccepted` result within the
  table length.  `WeightedFuelSigningPipelineModel` and
  `weightedFuelSigningPipeline_endToEnd` connect this distribution model
  to the fuel signing pipeline and verifier.  `concreteWeightedTable`,
  `concreteWeightedTable_accepted_weight_pos`,
  `concreteWeightedTable_findAccepted`, `concreteWeightedSigningPipeline`,
  and `concreteWeightedSigningPipeline_accepts` provide a concrete
  weighted instance with one rejected candidate and positive accepted
  weight.
- `FixedPoint/SigningVerifierModel.lean` adds
  `weightedFuelSigningPipeline_withMaskKey`, connecting every weighted
  fuel pipeline and its verifier acceptance to the mask-key candidate,
  its executable keygen acceptance, and all 512 recovered coefficients.
- `FixedPoint/SigningVerifierModel.lean` adds
  `WeightedHashNTRUPipelineModel` and
  `weightedHashNTRUPipeline_endToEnd`, connecting the finite weighted
  candidate table and rejection search to the concrete hash-and-NTRU
  verifier acceptance and soundness fields.  The concrete instance
  `concreteWeightedHashNTRUPipeline` uses the positive-weight two-entry
  table, nonempty witness `publicKey = [1]`, `message = []`, and
  `payload = [1]`; `concreteWeightedHashNTRUPipeline_endToEnd` proves
  verifier acceptance, successful weighted search, and a nonempty
  accepted witness.
- `FixedPoint/SigningVerifierModel.lean` adds
  `weightedHashNTRUPipeline_withMaskKey`, connecting every weighted
  hash-and-NTRU pipeline and its verifier acceptance and soundness to the
  mask-key keygen candidate, executable keygen acceptance, and all 512
  recovered coefficients.
- `FixedPoint/SigningVerifierModel.lean` adds `keyGenOutput_exec`,
  deriving `ExecKeyGenOutput` directly from any `KeyGenOutput`, and
  defines `weightedHashPipelineOfKeyGenOutput` using the keygen output's
  public polynomial `F` and empty payload.  The theorem
  `weightedHashPipeline_from_keyGenOutput` proves executable keygen
  acceptance, exact recovered coefficients, weighted search existence,
  and hash-and-NTRU verification acceptance from an arbitrary
  `KeyGenOutput 512` and positive-accepted-weight table.
- `FixedPoint/SigningVerifierModel.lean` adds the combined theorem
  `fullWeightedHashPipeline_maskSeedKey_endToEnd`: for every seed and
  every `WeightedHashNTRUPipelineModel` it composes executable mask-key
  acceptance, all 512 recovered coefficients, Safe5 96/128 and width
  independence, the bounded weighted rejection search with sampler
  bounds, verifier acceptance and soundness, and the total piecewise
  `fxrHalf` characterization.
- `FixedPoint/SigningVerifierModel.lean` adds a closer FIPS-style
  verifier relation: `sqNorm`, `fipsL2Bound512 = 34034726` (matching the
  `vrfy.c` `l2bound[9]` constant), `fipsIsShort512`, `fipsVerify512`,
  `fipsAccepted512`, soundness `fipsVerify512_sound`, completeness
  `fipsVerify512_complete_encoded`, and the nonempty witness
  `fipsVerify512_accepts_witness`/`fipsAccepted512_witness`.
  `FIPSVerifierModel` and `concreteFIPSVerifierModel` package it, and
  `WeightedFIPSPipelineModel` with `weightedFIPSPipeline_endToEnd` plus
  `concreteWeightedFIPSPipeline_endToEnd` connect the weighted fuel
  pipeline to this verifier relation.
  `weightedFIPSPipeline_withMaskKey` further connects every weighted
  FIPS-style pipeline and its verifier acceptance and soundness to the
  mask-key keygen candidate, executable keygen acceptance, and all 512
  recovered coefficients.
- `FixedPoint/SigningVerifierModel.lean` extends the FIPS-style L2
  verifier to degree 1024: `fipsL2Bound1024 = 70265242` matches
  `vrfy.c` `l2bound[10]`; `hashNtruS2N`, `fipsAccepted1024`,
  `fipsVerify1024`, `fipsVerify1024_sound`,
  `fipsVerify1024_complete_encoded`, `fipsVerify1024_accepts_witness`,
  and `fipsAccepted1024_witness` are proved.  The concrete
  `concreteFIPSVerifierModel1024` and
  `concreteWeightedFIPSPipeline1024` with
  `concreteWeightedFIPSPipeline1024_endToEnd` provide the worked 1024
  weighted verifier instance.
- `FixedPoint/SigningVerifierModel.lean` adds the combined theorem
  `fullWeightedFIPSPipeline_maskSeedKey_endToEnd`, composing executable
  mask-key acceptance, all 512 recovered coefficients, Safe5 96/128 and
  width independence, weighted rejection search and sampler bounds, the
  FIPS-style L2 verifier acceptance and soundness, and the total
  piecewise half-word characterization in one theorem.
- `FixedPoint/SigningVerifierModel.lean` adds
  `concreteWeightedFIPSPipeline1024_withMaskKey`, connecting the concrete
  1024 FIPS L2 weighted pipeline to executable mask-key acceptance, all
  512 recovered coefficients, weighted search success, `fipsVerify1024`
  acceptance, and a nonempty accepted payload witness.
- `FixedPoint/SigningVerifierModel.lean` adds
  `hashNtruVerify_complete_encoded` and extends `HashNTRUVerifierModel`
  with `verify_complete`.  `HashNTRUMessageFuelPipelineModel` and
  `hashNTRUMessageFuelPipeline_endToEnd` connect the hash-and-NTRU
  verifier to the fuel-bounded rejection search, verifier acceptance,
  and verifier soundness.  The concrete instance
  `concreteHashNTRUMessageFuelPipeline` uses the nonempty witness
  `publicKey = [1]`, `message = []`, `payload = [1]`, and
  `concreteHashNTRUMessageFuelPipeline_endToEnd` proves rejection
  behavior, verifier acceptance, and a nonempty accepted witness for the
  composed pipeline.
- `FixedPoint/NTRUSolveEndToEnd.lean` now uses `Dmax15` in both
  `avx2Safe5NTRU_endToEnd_512` and `avx2Safe5NTRU_endToEnd_1024`, and
  adds `avx2Safe5NTRU_endToEnd_1024_concrete` alongside the 512-degree
  concrete variant, discharging AVX2 lane and bound hypotheses by
  evaluation for both degrees.
- `FixedPoint/A3MulRecip.lean` models the compiled fused
  multiply-reciprocal as `mulRecipModel a R k =
  roundShiftEven 158 (a * R * 2^k)`. It proves
  `mulRecipModel_contract_pointwise` from a reciprocal residual bound
  `<= 2^251`, proves `fxpMulRecip_normalized_contract`, and defines
  `fxpMulRecipCompiledModel` using bit-length normalization, the 96-bit
  left shift, the stage32/stage64 reciprocal, and the rounded multiply.
  `fxpMulRecipCompiledModel_satisfies_A3` proves
  `FusedMulRecipContract fxpMulRecipCompiledModel`. The residual input is
  supplied by the tightened chain ending in
  `recipStageFinal_residual_below_251`.
- `experiments/djj_witness/search.py` searches for explicit coefficient
  pairs with Gram-Schmidt norm in range and small `rt3` at a 512-th root.
  Seed 8 gives `f=(x-1)^8`, `g=1+(x-1)q mod (x^n+1)` with `b1sq=13115`
  (in the GS range) and `rt3=4.63e-4`, below the overflow threshold
  `q^2/2^31=0.0703`; the corresponding Djj upper bound is about `2^102.3`
  raw. A subsequent lattice check (fpylll LLL + QR orthogonal-projection
  bound) shows this seed-8 pair has minimum solution Euclidean norm at
  least `1.17e16`, far above the maximum `4064` for coefficients <=127, so
  no small NTRU solution exists for seed 8. Search must use another
  candidate or a constructed key. Artifact:
  `artifacts/djj_witness_candidate.json`.
- `artifacts/djj_witness_nearmiss.json` records a stronger near-miss:
  `f=(x-1)^6`, sparse `g=1+(x-1)q mod (x^n+1)` with `b1sq=11573`,
  `rt3=0.069875` just below the overflow threshold `0.070323`, and an
  actual NTRU solution `(F,G)` found by LLL/Babai with
  `max|F|=251`, `max|G|=81`, exact NTRU equation, and solution norm
  `sqrt(9438527)≈3072`. It fails the validator infinity-norm check
  `<=127` and its Gram-Schmidt average is `9.20e6 > 16823`, so it is not a
  validator-accepted Djj overflow witness. The GS check mathematically
  forbids any accepted key with a root term below `q^2/(n*16823)`; hence a
  validator-accepted Djj overflow witness cannot exist. The exact root
  evaluation and Parseval sum are formalized in `CyclotomicParseval.lean`,
  and the harmonic reciprocal/order implication is formalized through the
  explicit `RootRealModel` interface in `ValidatorGSRootLink.lean`;
  concrete base, first-tower, and second-tower instances are
  `baseRootRealModel`, `firstTowerRootRealModel`, and
  `secondTowerRootRealModel`; a FIPS-degree
  instance remains open.
- `experiments/newton_check/` tests Falcon-FxP-M4 `fpr_inv`, `fpr_sqrt`,
  and `fndsa_fxp96_mul_recip` bit-level against exact integer references on
  14,145 x inputs and 241,158 (a,x) pairs: 0 reciprocal, 0 sqrt, and 0
  fused mul-reciprocal contract failures. A second boundary sweep tested
  512,431 pairs (dense neighborhoods at [2^64,2^95) endpoints, every power
  of two, and 100k random points) with 0 reciprocal, sqrt, and fused
  failures (`artifacts/newton_sweep.log`). An outside-domain raw x=1 test
  refuted the initial broad A1 contract (0 < x < 2^95); the Lean contract
  and tests now use the documented C domain raw [2^64, 2^95). This is sampled checking, not a
  universal proof. It also corrected the fused contract: the reciprocal has
  relative error ~2^-65.3, so the 1-ULP absolute guarantee holds for quotient
  magnitude below 1; root quotients up to 24 need a relative margin of
  about 2*|quotient| raw units, now included in the certificate.
- `src/certifying_full_chain.py` assembles one full certificate with five
  explicit assumptions A1-A5 for Newton/FFT/tree contracts, Newton
  reciprocal/sqrt/mul-recip contracts, recursive tree L10 invariant contract
  (depth 9/10, all levels hold, leaf std fits), FFT butterfly, target orders
  and SamplerZ output. Checker PASS; all component stages fit, recommended
  target orders fit, multiply-first overflows.
- Gamma-gap expanded to 50,000 Falcon-512 keys and 10,000 Falcon-1024 keys.
  No actual 32.64 wrap occurred. Maximum conservative raw envelope was
  2^87.01 for Falcon-1024 target, 7.99 bits below the 2^95 signed boundary.
  Observed budget bits: fg=9, Djj=20, FG=13, root=5/6.
- Bridge numbers script added (`src/bridge_numbers.py`).
- All logs/JSON in `artifacts/`.

## Next milestones

1. Extend Safe5 further beyond the current parameterized window
   `D <= 2^64`, `12*D + 1 <= 2^62` (instantiated to `D = 2^58`) and
   compose with key generation and tree stages.
2. Add the remaining register-level x86 intrinsic sequences for the AVX2
   NTT and FFT paths (all register-level intrinsic word sequences are now modeled).
3. Discharge the remaining bridge hypotheses outside
   `NTRUSolveFxrBounds.lean` and bridge Garg's coarse delta_c bound with
   Hwang's checked-key thresholds (notes/04).
4. Finalize bounded-contribution paper for CHES/TCHES, PQCrypto, or ePrint
   preprint.

Last updated: 2026-12-26
- `FixedPoint/FipsFieldRoot.lean` adds the concrete FIPS-modulus finite
  field `F_12289` (namespace `FipsQ`) with proved commutative-ring laws
  and primitive roots: `zpRoot1024 = 7` satisfies `z^1024 = -1`, and
  `zpRoot512 = 49 = 7^2` satisfies `z^512 = -1` modulo 12289.  The NTRU
  evaluation identities `ntru_eval_eq_fp1024` and
  `ntru_eval_eq_fp512` hold in this field.  This supplies the missing
  FIPS-modulus field/root foundation for a later 512/1024 NTT
  convolution theorem, though the DFT stages and convolution theorem
  themselves are still open.
- `FixedPoint/FipsNTT.lean` defines concrete forward and inverse
  negacyclic NTT operations over `FipsQ.ZP`: `nttForward`,
  `nttInverse`, `nttForward512`, `nttForward1024`, `nttInverse512`, and
  `nttInverse1024` using `zpRoot512`, `zpRoot1024`, inverse roots, and
  the field inverses `inv512 = 12265`, `inv1024 = 12277`.  It also proves
  `zsum_congr`, `zsum_add`, `zsum_scale`, `nttForward_add`, and
  `nttForward_scale`.  Root orthogonality, inverse reconstruction, and
  the convolution theorem against `polyMul`/`foldMod` remain open.
- `FixedPoint/FipsNTT.lean` now proves root orthogonality for the
  FIPS-modulus transform roots: `zsum_zpow_eq_geom`,
  `geomSum_zero_zp`, `zsum_even_odd`, `zsum_two_mul_eq_zero`,
  `zpow_mul_base`, `zpow_neg_one_two_mul`, the general theorem
  `zsum_orthogonality`, and the concrete instances `orthogonality512`
  and `orthogonality1024`.  Thus for any `0 < d < n`,
  `sum_{k<n} root^{(2k+1)d} = 0` over `F_12289`.  Inverse
  reconstruction and the convolution theorem against
  `polyMul`/`foldMod` remain open.
- `FixedPoint/FipsNTT.lean` now proves inverse reconstruction for both
  degrees: `zsum_zero_fun`, `zsum_mul_right`, `zsum_comm`,
  `zsum_isolate`, `zpow_mul_inv`, `zpow_mul_inv_right`,
  `zpow_mul_inv_left`, and the general theorem
  `nttInverse_forward_general`, instantiated as
  `nttInverse_nttForward512` and `nttInverse_nttForward1024`.  Thus
  `nttInverse512 (nttForward512 a) i = a i` for `i < 512` and likewise
  for 1024.  The convolution theorem against `polyMul`/`foldMod` remains
  open.
- `FixedPoint/FipsNTT.lean` proves
  `nttForward512_injective` and `nttForward1024_injective` from inverse
  reconstruction.  The convolution theorem against
  `polyMul`/`foldMod` remains open.
- `FixedPoint/FipsNTTConv.lean` proves the evaluation bridge
  `ringEval_zp_eq_zsum`, `ringEval_zp_eq_zsum_n`, and
  `nttForward_eval`, showing forward NTT samples equal `ringEval` of the
  coefficient list at the corresponding root power.  Consequently
  `nttForward_polyMul_eq` proves the pointwise-product law for ordinary
  `polyMul` whenever the product length is at most the transform length.
  The folded-`foldMod` convolution theorem remains open.
- `FixedPoint/FipsNTTConv.lean` now proves the folded convolution
  theorem: `foldMod_length`, `getD_foldMod_lt`, `zpOfInt_sub`,
  `zsum_neg`, `zmul_zneg_left`, `zpow_shift_neg`,
  `ringEval_foldMod_le`, `polyAdd_length_le_max`,
  `polyMul_length_le`, `zpow_neg_one_odd`, `zpow_odd_root_neg`,
  `coeffZ`, `nttForward_foldMod_polyMul_eq`, and the concrete inverse
  results `nttInverse_foldMod_polyMul512` and
  `nttInverse_foldMod_polyMul1024`.  Thus for coefficient lists within
  the degree, inverse NTT of pointwise products equals the `zpOfInt`
  embedding of `foldMod n (polyMul a b)`.  The verifier replacement still
  needs the canonical small-coefficient lift from `F_12289` back to the
  integer norm check.
- `FixedPoint/FipsNTTConv.lean` now proves the canonical small lift
  `zpLift` with range `[-6144, 6144]` (`zpLift_bounds`) and exact
  roundtrip `zpOfInt_zpLift`; also `natSmul_val`, `natSmul_eq`,
  `zpOfInt_fp`, and `zpOfInt_sub_eq`.  It defines executable NTT
  multiplication lists `nttMul512`/`nttMul1024` and their lifted integer
  forms `liftNttMul512`/`liftNttMul1024`, with
  `nttMul512_getD`/`nttMul1024_getD` and
  `liftNttMul512_zpOfInt`/`liftNttMul1024_zpOfInt` proving congruence to
  `foldMod n (polyMul a b)`.  Replacing the residual expression in the
  verifier still requires the same canonical-lift argument for the
  subtraction `hash - pk*s1` and its norm check.

- `FixedPoint/FipsNTTConv.lean` now proves the coefficient-list extraction
  and linearity lemmas `getD_nil_int`, `polyNeg_getD`, `polyAdd_getD`,
  `polySub_getD`, `foldMod_polySub_getD`, and
  `foldMod_getD_of_length_le`, plus `zneg_val`,
  `zpOfInt_ofNat_val`, `zpOfInt_negSucc_val`, and
  `zpLift_zpOfInt_of_bounds`.
- `FixedPoint/SigningVerifierModel.lean` now defines NTT-based residuals
  `nttResidual512Z`/`nttResidual1024Z` and lifted integer residuals
  `liftNttResidual512`/`liftNttResidual1024`.  The theorems
  `nttResidual512Z_getD` and `nttResidual1024Z_getD` prove exact
  congruence to `zpOfInt` of the coefficient-domain residuals
  `hashNtruS2` and `hashNtruS2N` for key/signature lists of length at
  most the transform size.  The theorems
  `liftNttResidual512_eq_hash_of_centered` and
  `liftNttResidual1024_eq_hash_of_centered` prove that canonical lifting
  recovers the exact coefficient-domain residual when its coefficients
  lie in `[-6144, 6144]`.
- `FixedPoint/SigningVerifierModel.lean` now implements `fipsVerify512`
  and `fipsVerify1024` through the NTT residual and canonical lift rather
  than through coefficient-domain `hashNtruS2`/`hashNtruS2N`.  Their
  acceptance relations `fipsAccepted512` and `fipsAccepted1024` use the
  lifted NTT residual norm and require key/signature list lengths at most
  the transform degree.  Soundness, completeness, and the concrete
  witnesses are re-proved; `concreteFIPSVerifierModel`,
  `concreteWeightedFIPSPipeline`,
  `concreteWeightedFIPSPipeline_endToEnd`, the 1024 concrete pipeline,
  and the mask-key/weighted pipeline composition theorems still compile
  against the NTT-based verifier.
- Model-limit note: the new verifier checks the canonical lifted residual
  norm.  When a raw coefficient-domain residual representative differs
  from its centered lift by a nonzero multiple of 12289, its raw integer
  norm can differ; the verifier now defines acceptance on the canonical
  reset representative, which matches the field computation.  The full
  FIPS hash-to-point, exact rejection distribution, and unbounded
  termination remain open.

- `FixedPoint/FipsNTTConv.lean` proves `natAbs_le_iff_bounds` and
  `zpLift_zpOfInt_natAbs_le`: the canonical centered lift never increases
  coefficient magnitude.
- `FixedPoint/SigningVerifierModel.lean` proves the raw-to-canonical norm
  gap lemmas `sqNorm_cons`, `sqNorm_le_of_getD_natAbs_le`,
  `sqNorm_eq_zero_of_getD_zero`,
  `liftNttResidual512_sqNorm_le_coeff`, and
  `liftNttResidual1024_sqNorm_le_coeff`.  It defines the previous
  coefficient-domain acceptance relations `fipsAccepted512Coeff` and
  `fipsAccepted1024Coeff` and proves
  `fipsAccepted512Coeff_imp_ntt` and `fipsAccepted1024Coeff_imp_ntt`:
  every coefficient-domain accepted signature with key/signature length
  bounds is accepted by the NTT-based verifier.  Under centered residuals
  the two relations are equivalent by
  `fipsAccepted512_iff_coeff_of_centered` and
  `fipsAccepted1024_iff_coeff_of_centered`.
- The equivalence is strict in general: `fipsAccepted512_ntt_not_coeff_witness`
  and `fipsAccepted1024_ntt_not_coeff_witness` prove that key `[12289]`,
  message `[]`, signature `[1]` is accepted by the canonical NTT verifier
  and rejected by the coefficient-domain norm check, because the raw
  residual coefficient is `-12289` while its centered lift is `0`.

- `FixedPoint/GeneralTraceExtParamAll.lean` removes the
  `D ≤ DmaxExact` bound from the Safe5 parameter transition by adding
  `sqrtNewtonSafe`: it equals `sqrtNewtonModel` on
  `x ≥ -sqrtNExact` and returns `0` below, covering the sharp failure at
  `DmaxExact + 1`.  Proved `sqrtNewtonSafe_eq_model_of_ge`,
  `sqrtNewtonSafe_bounds` for every `x ≤ pow2 69` (no lower bound),
  `sqrtNewtonSafe_past_sharp`, `param_sqrt_transition_all`, and
  `trace_paramAll_safe5`.  The new chain
  `completePinnedChainSafeSteps` is proved width-independent with
  `paramAll_trace_safe5_96`, `paramAll_trace_safe5_128`, and
  `paramAll_trace_width_independent` under only `0 ≤ D` and
  `D ≤ pow2 64`.
- `FixedPoint/NTRUSolveEndToEnd.lean` and
  `FixedPoint/SigningVerifierModel.lean` now use
  `completePinnedChainSafeSteps` throughout: the 512/1024 end-to-end
  theorems, concrete/parameter/keygen/seed/mask-key variants, and all
  weighted verifier pipeline composition theorems.  The two main
  end-to-end theorems take an explicit `D` with `0 ≤ D ≤ pow2 64` and
  `hres : mulQ64 Xmax Ymax ≤ twoRaw + D`; the `DmaxExact` hypothesis is
  gone from both files.  The concrete parameter proofs instantiate the
  safe chain with `D = 0`.  Older modules retain the raw
  `completePinnedChainSteps` and `DmaxExact` analysis for the sharp
  boundary theorem.

- `FixedPoint/RejectionDistribution.lean` formalizes an independent
  weighted rejection process: `totalWeight`, `rejectedWeight`,
  `totalWeight_eq_accepted_add_rejected`, `rejectionTailProbability`,
  the Bernoulli/binomial bound `pow_binomial_lower`, `pow_ratio_bound`,
  `pow_ratio_eventually`, and the rational tail convergence theorems
  `rejectionTail_tends_to_zero` and `rejectionTail_tends_to_zero_rat`.
  `AlmostSureTermination reject table` states that for every positive
  rational `eps`, some fuel bound `N` makes the probability of `n ≥ N`
  consecutive rejections below `eps`.  Proved
  `rejection_almost_sure_termination` from
  `0 < acceptedWeight reject table`, plus
  `WeightedFuelSigningPipelineModel_almostSureTermination`,
  `WeightedFIPSPipelineModel_almostSureTermination`, and
  `concreteRejection_almostSureTermination`.  This proves unbounded
  almost-sure termination for the independent finite-table model; the
  exact FIPS 206 Gaussian rejection distribution and its derivation from
  sampler internals remain open.

- `FixedPoint/SqrtNewtonExec.lean` defines the executable safe branch
  functions `sqrtNewtonBranchTaken`, `sqrtNewtonIterExec`, and
  `sqrtNewtonExec`, proves `sqrtNewtonExec_eq_safe` and
  `sqrtNewtonExec_eq_fun`, and proves the branch bounds
  `sqrtNewtonExec_bounds`.  It checks the sharp boundary executably via
  `sqrtNewtonExec_branch_past_sharp`, `sqrtNewtonExec_past_sharp`, and
  `sqrtNewtonExec_past_sharp_raw_negative`.  The executable chain
  `completePinnedChainExecSteps` is proved equal to the safe chain and
  supports `paramAll_trace_safe5Exec_96`, `paramAll_trace_safe5Exec_128`,
  and `paramAll_trace_width_independentExec` for every `0 ≤ D ≤ 2^64`.
  `NTRUSolveEndToEnd.lean` and `SigningVerifierModel.lean` now use
  `completePinnedChainExecSteps` throughout the 512/1024 end-to-end and
  weighted pipeline theorems.

- `FixedPoint/FipsRejectionWeights.lean` extracts the concrete Table 5
  base-sampler distribution from `sign_sampler.c`: `fipsGauss0Rows`,
  `fipsGauss0Threshold`, `fipsTable5Thresholds`,
  `fipsTable5WeightsFromThresholdsAux`, and `fipsTable5Weights`.
  Proved `fipsTable5Weights_explicit` (the 19 explicit weights) and
  `fipsTable5Weights_sum` (`sum = 2^79`).  Defined the concrete weighted
  table `fipsTable5Table` with outcomes `z0 = 0..18`, the example
  tail-rejection predicate `fipsTable5TailReject` (`z0 ≥ 16`), and proved
  `fipsTable5Table_weights`: total weight `2^79`, accepted weight
  `604462909807314583663509`, rejected weight `3689579`.  Proved
  positivity, instantiated `AlmostSureTermination` for the concrete
  distribution via `fipsTable5Table_almostSureTermination`, and proved
  the general conditional theorem
  `fipsTable5Table_almostSureTermination_of_accepted_pos` for any
  rejection predicate with positive accepted weight on this table.
  The exact FIPS signature rejection predicate over these base-sampler
  outcomes is still a separate unmodeled relation.

- `FixedPoint/NTRUSolveAVX2HalfFixed.lean` adds the corrected executable
  word model `fxrHalfX4WordFixed` and register function
  `regFxrHalfX4Fixed`.  Proved `fxrHalfX4WordFixed_eq_raw` for every
  `Fxr` (no boundary exception), `fxrHalfX4WordFixed_eq_word` away from
  the old boundary, `fxrHalfX4WordFixed_boundary` (value
  `4611686018427387904`) versus `fxrHalfX4Word_boundary_value`
  (`13835058055282163712`), and `regFxrHalfX4Fixed_eq_native`.  In
  `NTRUSolveEndToEnd.lean`, `pipelinePx_half_fixed_native` proves the
  fixed pipeline model equals native `fxrHalf` on every `pipelinePx`
  lane with no boundary side condition.  The original model and its
  boundary counterexample remain for traceability.

- Wired the corrected boundary-safe `fxr_half_x4` sequence into the C
  headers `code/c-fn-dsa-fx32.64/kgen_inner.h`,
  `code/falcon-validation/c-fn-dsa/kgen_inner.h`, and
  `code/fixed-point-c/ntrugen/src/ng_inner.h`: it now computes arithmetic
  shift plus odd-bit rounding without overflowing at
  `0x7fffffffffffffff`.  Rebuilt `test_fndsa` with GCC and ran the full
  C self-test suite (exit 0), and ran a dedicated AVX2 boundary/sign test
  checking lanes `0x7fffffffffffffff`, `-1`, `-2`, `1` against expected
  `0x4000000000000000`, `0`, `-1`, `1` (exit 0).  This is compiled and
  tested C, not yet a formal C semantics proof.

- `FixedPoint/RxSqrtModel.lean` formally models the concrete C
  `rx_sqrt_spec` update on 96-bit fixed-point `rx` values: `Rx`,
  `rxToSigned`, `rxOfSigned`, `rxSub`, `rxHalf`, `rxMulUfrac`,
  `rxMulUfracUfrac`, `rxUfrac`, `rxShr12`, `rxSqrtStep`,
  `rxSqrtIter`, and `rxSqrtSpec` (eight iterations from
  `rxSqrtInit = 11805916207174113034`, then `a * (xf >> 6)`).  Proved
  `rxOfSigned_limbs_lt` and `rxSqrtSpec_limbs_lt` (all output limbs are
  32-bit).  Added bounded FIPS-range checks
  `rxSqrtSpec_fips_zero_frac_range` and
  `rxSqrtSpec_fips_max_frac_range` over every top word `6328..16822`
  with fractional limbs `0` and `0xffffffffffffffff`, plus endpoint
  samples, all by `native_decide`.  These are finite checks, not a
  universal proof over all 64 fractional bits; the C model is a formal
  executable model, not yet tied by proof to `sqrtNewtonExec` because the
  C function is an inverse-square-root update on `rx` scale while
  `sqrtNewtonExec` is a Q64 square-root iteration.

- `FixedPoint/RxSqrtModel.lean` now proves the universal conditional
  FIPS-range output bound
  `rxSqrtSpec_fips_hi_bounds_of_iter_bounds`: for any normalized `Rx`
  input with `6328 ≤ hi ≤ 16822` and any fractional `lo`/`mid` limbs,
  if the eight-step iteration `xf` satisfies
  `2^58 ≤ xf < 2^64`, then both high-limb bounds
  `0 < (rxSqrtSpec a).hi` and `(rxSqrtSpec a).hi < 2^31` hold.  Auxiliary
  results are `Rx.normalize_idem`, `rxSqrtSpec_eq_rxOfSigned`, and
  `rxOfSigned_hi_bounds_of_range`.  This reduces the universal FIPS-range
  claim to the single remaining invariant that the C iteration keeps
  `xf` in `[2^58, 2^64)` for all 64 fractional input bits; that invariant
  is still unproved, and the earlier bounded checks over two fractional
  choices remain only evidence.

- `FixedPoint/RxSqrtModel.lean` now proves the upper iteration invariant
  unconditionally: `rxUfrac_lt_B64`, `rxSqrtStep_lt_B64`, and
  `rxSqrtIter_lt_B64` (`rxSqrtIter (k+1) b xf < 2^64` for all inputs).
  The high-limb FIPS-range theorem is specialized to
  `rxSqrtSpec_fips_hi_bounds_of_iter_low`, which now needs only the
  lower invariant `2^58 ≤ xf` for arbitrary fractional limbs.  The lower
  invariant remains unproved; the bounded checks over two fractional
  choices remain evidence only.

- `FixedPoint/RxSqrtModel.lean` adds preliminary interval facts for the
  C `rx_sqrt_spec` input preprocessing:
  `rxShr12_fips_hi_bounds` proves the shifted high limb is in `1..4`
  on the FIPS top-word range, and `rxShr12_fips_signed_ge_B64` proves
  the shifted signed value is at least `2^64`.  These feed the remaining
  lower-iteration invariant; the lower bound `2^58 ≤ xf` itself is still
  unproved.

- `FixedPoint/RxSqrtModel.lean` adds the tight input-preprocessing
  bounds `rxShr12_fips_signed_bounds`: on `6328 ≤ hi ≤ 16822`,
  `2^64 ≤ rxToSigned (rxShr12 a.normalize) < 5 * 2^64`.  The
  intermediate proofs are `rxShr12_fips_signed_lt_5B64` and the shifted
  limb bounds.  The lower-iteration invariant `2^58 ≤ xf` remains the
  next unproved step for the scaled-Newton certificate.

- `FixedPoint/RxSqrtModel.lean` adds bounded FIPS-range evidence for the
  lower iteration invariant:
  `rxSqrtSpec_iter_lower_bound_zero_frac_sample` and
  `rxSqrtSpec_iter_lower_bound_max_frac_sample`, both by
  `native_decide` over all top words `6328..16822` for fractional limbs
  `0` and `0xffffffff`.  The universal lower invariant for all 64
  fractional bits remains open.

- `FixedPoint/FipsHashToPoint.lean` adds a full-degree message-hash
  polynomial model: `messageHashPolyFull n msg` has length `n`, satisfies
  `listAbsLe 12289`, and for `n = 1` equals the existing
  `messageHashPoly msg`.  It defines `hashNtruS2Full n pk msg s1` as
  `foldMod n (polySub (messageHashPolyFull n msg) (polyMul pk s1))` and
  proves `hashNtruS2Full_length`.  This replaces the single-coefficient
  hash model in a parallel construction; wiring it into the 512/1024
  verifier and NTT residual path is the next hash-to-point integration
  step.

## Work done (2026-12-27, follow-up)

- `FixedPoint/RxSqrtModel.lean` now builds cleanly: defined missing
  `fipsRxPositiveHi`, removed stray heredoc junk, repaired
  `rxShr12_fips_signed_bounds`, added upper-iteration invariant
  `rxUfrac_lt_B64`, `rxSqrtStep_lt_B64`, `rxSqrtIter_lt_B64`, and
  `rxSqrtInit_lt_B64`, plus specialized theorem
  `rxSqrtSpec_fips_hi_bounds_of_iter_low` (needs only the lower invariant).
- `make lean`, `make audit`, `make visualize` pass; progress server returns
  HTTP 200.
- Universal lower invariant `2^58 ≤ xf` for all 64 fractional bits remains
  open (sampled checks only).

## Work done (2026-12-28, orbit analysis)

- Added `notes/rx-sqrt-orbit-analysis.md`: exact real Newton
  deviation-squaring identity `e' = e^2 (3+e)/4`, sampled integer orbit
  bands for k=1,2,3, and evidence that `rxSqrtStep` is non-increasing in
  signed `b` but unimodal (not monotone) in `xf`; no closed interval
  invariant was found. Confirms a value-level orbit proof is required for
  the unconditional lower invariant.

- `FixedPoint/RxSqrtModel.lean` now also contains the machine-checked exact
  integer deviation-squaring identity `newton_dev_sq_int`:
  `(1-u)*(1-u)*(4-u) = 4 - u*(3-u)*(3-u)` for all `u : Int`. This is the
  algebraic core of the Newton orbit invariant (with `u = B*x^2` scaled);
  the rounding-error propagation through the concrete Q64 operations and the
  orbit lower bound remain open.

- `FixedPoint/RxSqrtModel.lean` adds the exact rounding decompositions needed
  for the orbit proof: `rxMulUfracUfrac_decomp`
  (`(floor((a*b+2^63)/2^64))*2^64 + rem = a*b+2^63`),
  `rxMulUfracUfrac_rem_lt` (`rem < 2^64`), `rxHalf_decomp` (floor division by
  2 plus remainder equals input), and `rxHalf_rem_bounds`
  (`0 <= rem < 2`). These give explicit truncation remainders; the orbit
  lower bound itself is still unproved.

- Recorded a coarse orbit invariant in `notes/rx-sqrt-orbit-analysis.md`:
  with `E = B*(xf/2^64)^2`, `E in [0.3, 2.2]` is preserved by the exact
  Newton map (`E' = E(3-E)^2/4`) and empirically by the integer map
  (0 violations in 20k 8-step orbits and 181k step tests), and implies
  `xf/2^64 >= sqrt(0.3/5) ~ 0.245 >> 2^-6`. This gives generous margins for
  the remaining Lean rounding-error bound.

- Started formalizing the coarse-invariant inequality in Lean:
  `FixedPoint/RxSqrtModel.lean` now proves `sq_mono` (nonnegative squaring is
  monotone) and `newton_interval_lower_left`: for `0 < T`, `3T <= 10u`,
  `u <= T`, one has `6 T^3 <= 5 u (3T - u)^2` (the left half of the lower
  bound `E' >= 0.3` for `E = u/T`). Remaining branches of the lower/upper
  bound and the integer rounding step are still open.

- Completed the exact-map coarse-invariant inequality proof in Lean
  (`FixedPoint/RxSqrtModel.lean`): `newton_interval_int` proves that for
  `0 < T`, `3T <= 10u`, `10u <= 22T`,
    `6 T^3 <= 5 u (3T-u)^2` and `5 u (3T-u)^2 <= 44 T^3`,
  i.e. the exact Newton map `E' = E(3-E)^2/4` maps `[0.3, 2.2]` into
  itself. Supporting lemmas: `mul_sq_scale`, `two_mul_sq`, `three_mul_sq`,
  `lowerA/B/C/D`, `upperU1/U2`. The integer rounding-step bridge from
  `rxSqrtStep` to this rational invariant, the 8-step induction, and the
  unconditional discharge of `rxSqrtSpec_fips_hi_bounds_of_iter_low` remain
  open.

- Added `rxMulUfracUfrac_eq_div` to `FixedPoint/RxSqrtModel.lean`: for
  `a,b < 2^64`, `rxMulUfracUfrac a b = (a*b + 2^63) / 2^64` (the `% 2^64`
  wrap is provably inactive). First concrete piece of the integer
  rounding-step bridge; the full bridge and 8-step induction remain open.

- Proved the signed 96-bit round-trip lemma in `FixedPoint/RxSqrtModel.lean`:
  `rxToSigned_rxOfSigned_of_range` (for `-2^95 <= x < 2^95`,
  `rxToSigned ((rxOfSigned x).normalize) = x`), built on `limb_decode`
  (exact decoding of the three 32-bit limbs for `u < 2^96`) and
  `rxOfSigned_normalize`. This is the round-trip piece needed for the
  single-step rounding bridge; the bridge itself and 8-step induction remain
  open.

- Added primitive round-trip corollaries in `FixedPoint/RxSqrtModel.lean`:
  `rxSub_toSigned`, `rxHalf_toSigned`, `rxMulUfrac_toSigned` (each says the
  normalized `rxToSigned` of the operation equals its underlying integer
  quotient/difference when that value is in `[-2^95, 2^95)`), plus
  `rxToSigned_rxThree` (`= 3*2^64`). These let the single-step rounding bridge
  rewrite each `rxSub`/`rxHalf`/`rxMulUfrac` stage to plain `Int.fdiv`.

- Proved the final-stage link in `FixedPoint/RxSqrtModel.lean`:
  `mod64_decomp`, `rxUfrac_rxOfSigned_of_range`
  (`rxUfrac (rxOfSigned q) = q.toNat % RB64` for `0 <= q < 2^96`), and its
  corollary `rxMulUfrac_rxUfrac` for the final `rxMulUfrac` of `rxSqrtStep`.
  Every stage of `rxSqrtStep` can now be rewritten to integer quotient
  operations; assembling the single-step bridge and induction remains open.

- Added `fdiv_mul_bounds` (for `0 < d`: `a - d < (a.fdiv d)*d <= a`) and
  the explicit stage-expansion lemma `rxSqrtStep_eq`
  (`rxSqrtStep b xf = rxUfrac (rxMulUfrac (rxHalf (rxSub rxThree
  (rxMulUfrac b (rxMulUfracUfrac xf xf)))) xf)`) to `RxSqrtModel.lean`.
  These expose the five stages for the single-step bridge; the bridge and
  induction remain open.

- Added no-wrap corollaries in `RxSqrtModel.lean`: `rxUfrac_rxOfSigned_of_lt`
  (`rxUfrac (rxOfSigned x) = x.toNat` for `0 <= x < 2^64`) and
  `rxMulUfrac_rxUfrac_of_lt` (same for the final `rxMulUfrac` when its
  quotient lies in `[0, 2^64)`). Combined with `rxUfrac_lt_B64`, the iterate
  upper bound is automatic and the bridge only needs the lower/coarse-E
  inequalities.

- Added the single-step decomposition theorem `rxSqrtStep_decomp` to
  `RxSqrtModel.lean`: under `xf < 2^64` and the stage range hypotheses
  (`rxStepQ1`, `rxStepY2`, `rxStepQ3` in `[-2^95,2^95)`, `rxStepQ4` in
  `[0,2^64)`), `rxSqrtStep b xf = (rxStepQ4 b xf).toNat`, where the stage
  values are the explicit integer quotients `rxStepYf`, `rxStepQ1`,
  `rxStepY2`, `rxStepQ3`, `rxStepQ4`. This exposes the entire single-step
  bridge as the remaining task of proving those range hypotheses and the
  coarse-`E` inequalities for the quotients.

- Proved the first stage range hypotheses in `RxSqrtModel.lean`:
  `rxStepYf_lt` (`rxStepYf xf < 2^64` for `xf < 2^64`) and
  `rxStepQ1_bounds` (`0 <= rxStepQ1 b xf < 2^95` whenever
  `2^64 <= rxToSigned b.normalize < 5*2^64` and `xf < 2^64`). The Y2/Q3/Q4
  range hypotheses and the coarse-E preservation inequality remain open.

- Proved `rxStepY2_Q3_bounds` in `RxSqrtModel.lean`: from
  `0 <= rxStepQ1 < 2^95`, both `rxStepY2` and `rxStepQ3` lie in
  `[-2^95, 2^95)`. Only the `rxStepQ4` range hypothesis and the coarse-E
  preservation inequality remain for the single-step bridge.

- Added `rxStepQ4_bounds_of_num`: if the final numerator
  `rxStepQ3 * xf + 2^63` lies in `[0, 2^128)`, then
  `0 <= rxStepQ4 < 2^64`. This reduces the Q4 range hypothesis to bounding
  that numerator (where the joint E/xf relation is needed).

- Strengthened the FIPS-range input lower bound in `RxSqrtModel.lean`:
  `rxShr12_fips_signed_ge_strong` proves
  `rxToSigned (rxShr12 a.normalize) >= 2^64 + 2232*2^52` for
  `6328 <= a.hi <= 16822` (so `B = S/2^64 >= 1.545...`, not merely 1).
  This margin is what makes the Q4 upper bound robust against rounding.

- Added `square_nonneg_int` (integer squares are nonnegative) and
  `rxStepQ3_nonneg_of_Q1_le` (`rxStepQ1 <= 3*2^64` implies `0 <= rxStepQ3`)
  to `RxSqrtModel.lean`; both are small arithmetic helpers toward the
  final-numerator lower bound.

- Added `rxStepQ4_num_lower_of_Q1_le`: `rxStepQ1 <= 3*2^64` implies the
  final numerator `rxStepQ3*xf + 2^63` is nonnegative. The upper half
  (`< 2^128`) is the remaining part of the final-numerator bound.

- Added `rxShr12_fips_signed_ge_three_halves`: for FIPS-range inputs,
  `3*2^64 <= 2*rxToSigned (rxShr12 a.normalize)`, i.e. `B >= 3/2`.
  This is the uniform margin intended for the final-numerator upper bound
  (with `E(3-E)^2 <= 4`, the squared normalized map is at most `2/3 < (5/6)^2`).

- Proved the sharp deviation bound in `RxSqrtModel.lean`:
  `newton_dev_quartic_identity` (`u(3T-u)^2 + (u-T)^2(4T-u) = 4T^3`) and
  `newton_dev_max_int` (for `0<T`, `3T <= 10u <= 22T`:
  `u(3T-u)^2 <= 4 T^3`, giving `E(3-E)^2 <= 4`). This is the bound used
  with `B >= 3/2` to keep the normalized next iterate below 1
  (`E(3-E)^2/(4B) <= 2/3`).

- Added `q1_error_identity` to `RxSqrtModel.lean`: if
  `N + R/2 = Y*R + RY` and `S*Y + R/2 = Q*R + R1`, then
  `Q*R^2 = S*N + S*(R/2) - S*RY + (R/2)*R - R1*R`. This is the exact
  algebra for the first two rounding stages (`Y = rxStepYf`, `Q = rxStepQ1`),
  exposing the four remainder terms before bounding them.

- Instantiated `q1_error_identity` for the concrete divisions in
  `RxSqrtModel.lean`: `nat_divmod_cast` and `rxStepQ1_error_identity` express
  `rxStepQ1 b xf * R^2` exactly as
  `S*xf^2 + S*(R/2) - S*RY + (R/2)*R - R1*R`, with
  `RY = (xf^2 + 2^63) % R` and
  `R1 = fmod (S*rxStepYf xf + 2^63) R`.

- Bounded the two-stage rounding error in `RxSqrtModel.lean`:
  `rxStepQ1_error_bounds` proves, for `2^64 <= S < 5*2^64`,
  `-7*R^2 <= rxStepQ1*R^2 - S*xf^2 <= 4*R^2` (`R = 2^64`).
  This is the explicit first-stage error estimate needed for coarse-E
  preservation; the remaining stages and induction are still open.

- Added the remaining explicit stage decompositions to `RxSqrtModel.lean`:
  `rxStepQ3_decomp`, `rxStepQ3_rem_bounds`,
  `rxStepQ4_decomp`, `rxStepQ4_rem_bounds`. Together with
  `rxStepQ1_error_identity`/`bounds`, all five rounding stages now have exact
  quotient/remainder equations and remainder range bounds.

- Added `newton_dev_max_int_6_25`: on the invariant interval,
  `6*u*(3T-u)^2 < 25*T^3` (equivalently `6 E(3-E)^2 < 25`), the strict
  polynomial inequality that gives the `xf(3-E) <= (5/3)R` margin for the
  final-numerator upper bound.

- Proved the sqrt-free upper-core inequality `rx_upper_core`: for `R>0`,
  `3R <= 2S`, `x >= 0`, `3R^3 <= 10 S x^2 <= 22 R^3`,
  `9 (x(3R^3 - S x^2))^2 < 25 R^8` (equivalent to
  `(x(3-E))^2 <= (25/9) R^2`). This is the algebraic margin for the
  final-numerator upper bound.

- Extracted the linear-top form of the upper-core bound in `RxSqrtModel.lean`:
  `sq_lt_sq_nn`, `lt_of_sq_lt_sq_nn`, and `rx_upper_core_linear`
  (`3*x*(3R^3 - S*x^2) < 5*R^4` on the invariant interval). This removes the
  square root / squaring step from the final-numerator upper-bound chain.

- Added the first assembly lemmas for the final-numerator chain:
  `rxStepQ3_two_le` (`2*Q3 <= 3R - Q1`) and `rxStepQ3_mul_le`
  (`2*Q3*x <= (3R-Q1)*x`), derived from `rxStepQ3_decomp`/remainder bounds.
  These feed the `Q1` error bound into the numerator upper-bound estimate.

- Proved `rxStepQ1_le_threeR` in `RxSqrtModel.lean`: under the upper E
  bound `10*S*xf^2 <= 22*R^3` (and `S` in the FIPS range), `rxStepQ1 <= 3R`.
  This supplies the `Q1 <= 3R` hypothesis of the numerator lower bound.

- Proved the pure-integer assembly theorem `final_num_upper_core` in
  `RxSqrtModel.lean`: given `R = 2^64`, `x >= 0`, `x < R`, `3R <= 2S`,
  the E-interval bounds `3R^3 <= 10 S x^2 <= 22 R^3`, the Q1 lower bound
  `Sx^2 - 7R^2 <= Q1 R^2`, and `2 Q3 x <= (3R - Q1) x`, it concludes
  `Q3*x + 2^63 < R^2`. This chains `rx_upper_core_linear`, the Q1 error
  bound, and the Q3 inequality into the final-numerator upper bound.

- Instantiated the final-numerator bound in `RxSqrtModel.lean`:
  `rxStepQ4_num_upper` and the combined `rxStepQ4_num_bounds`
  (`0 <= rxStepQ3*xf + 2^63 < R^2`) under the E-interval hypotheses
  `3R^3 <= 10 S xf^2 <= 22 R^3`, `3R <= 2S`, and the FIPS S-range.
  This completes the final-numerator part of the single-step bridge;
  coarse-E preservation and the 8-step induction remain open.

- Assembled the full single-step evaluation theorem `rxSqrtStep_eq_toNat` in
  `RxSqrtModel.lean`: under `xf < 2^64`, FIPS S-range (`S < 5*2^64`),
  `3*2^64 <= 2*S`, and the E-interval bounds, the intermediate range
  hypotheses are discharged and `rxSqrtStep b xf = (rxStepQ4 b xf).toNat`.
  This packages the previously separate stage lemmas into one evaluation step.

- Proved the Q4 error bound in `RxSqrtModel.lean`: `q4_alg` (exact algebra
  eliminating Q3) and `rxStepQ4_error_bound`:
  `|2*Q4*R^3 - x*(3R^3 - S*x^2)| <= 8*R^3` for FIPS S-range and `xf < 2^64`.
  This is the per-step approximation of the final iterate to the exact
  rational Newton step.

- Proved the sharper lower deviation bound in `RxSqrtModel.lean`:
  `dev_branch` (generic positive-product case lemma) and
  `newton_dev_min_int`: for `0 < T` and `3T <= 10u <= 22T`,
  `5*T^3 <= 4*u*(3T-u)^2`, i.e. `u(3T-u)^2 >= (5/4)T^3`. Together with
  `newton_dev_max_int_6_25` this gives a strictly positive margin for the
  exact normalized Newton map on [0.3, 2.2].

- Added `rxStepQ4_close_bounds`: the Q4 error bound in interval form,
  `x(3R^3 - Sx^2) - 8R^3 <= 2 Q4 R^3 <= x(3R^3 - Sx^2) + 8R^3`.
  This is the working inequality for the E-interval preservation proof.

- Proved a key E-preservation sublemma in `RxSqrtModel.lean`:
  `sq_lt_sq_of_lt_nn` and `rxStep_x_ge_R_div5` (from
  `3R^3 <= 10 S x^2` and `S <= 5R`, one gets `R <= 5x`). This supplies the
  positivity of the lower close-bound `x(3R^3 - Sx^2) - 8R^3` needed for
  squaring in the E-preservation proof.

- Proved `rxStepQ4_L_nonneg` in `RxSqrtModel.lean`: under the E-interval
  and FIPS S-range hypotheses, the lower close-bound
  `L = x(3R^3 - Sx^2) - 8R^3` is nonnegative. This enables squaring in the
  lower-half E-preservation estimate.

- Added `sub_sq_expand` (`(a-b)^2 = a^2 - 2ab + b^2`) to `RxSqrtModel.lean`
  for the L^2 expansion in the E-preservation lower/upper estimates.

- Proved the lower E-preservation core in `RxSqrtModel.lean`:
  `e_preserve_lower_core`. Under the E-interval and FIPS S-range, with
  `L = x(3R^3 - Sx^2) - 8R^3 >= 0` and `L <= 2*Q4*R^3`, it shows
  `3R^3 <= 10*S*Q4^2`. Uses `newton_dev_min_int`, `sub_sq_expand`,
  `sq_lt_sq_nn`, and the R=2^64 error smallness check.

- Proved the upper E-preservation core in `RxSqrtModel.lean`:
  `add_sq_expand` and `e_preserve_upper_core`: under the E-interval, FIPS
  S-range, and close bounds `L >= 0`, `L <= 2Q4R^3 <= U`, it shows
  `10*S*Q4^2 <= 22*R^3`. Together with `e_preserve_lower_core` both halves
  of the pure-integer E-preservation estimate are now proved.

- Applied the E-preservation cores to the concrete iteration:
  `rxStepQ4_E_bounds` and `rxSqrtStep_E_bounds` in `RxSqrtModel.lean` prove
  that if the current state satisfies the E-interval
  `3R^3 <= 10 S xf^2 <= 22 R^3` (FIPS S-range), then the next state
  `rxSqrtStep b xf` satisfies the same interval.

- Proved initial E bounds and the lower extraction in `RxSqrtModel.lean`:
  `rxSqrtInit_E_bounds` (for `R <= S <= 5R`, the initial state
  `rxSqrtInit` satisfies the E-interval) and `rxSqrt_lower_of_E`
  (E lower bound `3R^3 <= 10 S x^2` with `S <= 5R` implies `2^58 <= x`).

- Closed the universal lower invariant in `RxSqrtModel.lean`:
  - `rxSqrtIter_E_bounds` proves by induction over `k` that every iterate
    `rxSqrtIter k (rxShr12..) rxSqrtInit` satisfies the E-interval
    `3R^3 <= 10 S xf^2 <= 22 R^3` (base `rxSqrtInit_E_bounds`, step
    `rxSqrtStep_E_bounds`, intermediate bound `rxSqrtIter_lt_B64`).
  - `rxSqrtIter8_lower` derives `2^58 <= rxSqrtIter 8 ...` from the E lower
    bound (`rxSqrt_lower_of_E`).
  - `rxShr12_normalize_id` and `rxSqrtIter8_lower_fips` transfer the FIPS
    input bounds to the concrete iteration.
  - `rxSqrtSpec_fips_hi_bounds_unconditional` discharges
    `rxSqrtSpec_fips_hi_bounds_of_iter_low` unconditionally:
    for every `a` with `6328 <= a.hi <= 16822`,
    `0 < (rxSqrtSpec a).hi < 2^31`.

- Extended `FipsRejectionWeights.lean` with
  `fipsTable5Table_tail_tends_to_zero_of_accepted_pos`: for any rejection
  predicate on the Table 5 weights with positive accepted weight, the rejection
  tail probability tends to zero (geometric-tail statement). This separates the
  probabilistic result from the still-unmodeled exact FIPS signature rejection
  predicate.

- Wired the full-degree message hash into concrete verifier models in
  `FipsHashToPoint.lean`: added `nttResidual512ZFull`/`1024ZFull`,
  `liftNttResidual512Full`/`1024Full`, `fipsAccepted512Full`/`1024Full`,
  `fipsVerify512Full`/`1024Full`, the pointwise getD bridge to
  `hashNtruS2Full`, and soundness/completeness theorems
  (`fipsVerify512Full_sound`, `fipsVerify512Full_complete_encoded`, and the
  1024 variants). The original `fipsVerify512/1024` definitions are unchanged.

- Added `hashNtruS2Full_ne_hashNtruS2_witness`: there are concrete inputs
  (`pk = msg = s1 = []`) where the full-degree message hash and the legacy
  single-coefficient hash differ already at coefficient 1. Thus the original
  `fipsVerify512/1024` cannot be proved equivalent to the `*Full` verifier;
  migrating the canonical verifier to the full hash is a model change (the
  `*Full` variants are the wired models). This resolves the "wire or prove
  equivalence" choice as: keep `*Full` as the wired verifier, legacy definitions
  stay for prior pipeline theorems.

- Scoped the canonical verifier model in `FipsHashToPoint.lean`:
  `fipsVerify512Canonical`/`fipsVerify1024Canonical` are aliases of the
  full-hash `*Full` verifiers, with soundness and completeness forwarded.
  The legacy `fipsVerify512`/`fipsVerify1024` (single-coefficient hash) are
  retained only for prior pipeline theorems and are not equivalent to the
  canonical model (`hashNtruS2Full_ne_hashNtruS2_witness`).

- Extended `RejectionCandidate` with optional rational SamplerZ parameters
  (`invSigma2`, `invSigma0Sq`, `ccs`, `u`, `expNegX`, all with defaults so
  existing code is unchanged). In `FipsRejectionWeights.lean` added the chosen
  SamplerZ/Falcon rejection model:
  `samplerZAccept` (rational threshold `u <= ccs * expNegX` with nonneg
  exponents), `fipsSignatureReject`, `samplerZTable` over all 19 Table 5
  outcomes with unit scaling, and proved accepted weight `2^79`,
  positivity, `AlmostSureTermination`, and tail decay
  (`samplerZTable_weights`, `samplerZTable_accepted_pos`,
  `samplerZTable_almostSureTermination`,
  `samplerZTable_tail_tends_to_zero`). This is a chosen rational Falcon
  model, not a claim about the unpublished FIPS bit-level BerExp test.

- Scoped the exact FIPS rejection predicate via `FipsSamplerZOracle` in
  `FipsRejectionWeights.lean`: a predicate with its positive accepted-weight
  proof immediately yields `AlmostSureTermination` and tail decay on
  `fipsTable5Table`. Also instantiated this for the chosen rational model
  (`fipsSignatureReject_accepted_pos`,
  `fipsSignatureRejectTable_almostSureTermination`,
  `fipsSignatureRejectTable_tail_tends_to_zero`).

- Extended `RejectionCandidate` with optional `berThreshold`/`berWord` Nat fields
  (default 0). Added the final Bernoulli comparison step from `rx_ber_exp`
  as a chosen model: `fipsBerExpAccept` (`berWord < berThreshold` on the
  64-bit/first-differing-byte comparison abstraction), `fipsBerExpReject`,
  `fipsBerExpTable`, and proved accepted weight `2^79`, positivity,
  almost-sure termination, and tail decay
  (`fipsBerExpTable_weights`, `fipsBerExpTable_accepted_pos`,
  `fipsBerExpTable_almostSureTermination`,
  `fipsBerExpTable_tail_tends_to_zero`).

- Started formalizing the SamplerZ ApproxExp/BerExp chain from
  `sign_sampler.c`: added the 13 `fipsExpmCoeffs` constants, `hiMul64`
  (high 64 bits of a 128-bit product), `approxExpP63` folding the Horner-like
  coefficient recurrence `y <- c - hiMul64 y x` and final `hiMul64 y ccs`,
  with `fipsExpmCoeffs_length = 13` and a concrete evaluation check
  `approxExpP63_zero_example`. Remaining: the fixed-point log2 reduction and
  the lazy bytewise Bernoulli comparison as one connected predicate.

- Formalized the lazy bytewise Bernoulli comparison from `rx_ber_exp` in
  `FipsRejectionWeights.lean`: `berByteShifts = [56,48,...,0]`,
  `berByteCompareAux`, `berByteCompare`, with concrete witnesses
  (`berByteCompare_witness_lt`, `berByteCompare_equal_false`,
  `berByteCompare_exhausted_false`). This models the exact loop that compares
  the 64-bit threshold against random bytes until the first differing byte.

- Added the `sign_sampler.c` log2 reduction constants as formal limb triples
  (`fipsRxLog2Limbs`, `fipsRxInvLog2Limbs`, with exact `limbsValue` theorems)
  and the BerExp threshold step `berExpThreshold x ccs s =
  (((approxExpP63 x ccs) * 2) - 1) / 2^s` with `berExpThreshold_zero`.

- Added the Q64 log2 reduction step to `FipsRejectionWeights.lean`:
  `fipsLog2Q64`, `fipsInvLog2Q64`, `berLog2Step` (floor `x*inv_log2`,
  `s = floor(t)`, `r = x - s*log2`) with concrete checks
  `berLog2Step_zero` and `berLog2Step_two_log2` (boundary note: the truncated
  constants make `berLog2Step fipsLog2Q64` return `s=0`, so the identity at
  one log2 is off by one; the model follows the C truncation).

- Added reduction lemmas for `berByteCompare` in `FipsRejectionWeights.lean`:
  exhaustion lemmas `berByteCompareAux_nil`/`berByteCompareAux_no_shifts`,
  first-byte decision `berByteCompareAux_cons_diff`, equal-byte reduction
  `berByteCompareAux_cons_eq`, and `berByteCompare_nil`. These are the
  rewrite steps for the upcoming 8-byte whole-word equivalence proof.

- Proved `berByteCompareAux_take` and `berByteCompare_length_eq`: the
  lazy bytewise comparison depends only on the first 8 bytes (`bytes.take 8`),
  matching the C loop's 56..0 shift schedule.

- Added `bytesWord8` (big-endian 8-byte word) and three `native_decide`
  equivalence samples for `berByteCompare` vs whole-word `<`
  (`berByteCompare_word_sample_lt`, `_eq`, `_extra`). General equivalence
  proof still open.

- Added a first formal FIPS keygen model wrapper in `NTRUSolveEndToEnd.lean`:
  `FipsKeyGenModel` requires a FIPS degree (`512` or `1024`) plus
  `KeyGenOutput`; conversion theorems
  `keyGenOutput_512_to_fipsKeyGenModel`,
  `keyGenOutput_1024_to_fipsKeyGenModel`, and concrete instances
  `concrete_key_fipsKeyGenModel_512/1024`. This is a scoping wrapper, not yet
  the full FIPS distribution/seed checking model.

- Strengthened the `FipsKeyGenModel` wrapper with seed-parameterized
  derivability: `maskSeedKey_fipsKeyGenModel_512` and
  `maskSeedKey_fipsKeyGenModel_1024` prove every seed-masked key produced by
  `maskSeedKey` satisfies the FIPS-degree keygen model.

- Added `byteAt z k = (z / 2^(8k)) % 256`, `byteAt_zero`, and
  `byteAt_seven` (`byteAt z 7 = z / 2^56` for `z < 2^64`). These are the
  byte-extraction facts for the 8-byte `berByteCompare` equivalence proof.

- Added the recursive shift/word framework for the general byte-comparison
  proof: `berShifts`, `byteWord`, `berShifts_eight = berByteShifts`,
  `byteWord_eight = bytesWord8`, and the base case `compareAux_base`
  (1-byte comparison equals the 1-byte word comparison).

- Proved the first general `approxExpP63` facts in
  `FipsRejectionWeights.lean`: `approxExpP63_zero`
  (`approxExpP63 0 ccs = (2^63 * ccs)/2^64`) and
  `approxExpP63_zero_lt` (for `ccs < 2^64`, output `< 2^63`).

- Proved `byteAt_mod_pow`: for `k < n`,
  `byteAt (z % 2^(8*n)) k = byteAt z k` (masking off higher bytes does not
  change lower byte positions). This is the key byte-extraction lemma for the
  induction in the 8-byte `berByteCompare` whole-word equivalence.

- Proved `byteWord_lt` (a word of `n` bytes each `<256` is `<2^(8n)`)
  and `berByteCompareAux_congr` (comparison depends only on the extracted
  byte positions via `byteAt`). These supply the word-size bound and byte
  congruence for the induction step of the 8-byte whole-word equivalence.

- Completed the general 8-byte byte-comparison equivalence in
  `FipsRejectionWeights.lean`: `compareAux_word` (induction over n bytes),
  `byteWord_eight_list`, and `berByteCompare_eq_whole_word`:
  for `z < 2^64`, bytes `< 256`, and at least 8 bytes,
  `berByteCompare z bs = decide (bytesWord8 (bs.take 8) < z)`.

- Proved the general `approxExpP63` range bound in
  `FipsRejectionWeights.lean`: `fold_step_le`, `fipsExpmCoeffs_le`
  (all 13 coefficients ≤ 2^63), and `approxExpP63_lt`:
  for `x < 2^64` and `ccs < 2^64`, `approxExpP63 x ccs < 2^63`.

- Assembled the full chosen BerExp rejection predicate in
  `FipsRejectionWeights.lean`: extended `RejectionCandidate` with optional
  `berBytes`/`berX`/`berCcs`/`berS` fields; defined
  `fipsBerExpFullReject` (negation of
  `berByteCompare (berExpThreshold berX berCcs berS) berBytes`),
  `fipsBerExpFullTable`, and proved accepted weight `2^79`, positivity,
  almost-sure termination and tail decay
  (`fipsBerExpFullTable_weights`, `_accepted_pos`,
  `_almostSureTermination`, `_tail_tends_to_zero`). This connects the
  log2/ApproxExp/threshold/byte-comparison pieces in the chosen model.

- Extended seed-derived keygen coverage in `NTRUSolveEndToEnd.lean`:
  `shiftSeedKey_fipsKeyGenModel_512`/`_1024` prove all keys generated by
  `shiftSeedKey` satisfy `FipsKeyGenModel`.

- Proved `berExpThreshold_lt`: for `x < 2^64`, `ccs < 2^64`, and any shift
  `s`, the BerExp comparison threshold is `< 2^64`. This is the range fact
  needed for matching the threshold against a 64-bit random word.

- Proved `approxExpP63_le_ccs`: `approxExpP63 x ccs` is monotone in the
  scaling input `ccs` (`c1 <= c2` implies output at `c1` <= output at `c2`).

- Added the exact sample evaluation
  `approxExpP63_quarter_sample : approxExpP63 (2^62) (2^63) =
  3591584682430697744`. Compared with high-precision
  `0.5*exp(-0.25)*2^63 = 3591584682430699601...`, this agrees within 1 unit
  at that point (sample evidence, not the general accuracy proof).

- Added `notes/fips-model-scope.md`: explicit separation of unconditionally
  proved results, chosen/scoped models, and the three blocked exact-FIPS
  items (exact rejection predicate, general ApproxExp relative-error bound,
  full FIPS keygen seed/distribution model), with the reason each needs the
  finalized FIPS 206 text.

- Tried adding a canonical-vs-legacy verifier disagreement witness
  (`fipsVerify512 [1] [] (encodeSignature [1]) = true` and canonical `= false`);
  both evaluate correctly in a standalone `native_decide` check, but the full
  module build exceeded 590s, so the theorem was removed to keep `make lean`
  fast and passing. Recorded as scratch evidence, not a checked-in theorem.

- Proved exact acceptance characterizations for the canonical full-hash
  verifier: `fipsVerify512Canonical_eq_true_iff` and
  `fipsVerify1024Canonical_eq_true_iff`:
  `fipsVerifyNNNCanonical pk msg bytes = true ↔ ∃ s1,
  decodeSignedList bytes = some s1 ∧ fipsAcceptedNNNFull pk msg s1`.

- Added optional checked-in verifier supersession witnesses at
  `lean/Checks/VerifierSupersession.lean`:
  `fipsVerify512/1024 [] [] (encodeSignedList []) = true` while
  `fipsVerify512/1024Canonical ... = false`. This target uses slow native
  evaluation of the full-hash residuals, so it is kept out of the default
  `make lean` library and invoked with `make test-verifier-supersession`.

- Replaced the slow native verifier-supersession witnesses with fast symbolic
  proofs in `lean/Checks/VerifierSupersession.lean` (empty-input full-hash
  residuals add up to 44,608,256 / 357,389,824 > FIPS bounds, while legacy
  empty residual is folded to zero). `make test-verifier-supersession` now
  runs in under a second.

- Pinned the external reference specification to Falcon Round 3 v1.2
  (01/10/2020, https://www.falcon-sign.info/falcon.pdf) in
  `notes/falcon-round3-reference.md`, `README.md`,
  `draft/paper-draft-v3-bounded.md`, and `notes/fips-model-scope.md`.

- Wrote the IEEEtran conference manuscript `draft/ieee-manuscript.tex`
  (compiled to `draft/ieee-manuscript.pdf`, 5 pages) with the review record
  `draft/ieee-manuscript-review.md` and build log
  `artifacts/ieee_manuscript_build.log`. The manuscript covers the
  unconditional high-limb theorem, proof architecture, supporting models,
  evaluation, and the explicit Falcon Round 3 v1.2 / FIPS 206 boundary.

- Revised the IEEE manuscript to academic-prose-only style: removed all file
  and module paths, commands, flags, harness names, source-level identifiers,
  and own-tool version numbers. Added `artifacts/ARTIFACT_MAP.md` as the
  traceability layer from each manuscript claim to Lean declarations, files,
  and logs. Recompiled to 5 pages with no LaTeX warnings.

## Strengthening pass: model-boundary interfaces and approxExpP63 certificate (2026-12-28)

- Added `lean/FixedPoint/ApproxExpError.lean` with a machine-checked
  relative-error certificate for the reference approximate exponential:
  - `poly_qList48_bound`: exact rational interval certificate proving
    `|P(z) - E_48(z)| <= 2^-48` for all `0 <= z <= 7/10`, with 14 intervals
    verified by `native_decide` (`approxExpCheck_true`).
  - `horner_step_le`, `horner_step_lt`, `horner_step_error`,
    `foldl_error_aux`: integer floor-rounding error propagation bound
    `10/3` for the concrete 12-step Horner fold over the FIPS coefficients.
  - `approxExpP63_relative_error_E`: combines both to prove
    `|approxExpP63 x ccs - (ccs/2) E_48(x/2^64)| <= ((ccs/2) E_48) / 2^43`
    for `10 x <= 7 * 2^64`, `2^62 <= ccs < 2^64`.
  - Standard alternating remainder gives `(7/10)^49/49! < 2^-233` for the
    exponential tail (prose bridge; the Lean theorem is against `E_48`).

- Added `lean/FixedPoint/FipsParametricModels.lean`:
  - `FipsSamplerSpec` packages any predicate and table with positive accepted
    weight and derives termination and tail decay; current full predicate is
    an instance (`fipsBerExpFullSamplerSpec`).
  - `FipsKeyGenCheckModel` (degree plus output check) is proved equivalent to
    `FipsKeyGenModel` (`fipsKeyGenCheckModel_iff`); seeded keys pass the check
    (`maskSeedKey_fipsKeyGenAccepted_512`,
    `shiftSeedKey_fipsKeyGenAccepted_1024`).

- Updated `README.md`, `notes/fips-model-scope.md`,
  `draft/paper-draft-v3-bounded.md`, `draft/ieee-manuscript.tex`,
  `draft/ieee-manuscript-review.md`, and rebuilt the IEEE PDF (5 pages, exit 0).

- `make lean`: 308 jobs, build completed successfully.
  2,690 theorems/lemmas in 66,884 lines; zero `sorry`.

## Alternating-tail theorem and kernel integer check (2026-12-28)

- Added `lean/FixedPoint/ExpTail.lean`:
  - general alternating partial-sum bounds (`altSum_bounds`),
  - `expPartial_tail_bound` / `expPartial_tail_bound_const`: for every
    `M >= 49` and `0 <= z <= 7/10`, `|E_M(z) - E_48(z)| <= z^49/49! <=
    (7/10)^49/49! < 2^-233`,
  - `expPartial48_ge`: `E_48(z) >= 3/10` proved from the alternating lower
    bound rather than finite checks,
  - `approxExpP63_close_seriesM`: uniform bound against every partial sum
    `M >= 49`.
- Added standalone kernel-checked integer certificate
  `lean/Checks/KernelApproxExpCheck.lean` (`make test-kernel-approx-exp`):
  the coefficients are rounded to 64 fractional bits, shifted at rational
  midpoints with pure integer arithmetic, and checked by kernel `decide`;
  it passes in about 20 s (exit 0, `#eval` prints `true`). The main theorem
  still uses the existing `native_decide` interval check; wiring the kernel
  certificate into it is the next cleanup.
- `make lean`: 310 jobs, build successful; 2,711 theorems/lemmas in 67,307
  lines; zero `sorry`.

## Kernel certificate wired into main polynomial bound (2026-12-28)

- Merged the soundness proof for the 64-bit-scaled integer interval
  certificate into `ApproxExpError.lean`: `shiftScaleInt` evaluation,
  `absBoundPoly` bounds, rational closeness of `qList48` to `Qrat64`, and
  `poly_qList48_bound_kernel`.
- `approxExpP63_relative_error_E` now uses
  `poly_qList48_bound_kernel`/`checkAllK_true` (kernel `decide`) instead of
  the removed `approxExpCheck_true`/`native_decide` rational interval check.
- `lean/Checks/KernelApproxExpCheck.lean` now re-checks `checkAllK` directly;
  `make test-kernel-approx-exp` exits 0 and prints `true` (~20 s).
- `make lean`: 310 jobs, build successful; 2,732 theorems/lemmas in 67,788
  lines; zero `sorry`.

## Native check cleanup pass (2026-12-28)

- Replaced closed rational `native_decide` checks in `ApproxExpError.lean`
  with `grind`/explicit rational proofs and made `eList48`/`qList48`
  formulaic (`eCoeffF`/`factF`), so `ePrefix 48 = eList48` is `rfl` and the
  `eList48` lower bound is proved from the alternating-series lemma
  (`expPartial48_ge`) instead of `lowerCheck`.
- Moved the alternating-series primitive and tail lemmas into
  `ApproxExpError.lean` (shared by `ExpTail.lean`).
- Verified `make lean`: 310 jobs; `make test-kernel-approx-exp`: exit 0,
  `true`.
- One `native_decide` remains: `closeCheckK_true` (49 concrete coefficient
  closeness inequalities between `qList48` and `QInt64/2^64`).

## Coefficient-closeness native check removed (2026-12-28)

- Replaced `closeCheckK_true` (`native_decide`) with the analytic
  `coeff_close` proof in `ApproxExpError.lean`, using formulaic
  `pCoeffF`/`pList13`, formulaic `QInt64`, `qList_getD`, and the factorial
  floor-remainder bound.
- `ApproxExpError.lean` and `ExpTail.lean` now contain zero `native_decide`
  occurrences.
- Verified: `make lean` 310 jobs; `make test-kernel-approx-exp` exit 0,
  `true`; 2,737 theorems/lemmas in 67,805 lines.
- Remaining: explicit Lean object/formalization for the `E_48 -> exp` real
  limit (the partial-sum tail and uniform `close_seriesM` bounds are proved).

## Scaled limit cut and bracket theorem (2026-12-28)

- Added `ExpNegScaledCut` in `ExpTail.lean`: a rational lower-cut predicate
  over large odd alternating partial sums for the scaled value
  `scale * exp(-z)`.
- Proved helpers `rat_neg_abs_le`, `rat_le_abs`, `rat_div_le_of_mul_le`,
  `absTerm49_le_hundred`, `expPartial_ge_quarter`, `expPartial48_le_one`,
  and `approxExpP63_closeM_half` (relative error at most `1/2`).
- Proved `approxExpP63_cut_bracket`: for all FIPS-range inputs, the scaled
  limit cut is bracketed by `a/2` and `2a` around the machine output `a`.
- `make lean`: 310 jobs; `make test-kernel-approx-exp`: exit 0, `true`;
  2,745 theorems/lemmas in 68,014 lines; zero `native_decide` in
  `ApproxExpError.lean`/`ExpTail.lean`.

## Tight cut bracket (2026-12-28)

- Added `absTerm49_le_pow100`, `approxExpP63_closeM_tight`, and
  `approxExpP63_cut_bracket_tight`.
- `ExpNegScaledCut` is now bracketed by `(1 - 2^-43)·a` and
  `(1 + 2^-43)·a` for the scaled output `a`; no coarse 4x caveat remains.
- `make lean`: 310 jobs; `make test-kernel-approx-exp`: exit 0, `true`;
  2,748 theorems/lemmas in 68,256 lines.
