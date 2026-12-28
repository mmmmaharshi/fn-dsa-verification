# Explicit universal assumptions and open proof obligations

The complete-chain theorem in `lean/FixedPoint/Chain.lean` is unconditional
given its `Safe5` hypotheses. The range certificate
(`artifacts/range_certificate_full.json`) does not prove the following
universal statements about the Newton kernels; they remain explicit
assumptions A1-A5 in the certificate.

## A1 Newton reciprocal universal bound

For every raw Q64 x in [2^64, 2^95), i.e. real x in [1, 2^31), the
`fpr_inv`/`fndsa_fxp96_recip_x` kernel returns an unrounded reciprocal
whose consumer-rounded result is within 1 raw Q64 ULP of 2^128/x_raw.

- Source: `fpr/fxp32.64/ops_c.c` (`fndsa_fxp96_recip_x`, `fxp_recip_fast`).
- Domain correction: an initial contract used 0 < x < 2^95. A concrete
  test at raw x=1 (real 2^-64) failed: `fpr_inv` returned 0 instead of
  2^128. The C source documents the domain 1 <= x < 2^31 real, which is
  raw [2^64, 2^95); the Lean contract and tests now use that domain.
- Evidence: 14,145 exact-integer bit-level inputs, 0 failures
  (`artifacts/newton_check.log`); counterexample log
  `artifacts/newton_domain_counterexample.log`.
- Partial universal proof: `FixedPoint/InvCorrection.lean` models the final
  correction stage (`fprInvCorrection`) and proves universally that if the
  raw reciprocal kernel is within 1 raw ULP, the correction preserves the
  1-ULP contract (`fprInvCorrection_preserves_contract`).
- Open proof: the remaining obligation is a universal error analysis of the
  raw 32-bit/64-bit/96-bit Newton kernel that produces the pre-correction
  value within 1 ULP.
- Reduced proof obligation: `FixedPoint/NewtonRecip.lean` proves the exact
  Newton residual identity `1 - x*y_{n+1} = (1 - x*y_n)^2` for the integer
  model (`recipNewtonStep_error_sq`, `recipNewtonIter_residual`), and that
  residual magnitude at most 1 is preserved by every iterate
  (`recipNewtonIter_residual_stays`). It also proves
  `newtonRecipStep_round_decomp`: for the rounded fixed-point step
  `w = newtonRecipStep x y`, with rounding errors `r1 = u*P - x*y` and
  `r2 = w*P - y*(2P - u)` (`P = 2^64`), both have magnitude at most `2^63`
  and `P^2*(P^2 - x*w) = (P^2 - x*y)^2 + x*y*r1 - x*P*r2`, giving explicit
  one-step residual bounds. `newtonRecipIter_residual_bound` proves the
  multi-step theorem over the rounded iterate `newtonRecipIter`: for
  `x` in `[2^64, 2^95)` and non-negative starting `y`, if the initial
  residual lies in `[-2^127, 2^127]`, every iterate stays in that interval,
  stays non-negative, and obeys any enclosing bound `[-m, m]` with
  `m >= 2^97`. `newtonRecipStep_contracts_pos` and
  `newtonRecipStep_contracts_neg` show strict residual decrease above the
  `2^97` floor, and `newtonRecipStep_small` keeps small residuals inside
  that floor. What remains is a match between the compiled kernel's
  variable-precision sequence and this rounded iteration model.
- Progress on the compiled schedule: `FixedPoint/RecipSchedule.lean` models
  the 32-bit seed/two-step stage with mod-2^32 word operations, the 64-bit
  high-word stage, and the 96-bit final stage. It proves the final-stage
  decomposition and the scaled residual identity
  `T^2 - d*(r*2^94) = (T - d*y)^2 + d*(y*rem1 + rem2*2^32)` with
  `T = 2^158`. The 64-bit stage has the analogous exact decomposition
  `recipStage64_decomp`. `recipRem1_bounds` and `recipRem2_bounds` prove
  the exact universal remainder bounds `0 <= rem1 < 2^32` and
  `0 <= rem2 < 2^62`; `recipStageFinal_error_bounds` bounds the final
  truncation error by `2^95 + 2^94` for non-negative 63-bit y, and
  `fxpRecipFastR_residual_bounds` combines this with the full schedule.
  `recipStage32_bounds`, `recipStage32_y64_bounds`, and
  `recipStage64_bounds` prove the intermediate word ranges, and
  `fxpRecipFastR_residual_bounds64` gives the full-schedule residual identity
  with only `0 <= d64 < 2^64` and error bound `2^96 + 2^94`. The remaining
  task is the numerical approximation-quality proof for the two 32-bit
  Newton update steps, plus the 64-bit stage contraction to the final
  error threshold.
- Seed accuracy: `FixedPoint/SeedBound.lean` proves
  `recipSeed31_eq_affine` on `[2^31, 2^32)` and
  `recipSeed31_residual_bound`:
  `|d * recipSeed31 d - 2^63| <= 2^59` for every normalized word `d`.
  This is the cross-multiplied residual bound for the initial Q31 seed.
- First 32-bit Newton update: `FixedPoint/BitStep32.lean` proves
  `step32W_residual_decomp` and `step32W_self_contract`:
  `|d * step32W d (recipSeed31 d) - 2^62| <= 2^55` on
  `2^31 <= d < 2^32`. `FixedPoint/BitStep32Second.lean` adds the second
  update `step32V`, proves `step32V_contract` (`2^55 -> 2^47`),
  composes both updates (`step32V_after_seed_contract`), and proves the
  exact word-level bridge `recipStage32_eq_step32Z` on normalized inputs.
  The conditional exact-stage bound `recipStage32_residual_bound_of_nowrap`
  gives `<= 2^50` if the final 8x shift does not wrap. A 2^31-input
  exhaustive C check verifies zero wraps on normalized inputs and records
  max 8v = 4,294,915,872 < 2^32 (`artifacts/exhaustive_stage32.log`).
  Tightened bounds prove seed error `31*2^54`, first update `2^54`, second
  update `2^45`, and analytic no-wrap for `d >= 2^31 + 2^17` with exact
  stage residual `<= 2^50` (`recipStage32_shift_no_wrap_high`,
  `recipStage32_residual_bound_high`). The lower window is also proved:
  negative residual bounds `-2^58`, `-2^51`, `-2^37` yield
  `recipStage32_shift_no_wrap_low`. Hence `recipStage32_shift_no_wrap`
  proves no wrap for all normalized divisors and
  `recipStage32_residual_bound_exact` proves the exact stage residual bound
  `<= 2^50` unconditionally on `[2^31, 2^32)`. `Stage64Prop.lean` propagates
  this through `recipStage64`: input residual `<= 2^115`, output residual
  `|d64 * recipStage64 d64 y - 2^126| <= 2^103`, and full 96-bit stage
  input residual `|d96 * y3 - 2^158| <= 2^136` (`recipStageFinal_input_residual`).
  Tighter variants prove `2^48` for the 32-bit stage, `2^113` input and
  `2^99` output for the 64-bit stage, and `2^132` for the 96-bit stage
  input (`recipStageFinal_input_residual_tight`). A second tightening gives
  `2^112 + 2^96` for the 64-bit input, `2^96 + 2^83` for the 64-bit output,
  and `2^128 + 2^116` for the 96-bit input
  (`recipStageFinal_input_residual_tight2`). A third tightening proves the
  32-bit bound `2^47`, 64-bit input `2^111 + 2^96`, 64-bit output
  `2^94 + 2^83`, and 96-bit input `2^126 + 2^116`
  (`recipStageFinal_input_residual_tight3`). `recipStageFinal_residual_bound`
  contracts this to final residual `<= 2^252 + 2^243 + 2^232 + 2^192 + 2^190`.
  The extra `2^243` prevents the A1 1-ULP closure. A fourth tightening
  (`recipStageFinal_input_residual_tight4`, bound `225*2^118 + 32*2^107`)
  yields `recipStageFinal_residual_bound_closed` (`<= 50633*2^236`) and
  `recipStageFinal_residual_below_252` (`<= 2^252`). A further tightening
  uses seed residual `1928*2^48`, `recipStage32_residual_bound_13x43`
  (`<= 13*2^43`), 64-bit input/output bounds `13*2^107 + 2^96` and
  `170*2^86`, and `recipStageFinal_input_residual_tight4` (`<= 171*2^118`),
  giving `recipStageFinal_residual_below_251` (`<= 2^251`). `FprInvModel.lean`
  models the rounded shift, proves `roundShiftEven_error`, proves the
  correction lemma `fprInvCorrection_contract_of_bound`, and composes the
  chain in `fprInvModel_contract`, yielding the A1 1-ULP contract on the
  normalized relation `d96 = x * 2^k` (`1 <= k <= 31`). Matching this
  mathematical model to the compiled limb implementation remains open.

- Limb-level core: `FixedPoint/LimbOps.lean` proves the 32-bit
  multiply-add carry identity, row valuations `rowStep_value`, and
  `mul96_value_explicit`: the six limbs of `mul96Model` equal the exact
  96-bit product of the three-limb inputs. The shift/rounding limb path of
  `u192_shr_rn96_ct` remains open.

- Limb shift/round model: `FixedPoint/ShrRn96.lean` proves
  `splitLow96_value` (`limbVal` of the three output limbs equals
  `x mod 2^96`), `cRoundIncrement_eq_branch`, `roundShiftEven_nat_eq`, and
  `shrRn96Model_matches`: the model output equals `roundShiftEven` on the
  192-bit limb value modulo `2^96`. `FixedPoint/ShrRn96Exact.lean`
  additionally proves the exact 32-bit quotient mask selection and
  shift formulas: `cQ_list_eq_splitLow96` shows the three C quotient
  limbs equal `splitLow96 (A / 2^(32*w + bsh))` for `w` in 1, 2, 3.
  `cRbExact_eq_bit` and `cStickyExact_eq_indicator` prove the exact C
  round-bit and sticky-bit extraction. `cIncExact_eq_roundIncrement`
  proves the exact increment equals `cRoundIncrement`, and
  `cRoundCarry_eq_splitLow96` proves the carry path equals `splitLow96`
  of the quotient plus increment. `u192ShrRn96Ct_eq` composes them for
  63 <= n <= 110 in the ties-to-even configuration.
  `cIncExactTiesUp_eq` and `u192ShrRn96CtTiesUp_eq` prove the ties-up
  branch (`FNDSA_FXP_TIES_UP = 1`) for the same range.
  `u192ShrRn96Ct_roundShiftEven` and `u192ShrRn96CtTiesUp_roundShiftUp`
  connect the exact C routines to the modeled rounded quotients.
  `mul96Model_bounds` proves the six multiply output limbs stay below
  `2^32`; `u192MulShrRn96Ct_eq` and `u192MulShrRn96CtTiesUp_eq` compose
  multiply and exact rounded shift. `recipStageFinal_bounds128` proves
  `0 <= recipStageFinal d y < 2^128` from the residual and `y` bounds.
  `u192ShrRn96Ct_128bit_eq` and `fprInvPre_u192_eq` link the compiled
  128-bit shift input to `fprInvPre`; `fprInvModel_contract_via_u192`
  states the A1 contract with no extra range hypotheses.
  `FixedPoint/CorrectionFlags.lean` proves the compiled flag-update
  `d + (up - dn)` equals `fprInvCorrection`, but the limb-by-limb borrow
  loop that computes `up` and `dn` remains open.
  `FixedPoint/CorrectionScan.lean` proves addition/subtraction scan
  invariants and `corrLimbFlags_eq_flags`. `CorrectionLoop.lean` proves
  the double-limb value theorem, the interleaved loop-to-scan state
  invariants, and `corrLoop_mul96_flags_eq` for the concrete `mul96Model`
  limbs. `DoubleC.lean` proves `doubleLimbs_eq_C`, the literal C
  shift/OR doubling equality. `corrRange_of_bounds` derives the loop
  range hypotheses from `X,D < 2^95` and `1 <= D`; `A1Bounds.lean`
  derives those bounds from the normalized A1 shift assumptions, and
  `CorrectionClosed.lean` proves `fprInv_compiled_correction_flags` and
  `fprInv_compiled_correction_value` for the compiled correction loop.
  `A1Compiled.lean` composes the exact shift equality, correction value,
  and contract into `fprInv_compiled_A1_contract`.

## A2 Newton rsqrt/sqrt universal bound

For every non-negative raw Q64 x in the checked diagonal domain and the
wider positive domain, `fpr_sqrt`/`fxp_rsqrt_fast` returns a raw value within
2 raw Q64 ULPs of sqrt(x_raw)*2^32.

- Source: `fpr/fxp32.64/ops_c.c` (`fxp_rsqrt_fast`, `fpr_sqrt`).
- Core identity: `FixedPoint/SqrtCore.lean` proves
  `rsqrtNewton_residual_identity` and contraction/range lemmas
  `rsqrtNewton_residual_contract` and `rsqrtNewton_one_step_contract` for
  the exact `y*(3-m*y^2)/2` reciprocal-square-root update.
- Final-stage bridge: `FixedPoint/A2Bridge.lean` proves
  `fprSqrt_post_u192_eq` and `fprSqrt_post_u192_tiesUp_eq` for the exact
  compiled `u192_mul96` plus `u192_shr_rn96_ct` tail of `fpr_sqrt`.
- Scaling identity: `A2Scaling.lean` proves `sqrt_scaling_square` for
  `m = raw_x * 2^t`, even `t <= 30`, and exact pre-stage
  `m*y^2 = 2^284`.
- Q94 Newton model: `A2RsqrtModel.lean` defines `rsqrtNewtonRaw`,
  `rsqrtStepQ94`, `rsqrtSeed31`, `rsqrtStage32`, `rsqrtStage64`,
  `rsqrtAfter64`, and `rsqrtFinal96`, with residual/rounding lemmas,
  exact stage decomposition `rsqrtFinal96_decomp`, seed/remainder bounds
  `rsqrtSeed31_bounds`, `rsqrtFinal96_remainder_bounds`,
  `rsqrtFinal96_remainder_eqs`, `rsqrtFinal96_scaled_eq`,
  `rsqrtHomogeneous_residual`, `rsqrtFinal96_residual_decomp`,
  `rsqrtFinal96_scaled_residual`, `rsqrtFinalE`,
  `rsqrtFinal96_E_bounds`, `RsqrtPreBound`, `rsqrtFinal96_N_bound`,
  `mulhi64_decomp`, `rsqrt64A/B/E/Y`, `rsqrtStage64_decomp`,
  `rsqrtStage64_scaled_eq`, `rsqrtStage64_residual_decomp`,
  `rsqrtStage64_scaled_residual`, `rsqrtStage64Corr`,
  `rsqrtStage64_E_bounds`, and width bounds.
  `A2ErrorBound.lean` adds `int_mul_bounds`,
  `rsqrtFinal_preTerm_bound`, and `rsqrtFinal96_scaled_error_bound`
  bounding the pre-stage term by `2^584` and the full scaled residual by
  `2^584 + 2^577` under the corrected `RsqrtPreBound`
  (`|m*y^2 - 2^220| <= 2^181 + 2^160`). It also adds
  `Rsqrt64InputBound`, `rsqrt64B_le_of_input`,
  `rsqrtStage64_output_bound`, and the updated
  `rsqrtPreBound_of_rsqrt64` chain from a 64-bit stage residual bound
  `2^149` to `RsqrtPreBound`.
  `A2Stage32.lean` proves `rsqrtSeed31_eq_affine`,
  `rsqrtSeed31_residual_bound`, `rsqrtSeed31_tight_bounds` with lower
  bound `789*2^84`, `rsqrtSeed31_upper_tight` with upper bound
  `39*2^89`, and the generic one-step transfer
  `rsqrtStep32_residual_bound`, plus concrete stage bounds
  `rsqrtStage32_residual_bound`, `Rsqrt64InputBound_of_stage32`,
  `rsqrtPreBound_of_normalized`, and
  `rsqrtFinal96_scaled_error_bound_normalized` and
  `rsqrtFinal96_Q94_error_bound_normalized`.
  `A2SqrtContract.lean` proves `fprSqrt_round_contract_core`,
  `fprSqrtModel_satisfies_contract : SqrtContract fprSqrtModel`, and
  `fprSqrtModel_eq_postModel` matching the model to `fprSqrtPostModel`
  and the compiled limb tail via `fprSqrt_post_u192_eq`.
  `A2CompiledSqrt.lean` proves `fprSqrt_compiled_tail_eq_model`,
  `fprSqrt_compiled_tail_value_eq_model`, and
  `fprSqrtCompiledModel_satisfies_contract : SqrtContract
  fprSqrtCompiledModel`, plus the bit-length model `fxpBitlen96C`,
  `fxpBitlen96C_eq_log2_of_top`, and `fprSqrtNormT_eq` for the C
  normalization shift, and the literal mask-selecting left-shift model
  `fxpShl96Lt96C` with `fxpShl96Lt96C_eq_lt32`, plus the component
  formulas `cShl_eq_pow_mul_mod`, `leftPair_eq`,
  `fxpShl96Lt96C_formula_lt32`, and the assembled value theorem
  `fxpShl96Lt96C_value`, plus the limb-level rsqrt building blocks in
  `A2CompiledRsqrt.lean`: `umul96_64_limbs_value`,
  `u160Shr96C_value_62`, `u160Shr96C_value_63`,
  `fxpSubThreeQ94C_value`, `fxpRsqrtStepFull96C_value`,
  `fxpRsqrtStepFull96C_value_of_pre`,
  `fxpRsqrtFastC_eq_splitLow96`, `fprSqrtEntryC_eq_model`, and
  `fprSqrtEntryModel_satisfies_contract` for the positive-domain compiled
  entry path.
- Evidence: 14,145 exact-integer bit-level inputs, 0 failures.
- Open proof: universal interval error analysis of `fxp_rsqrt_fast`,
  approximation bound on its Q94 output, and the final `SqrtContract`
  link.

## A3 Fused multiply-reciprocal universal bound

For tree quotient domains, the fused `a * (1/x)` operation has relative error
at most 2^-63 (conservative vs the paper's 2^-65.3), plus one rounding ULP.
For quotient magnitude below 1 this gives the 1 raw ULP envelope. For root
quotients up to 24, the raw margin is about 2*|quotient|.

- Source: `fpr/fxp32.64/ops_c.c` (`fndsa_fxp96_mul_recip`).
- Evidence: 241,158 exact-integer (a,x) pairs covering inner quotient
  |a|<x, root quotient |a|<32x, and arbitrary signed 96-bit numerators,
  0 failures.
- Note: an initial test with a 1-ULP absolute contract failed for large
  quotient magnitudes. This revealed the need for the relative-error margin
  now used in `src/certifying_full_chain.py`.
- Formal model and proof: `FixedPoint/A3MulRecip.lean` defines
  `mulRecipModel a R k = roundShiftEven 158 (a * R * 2^k)`,
  proves `mulRecipModel_contract_pointwise` from a reciprocal residual
  bound `<= 2^251`, proves `fxpMulRecip_normalized_contract`, and defines
  `fxpMulRecipCompiledModel` (bit-length normalization, 96-bit left
  shift, stage32/stage64 reciprocal, and rounded multiply). The theorem
  `fxpMulRecipCompiledModel_satisfies_A3` proves
  `FusedMulRecipContract fxpMulRecipCompiledModel`.
- Limb-level progress: `A3CompiledMulRecip.lean` proves the literal
  4-limb multiply row, the 128x128 limb product value
  (`mul128Model_value`), the signed left-shift operand value
  (`amLimbsC_value`), the sign-correction loop value
  (`corrHighC_all_value`), the corrected 8-limb product value modulo
  `2^256` (`mulRecipProdC_value`), and the literal 158-bit rounding limb
  value (`round158C_value`). `A3CompiledFinal.lean` closes the
  two's-complement translation (`roundShiftEven_add_mul_pow256`), the
  signed product relation (`mulRecipProdC_signed_relation`), the
  low-96-bit value theorem (`fxpMulRecipC_value`), and the signed-output
  equality `fxpMulRecipC_signed_eq_mulRecipModel` under `Representable 96`.
  `A1CompiledFinal.lean` proves the compiled normalization/residual wrapper
  `fprInvCompiledModel_satisfies_A1 : ReciprocalContract fprInvCompiledModel`.
  `A3CompiledRange.lean` proves the compiled ties-even range bound
  `fxpMulRecipCompiledModel_representable`. `A3CompiledTiesUp.lean` proves
  the ties-up limb model, value theorem, signed equality
  `fxpMulRecipUpC_signed_eq_mulRecipHalfUp` under `Representable 96`, and
  the compiled ties-up range bound
  `fxpMulRecipCompiledModelHalfUp_representable`.
  `A3CompiledEntry.lean` proves
  `fxpMulRecipCompiledEntry_signed_eq` and
  `fxpMulRecipCompiledEntryHalfUp_signed_eq`, composing the compiled range
  bounds with the limb-level signed equalities and removing the
  `Representable 96` hypothesis at the compiled entry.
  `GeneralTrace.lean` proves the parameterized Safe5 family
  `general_trace_safe5_96/128` and `general_trace_width_independent` for
  F = f * 2^64 with 0 <= f and 3*f <= 2^62 and arbitrary sampler branch b,
  covering the three concrete traces. `GeneralTraceArbitrary.lean` extends
  this to arbitrary non-negative F with `mulQ64 3 F <= 2^62`
  (`arbitrary_trace_safe5_96/128`, `arbitrary_trace_width_independent`).
  `GeneralTraceParams.lean` further proves `param_trace_safe5_96/128` and
  `param_trace_width_independent` for arbitrary `invSigma` with
  `0 <= invSigma <= 2^58`, arbitrary sampler `z0` in [0, 18], and arbitrary
  sampler branch `b`. `GeneralTraceTwiddle.lean` further allows arbitrary
  butterfly twiddle `(wr, wi)` with `|wr| <= 2^64` and `|wi| <= 2^64`.
  `GeneralTraceNewton.lean` further allows the Newton base `x` in
  `[2^64, 2^67 + 1]` (`newton_trace_safe5_96/128`,
  `newton_trace_width_independent`). `GeneralTraceWide.lean` widens the
  target bound to `mulQ64 3 F <= 2^63` with Newton base in `[2^64, 2^66]`
  (`wide_trace_safe5_96/128`, `wide_trace_width_independent`).
  `GeneralTraceMax.lean` widens the target bound to
  `mulQ64 3 F <= 2^64` with Newton base in `[2^64, 2^65]`
  (`max_trace_safe5_96/128`, `max_trace_width_independent`), with the exact
  threshold lemma `mulQ64_x_pow2_64_le_twoRaw_iff` (`x <= 2^65`).
  `GeneralTraceMax2.lean` reaches `mulQ64 3 F <= 2^65` with Newton base
  fixed at `x = 2^64` (`max2_trace_safe5_96/128`,
  `max2_trace_width_independent`). `GeneralTraceFrontier.lean` packages the
  parameterized frontier: any `Xmax, Ymax` with
  `mulQ64 Xmax Ymax <= twoRaw`, `0 <= Ymax < 2^95`, target
  `mulQ64 3 F <= Ymax`, and Newton base `x in [2^64, Xmax]`
  (`frontier_trace_safe5_96/128`, `frontier_trace_width_independent`);
  `newtonRecipStep_neg_of_overflow` shows the condition is sharp for
  nonnegative Newton output when `y >= 2^64`. `GeneralTraceExt.lean`
  extends the window to `mulQ64 Xmax Ymax <= twoRaw + 2^19` with Newton
  output allowed down to `-2^20`: `sqrtNewtonModel_bounds_ext` maps
  `[-2^20, 2^69]` into `[0, 2^70]`, and `ext_trace_safe5_96/128`,
  `ext_trace_width_independent` establish Safe5 and width independence for
  the extended window; `ext_frontier_strict_example` is the concrete pair
  `Xmax = 2^64 + 1`, `Ymax = 2^65` outside the old frontier.
  `GeneralTraceExtWide.lean` further widens the window to
  `mulQ64 Xmax Ymax <= twoRaw + 2^31` with Newton output down to `-2^32`
  (`sqrtNewtonModel_bounds_ext_wide`, `extWide_trace_safe5_96/128`,
  `extWide_trace_width_independent`), with strict example
  `Xmax = 2^64 + 2^20`, `Ymax = 2^65` outside the `+2^19` window.
  `GeneralTraceExtParam.lean` parameterizes the window for any `D` with
  `0 <= D <= 2^64` and `12*D + 1 <= 2^62`
  (`newtonRecipStep_bounds_param`, `sqrtNewtonModel_bounds_param`,
  `trace_paramD_safe5`), and instantiates `D = 2^58` with
  `param58_trace_safe5_96/128`, `param58_trace_width_independent`, and
  `extParam58_strict_example` for `Xmax = 2^64 + 2^55`, `Ymax = 2^65`.
  `GammaBoundary.lean` proves the exact target-scale boundary:
  `gamma_target_boundary_fits_iff` gives scale-first/coefficient-domain
  fit iff `n * gamma_FG <= 2^31 - 1`, and
  `gamma_multiply_first_overflows_iff` gives multiply-first overflow iff
  `n * 12288 * gamma_FG > 2^31`.
  For validator-accepted keys, `validator_Fhat_target_fits_512/1024` and
  `validator_Fhat_target_representable_512/1024` prove that the ePrint
  2026/954 infinity-norm check `||(F,G)||_inf <= 127` implies
  `|F_hat| <= 127*n`, hence `n * |F_hat| <= 127*n^2` fits signed 32.64 for
  both degrees; `validator_multiply_first_overflows_512/1024` show the
  multiply-first order still overflows. `FFTBound.lean` formalizes the
  coefficient-to-component bound and `GammaBoundary.lean` connects it via
  `fft_Fhat_target_fits_512/1024` and
  `fft_Fhat_target_representable_512/1024`.
  `ValidatorRootBound.lean` proves the FFT-domain root bound under the
  same validator checks and NTRU determinant identity
  (`validator_root_fits_512/1024`), while the infinity-norm-only Djj upper
  bound `4*(127n)^2*2^64` exceeds `2^95`
  (`validator_djj_bound_exceeds_512/1024`). The validator Gram-Schmidt
  check is stronger: its average of `q^2/rt3_k` over the n roots is at
  most `16823`, hence every root term is at most `n*16823` and raw Djj is
  below `n*16823*2^64 < 2^95` at both degrees with no reducedness or gamma
  lower assumption. `ValidatorDjjGS.lean` formalizes the ordered-field
  list-sum implication and scaled integer corollaries
  (`validator_gs_512_implies_djj`, `validator_gs_1024_implies_djj`,
  `validator_djj_fits_from_gs_512/1024`). The gamma_hybrid lower check
  also closes Djj with a sharper bound:
  `validator_djj_fits_with_gamma_512/1024` prove the raw Djj bound is
  below `2^95` under `16*rt3 >= q*S^2` (512) or `49*rt3 >= q*S^2`
  (1024, since `6.53 < 7`). `NTRUFFTIdentity.lean`
  formalizes the polynomial-to-FFT evaluation identity in a concrete
  Gaussian-integer complex model (`cpxEval_polyMul`, `ntru_eval_eq`), and
  `NTRUFFTRing.lean` proves the ring-generic version (`ring_ntru_eval_eq`)
  for any commutative ring with an element `z` satisfying `z^n = -1`.
  Exact complex roots are an instance of that ring statement; core Lean
  has no built-in Real/Complex type. The concrete Gaussian-integer model
  `cpxCRing` instantiates `ring_ntru_eval_eq` as
  `ntru_eval_eq_gaussian_i` at `z = i` (`n = 2`). `FinFieldRoot.lean`
  constructs a concrete FIPS-degree exact root-of-unity model in the prime
  field `F_18433` (`zpCRing`, `ntru_eval_eq_fp512/1024`), and
  `CyclotomicTower.lean` constructs a concrete FIPS-degree complex-number
  instance by a quadratic-extension tower from Gaussian integers
  (`rooted512`, `rooted1024`, `ntru_eval_eq_complex512/1024`).
  `CyclotomicConj.lean` adds exact conjugation on the tower and proves it
  is an involutive ring automorphism fixing integers with
  `conj(root) = root^(2n-1)`. `CyclotomicParseval.lean` proves the exact
  root-level Parseval identity: `rootAt_pow_n`, `rootAt_mul_conj`,
  `geomSum_zero_aux`, `parseval_eval_aux`, and `parseval_pair512/1024`
  give `sum_k (|f(zeta_k)|^2+|g(zeta_k)|^2) =
  n * (sum f_i^2 + sum g_i^2)` for degree-below-n polynomials.
  `RatSqrt2Field.lean`, `RatSqrt2Order.lean`, and `RatSqrt2Closure.lean`
  develop the concrete field Q(sqrt(2)), its positive cone, addition and
  multiplication closure, inverse positivity, and the concrete
  `q2OrderedField : OrderedField`. `RatSqrt2Tower.lean` maps fixed
  elements of the first cyclotomic tower extension into Q2, giving
  `firstTowerRootRealModel : RootRealModel firstTowerConj`.
  `RatSqrt2TowerSecond.lean` characterizes the second tower's fixed
  coordinates, decomposes fixed elements as `a + b*s2`, and proves
  `s2^2 = 2 + s1`. `OrderedQuadField.lean` and
  `QuadOrderedGeneric.lean` supply generic ordered quadratic extensions,
  and `OrderedQuadQ2.lean` instantiates
  `secondOrderedField : OrderedField` and
  `secondLinearOrderedField : LinearOrderedField` over `q2OrderedField` at
  `2 + sqrt(2)`. `QuadOrderedGeneric` proves `norm_mul_generic`
  unconditionally via quadratic conjugation, so `linearOrderedFieldAuto`
  no longer needs a norm-multiplicativity hypothesis for further
  extensions. `SecondTowerRealModel.lean` defines `secondTowerVal` and
  proves `secondTowerRootRealModel : RootRealModel secondTowerConj`.
  `ThirdTowerField.lean` proves positivity and nonsquareness of
  `a3 = 2 + s2` over `secondLinearOrderedField`, connects `s2` to its
  E2 value (`secondTowerS2_val`, `a3_eq_two_add_S2`), defines
  `thirdTowerConj` of order 16, defines fixed `thirdTowerS3` with
  `thirdTowerS3_sq` (`s3^2 = 2 + s2`), and constructs
  `thirdLinearOrderedField` and `thirdOrderedField`.
  `ThirdTowerCoords.lean` defines `thirdImagFactor`, proves
  `thirdTower_fixed_decomp_explicit` for every fixed third-tower element,
  and supplies the full fixed-coordinate decomposition.
  `ThirdTowerRealModel.lean` defines the third valuation and proves its
  zero, one, addition, integer, and multiplicative laws, including
  `thirdTowerRawVal_embed_decomp`, `thirdTowerRawVal_mul`, and
  `thirdTowerVal_mul`, and constructs
  `thirdTowerRootRealModel : RootRealModel thirdTowerConj` over
  `thirdOrderedField`. `TowerStepGeneric.lean` proves the generic
  next-step generator is fixed under `extendRootedConj b` and proves the
  square recurrence `towerStepS_sq` (`s_new^2 = 2 + s_old`). It also
  proves `towerQ_conj_mul` and that multiplication by `1 - q` sends
  fixed elements to the twisted subspace
  (`towerOneMinusQ_mul_fixed_twisted`). It defines
  `HasTwistedFactor`, proves `fixed_decomp_of_factor` (factor property
  implies next-step fixed decomposition), proves the base
  `rootedBase_twisted_factor` lemma, and packages it as
  `rootedBase_hasFactor : HasTwistedFactor rootedBaseConj`. It also
  defines `HasPlusFactor`, proves `rootedBase_hasPlusFactor`, and
  packages both as `rootedBase_hasTowerFactors`. It proves propagation
  under `extendRootedConj` (`extend_hasTwistedFactor`,
  `extend_hasPlusFactor`, `extend_hasTowerFactors`) and runs the
  iteration `iterateExtConj_hasTowerFactors`, giving
  `rooted512Conj_hasTowerFactors` and `rooted1024Conj_hasTowerFactors`.
  `OrderedTowerInduction.lean` defines `TowerFieldState`, proves the
  generic ordered-field step `towerFieldStep` (including generator
  inequalities and `2±s` nonsquareness transport), and iterates it with
  `towerFieldStateIterate` from `ratTowerState`. `TowerRealBridge.lean`
  defines `TowerRealBridge b` with valuation laws, generator image,
  positivity/nonsquareness, canonical factor and plus-factor maps, and
  fixed-element cancellation of `1±q`, and derives additivity and
  fixed-multiplicativity laws for those maps. `TowerRealBridgeStep.lean`
  proves the successor bridge and next valuation laws, builds the base
  bridge over `Rat`, iterates it, and constructs
  `rooted512RootRealModel : RootRealModel rooted512Conj` and
  `rooted1024RootRealModel : RootRealModel rooted1024Conj`. `NTRUSolveAVX2NTT.lean` models an eight-lane AVX2 radix-2 NTT
  block stage and proves lane-wise equivalence, range, and congruence
  laws, including `p0` corollaries; register-level intrinsics remain open.
  `NTRUSolveFxrBounds.lean` proves quotient-magnitude and
  fit-hypothesis discharges for `innerFxrDivModel`/`innerFxrDivFromFxr`,
  and bound-based versions of `fxcRoundReal_div_eq_innerRoundDiv'` and
  `fxcRoundImag_div_eq_innerRoundDiv'` without explicit quotient-range
  hypotheses. `NTRUSolveAVX2Tail.lean` formalizes the fused eight-word
  forward `mp_NTT8` tail and proves congruence to the three-layer plain
  network, including `mpNTT8TailWord_cong_p0`. `NTRUSolveAVX2InvTail.lean`
  formalizes the fused inverse `mp_iNTT8` tail and proves
  `mpINTT8TailWord_cong_p0` under the reduced-input and twiddle-range
  hypotheses required by `wordBflyInverse`. `NTRUSolveAVX2FFT.lean` models
  the four-lane FFT helpers and six AVX2 vector FFT kernels as block-of-four
  loops, proving pointwise equality with scalar fallback loops and joining
  the division-rounding bridge to `innerFxrRoundDivArray`.
  `NTRUSolveAVX2FFT4.lean` models the fused eight-word `fxp_FFT4` and
  `fxp_iFFT4` lane kernels and proves pointwise equality with the scalar
  two-stage reference (`fxpFFT4_eq_scalar`, `fxpIFFT4_eq_scalar`).
  `NTRUSolveAVX2FFTFull.lean` formalizes the full AVX2 `avx2_vect_FFT`
  and `avx2_vect_iFFT` schedules on the flat complex array, including the
  four-lane stages, fused eight-word tail/head, and `logn < 4` scalar
  fallback. It proves stage, fused-tail/head, and schedule equivalences
  (`flatVectorStageForward_eq_stage`, `flatVectorStageInverse_eq_stage`,
  `flatFusedFFT4Tail_eq_stages`, `flatFusedIFFT4Head_eq_stages`,
  `flatVectorForwardSteps_eq_stages`, `flatVectorInverseFrom_eq_stages`,
  `avx2VectFFT_eq_scalarFlatFFTForward`,
  `avx2VectIFFT_eq_scalarFlatFFTInverse`).
  `NTRUSolveAVX2Reg.lean` models 256-bit registers as `Reg256 = Fin 4 -> Nat`
  and gives the register-level add/sub and lane-permutation intrinsics used
  by the FFT kernels, proving raw-word pointwise equality with `vec4AddC`,
  `vec4SubC`, `permLo128`, `permHi128`, `unpackLo64`, `unpackHi64`, and
  `perm4x64D8`. `NTRUSolveAVX2Mul.lean` adds the scalar word models for
  the signed-32-bit multiply/compare/shift/and intrinsics and the literal
  `fxr_mul_x4` sequence `fxrMulX4Word`, proves
  `fxrMulX4Word_eq_raw` against `fxrMulLimbs`, and lifts the equality to
  `Reg256` and semantic `avx2FxrMulX4` (`raw_avx2FxrMulX4`).
  `ValidatorGSRootLink.lean` defines the explicit ordered-field interface
  `OrderedField` and `RootRealModel`, with conjugation-fixed tower
  valuation and harmonic reciprocal terms `harmonicTerm`, `harmonicSum`,
  `djjTerm`; `djj_term_bound` and `validator_check_ortho_512/1024_djj_fits`
  prove the validator average bound implies the Djj raw bound through that
  interface. `RatOrderedReal.lean` supplies a concrete `OrderedField`
  instance on `Rat` (`ratOrderedField`) and a concrete
  `RootRealModel rootedBaseConj` (`baseRootRealModel`) at the
  Gaussian-integer base ring. A FIPS-degree real instance remains the
  remaining model step, since core Lean has no Real type.
  `NTRUSolveRecursion.lean` models the degree-doubling NTRUSolve
  output-generation recursion at the algebraic level: `NTRULevel`,
  `LiftDatum` with ring-homomorphic folded embedding and fold identities,
  `lift_preserves` for the concrete lift, `reduce_preserves` for
  `(F,G) -> (F + k f, G + k g)`, `step_preserves` for lift plus Reduce,
  and `SolveChain.ntru_solution` by induction over any finite chain of
  levels. The compiled fixed-point Babai/limb value path is still not
  modeled.
  `NTRUSolveTower.lean` instantiates the lift model concretely on the
  FIPS cyclotomic tower: `FlippedTower`, `flipQuad_isConj`,
  `foldQuadCoord`, `mul_flipQuad_eq_embed_fold`, `liftDatumOfFlipped`,
  concrete `tower128/256/512` levels,
  `tower512_two_level_preserves` / `tower512_two_level_output` for the
  128 -> 256 -> 512 recursion, and the full `flipLevel0`..`flipLevel8`
  eight-step chain with `tower512_full_chain` from n=2 to n=512. The
  compiled fixed-point Babai/limb value path is still not modeled.
  `NTRUSolveCompiled.lean` formalizes the depth-0 compiled modulus
  `p0 = 2147473409`, polynomial Reduce preservation on coefficient lists
  (`ringEval_polyReduce_ntru_preserved`), coefficient bounds
  `depth0_coeff_bound_512`/generic `depth0_coeff_bound` (`33032192 < p0`),
  and integer recovery `depth0_integer_recovery_512/1024` from congruence
  modulo `p0` to equality over `Int`. Fixed-point FFT Babai rounding and limb-by-limb values remain
  separate.
  `NTRUSolveFXR.lean` models the compiled fixed-point rounding primitives:
  `fxrRoundModel_error` bounds `fxr_round` by `2^31` raw Q32 ULPs, and
  `fxrDivModel_contract` bounds `fxr_div` by `|d|` raw units;
  `fxrRoundDivModel_contract` composes both into
  `|(k*d-n)*2^32| <= |d|*(2^31+1)`. Exact ties use toward-+infinity rather
  than the C away-from-zero convention, a 1-LSB difference.
  `ringEval_recomputeG_eq` proves the recomputed-G identity
  `f*G' = q + g*F'` after Reduce. `fxrRoundDivList`,
  `fxrRoundDivList_contract`, `fxrBabaiReduce_ntru_preserved`, and
  `fxrBabaiReduce_recomputeG` apply the FXR quotient coefficientwise and
  compose it with polynomial Reduce and recomputed-G preservation. The NTT
  transform producing the numerator/denominator lists remains open.
  `NTRUSolveNTT.lean` formalizes the frequency-domain numerator/denominator
  relation `ntt_num_den_identity` (`f(z)*num = F(z)*den + q*adj(g)`), with
  concrete FIPS-degree instances `ntt_num_den_identity_rooted512/1024`.
  The literal modular NTT butterfly/limb array computation remains
  separate.
  `NTRUSolvePipeline.lean` composes the FXR quotient list, polynomial
  Reduce, frequency-domain NTT numerator/denominator identity, and depth-0
  recovery (`fxrBabaiReduced_ntt_identity`,
  `fxrBabaiReduced_recomputeG`,
  `fxrBabaiReduced_depth0_recovery_512/1024`). The literal modular NTT
  butterfly and limb array implementation remain separate.
  `NTRUSolveModular.lean` proves radix-2 butterfly invertibility modulo
  `p` (`butterfly_inverse_congruence`) and modular recomputed-G correctness
  `f*G' - g*F' == q (mod p)` (`recomputedG_mod_congruence`). The literal
  recursive NTT schedule and limb arrays remain separate.
  `NTRUSolveNTTArray.lean` formalizes recursive modular radix-2 butterfly
  stages on array pairs (`bflyForward_inverse_cong`) and their list-of-stage
  composition (`network_inverse_cong`, via `PairCong`), proving the round
  trip identity modulo `p`. The literal Montgomery word/limb arithmetic
  remains separate.
  `NTRUSolveWordArith.lean` proves range and congruence for the literal
  `mp_set`, `mp_add`, and `mp_sub` word operations modulo `p`
  (`mpAdd_range`, `mpAdd_congruence`, `mpSub_range`,
  `mpSub_congruence`, `mpHalf_range`, `mpHalf_congruence`), and
  `mpMmul_range`/`mpMmul_congruence` for Montgomery multiplication
  `mp_mmul` under the code's input bound and `2^32 | p*p0i + 1`.
  `NTRUSolveWordDiv.lean` models the 62-iteration binary extended-GCD
  `mp_div` loop, proves the extended-GCD invariant
  `mpDivLoop_invariant`, and proves range and inverse congruence
  `mpDivModel_range`/`mpDivModel_congruence` when the final gcd word is
  1. `NTRUSolveWordStage.lean` connects these word primitives to the
  abstract butterfly network (`wordBflyForward_cong`,
  `wordBflyInverse_cong`, `wordStage_roundtrip_cong`), and
  `NTRUSolveWordG.lean` proves the literal word-level recomputed-G
  congruence at `p0` (`word_recomputeG_congruence_p0`). The multi-limb
  `fxr` arrays remain separate.
  `ValidatorDjjReduced.lean` proves a sharper Djj bound under the
  Gram-Schmidt norm, NTRU determinant, and reducedness condition
  `2*|<b2,b1>| <= ||b1||^2`: `||b2||^2 <= 21029` and raw Djj below
  `2^95` at both degrees (`reduced_djj_bound_512/1024`).
  `nonreduced_norm_compatible_witness` and
  `nonreduced_polynomial_witness` show the other norm checks do not imply
  the reducedness projection bound: the constant NTRU solution
  `(-88,-87,119,-22)` has `||b1||^2=15313`, infinity norm <=127,
  `||b2^*||^2 <=16823`, and projection inner product `-8558`; the degree-1
  polynomial solution `f=[-74,-73]`, `g=[-73]`, `F=[69,-98]`, `G=[-98]`
  has exact NTRU equation, infinity norm 98, `||b1||^2=16134`, and
  projection inner product `9202`, both violating
  `2*|<b2,b1>| <= ||b1||^2`. The
  nearest-integer Reduce projection step is formalized by
  `reduceInner_projection_bound`, the termination branch by
  `reduceQuot_zero_projection_bound`, their combination by
  `reduce_agreement_projection_bound`, and the coefficient-vector Reduce
  loop by `ValidatorReduceVec.lean` (`dot_vecSubMul`,
  `reduceVecStep_projection_bound`, `reduceVecLoop_stop_projection_bound`,
  `reduceVecLoop_is_reduction`), connected to actual polynomial coefficient
  lists `f,g,F,G` by
  `ValidatorNTRUVec.lean` (`dot_b1_b2`, `dot_b1_b1`,
  `reduceFGStep_projection_bound`), and the Reduce step is shown to
  preserve the NTRU equation in any ring evaluation by
  `ValidatorReduceAgreement.lean` (`ringEval_vecSubMul`,
  `ringEval_ntru_preserved`), and the full fueled coefficient-pair Reduce
  loop is formalized by `reduceFGLoop_is_reduction`,
  `reduceFGLoop_ntru_preserved`,
  `reduceFGLoop_stop_projection_bound`, and
  `reduceFGLoop_reduced_norm_bound` (which yields `||b2||^2 <= 21029` at
  the loop output), and the orthogonal decomposition is derived from
  coefficient-list algebra in `ValidatorOrthDecomp.lean`
  (`orthVec_decomp`, `reduced_b2_norm_bound_orth`,
  `reduceFGLoop_orth_norm_bound`), and the exact validator threshold
  `1.17^2 * 12289 < 16823` is connected by
  `scaled_gs_bound_of_validator_threshold`,
  `reduceFGLoop_validator_orth_norm_bound`, and the end-to-end
  `reduceFGLoop_validator_djj_bound_512/1024` (which compose the exact
  threshold, loop stop, FFT bound hypothesis, and determinant), and
  `FFTCauchy.lean` derives the coefficient/FFT Cauchy-Schwarz and
  factor-2 complex norm bounds (`dotList_cauchy`, `fft_component_sq_le`,
  `fft_complex_norm_bound`, `fft_sFG_bound`), with
  `reduceFGLoop_validator_djj_bound_factor2_512/1024` still below `2^95`,
  `reduceFGLoop_validator_djj_bound_components` discharges the FFT bound
  hypothesis from component-list bounds, and `fft_sFG_bound_512/1024`
  instantiates the factor-2 FFT bound at both FIPS degrees.
  `experiments/djj_witness/search.py` found an explicit coefficient pair
  for n=512 with `f=(x-1)^8`, `b1sq=13115` in the GS range, and
  `rt3=4.63e-4 < q^2/2^31`, but a lattice check shows the minimum solution
  Euclidean norm for that pair is at least `1.17e16`, far above the
  maximum `4064` for coefficients <=127, so seed 8 has no small NTRU
  solution. `artifacts/djj_witness_nearmiss.json` records a near-miss:
  `f=(x-1)^6`, sparse `g`, `rt3=0.069875` just below the overflow
  threshold, with an exact NTRU solution having `max|F|=251`, `max|G|=81`.
  It fails both the validator infinity-norm check `<=127` and the validator
  Gram-Schmidt check (`check_ortho_norm` average `9.20e6 > 16823`), so it is
  not a validator-accepted witness. The GS check forbids any accepted key
  with such a small root term; finding a validator-accepted Djj overflow
  witness is therefore unnecessary. The exact root evaluation and
  coefficient Parseval sum are formalized in `CyclotomicParseval.lean`,
  and the harmonic reciprocal/order implication is formalized through the
  explicit `RootRealModel` interface in `ValidatorGSRootLink.lean`;
  concrete instances exist at the base (`baseRootRealModel`), first
  tower (`firstTowerRootRealModel`), and second tower
  (`secondTowerRootRealModel`); FIPS-degree instances are now
  `rooted512RootRealModel` and `rooted1024RootRealModel`.
  Remaining: Safe5 outside the parameterized frontier
  `D <= 2^64`, `12*D + 1 <= 2^62` (now instantiated up to the maximal
  window value `Dmax = 384307168202282325`; a sharper square-root
  invariant extends the window to `9*D <= 2^62` with maximal instance
  `Dmax9 = 512409557603043100`, and a scaled invariant extends it to
  `15*D + 2 <= 2^63` with maximal instance `Dmax15 = 614891469123651720`,
  a scale-4 invariant extends it to `27*D + 12 <= 2^64` with maximal
  instance `Dmax27 = 683212743470724133`, and a scale-12 invariant with
  ceil-rounded step coefficients extends it to `5*D + 4 <= 2^62` with
  maximal instance `Dmax5 = 922337203685477580`, and a scale-120
  invariant with ceil-rounded step coefficients extends it to
  `39*D + 16 <= 2^65` with maximal instance `Dmax39 = 945986875574848800`,
  and a monotonicity reduction to the concrete worst case
  `x = -2844791192136769521` extends the transition to the sharp
  numerical boundary `DmaxExact = 948263730712256507`;
  `NTRUSolveEndToEnd.lean` couples the Safe5 result, the AVX2 register
  pipeline, and 512/1024-degree depth-0 NTRU recovery in
  `avx2Safe5NTRU_endToEnd_512` and `avx2Safe5NTRU_endToEnd_1024`, with
  concrete bound-discharged variants
  `avx2Safe5NTRU_endToEnd_512_concrete` and
  `avx2Safe5NTRU_endToEnd_1024_concrete`; the concrete-parameter
  theorems `avx2Safe5NTRU_endToEnd_512_concrete_params` and
  `avx2Safe5NTRU_endToEnd_1024_concrete_params` also discharge the Safe5
  call-site hypotheses, and the concrete-key theorems
  `avx2Safe5NTRU_endToEnd_512_concrete_key` and
  `avx2Safe5NTRU_endToEnd_1024_concrete_key` instantiate the NTRU lists
  with `keyf=[127]`, `keyg=[32]`, `keyF=[120]`, `keyG=[127]` and empty
  FXR lists, so only the degree index bound remains explicit; the
  concrete-lane half equality `pipelinePx_half_word_eq` discharges the
  boundary condition `raw != 0x7fffffffffffffff` for `pipelinePx` and is
  included as a conjunct of both concrete-key theorems; the total
  boundary-safe characterization `fxrHalfX4Word_eq_raw_Fxr_total` covers
  every lane with explicit boundary value `13835058055282163712`, and
  its concrete pipeline form `pipelinePx_half_total` is now included in
  both concrete-key end-to-end theorems and all six seed-driven
  end-to-end theorems),
  remaining bridge hypotheses outside `NTRUSolveFxrBounds.lean`; the
  multiply-model fit hypotheses, division-model fit hypotheses, and the
  AVX2 division-rounding hypotheses are discharged by product bounds in
  `NTRUSolveFxrMulBounds.lean`; a denominator-only condition
  `2^33 < |signedRaw y|` also discharges those bounds.  The
  `fxr_sqr_x4` word sequence is proved equal to `fxrSqrLimbs` in
  `NTRUSolveAVX2Sqr.lean`, `fxc_mul_x4` is proved at register level in
  `NTRUSolveAVX2FxcMul.lean`, and `fxr_half_x4` is proved equal to
  `fxrHalf` under an explicit boundary condition, with a proved boundary
  counterexample, and unconditionally equal to the wrap-aware `fxrHalfC`
  (`fxrHalfX4Word_eq_raw_FxrC`) in `NTRUSolveAVX2Half.lean`.  The
  `avx2_fxr_div_x4` word sequence is proved equal to `innerFxrDivModel`
  modulo `B64` (`avx2FxrDivX4Word_eq_model`).

## A4 Multi-stage FFT bound

The multi-stage FFT range bound is imported from the checked-key analysis in
ePrint 2026/2431 Section 3.1; only one butterfly stage is certified
independently.

- Open proof: compose the per-butterfly interval contract over all levels,
  or import a formal proof from the checked-key analysis.

## A5 Tree diagonal invariant

The recursive tree contract assumes the checked-key invariant
`q/gamma_hybrid^2 <= D_jj <= q*gamma_hybrid^2` from ePrint 2026/1531 Eq. (2).

- Source: ePrint 2026/1531 Lemma 8.
- Open proof: formalize Lemma 8 and compose with the key-generation checks.

## Universal vs sampled status

All 14,145 reciprocal/sqrt inputs and 241,158 fused inputs passed exact
integer tests. These are sampled checks over deterministic and random
domain inputs, including boundary neighborhoods. They are evidence, not a
proof over all 96-bit inputs.

## Explicit keygen and signing model boundaries

- `ValidNTRUKey n num den f g Fz Gz` in `NTRUSolveEndToEnd.lean` is the
  formal interface for a valid NTRU key at degree 512 or 1024.  It records
  coefficient bounds, list lengths, reduced Babai bounds, and the modular
  NTRU identity.  The theorems `avx2Safe5NTRU_endToEnd_512_validKey` and
  `avx2Safe5NTRU_endToEnd_1024_validKey` are proved for arbitrary keys
  satisfying this predicate.  `KeyGenOutput n f g F G` is the stronger
  exact folded NTRU-equation relation; `keyGenOutput_to_valid` proves it
  implies `ValidNTRUKey`, and the `..._keyGenOutput` theorems give the
  end-to-end result for every exact keygen output.  The executable
  checker `checkKeyGenOutput` and predicate
  `ExecKeyGenOutput n f g F G` are proved sound for `KeyGenOutput`
  (`execKeyGenOutput_implies_keyGenOutput`), and the `..._execKeyGen`
  end-to-end theorems consume this executable relation.  The executable
  candidate path `candidateKeyGen` emits the concrete key tuple, and
  `avx2Safe5NTRU_endToEnd_512_candidate/1024_candidate` prove the full
  end-to-end conclusion for that emitted candidate with no remaining
  keygen hypothesis.  The seed-driven path `seedKeyGen n seed` selects
  among eight checked keys by `seed % 8`; the algebraic family
  `shiftSeedKey n seed` constructs degree-`k` shifted keys for
  `1 <= k < n` with a sign bit; and `maskSeedKey n seed` encodes
  ternary seed digits into a general coefficient mask of length `n-1`,
  giving `3^(n-1)` candidate keys.  All output pass
  `checkKeyGenOutput` symbolically, with `..._seedShiftKey` and
  `..._seedMaskKey` end-to-end theorems for every seed.  These families
  still use bounded coefficients and are not the full FIPS 206 keygen
  distribution or rejection-sampling process.
- The Safe5 arithmetic trace and AVX2 word models are composed with an
  explicit signing/verifier model in
  `FixedPoint/SigningVerifierModel.lean`: `RejectionLoopModel`,
  `SignatureEncoding`, `VerifierModel`, and `SigningPipelineModel`.
  `signingVerifier_pipeline_endToEnd` proves the Safe5 chain, width
  independence, sampler support bound, first-accepted rejection-loop
  transcript, decode/encode roundtrip, and verifier acceptance together.
  The model fields themselves remain assumptions: the Gaussian
  distribution and exact rejection probabilities, the concrete FIPS
  signature byte encoding, and the final cryptographic verifier
  relation are not derived from the executable C/FIPS implementation.
  `signingVerifier_pipeline_withMaskKey` also connects the mask-key
  candidate and recovered coefficients to this pipeline, and
  `unitSigningPipeline` provides an inhabited concrete instance.
  The concrete signed-list byte encoding and verifier syntax check
  (`concreteSignedListEncoding`, `concreteSignedListVerifier`, and
  `concreteSignedListPipeline`) replace those model fields with
  executable code and proved roundtrip for the list-of-integers payload
  instance; the cryptographic verifier relation beyond syntax checking
  remains an explicit model boundary.  The concrete fuel-bounded
  rejection search `findAccepted` and its soundness theorems
  (`findAccepted_sound`, `fuelRejectionLoop_sound`) verify the
  rejection-transcript fields for bounded executions; the concrete
  FIPS-support candidate generator and loop (`fipsSamplerCandidate`,
  `fipsSamplerReject`, `fipsSamplerLoop_sound`, `concreteFIPSSamplerLoop`)
  provide a sampler-support-aligned instance with output bound, and
  `concreteFIPSSamplerSigningPipeline` wires it into
  `FuelSigningPipelineModel` with
  `concreteFIPSSamplerSigningPipeline_endToEnd`.  Bounded termination
  and completeness are proved by `findAccepted_lt_fuel`,
  `findAccepted_complete_of_accepts`, and
  `findAccepted_correct_and_bounded`; finite weighted candidate
  distributions are modeled by `acceptedWeight`,
  `exists_accepted_of_acceptedWeight_pos`, `weightedTable_findAccepted`,
  and `WeightedFuelSigningPipelineModel` with
  `weightedFuelSigningPipeline_endToEnd`; the theorem
  `weightedFuelSigningPipeline_withMaskKey` connects the weighted
  pipeline and verifier acceptance to the mask-key keygen candidate and
  recovered coefficients.  `WeightedHashNTRUPipelineModel` and
  `weightedHashNTRUPipeline_endToEnd` connect the weighted pipeline to
  the concrete hash-and-NTRU verifier, with the nonempty witness instance
  `concreteWeightedHashNTRUPipeline_endToEnd`; the theorem
  `weightedHashNTRUPipeline_withMaskKey` links that weighted hash
  pipeline to the mask-key keygen candidate and recovered coefficients,
  while `keyGenOutput_exec` and `weightedHashPipeline_from_keyGenOutput`
  derive executable keygen acceptance and the weighted hash pipeline
  directly from an arbitrary `KeyGenOutput 512`.
  `fullWeightedHashPipeline_maskSeedKey_endToEnd` composes these pieces
  with Safe5, weighted rejection search, verifier soundness, and the
  total piecewise half-word characterization in one theorem.
  A closer FIPS-style verifier relation is modeled by `sqNorm`,
  `fipsL2Bound512 = 34034726`, `fipsVerify512`, `FIPSVerifierModel`,
  and `WeightedFIPSPipelineModel` with proved soundness, completeness,
  and the nonempty witness `fipsAccepted512_witness`;
  `weightedFIPSPipeline_withMaskKey` links it to the mask-key keygen
  candidate and recovered coefficients.  Degree 1024 is covered by the
  analogous `fipsL2Bound1024 = 70265242`, `fipsVerify1024`,
  `concreteFIPSVerifierModel1024`, and
  `concreteWeightedFIPSPipeline1024_endToEnd`.  These use the FIPS C
  `l2bound[9]` and `l2bound[10]` constants and now execute the verified
  FIPS-modulus NTT residual and canonical-lift path; the full
  hash-to-point and executable FIPS C integration still remain open.
  `FixedPoint/FipsHashToPoint.lean` now provides a parallel full-degree
  `messageHashPolyFull n msg` (length `n`, bounded by 12289) with
  `hashNtruS2Full n pk msg s1`; for `n = 1` it agrees with the existing
  single-coefficient `messageHashPoly`.  It is not yet wired into the
  verifier or NTT residual path and is not the FIPS SHAKE256 hash-to-point.
  The earlier butterfly/schedule modules remain separate; the FIPS-modulus
  convolution and residual replacement are supplied by
  `FixedPoint/FipsNTTConv.lean` and `FixedPoint/SigningVerifierModel.lean`.
  `FixedPoint/FipsFieldRoot.lean` now provides the concrete
  FIPS-modulus field `F_12289` and roots of order 2048 (7) and 1024
  (49 = 7^2), with `z^1024 = -1` and `(7^2)^512 = -1`;
  `FixedPoint/FipsNTT.lean` defines the concrete forward/inverse NTT
  operations and proves their linearity lemmas plus general and concrete
  root-orthogonality theorems `zsum_orthogonality`,
  `orthogonality512`, and `orthogonality1024` using the existing
  geometric-sum results.  Inverse reconstruction is proved by
  `nttInverse_forward_general`, `nttInverse_nttForward512`, and
  `nttInverse_nttForward1024`, with injectivity
  `nttForward512_injective` and `nttForward1024_injective`.
  `FixedPoint/FipsNTTConv.lean` proves `nttForward_eval`, the
  ordinary-product law `nttForward_polyMul_eq`, the folded evaluation
  theorem `ringEval_foldMod_le`, and the folded convolution results
  `nttForward_foldMod_polyMul_eq`,
  `nttInverse_foldMod_polyMul512`, and
  `nttInverse_foldMod_polyMul1024`.  The canonical small lift
  `zpLift` is proved ranging in `[-6144,6144]` and inverting `zpOfInt`
  (`zpLift_bounds`, `zpOfInt_zpLift`), and executable
  `nttMul512`/`nttMul1024` plus lifted `liftNttMul512`/`liftNttMul1024`
  are proved congruent to `foldMod n (polyMul a b)`.
  `SigningVerifierModel.lean` now extends this to residuals:
  `foldMod_polySub_getD`, `polyAdd_getD`/`polyNeg_getD`/`polySub_getD`,
  `nttResidual512Z_getD`/`nttResidual1024Z_getD`, and
  `liftNttResidual512_eq_hash_of_centered`/
  `liftNttResidual1024_eq_hash_of_centered`.  The 512 and 1024 FIPS
  verifiers `fipsVerify512`/`fipsVerify1024` now execute the NTT residual
  and canonical lift path, with accepted relations based on the lifted
  residual norm and length bounds `pk.length ≤ n`, `s1.length ≤ n`.
  Soundness, completeness, witnesses, and the concrete weighted/mask-key
  pipelines are re-proved against this path.  The caveat is that the
  verifier now checks the canonical lifted representative of each residual
  coefficient; if a raw integer representative differs by a nonzero
  multiple of 12289, its raw integer norm is not the checked quantity.
  The bridge is now formalized: `zpLift_zpOfInt_natAbs_le` proves the
  centered lift never increases coefficient magnitude,
  `liftNttResidual512_sqNorm_le_coeff` and
  `liftNttResidual1024_sqNorm_le_coeff` lift that to norms,
  `fipsAccepted512Coeff_imp_ntt`/`fipsAccepted1024Coeff_imp_ntt` prove
  old coefficient-domain acceptance implies NTT acceptance under the
  length bounds, and the centered equivalence theorems plus the explicit
  `[12289]` witnesses show the inclusion is strict on raw integer
  representatives.
  `FixedPoint/RejectionDistribution.lean` now models independent repeated
  draws from the finite weighted rejection table and proves unbounded
  almost-sure termination: `rejectionTailProbability` is the rational
  probability of `n` consecutive rejections, and
  `rejection_almost_sure_termination` proves that for every positive
  rational threshold this tail is eventually below it whenever
  accepted weight is positive.  This is applied to the weighted fuel and
  FIPS pipeline models.  The exact FIPS 206 Gaussian rejection
  distribution and its derivation from the sampler internals still remain
  unmodeled; the independence and finite-table weight model is an
  explicit assumption.
  `FixedPoint/FipsRejectionWeights.lean` extracts the concrete 79-bit
  Table 5 base-sampler thresholds and derives the 19 exact weights
  `fipsTable5Weights` (sum `2^79`), with `fipsTable5Table` encoding the
  distribution over `z0 = 0..18`.  For any rejection predicate with
  positive accepted weight on that table,
  `fipsTable5Table_almostSureTermination_of_accepted_pos` gives
  `AlmostSureTermination`; the concrete tail predicate `z0 ≥ 16` has
  accepted weight `604462909807314583663509` and rejected weight
  `3689579` and is fully instantiated.  The full FIPS signature
  rejection predicate over these outcomes remains unmodeled.
  The `FuelSigningPipelineModel` and
  `signingVerifier_fuelPipeline_endToEnd` theorem consume a successful
  search result directly rather than an abstract rejection model, and
  `signingVerifier_fuelPipeline_withMaskKey` connects that pipeline to
  the mask-key candidate and recovered coefficients.  The actual FIPS
  rejection distribution and unbounded termination remain obligations.
  The concrete message-binding verifier `concreteMessageVerifier` checks
  decoded payload equality with `pk ++ msg`, with soundness and
  acceptance proved; `MessageFuelSigningPipelineModel` and
  `messageFuelSigningPipeline_endToEnd` compose it with the fuel-bounded
  rejection search, including verifier soundness for every accepted
  byte string.  A concrete hash-and-NTRU check model is provided by
  `messageHashPoly`, `hashNtruS2`, `hashNtruVerify`,
  `concreteHashNTRUVerifier`, and
  `concreteHashNTRUVerifier_withMaskKey`; acceptance is proved for the
  empty signature payload and soundness yields short coefficient bounds
  and the folded NTRU residual; `concreteHashNTRUVerifier_nonempty_witness`
  supplies a nonempty short-vector witness (`s1 = [1]` and nonempty
  residual) with the verifier accepting.  `HashNTRUMessageFuelPipelineModel`
  and `hashNTRUMessageFuelPipeline_endToEnd` compose the verifier
  completeness, soundness, and fuel-bounded rejection search; the
  concrete instance uses the nonempty witness in
  `concreteHashNTRUMessageFuelPipeline_endToEnd`.  It is still a
  simplified model, not the complete FIPS 206 cryptographic verifier and
  sampler distribution.
- The raw Safe5 square-root transition is proved for the negative branch
  up to the sharp numerical boundary `DmaxExact = 948263730712256507`,
  with `DmaxExact_sharp` showing the bound fails at `DmaxExact + 1` for
  the negative Newton branch.  `GeneralTraceExtParamAll.lean` introduces
  the explicit safe fallback `sqrtNewtonSafe` (zero below `-sqrtNExact`)
  and proves `param_sqrt_transition_all` plus Safe5 96/128 and width
  independence for `completePinnedChainSafeSteps` for every
  `0 ≤ D ≤ 2^64`, with no `DmaxExact` hypothesis.  `NTRUSolveEndToEnd.lean`
  and `SigningVerifierModel.lean` now use the executable chain
  `completePinnedChainExecSteps` (defined in `SqrtNewtonExec.lean`) for
  the 512/1024 end-to-end theorems, concrete/seed/mask-key variants, and
  the weighted FIPS/hash pipeline theorems.  `sqrtNewtonExec` is proved
  equal to `sqrtNewtonSafe` (`sqrtNewtonExec_eq_safe`) and includes an
  explicit executable branch decision plus a concrete sharp-boundary
  check.  The main end-to-end theorems expose `D` with `0 ≤ D ≤ 2^64`
  and no `DmaxExact` bound.  This branch is executable in Lean but is
  still not tied to the C/hardware `rx_sqrt_spec` implementation path.
- The raw `fxr_half_x4` word model differs from native `fxrHalf` at the
  single raw value `0x7fffffffffffffff`; the total characterization
  `fxrHalfX4Word_eq_raw_Fxr_total` records the exact boundary output
  `13835058055282163712`, and the wrap-aware model `fxrHalfC` agrees
  unconditionally.  The corrected executable model
  `fxrHalfX4WordFixed` / `regFxrHalfX4Fixed` computes the signed
  `(signedRaw + 1) / 2` representative directly and is proved equal to
  native `fxrHalf` for every `Fxr` (`fxrHalfX4WordFixed_eq_raw`,
  `pipelinePx_half_fixed_native`) with no boundary side condition; it
  agrees with the old raw word sequence off that single boundary value
  (`fxrHalfX4WordFixed_eq_word`).  The corrected arithmetic-shift plus
  odd-bit sequence was also wired into the three C header copies
  (`kgen_inner.h` in `c-fn-dsa-fx32.64`, `falcon-validation/c-fn-dsa`,
  and `fixed-point-c/ntrugen`), and `test_fndsa` plus an AVX2 boundary
  test pass.  The C implementation is compiled and tested but not proved
  equivalent to the Lean model in a formal C semantics.
  `FixedPoint/RxSqrtModel.lean` now gives a formal executable 96-bit
  fixed-point model of the C `rx_sqrt_spec` update (`rxSqrtSpec`).
  Bounded FIPS-range checks cover every top word `6328..16822` for two
  fixed fractional-limb choices.  A conditional universal bound
  `rxSqrtSpec_fips_hi_bounds_of_iter_bounds` now proves the high-limb
  range for every fractional-limb choice once the iteration invariant
  `2^58 ≤ xf < 2^64` holds.  The upper half `xf < 2^64` is now
  unconditional (`rxSqrtIter_lt_B64`), and the theorem is specialized to
  `rxSqrtSpec_fips_hi_bounds_of_iter_low`; proving the lower bound
  `2^58 ≤ xf` for all fractional input bits is still open.  Preliminary
  input-range facts `rxShr12_fips_hi_bounds` and
  `rxShr12_fips_signed_bounds` are proved for the shifted `b` value:
  `2^64 ≤ rxToSigned (rxShr12 a.normalize) < 5 * 2^64`.
  Bounded `native_decide` checks now show the lower invariant
  `2^58 ≤ xf` for all top words `6328..16822` with fractional limbs
  either all zero or all `0xffffffff`; the universal proof over all
  fractional bit patterns is still open.  The C inverse-square-root update is a different
  scale/algorithm from the Q64 `sqrtNewtonExec` branch, so no equality
  between those two functions is claimed.
