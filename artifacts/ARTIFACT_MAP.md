# Artifact map for `draft/ieee-manuscript.tex`

This map connects each claim in the manuscript to the checkable artifact. The
manuscript itself avoids file, module, command, and source identifiers by
design; this file is the traceability layer.

`#print axioms FixedPoint.rxSqrtSpec_fips_hi_bounds_unconditional` lists only
`propext`, `Classical.choice`, and `Quot.sound`. A few supporting finite
sweeps and witness norms still use `native_decide`; they are not dependencies
of the two main theorems.

## Main theorem and proof chain

| Manuscript claim | Lean declaration | File |
| --- | --- | --- |
| Unconditional high-word bound, Theorem 2 | `FixedPoint.rxSqrtSpec_fips_hi_bounds_unconditional` | `lean/FixedPoint/RxSqrtModel.lean` |
| Eight-step lower bound, Theorem 1 | `FixedPoint.rxSqrtIter8_lower` | `lean/FixedPoint/RxSqrtModel.lean` |
| FIPS-range lower-bound corollary | `FixedPoint.rxSqrtIter8_lower_fips` | `lean/FixedPoint/RxSqrtModel.lean` |
| High-word bound from iteration lower bound | `FixedPoint.rxSqrtSpec_fips_hi_bounds_of_iter_low` | `lean/FixedPoint/RxSqrtModel.lean` |
| Shifted input range | `FixedPoint.rxShr12_fips_signed_bounds` | `lean/FixedPoint/RxSqrtModel.lean` |
| Initial E-interval | `FixedPoint.rxSqrtInit_E_bounds` | `lean/FixedPoint/RxSqrtModel.lean` |
| Iterated E-interval | `FixedPoint.rxSqrtIter_E_bounds` | `lean/FixedPoint/RxSqrtModel.lean` |
| Step E-interval | `FixedPoint.rxSqrtStep_E_bounds`, `FixedPoint.rxStepQ4_E_bounds` | `lean/FixedPoint/RxSqrtModel.lean` |
| Step decomposition | `FixedPoint.rxSqrtStep_decomp` | `lean/FixedPoint/RxSqrtModel.lean` |
| First rounded product bound | `FixedPoint.rxStepQ1_error_bounds` | `lean/FixedPoint/RxSqrtModel.lean` |
| Final rounded division bound | `FixedPoint.rxStepQ4_error_bound` | `lean/FixedPoint/RxSqrtModel.lean` |
| Newton deviation bounds | `FixedPoint.newton_dev_min_int`, `FixedPoint.newton_dev_max_int_6_25` | `lean/FixedPoint/RxSqrtModel.lean` |
| Lower bound from E-interval | `FixedPoint.rxSqrt_lower_of_E` | `lean/FixedPoint/RxSqrtModel.lean` |

## Supporting formal components

| Manuscript claim | Lean declaration | File |
| --- | --- | --- |
| Table 5 weights and sum `2^79` | `fipsTable5Weights_explicit`, `fipsTable5Weights_sum` | `lean/FixedPoint/FipsRejectionWeights.lean` |
| Chosen rejection predicates: acceptance, termination, tail | `fipsSignatureReject_accepted_pos`, `fipsSignatureRejectTable_almostSureTermination`, `fipsSignatureRejectTable_tail_tends_to_zero` | `lean/FixedPoint/FipsRejectionWeights.lean` |
| Approximate exponential range and monotonicity | `approxExpP63_lt`, `approxExpP63_le_ccs` | `lean/FixedPoint/FipsRejectionWeights.lean` |
| Threshold range | `berExpThreshold_lt` | `lean/FixedPoint/FipsRejectionWeights.lean` |
| Byte comparison equals whole-word comparison | `berByteCompare_eq_whole_word` | `lean/FixedPoint/FipsRejectionWeights.lean` |
| Full-hash verifier soundness/completeness (512) | `fipsVerify512Full_sound`, `fipsVerify512Full_complete_encoded` | `lean/FixedPoint/FipsHashToPoint.lean` |
| Full-hash verifier soundness/completeness (1024) | `fipsVerify1024Full_sound`, `fipsVerify1024Full_complete_encoded` | `lean/FixedPoint/FipsHashToPoint.lean` |
| Canonical verifier aliases and exact acceptance | `fipsVerify512Canonical_eq_true_iff`, `fipsVerify1024Canonical_eq_true_iff` | `lean/FixedPoint/FipsHashToPoint.lean` |
| Legacy and full-hash hash models differ | `hashNtruS2Full_ne_hashNtruS2_witness` | `lean/FixedPoint/FipsHashToPoint.lean` |
| Fast canonical-vs-legacy witnesses | `fipsVerify512Canonical_ne_legacy_witness`, `fipsVerify1024Canonical_ne_legacy_witness` | `lean/Checks/VerifierSupersession.lean` |
| Keygen output model and seed wrappers | `KeyGenOutput`, `FipsKeyGenModel`, `maskSeedKey`, `shiftSeedKey` | `lean/FixedPoint/NTRUSolveEndToEnd.lean` |

## Reproduction results in the manuscript

| Manuscript result | Command | Log |
| --- | --- | --- |
| 304 build jobs, completed | `make lean` | `artifacts/lean_build.log` |
| Precision audit completed, max difference 0.10 | `make audit` | `artifacts/precision_audit.log` |
| Three C self-tests passed | `make test-c` | `artifacts/test_fixed_point_c.log`, `artifacts/test_c_fn_dsa_fx3264.log`, `artifacts/test_Falcon_FxP_M4.log` |
| Progress summary regenerated | `make visualize` | `progress.html` |
| Verifier witnesses completed in under 1 s | `make test-verifier-supersession` | `/tmp/opencode/checksup2.log` (rerun in turn log) |
| 2,646 lemmas and theorems, 65,879 lines, no unfinished proofs | `grep -rho '^theorem ' lean/FixedPoint lean/Checks`; `wc -l` | counts in `notes/00-status.md` |

## Model boundary (not claimed)

- Exact FIPS 206 bit-level rejection rules (`SamplerZ`/`BerExp`/`ApproxExp`).
- General relative-error certificate for `approxExpP63`.
- Full FIPS keygen seed expansion and distribution checks.

These are listed in `notes/fips-model-scope.md` and in Section VI of the
manuscript.
