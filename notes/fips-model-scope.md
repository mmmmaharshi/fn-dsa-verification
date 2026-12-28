# FIPS 206 model scope and blockers (2026-12-28)

## Reference specification pinned

The research result is pinned to the public Falcon Round 3 v1.2
specification (01/10/2020, https://www.falcon-sign.info/falcon.pdf).
See `notes/falcon-round3-reference.md`. FIPS 206 remains pending.

## Proved unconditionally
- `rxSqrtIter8_lower`: `2^58 <= rxSqrtIter 8 (rxShr12 (a.normalize)) rxSqrtInit`
  for every `a` with `6328 <= a.hi <= 16822` (all 64 fractional bits).
- `rxSqrtSpec_fips_hi_bounds_unconditional`:
  `0 < (rxSqrtSpec a).hi < 2^31` for the same FIPS-range inputs.

## Chosen / scoped models (not exact FIPS bit-level claims)
- `FipsRejectionWeights.lean`:
  - exact Table 5 weights and sum `2^79`;
  - `fipsSignatureReject`, `fipsBerExpReject`, `fipsBerExpFullReject` are
    chosen rational/threshold predicates over extended `RejectionCandidate`
    parameters;
  - `approxExpP63`, `fipsExpmCoeffs`, `berLog2Step`, `berExpThreshold`,
    `berByteCompare` model the C reference's arithmetic;
  - `berByteCompare_eq_whole_word` proves the byte loop equals the 8-byte
    whole-word comparison;
  - `approxExpP63_lt` proves the output range `< 2^63`;
  - `berExpThreshold_lt` proves the threshold `< 2^64`;
  - termination/tail theorems are proved for the chosen predicates.
- `FipsHashToPoint.lean`:
  - `fipsVerify512Full`/`1024Full` are the full-hash wired verifier models
    with soundness/completeness;
  - `fipsVerify512Canonical`/`1024Canonical` alias those models;
  - `hashNtruS2Full_ne_hashNtruS2_witness` proves the legacy single-coefficient
    verifier is not equivalent to the full-hash verifier, so the legacy
    `fipsVerify512/1024` definitions remain only for older pipeline theorems.
- `NTRUSolveEndToEnd.lean`:
  - `FipsKeyGenModel` wraps FIPS degree (512/1024) + `KeyGenOutput`
    (bounds + NTRU equation), with seed-derived coverage for
    `maskSeedKey` and `shiftSeedKey`.

## Model boundary after the 2026-12-28 strengthening pass

1. **Exact FIPS signature rejection predicate** (still waiting on FIPS 206
   text for its exact bit-level rule, but no longer a proof-architecture
   blocker):
   - `FipsSamplerSpec` (`FipsParametricModels.lean`) packages any predicate
     and table with positive accepted weight and derives almost-sure
     termination and tail decay once and for all.
   - The final FIPS predicate only needs to establish positive accepted
     weight; the existing full predicate is an instance.

2. **`approxExpP63` relative-error certificate** (proved):
   - `poly_qList48_bound` (`ApproxExpError.lean`) certifies
     `|P(z) - E_48(z)| <= 2^-48` on `[0, 7/10]` by rational interval
     arithmetic and `native_decide`.
   - `approxExpP63_relative_error_E` combines this with the floor-rounding
     error bound `10/3` and gives
     `|approxExpP63 x ccs - (ccs/2) E_48(z)| <= (ccs/2) E_48(z) / 2^43`
     for `10 x <= 7 * 2^64`, `2^62 <= ccs < 2^64`, `z = x / 2^64`.
   - The alternating remainder is proved in Lean core (`ExpTail.lean`):
     `expPartial_tail_bound` gives `|E_M - E_48| <= z^49/49! <=
     (7/10)^49/49! < 2^-233` for every `M >= 49`; `expPartial48_ge` derives
     the lower bound `E_48 >= 3/10`; and `approxExpP63_close_seriesM` bounds
     the output against every partial sum `M >= 49`. The identification of
     the scaled limit is formalized as the rational lower-cut predicate
     `ExpNegScaledCut`; `approxExpP63_cut_bracket_tight` proves the cut lies
     between `(1 - 2^-43) * a` and `(1 + 2^-43) * a` for the scaled output
     `a`. The finite partial-sum bound is `2^-44` via
     `approxExpP63_relative_error_E` and `approxExpP63_closeM_tight`.
   - The rational interval check is now replaced by a kernel-checked
     integer certificate wired into the main polynomial bound
     (`poly_qList48_bound_kernel`, `checkAllK_true` in `ApproxExpError.lean`);
     it passes kernel `decide` in about 20 seconds (`make
     test-kernel-approx-exp`). Remaining `native_decide` uses in the support
     chain are the concrete coefficient-closeness check, closed rational
     constant comparisons, and the `eList48` lower-bound finite check.

3. **Full FIPS keygen seed/distribution model** (recast by the NIST plan):
   - NIST's 28 Sep 2026 plan validates keygen black-box (ePrint 2026/954).
   - `FipsKeyGenCheckModel` records degree plus the output check
     (`checkKeyGenOutput`), and `fipsKeyGenCheckModel_iff` proves it
     equivalent to `FipsKeyGenModel`.
   - Seed-derived masks and shifts pass the check
     (`maskSeedKey_fipsKeyGenAccepted_512`,
     `shiftSeedKey_fipsKeyGenAccepted_1024`).
   - Exact seed expansion and distribution matching are therefore outside the
     validation boundary; no distribution model is required for accepted
     output checks.

## Evidence
- `make lean`: Build completed successfully (304 jobs).
- `make audit`: exit 0.
- `make visualize`: wrote `progress.html`; progress server HTTP 200.
- `make lean` after the strengthening pass: Build completed successfully (308 jobs).
- New files: `lean/FixedPoint/ApproxExpError.lean`,
  `lean/FixedPoint/FipsParametricModels.lean`.
