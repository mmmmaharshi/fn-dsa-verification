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

## Blocked (needs external FIPS 206 text)
1. Exact FIPS signature rejection predicate:
   requires the finalized FIPS 206 `SamplerZ`/`BerExp`/`ApproxExp`
   bit-level specification (random-bit consumption and approximation
   tolerances). Public material found at research time describes FIPS 206
   as still in development; papers only give the mathematical probability
   `ccs * exp(-x)`.
2. General `approxExpP63` relative-error bound:
   requires the exact specification tolerance / reference constants; the
   repo has the C constants but no external certificate of the error bound.
3. Full FIPS keygen seed/distribution model:
   requires the finalized FIPS keygen seed expansion and distribution checks;
   current model covers degree + NTRU output only.

## Evidence
- `make lean`: Build completed successfully (304 jobs).
- `make audit`: exit 0.
- `make visualize`: wrote `progress.html`; progress server HTTP 200.
