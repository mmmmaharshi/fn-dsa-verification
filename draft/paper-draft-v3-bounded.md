# Certified Fixed-Point FN-DSA (FIPS 206): Proven Range/Safety Invariants and Explicit Model Boundary

## Abstract

We prove, in Lean 4 without Mathlib, that the concrete 96-bit fixed-point
inverse-square-root routine `rx_sqrt_spec` used in the FN-DSA/Falcon signing
path keeps its high word in the FIPS-safe range `1..2^31-1` for every input
with `6328 <= hi <= 16822`. The argument covers all
`10495 * 2^64 = 193,598,579,053,581,744,209,920` normalized inputs and is
unconditional: it combines a proved E-interval invariant for the eight Newton
iterations with exact integer rounding bounds. We also formalize the
supporting components: the E-interval map, Table 5 base-sampler weights,
full-degree hash-to-point verifier models, and seed-derived keygen output
models. We state the remaining FIPS-206-specific boundary explicitly.

## 1. Unconditional results

- `FixedPoint.rxSqrtIter8_lower`:
  for every `Rx` value `a` with `6328 <= a.hi <= 16822`,
  `2^58 <= rxSqrtIter 8 (rxShr12 (a.normalize)) rxSqrtInit`.

- `FixedPoint.rxSqrtSpec_fips_hi_bounds_unconditional`:
  for the same input range,
  `0 < (rxSqrtSpec a).hi < 2^31`.

Proof architecture:
1. `rxSqrtInit_E_bounds`: initial state satisfies the E-interval
   `3R^3 <= 10 S x^2 <= 22R^3`.
2. `rxSqrtStep_E_bounds` and `rxStepQ4_E_bounds`: one step preserves the
   E-interval; `rxSqrtIter_E_bounds` inducts over 8 iterations.
3. `rxSqrt_lower_of_E`: the E lower bound implies `2^58 <= x`.
4. `rxShr12_fips_signed_bounds` and `rxSqrtIter8_lower_fips` connect the FIPS
   input range to the iteration; `rxSqrtSpec_fips_hi_bounds_of_iter_low` then
   yields the high-limb theorem.

Round-by-round bridge:
`rxMulUfracUfrac_eq_div`, `rxSqrtStep_decomp`, `rxStepQ1_error_bounds`,
`rxStepQ4_error_bound`, `q4_alg`, `e_preserve_lower_core`,
`e_preserve_upper_core`, `newton_dev_min_int`, `newton_dev_max_int_6_25`.

## 2. Modeled and machine-checked components

- Table 5 base-sampler weights: exact 19 weights, total `2^79`
  (`FipsRejectionWeights.lean`).
- Sampler rejection models: chosen rational/threshold predicates over extended
  `RejectionCandidate` fields, with positive accepted weight, almost-sure
  termination, and tail decay.
- Sampler arithmetic pieces: `approxExpP63` constants/evaluator, range
  `< 2^63`, monotonicity; `berExpThreshold < 2^64`; `berLog2Step`;
  `berByteCompare` proved equal to the 8-byte whole-word comparison
  (`berByteCompare_eq_whole_word`).
- Full-hash verifier: `fipsVerify512Full`/`1024Full` with soundness,
  completeness, and exact `= true` acceptance characterizations; canonical
  aliases `fipsVerify512Canonical`/`1024Canonical`. The legacy
  single-coefficient verifier is non-equivalent
  (`hashNtruS2Full_ne_hashNtruS2_witness` and checked-in witnesses
  `fipsVerify512Canonical_ne_legacy_witness` /
  `fipsVerify1024Canonical_ne_legacy_witness`) and retained only for older
  pipeline theorems.
- Keygen output: `KeyGenOutput` and `FipsKeyGenModel` (FIPS degree plus bounds
  and NTRU equation), with coverage for `maskSeedKey` and `shiftSeedKey`.

## 3. Explicit boundary (not claimed)

1. **Exact FIPS bit-level signature rejection predicate.** The repository and
   public material describe the Falcon probability form `ccs * exp(-x)` but
   do not contain the finalized FIPS 206 `BerExp`/`ApproxExp` bit-level
   specification and tolerances. Our rejection predicates are explicitly
   chosen/scoped models.
2. **General `approxExpP63` relative-error bound.** Range, monotonicity, and
   sample checks are proved; the full approximation-accuracy certificate is
   not.
3. **Full FIPS keygen seed/distribution model.** Current keygen model covers
   degree, output bounds, NTRU equation, and deterministic seed routines, not
   the finalized FIPS seed-expansion/distribution checks.

The reference specification is pinned in `notes/falcon-round3-reference.md`.
These limits are documented in `notes/fips-model-scope.md`; they are
assumptions on the model boundary, not hidden gaps in the unconditional
results above.

## 4. Reproducibility

```sh
cd ~/Desktop/fn-dsa-verification
PATH=$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin:$PATH make lean
PATH=$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin:$PATH make audit
PATH=$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin:$PATH make visualize
```

`make lean` builds 304 jobs successfully; `make audit` exits 0; the progress
dashboard is at `progress.html` and served at `http://127.0.0.1:8765/`.
`make test-verifier-supersession` checks the fast checked-in
canonical-vs-legacy disagreement witnesses (`lean/Checks/VerifierSupersession.lean`).

- Optional checked-in verifier-supersession witnesses live in
  `lean/Checks/VerifierSupersession.lean`; run `make test-verifier-supersession`.


## 5. Reference specification

The public reference for the Falcon/FN-DSA work is:

- Falcon: Fast-Fourier Lattice-based Compact Signatures over NTRU,
  Specification v1.2, 01/10/2020, Round-3 submission to the NIST PQC
  Standardization process, https://www.falcon-sign.info/falcon.pdf.

The final FIPS 206 (FN-DSA) standard is still pending. Claims that require
final FIPS 206 bit-level conventions remain outside this bounded result.
