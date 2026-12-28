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
- Certified relative-error bound for `approxExpP63`:
  `poly_qList48_bound` proves `|P(z) - E_48(z)| <= 2^-48` on `[0, 7/10]`
  by an exact rational interval certificate, and
  `approxExpP63_relative_error_E` combines it with the integer floor
  rounding bound to give
  `|approxExpP63 x ccs - (ccs/2) E_48(z)| <= (ccs/2) E_48(z) / 2^43`
  for `10 x <= 7 * 2^64` and `2^62 <= ccs < 2^64`. The standard alternating
  remainder bounds the exponential tail by `(7/10)^49/49! < 2^-233`.
- Full-hash verifier: `fipsVerify512Full`/`1024Full` with soundness,
  completeness, and exact `= true` acceptance characterizations; canonical
  aliases `fipsVerify512Canonical`/`1024Canonical`. The legacy
  single-coefficient verifier is non-equivalent
  (`hashNtruS2Full_ne_hashNtruS2_witness` and checked-in witnesses
  `fipsVerify512Canonical_ne_legacy_witness` /
  `fipsVerify1024Canonical_ne_legacy_witness`) and retained only for older
  pipeline theorems.
- Keygen output: `KeyGenOutput` and `FipsKeyGenModel` (FIPS degree plus bounds
  and NTRU equation), with coverage for `maskSeedKey` and `shiftSeedKey`; the
  black-box check model `FipsKeyGenCheckModel` is proved equivalent to
  `FipsKeyGenModel` (`fipsKeyGenCheckModel_iff`).
- Parametric sampler interface: `FipsSamplerSpec` derives termination and
  tail decay for any predicate/table pair with positive accepted weight, so
  the final FIPS 206 predicate only supplies that fact.

## 3. Explicit boundary after the strengthening pass

1. **Exact FIPS bit-level signature rejection predicate.** The repository and
   public material describe the Falcon probability form `ccs * exp(-x)` but
   do not contain the finalized FIPS 206 `BerExp`/`ApproxExp` bit-level
   specification and tolerances. The termination/tail machinery is now
   parameterized (`FipsSamplerSpec`), so the final predicate only needs to
   instantiate the contract with positive accepted weight; the concrete
   bit-level predicate still awaits the final text.
2. **`approxExpP63` relative-error certificate.** This is proved against the
   48-term alternating expansion (`approxExpP63_relative_error_E`, bound
   `2^-43`), and `ExpTail.lean` proves the tail bound
   `(7/10)^49/49! < 2^-233` for all partial sums `M >= 49` plus the uniform
   bound `approxExpP63_close_seriesM`. The scaled limit is represented by the
   rational lower-cut predicate `ExpNegScaledCut` over large odd partial sums,
   and `approxExpP63_cut_bracket_tight` proves the cut lies between
   `(1 - 2^-43) * a` and `(1 + 2^-43) * a` for the scaled output `a`; the
   finite partial-sum bound is `2^-44` via `approxExpP63_relative_error_E` and
   `approxExpP63_closeM_tight`. No real-exponential type is defined in Lean
   core. The interval certificate is kernel-checked as an
   integer certificate (`poly_qList48_bound_kernel`, `checkAllK_true`) and
   wired into the main polynomial bound; it passes in about 20 s
   (`make test-kernel-approx-exp`).
3. **FIPS keygen seed/distribution checking.** The validation model is now the
   black-box output check (`FipsKeyGenCheckModel`), equivalent to the keygen
   model; exact seed expansion and distribution matching remain outside the
   validation boundary, consistent with NIST's 28 September 2026 plan.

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

`make lean` builds 310 jobs successfully; `make audit` exits 0; the progress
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
