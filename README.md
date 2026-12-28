# Certified fixed-point FN-DSA (FIPS 206)

Research workspace for solo, low-resource work on machine-checked precision,
range safety, and format equivalence for fixed-point FN-DSA.

## Current blocker (2026-12-28)

**The main fixed-point square-root result is proved unconditionally, and the
project is now pinned to the public Falcon Round 3 v1.2 specification
(01/10/2020, https://www.falcon-sign.info/falcon.pdf). Claims that require the
final FIPS 206 standard remain blocked until that standard is published.**

The current reference specification is Falcon Round 3 v1.2. To continue the
final FIPS-206 work you need one of:

1. **Finalized FIPS 206 text** for the `SamplerZ` / `BerExp` / `ApproxExp`
   bit-level rules (random-bit consumption, approximation tolerances, keygen
   seed/distribution checks).
2. **A decision to keep Falcon Round 3 v1.2 as the explicit model boundary**
   and mark every FIPS-206-only claim as pending.

Remaining model boundary:
- exact bit-level FIPS signature rejection predicate: the termination and
  tail machinery is now parameterized over any positive-acceptance predicate
  (`FipsSamplerSpec`), so the final FIPS predicate only needs to supply that
  positive-acceptance fact; the final text is still pending;
- `approxExpP63` relative-error certificate: proved against the 48-term
  alternating expansion with a kernel-checked integer interval certificate in
  the main polynomial bound chain (the remaining `native_decide` uses are
  concrete coefficient-closeness/constant checks and the `eList48` lower-bound
  check, not the interval certificate); originally stated against the 48-term
  alternating expansion with rational interval certificates
  (`approxExpP63_relative_error_E`, relative error at most `2^-43` for
  `x <= 0.7 * 2^64` and `2^62 <= ccs < 2^64`); the alternating tail is now
  proved in Lean (`ExpTail.lean`: `expPartial_tail_bound`,
  `expPartial_tail_bound_const`, `approxExpP63_close_seriesM`) with tail at
  most `(7/10)^49/49! < 2^-233`, and the scaled limit is represented by the
  rational lower-cut predicate `ExpNegScaledCut`; the bracket theorem
  `approxExpP63_cut_bracket` proves the cut lies between `a/2` and `2a`
  for the scaled output `a` (coarse 4x bracket; the tight `2^-43` bound is
  against finite partial sums);
- full FIPS keygen seed/distribution model: replaced by the black-box
  output-check model `FipsKeyGenCheckModel`, proved equivalent to
  `FipsKeyGenModel` (`fipsKeyGenCheckModel_iff`); exact FIPS seed expansion
  and distribution matching are out of scope under NIST's black-box keygen
  validation plan (ePrint 2026/954).

What is **not** blocked and is already done:
- `rxSqrtSpec_fips_hi_bounds_unconditional` and `rxSqrtIter8_lower` for all
  `10495 * 2^64` FIPS-range inputs;
- E-interval preservation and the rounding bridge;
- Table 5 weights/termination/tail, full-hash verifier models, canonical
  verifier aliases, and seed-derived keygen output models;
- certified relative-error bound for `approxExpP63`
  (`approxExpP63_relative_error_E` in `lean/FixedPoint/ApproxExpError.lean`),
  alternating-tail bounds (`lean/FixedPoint/ExpTail.lean`), a kernel-checked
  integer interval certificate wired into the main polynomial bound
  (`poly_qList48_bound_kernel`, `checkAllK_true`; also runnable with
  `make test-kernel-approx-exp`, about 20 s), and the FIPS-ready model
  interfaces in `lean/FixedPoint/FipsParametricModels.lean`.

Details: `notes/fips-model-scope.md` and
`draft/paper-draft-v3-bounded.md`.

## Layout

- `papers/` — downloaded ePrint PDFs and extracted text (2026/1531, 2902,
  3113, 2431, 954, 1915, 1239) + the NIST pqc-forum thread HTML.
- `code/` — cloned public implementations and prototypes:
  `fixed-point-c`, `c-fn-dsa-fx32.64`, `Falcon-FxP-M4`, `fxp-falcon-py`,
  `falcon-validation`.
- `notes/` — status, literature/gap review, research plan, first observations,
  gamma-validation experiment.
- `src/` — exact-arithmetic audit scripts (`precision_audit.py`,
  `range_audit.py`, `bridge_numbers.py`).
- `experiments/gamma_gap/` — GAMMA=0 validation-gap harness and CSV analysis.
- `lean/` — Lean 4.36 core-only proof project (`FixedPoint/Basic.lean`).
- `draft/` — working papers / reports (`working-paper-01.md`,
  `paper-draft-v2.md` bounded-contribution draft with explicit assumptions
  and limitations).
- `progress.html` — generated live research dashboard (`make visualize`).
- `artifacts/` — logs, JSON results, test outputs.

## Reproduce

```sh
make audit       # exact reproduction of 2026 precision and range budgets
make lean        # build Lean proof library
make visualize   # refresh progress.html
make test-c      # run the three C implementation self-tests
```

Environment: Python venv at `.venv` (mpmath, sympy, z3 installed), gcc 15,
Lean 4.36 toolchain at `~/.elan/toolchains/leanprover--lean4---v4.36.0`.


## Current verified research result (2026-12-28)

- Unconditional FIPS-range square-root high-limb theorem:
  `FixedPoint.rxSqrtSpec_fips_hi_bounds_unconditional` proves
  `0 < (rxSqrtSpec a).hi < 2^31` for every normalized `Rx` with
  `6328 <= hi <= 16822` (all 10495 * 2^64 inputs).
- Underlying universal lower invariant:
  `FixedPoint.rxSqrtIter8_lower` proves `2^58 <= rxSqrtIter 8 ...` for all
  such inputs.
- Supporting machine-checked models: E-interval preservation, Table 5
  rejection weights/termination/tail, full-hash verifier models and canonical
  aliases, and keygen output/seed models.
- Remaining exact-FIPS boundary (unpublished/draft-dependent): exact bit-level
  `BerExp`/`ApproxExp` rejection predicate, general `approxExpP63`
  relative-error certificate, and full FIPS keygen seed/distribution model.
  See `notes/fips-model-scope.md` and
  `draft/paper-draft-v3-bounded.md`.

- Checked-in verifier-supersession witnesses live in
  `lean/Checks/VerifierSupersession.lean` and build quickly with
  `make test-verifier-supersession`.
