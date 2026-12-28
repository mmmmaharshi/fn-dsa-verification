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

Blocked items, in priority order:
- exact bit-level FIPS signature rejection predicate (current predicates are
  chosen rational/threshold models);
- general `approxExpP63` relative-error certificate (range and empirical
  samples are proved only);
- full FIPS keygen seed/distribution model (current `FipsKeyGenModel` covers
  degree, bounds, NTRU equation, and deterministic seed routines only).

What is **not** blocked and is already done:
- `rxSqrtSpec_fips_hi_bounds_unconditional` and `rxSqrtIter8_lower` for all
  `10495 * 2^64` FIPS-range inputs;
- E-interval preservation and the rounding bridge;
- Table 5 weights/termination/tail, full-hash verifier models, canonical
  verifier aliases, and seed-derived keygen output models.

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
