# Research plan: Certified fixed-point FN-DSA

## One path

Build a **sound, proof-carrying precision and range assurance framework for the
fixed-point FN-DSA signing path (NIST FIPS 206)**, starting from the public
2026 results and implementations. The output should let a standards body or an
implementer answer, for a pinned operation schedule:

1. Does every intermediate fit the declared integer width for every accepted
   key (not only 10^5 sampled keys)?
2. Does a narrow format (32.64) produce identical rounding decisions and
   signatures as 64.64 for every input?
3. Is the worst-case Rényi-divergence loss below a stated bound, and which
   input distributions/tail events are excluded?
4. Which key-generation/validation checks are necessary for those guarantees?

## Why it is research, not a toy verification

- NIST's FIPS 206 plan explicitly leaves open a *precise* fixed-point
  specification and validation strategy. Halmans et al. show KATs cannot test
  precision, and that the black-box NIST key-generation validator does not
  test the gamma thresholds that 32.64 depends on.
- The existing worst-case precision bound (Garg's Lemma 9) is too coarse to
  prove the 64.64 format that the other 2026 work (Hwang) machine-checks:
  at 64 fractional bits Garg's bound gives delta_c <= 2^-15.9 at n=512,
  versus the 2^-42.5 budget; yet Hwang's 64.64 signer is proved to retain
  126.28 bits. Understanding and certifying the exact gap is substantive.
- A certificate must cover *all* accepted keys and randomness. Exhaustive
  sampling over 10^5 keys is not a proof.

## Work packages

### WP1. Exact reproduction and audit of the 2026 precision bounds (in progress)

- Reproduce Garg Lemma 9 and Table 4 exactly (`src/precision_audit.py`).
- Check the discrepancy between Garg's coarse 93-fraction-bit requirement and
  Hwang's 64.64 machine-checked result. Identify which hypothesis/step causes
  the looseness (crude M_z/M_t maxima, worst-case triangle inequality, key
  checks, tail-event conditioning, leaf-weighted bounds).
- Deliverable: technical report section with exact arithmetic and derivation.

### WP2. Pinned operation schedule and format-equivalence theorem

- Extract the recommended 32.64/64.64 signing operation schedule from ePrint
  2026/2431 and `Falcon-FxP-M4` (which knobs, rounding rule, constants, target
  order, split, fused reciprocal/sqrt).
- Extend `lean/FixedPoint/Basic.lean` from the multiplication kernel to every
  operation in the pinned chain (add/sub, mul, complex mul, FFT butterfly,
  reciprocal/sqrt Newton steps, division by q, SamplerZ arithmetic).
- Prove: with 64 fractional bits and a pinned operation order, every rounding
  decision is independent of total integer width; if all word values fit in
  31 integer bits + sign, the 32.64 and 64.64 executions have identical
  integer state and identical randomness consumption.
- Deliverable: Lean 4 library + paper theorem.

### WP3. Range certificate for the full signing chain

- Model the accepted-key constraints (gamma thresholds from 2026/1531 and
  2026/2431) and the deterministic tree/target/FFT computations.
- Use interval/abstract-interpretation certificates for all intermediates,
  including the intermediate `c_hat` of size n(q-1) that makes scale-first
  need 23/24 integer bits rather than the 21/23 of coefficient-domain.
- Handle SamplerZ outcomes via the bounded base sampler support and/or the
  tail-cut event explicitly; do not silently assume unbounded Gaussian tails.
- Deliverable: certificate generator + verified table of maximal integer
  budgets for recommended and alternative chains, plus a counterexample for
  multiply-first order (which overflows 32.64).

### WP4. Validation gap and key-load checks

- Test the claim that a key generator skipping gamma checks can still pass
  NIST's black-box validator (ePrint 2026/954), yet violate 32.64 range
  assumptions.
- Build reproducible adversarial key/validation vectors; quantify failure
  modes in public implementations (silent wrap, infinite signing loop,
  wrong/precision-degraded signatures).
- Propose minimal key-load or validation conditions that ensure 32.64 safety.
- Deliverable: short security note + pqc-forum feedback + test vectors.

### WP5. Paper and artifact

- Target venue: CHES/TCHES (artifact-friendly), PQCrypto, or SAC; preprint on
  ePrint.
- Title candidate: *Certified Precision and Range for Fixed-Point FN-DSA*.
- Contributions: Lean library, certifying analyzer, audit of NIST plan,
  validation vectors.

## Resource plan (4 GB laptop)

- Lean 4 project uses core only, no Mathlib; small builds.
- Python with `fractions`/`sympy`/`z3` in local venv.
- Carbon: all public C implementations compile with gcc; no hardware required.
- If a proof or simulation exceeds 4 GB, split the theorem/analysis or run the
  check on CI rather than requiring a bigger machine.

## Success criteria for the first paper (minimum publishable unit)

1. Exact proof of the single-operation width-independence lemma in Lean
   (done in `lean/FixedPoint/Basic.lean`).
2. Machine-checked width-independence for the full recommended signing
   operation chain (or a clearly delimited, non-trivial core of it).
3. A sound range certificate for the recommended 32.64 chain under the
   gamma thresholds, checked independently and validated against the C
   implementation's sampled data.
4. Documented validation gap and concrete test vectors.
5. Independent reproduction of the 2026 center-error numbers and an
   explanation of the coarse-vs-fine bound gap.

## Immediate next tasks

1. Finish `notes/03-first-observations.md` and initial draft.
2. Model the target computation exactly in Python (all three orderings) and
   reproduce Halmans Table 1/§3.1 budgets; use it as the first range-analysis
   case study.
3. Extract the complete operation chain from `Falcon-FxP-M4` and formalize the
   next kernel lemmas (add/sub exactness, complex multiply, FFT butterfly).
4. Build the gamma-check experiment on `Falcon-FxP-M4` (`-DFNDSA_KGEN_GAMMA=0`).
