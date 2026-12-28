# Review record for `draft/ieee-manuscript.tex`

This file records the pre-submission self-review required by the
research-paper-writing workflow. It is not part of the submitted manuscript.

## Reverse outline

- Title: fixed-point FN-DSA range-safety theorem plus explicit model boundary.
- Abstract: task, challenge, theorem, supporting models, artifact size.
- I. Introduction: fixed-point move, failure modes, gap in 2026 analyses,
  four contributions.
- II. Background: Falcon parameters, 96-bit representation, Newton step,
  input range, pinned Falcon Round 3 v1.2 reference.
- III. Related work: precision/security analyses, implementation validation,
  formal verification of PQC standards. Each paragraph ends with the gap this
  paper fills.
- IV. Formal model and proof architecture: concrete model, two theorems,
  five-link proof chain (Fig. 1), supporting components (Table I).
- V. Evaluation: artifact size, commands, results (Table II).
- VI. Limitations: FIPS-206 boundary, coarse cut bracket vs. tight partial-sum bound, scope limits.
- VII. Conclusion: scope limit and next step after FIPS 206.
- Data availability: public repository URL.
- Ethics, conflict of interest, and funding statements.
- References: 13 entries, all cited in the text.

## Claim-evidence map

| Claim | Evidence in artifact | Status |
| --- | --- | --- |
| High limb stays in `1..2^31-1` for all `10495 * 2^64` inputs | `FixedPoint.rxSqrtSpec_fips_hi_bounds_unconditional` | Supported |
| Eight-step lower bound `2^58 <= x` | `FixedPoint.rxSqrtIter8_lower` | Supported |
| E-interval invariant preserved for all `k` | `FixedPoint.rxSqrtIter_E_bounds` | Supported |
| Rounding bridge for each rounded operation | `rxSqrtStep_decomp`, `rxStepQ1_error_bounds`, `rxStepQ4_error_bound` | Supported |
| Table 5 weights sum to `2^79` | `FipsRejectionWeights.lean` | Supported |
| Chosen rejection predicates terminate and decay | `fipsSignatureRejectTable_almostSureTermination`, `fipsSignatureRejectTable_tail_tends_to_zero` | Supported for chosen predicates |
| Full-hash verifier sound and complete | `fipsVerify512Full_sound`, `fipsVerify512Full_complete_encoded`, 1024 analogues | Supported |
| Legacy verifier differs from canonical full-hash verifier | `lean/Checks/VerifierSupersession.lean`, both witnesses exit 0 in under 1 s | Supported |
| Keygen model covers degree, bounds, NTRU equation, seed wrappers | `FipsKeyGenModel`, `NTRUSolveEndToEnd.lean` | Supported |
| `approxExpP63` relative error ≤ `2^-43` vs 48-term series | `approxExpP63_relative_error_E`, `poly_qList48_bound` | Supported |
| Alternating tail ≤ `(7/10)^49/49! < 2^-233` for all `M ≥ 49` | `expPartial_tail_bound`, `expPartial_tail_bound_const` | Supported |
| `E_48 ≥ 3/10` and uniform partial-sum bound | `expPartial48_ge`, `approxExpP63_close_seriesM` | Supported |
| Kernel-checked integer interval certificate wired into main bound (~20 s) | `poly_qList48_bound_kernel`, `checkAllK_true`, `make test-kernel-approx-exp` | Supported |
| Scaled limit cut bracketed by `a/2` and `2a` | `ExpNegScaledCut`, `approxExpP63_cut_bracket`, `approxExpP63_closeM_half` | Supported |
| Any positive-acceptance rejection predicate terminates/decays | `FipsSamplerSpec`, `FipsSamplerSpec_almostSureTermination` | Supported |
| Black-box keygen check equivalent to keygen model | `FipsKeyGenCheckModel`, `fipsKeyGenCheckModel_iff` | Supported |
| Theorem/line/build counts | `grep` scan, line count, and build logs | Supported |
| Exact FIPS-206 rejection predicate and seed expansion | Not in artifact; FIPS 206 not final | Explicitly not claimed (interface ready) |

## Five-dimension self-review

1. Contribution. New knowledge: an unconditional machine-checked range theorem
   for the concrete 96-bit routine, plus reusable proof architecture and an
   explicit boundary. Pass.
2. Writing clarity. Every term is defined before use in Section II; the proof
   chain has a figure; notation is stable; all identifiers match the Lean
   sources. Pass.
3. Experimental strength. Not an empirical paper. Evidence is the Lean artifact
   plus reproducible build and test commands. No performance claim is made.
   Pass.
4. Evaluation completeness. Build, audit, C tests, fast witness, and zero
   `sorry` scan are all reported. The audit difference of 0.10 is reported
   honestly. Pass.
5. Method design soundness. The model is total and concrete. The boundary
   section lists every blocked item and every out-of-scope obligation (security
   bounds, hash function, FFT, assembly, constant-time). Pass.

## Adversarial risks and fixes applied

- Risk: a reader reads "proved FN-DSA" as a full FIPS 206 claim. Fix: the
  boundary appears in the abstract, contribution 4, Table I, Section VI, and
  the conclusion.
- Risk: the 0.10 audit difference is hidden. Fix: Section V states "0.10 in one
  row and 0.00 in the other three".
- Risk: unsupported prior-art claim in Related Work. Fix: removed specific
  uncited formal-verification claims; only cited works are named.
- Risk: uncited reference entries. Fix: `nistir` and `lean` are cited in the
  text.
- Risk: overfull tables. Fix: wide `table*` layouts with ragged-right columns;
  final LaTeX log has no overfull boxes or warnings.

## Compilation

`pdflatex` (two passes), IEEEtran conference template, 5 pages, exit code 0,
no errors, no overfull boxes, no undefined references. Log is stored at
`artifacts/ieee_manuscript_build.log`.

## Manuscript rule compliance

- Academic prose only: no file paths, module paths, crate names, or directory
  names appear in `draft/ieee-manuscript.tex`.
- No commands, flags, or harness names appear in the manuscript. Section V
  describes the checks and their observed behaviour in prose, and Table II
  lists check scopes without command lines.
- No source-level identifiers (function, type, field, or test names) appear in
  the manuscript. The routine, state, and theorems are written in mathematical
  notation. The mapping from each claim to Lean declarations and files lives
  in `artifacts/ARTIFACT_MAP.md`.
- No version numbers of our own tools appear. External specifications keep
  their names and versions (for example Falcon specification v1.2).
- URLs remain in citations and in the Data Availability statement.
- The Data Availability statement points to the artifact map and archived
  files for traceability.

## Post-review correction sweep (2026-12-28)

- Corrected the Newton convergence target from `1/sqrt(b/2^12)` to
  `1/sqrt(b)` and clarified the practical range in value units.
- Defined `S = v(b)` in the E-interval equation and figure caption, and added
  the second shifted-input hypothesis to Fig. 1.
- Reconciled the proof check wording with the artifact: the two main theorems
  were re-checked with kernel `decide` and now depend only on
  `propext`, `Classical.choice`, and `Quot.sound`; remaining supporting
  native-evaluation checks are disclosed in Section VI.
- Verified ePrint reference metadata against the local copies; added missing
  URLs, DOIs, and NIST IR 8547 authors.
- Added the Ethics Statement, Conflict of Interest, and Funding sections.
- Rebuilt: 308 jobs, 2,646 theorems and lemmas, 65,879 lines, 5 pages,
  no compile errors.
- Writing pass: expanded NIST/FIPS/FFT and U0.64 at first use, renamed the
  square-root output to `Y(a)` to avoid collision with `S = v(b)`, removed the
  dashboard row from Table II, removed repeated result statements from the
  conclusion, and tightened the verifier-witness wording.
