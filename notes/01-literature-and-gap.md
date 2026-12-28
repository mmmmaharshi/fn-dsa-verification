# Literature review and gap analysis

All links are public; downloaded copies are in `papers/`.

## Standards and process

- **NIST IR 8547 (final, Oct 2026)**: deprecate quantum-vulnerable public-key
  algorithms after 2030; disallow after 2035.
- **FIPS 206 (FN-DSA)**: still in development as of 24 Dec 2026.
- **NIST pqc-forum, "New plan for FN-DSA" (28 Sep 2026)**:
  https://groups.google.com/a/list.nist.gov/g/pqc-forum/c/7z-y5qp-W2Y
  - One fixed signing procedure, exact KAT matching; future compatible but
    inequivalent signing procedures allowed via later Special Publications.
  - Fixed point only: initial plan 32.32 for key generation and 64.64 for
    signing; 32.64 acceptable if it yields equivalent KATs.
  - Key generation validated black-box along ePrint 2026/954, not exact KATs.
  - Key-generation checks needed by attractive later signing techniques (e.g.
    "Type-2" fixed-point) should be specified now.
  - Thread contains important community findings:
    - Conner Webber: rare BerExp/ApproxExp decision differences (~2^-33) can
      pass official Falcon KATs; needs component-level boundary vectors.
      Falcon-rust CVE-2026-77382 involved a ~2^-33 ApproxExp error.
    - Stef Halmans: 32.64 and 64.64 give identical signatures only if the
      operation order is pinned; multiply-before-divide overflows 32 integer
      bits; scale by 1/q first.
    - Thomas Prest: KATs on non-integer intermediates may over-pin an
      implementation; prefers intervals or integer KATs.
    - Christopher Celi (NIST CAVP): plans worked intermediate value examples
      but currently only end-to-end ACVP tests, no component-level tests.
- **FIPS 203/204/205** are final; FN-DSA and HQC are the remaining PQC
  standards in progress.

## Key 2026 papers

### 1. De Almeida Braga, Fouque, Lachguel, Prest. Toward a Secure Fixed-Point
Implementation of the Falcon Signature Scheme. ePrint 2026/1531 (CRYPTO 2026).

- Defines Type 1 (uniform i.f) and Type 2 (uniform word, per-operand fraction)
  fixed-point formats.
- Adds four key-generation rejection checks (gamma thresholds) that make every
  signing intermediate bounded as a function of four checked key quantities.
- Proves a Rényi-divergence bound for fixed-point Falcon conditioned on error
  bounds; derives concrete bounds with Gaussian concentration and symplectic
  pairs.
- **Open / weak point**: "our precision analysis remains, for now, partly
  empirical"; center and width error requirements are instantiated from
  experiments.
- Provides C prototype (`fixed-point-c`, 64.64 Type 1) and Python Type 2
  prototype (`fxp-falcon-py`).

### 2. Garg. It Works in Practice, But Does It Work in Theory? An Audit of
Lattice-Based Signatures. ePrint 2026/3113 (29 Nov 2026, preprint).

- Shows lattice signature proofs assume an exact signer while implementations
  approximate it (even with exact arithmetic in Falcon's prescribed algorithm).
- Composes all approximations into a single Rényi-divergence claim, with new
  lemmas (truncation composed with relative error, latent randomness cuts,
  close-center Gaussian divergence, quantized continuous Gaussian).
- Falcon: at Q_s = 2^64, budget delta_c <= 2^-42.5 (n=512) / 2^-43.9 (n=1024);
  total loss 4.19 / 4.53 bits. Lemma 9 propagates stored precision to center
  error; equal allocation gives delta_t/delta_zeta/delta_ell = 2^-56.7 /
  2^-92.2 / 2^-73.5 at n=512 (93 fractional bits on twiddles, 98 at n=1024).
  At 53 fractional bits worst-case center error is only 2^-4.9.
- Finds Falcon's specified BerExp clamps s to 63 for s >= 64, giving an
  unbounded one-sided acceptance probability; proposes rejecting instead.
- Proposes a 1D Gaussian oracle with bounded relative error (Algorithm 6).
- **Open**: error propagation in key generation is outside scope; side channels
  orthogonal; decision-game Rényi argument remains open.

### 3. Hwang. Bounds of Falcon's Fast Fourier Sampler with Fixed-Point
Arithmetic. ePrint 2026/2902 (30 Nov 2026, 781-page report, v0.1.1).

- Machine-checked (CryptoLine + Lean) Rényi-divergence bound between ideal
  real-arithmetic FFT sampler and a 64.64 fixed-point signer over 2^64
  signatures: 126.28 / 248.78 bits at plain center; 126.70 / 253.53 bits at
  fractional center (n=512 / 1024).
- Proposes four implementation changes: (i) reject at saturated shift,
  (ii) three keygen checks on leaf stddev deviation, tree-map perturbation,
  and rounding remainder, (iii) NTRU-identity root node, (iv) division instead
  of inversion*multiply.
- Fixed-point signer: c-fn-dsa mirrored on a 64.64 type, with the four key
  checks; signs and verifies on samples; code under `fxp/`.
- **Explicit open gaps**:
  1. Four code-alignment hypotheses I.22, I.23, I.24, I.87 not discharged.
  2. Lean theorems assume summability of infinite series; paper argues finite
     support, expects to close once code-alignment hypotheses are closed.
  3. Compiled Cortex-A72 object has key-dependent branches introduced by the
     compiler in keygen arithmetic; that arithmetic is verified on the Apple M1
     object instead. A **branchless assembly reference is future work**.
  4. Floating-point signer analysis left open (stopped at numerical
     contradiction while closing hypotheses).
  5. Trusted base: tracer/QEMU, instruction table, cv tool (to be released),
     hand-transcribed definitions, memory bindings, etc.
- Cost: built since July 2026 with heavy Claude Code agent use (hundreds of
  millions of tokens; cost table in paper). This is important context for what
  a solo researcher can replicate.

### 4. Halmans, Kumar, Gueneysu. Flying, Not Floating: Precise Fixed-Point
Falcon on Embedded Processors. ePrint 2026/2431 (5 Nov 2026).

- First 32.64 fixed-point FN-DSA signer on Cortex-M4, constant-time assembly.
- Precision: recommended configuration reaches Q_s = 2^99.7 / 2^96.7 (512/1024)
  vs target 2^64, using split target, Symplecroot, integer Gram, fused
  reciprocal/sqrt, wide 1/q and 1/sigma constants rounded once at consumer.
- 32.64 and 64.64 share 64 fraction bits; if nothing overflows, rounding
  decisions are identical.
- Target computation: multiply-first needs 35/37 integer bits (overflows
  32.64, causes infinite signing loop); scale-first 23/24; coefficient-domain
  21/23. So operation order must be pinned.
- ApproxExp input floor(2^63 * x) overflows 32.64 if formed as product; taking
  top 63 fraction bits avoids it.
- **Provides gamma thresholds for Falcon-1024** (accepted 72.3% vs 8.5% with
  Falcon-512 thresholds). Gamma checks cost 14-18% keygen cycles.
- **Validation gap**: ePrint 2026/954 validator checks NTRU equation, Gram-
  Schmidt norm, ||(F,G)||_inf, seed stream, but not gamma. A key generator that
  skips gamma checks passes validation, yet 32.64 relies on gamma for integer
  ranges. Therefore validator or signer at key load must check gamma.
- **KAT limitation**: structural floor divergence for exact-integer centers is
  ~1/7100 per signature; a 1000-signature KAT set has ~87% chance of passing a
  binary64 signer against a pinned fixed-point chain. Recommends LTYZ25 fixes
  (round center in SamplerZ, force ||(g,-f)||_2 odd). Precision assurance must
  come from analysis of the pinned chain; KATs cannot check precision.
- **Open future work**: combine with c-fn-dsa-alt structure; 64-bit Type 2
  format; masking; KATs that every sufficiently precise implementation matches;
  identify precision amplifier at root target update (unexplored).

### 5. Bros, Celi, Ciadoux, Perlner. Black-box validation of Falcon key
generation under numerical instability. ePrint 2026/954.

- Validation procedure that accepts correct keys differing due to numerical
  instability, while checking NTRU equation, Gram-Schmidt norm,
  ||(F,G)||_inf <= 127, seed regeneration, and NTRUSolve agreement.
- Explicitly black-box; does not cover side channels. Does not mention gamma
  checks (confirmed by Halmans; we should verify in code).
- Code: https://github.com/usnistgov/falcon-validation

### 6. Pornin. A RAM-Efficient Implementation of Falcon. ePrint 2026/1915.
- Small-RAM structure (c-fn-dsa-alt); fixed-point variant c-fn-dsa-fx32.64
  later put 32.64 arithmetic on this structure.

### 7. Pornin. Improved (Again) Key Pair Generation for Falcon, BAT and Hawk.
ePrint 2025/1239.
- Constant-time, floating-point-free key generation (32.32 fixed point).

## Productive gaps for a solo, low-compute researcher

1. **Certificate-based precision/range assurance.** Existing work either
   measures precision empirically on samples (2431), proves a huge conditional
   model with undischarged alignment hypotheses (2902), or uses crude
   worst-case bounds (3113). KATs cannot check precision (2431 Section 5). A
   sound, proof-carrying analyzer that checks a pinned operation chain against
   a FIPS 206 specification would be directly useful and is feasible with
   symbolic/interval methods on 4 GB.
2. **Format equivalence theorem for 32.64 vs 64.64.** NIST's plan allows
   either format if signatures are identical for every input; Halmans states
   the condition ("same fraction bits, nothing overflows, same rounding") but
   no machine-checked end-to-end proof for a pinned chain exists.
3. **Gamma enforcement at validation/key load.** Demonstrate concretely that a
   key omitting gamma checks can pass 2026/954 validation yet break 32.64
   range/precision assumptions; propose and verify acceptance conditions.
4. **Branchless compiled-code constant-time verification** (explicit Hwang open
   problem). Higher engineering barrier; good second-stage/companion project.
5. **Key generation precision/range** for 32.32 FN-DSA (outside Garg/Hwang
   scope; validation gap above is one slice).

## Non-goals / avoid

- Reduced-parameter/toy cryptanalysis.
- Competing with AI labs on quantum/lattice asymptotic cryptanalysis.
- Physical side-channel lab work (no hardware lab).
- Re-proving ML-KEM/ML-DSA implementation correctness (crowded; AI-automated).
