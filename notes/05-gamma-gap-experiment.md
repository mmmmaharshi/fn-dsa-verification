# Gamma-validation gap experiment (2026-12-24)

## Setup

- Built a copy of `Falcon-FxP-M4` (`experiments/gamma_gap/tree`) with
  `BACKEND=fxp32.64 GAMMA=0`, disabling the four key-generation gamma checks.
- `experiments/gamma_gap/gamma_gap.c` generates unfiltered keys from
  deterministic seeds, decodes `(f,g,F)`, reconstructs `G`, verifies the NTRU
  equation `f*G - g*F = q`, evaluates the four gamma checks using copies of
  the check routines from `kgen_ntru.c` (GAMMA=1), signs a message with the
  same gamma-off 32.64 signer, and verifies the signature.
- No changes were made to the upstream implementation directories.

## Results

### Falcon-512 (n=512, gamma tuple 255 / 4 / 3500 / 24)

50,000 unfiltered keys (expanded from 10,000):
- 33,005/50,000 (66.01%) pass all four gamma checks; 16,995 keys (33.99%)
  fail at least one.
- Failure counts: `gamma_fg` 6,688, `alpha_hybrid` 11,299, `gamma_FG` 694,
  `gamma_root` 12.
- All 50,000 keys pass the NTRU equation check and produce verified
  signatures with the 32.64 signer.
- Extremes observed: max `|f_hat|,|g_hat|` = 347.35 (threshold 255),
  max `alpha_hybrid^2` ratio = 54.46 (threshold 16),
  max `|F_hat|,|G_hat|` = 5,576.99 (threshold 3,500),
  max root norm = 25.50 (threshold 24), max `||(F,G)||_inf = 127`.
- Acceptance rate 66.01%, matching the 66.0% reported in ePrint 2026/2431.

### Falcon-1024 (n=1024, tuple B 256 / 6.53 / 7365 / 32)

10,000 unfiltered keys (expanded from 2,000):
- 7,194/10,000 (71.94%) pass all four checks; 2,806 keys (28.06%) fail at
  least one.
- All 10,000 pass the NTRU equation and verify after 32.64 signing.
- Extremes: max `||f_hat,g_hat||` = 388.03 (threshold 256), max
  `alpha_hybrid^2` ratio = 75.10 (threshold 42.64), max
  `||F_hat,G_hat||` = 8,263.19 (threshold 7,365), max root norm = 36.31
  (threshold 32), max `||(F,G)||_inf = 127`.
- Acceptance rate 71.94%, matching the 72.3% reported in ePrint 2026/2431.

### Maximum raw 32.64 intermediate envelopes (from measured per-key metrics)

For each key we computed conservative raw Q64 envelopes for key and signing
intermediates: `fg_norm_raw`, `FG_norm_raw`, `Djj_raw`, scale-first
`target_raw = n*max_FG*2^64`, and `G10_root_raw = 2*max_fg*max_FG*2^64`.
Across all 50,000 Falcon-512 keys and 10,000 Falcon-1024 keys, the largest raw
envelope was 2^87.01 (Falcon-1024 target, key `gap-10-9074`), leaving at least
7.99 bits of margin below the signed 96-bit boundary 2^95. No observed key
breaks the 32.64 representation. The smallest margin was 7.99 bits; all
envelopes are recorded in `artifacts/gamma_gap_summary.json`.

### Interpretation / nuance

- This confirms the validation gap: a gamma-skipping key generator passes
  NTRU / key-integrity checks and signs/verifies, while about 27-33% of its
  keys would be rejected by the gamma checks. The public NIST
  `falcon-validation` Python code has no gamma/alpha_hybrid checks, so
  gamma-nonconforming keys are not caught by the published validation logic.
- Caveat: no sampled key produced a 32.64 overflow. Tight gamma budgets are
  m<=21-23, while 32.64 has 31 integer bits, so the 10-bit headroom absorbs
  typical gamma violations. The experiment demonstrates a
  conformance/assurance gap: the validator cannot enforce the formal range
  hypothesis. Actual overflow needs a constructed extreme or malformed key,
  not a random unfiltered key.
- Validator-implied target bound: all 60,000 keys have
  `||(F,G)||_inf <= 127`. By the triangle inequality this gives
  `|F_hat| <= 127*n` at every FFT component, so the
  scale-first/coefficient-domain target envelope is at most `127*n^2`
  (33,292,288 for n=512; 133,169,152 for n=1024), well below `2^31`.
  `artifacts/gamma_gap_summary.json` records these validator-implied bounds
  and confirms all sampled keys stay inside the infinity-norm check. The
  multiply-first order still overflows under the same bound. The Lean
  theorems are in `FixedPoint/GammaBoundary.lean`.
- Validator root/Djj follow-up: `ValidatorRootBound.lean` uses the NTRU
  determinant identity `q^2 <= (|f_hat|^2+|g_hat|^2)(|F_hat|^2+|G_hat|^2)`
  to prove the root raw value fits 32.64 under the validator checks
  (`validator_root_fits_512/1024`). The infinity-norm-only Djj bound still
  exceeds `2^95` (`validator_djj_bound_exceeds_512/1024`), but the validator
  also checks the Gram-Schmidt average computed by `check_ortho_norm` from
  `(f,g)`: the average of `q^2/rt3_k` over the n roots is at most
  `16823`. Therefore every root term is at most `n*16823`, so
  `Djj_raw = q^2*2^64/rt3_k <= n*16823*2^64 < 2^95` at both FIPS degrees
  without reducedness or the gamma_hybrid lower check.
  `ValidatorDjjGS.lean` formalizes this ordered-field implication
  (`validator_gs_512_implies_djj`, `validator_gs_1024_implies_djj`, and
  integer scaled corollaries). `artifacts/djj_gs_bound_check.json` checks
  the formula on a real Falcon-512 key: GS average `15151.68 <= 16823`,
  max `q^2/rt3=103689.63 <= 8613376`, observed raw Djj upper `2^80.66`
  and validator bound `2^87.04`, both below `2^95`. The small-`rt3`
  near-miss pair has GS average `9.20e6`, so it is rejected by the
  validator Gram-Schmidt check.

## Reproduce

```sh
cd ~/Desktop/fn-dsa-verification/experiments/gamma_gap
# existing 10,000 + four offset chunks of 10,000 = 50,000 Falcon-512 keys
./gamma_gap 9 10000 > ../../artifacts/gamma_gap_512_10000.csv
for off in 10000 20000 30000 40000; do
  ./gamma_gap 9 10000 $off
done
# existing 2,000 + four offset chunks of 2,000 = 10,000 Falcon-1024 keys
./gamma_gap 10 2000 > ../../artifacts/gamma_gap_1024_2000.csv
for off in 2000 4000 6000 8000; do
  ./gamma_gap 10 2000 $off
done
../../.venv/bin/python analyze.py
```

Logs/CSVs: `artifacts/gamma_gap_*.csv`, `artifacts/gamma_gap_summary.json`.
