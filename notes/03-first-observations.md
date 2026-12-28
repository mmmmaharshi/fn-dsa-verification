# First observations (2026-12-24)

## 1. Exact reproduction of Garg's Lemma 9 / Table 4

`src/precision_audit.py` reproduces all four rows of Table 4 of ePrint
2026/3113 with exact rational arithmetic:

```
n= 512 Qs=2^64 delta_c=2^-42.5  pred= 56.7/92.2/73.5  paper=56.7/92.2/73.5
n= 512 Qs=2^58 delta_c=2^-41.0  pred= 55.2/90.7/72.0  paper=55.2/90.7/72.0
n=1024 Qs=2^64 delta_c=2^-43.9  pred= 59.1/97.6/77.9  paper=59.1/97.6/77.9
n=1024 Qs=2^58 delta_c=2^-42.0  pred= 57.2/95.7/76.0  paper=57.3/95.7/76.1
```

The table rule is exactly: split the centre-error budget delta_c equally
between the three stored-error terms (delta_t, delta_zeta, delta_ell) in
Lemma 9's inequality and round the required fractional bits to one decimal.
The only discrepancy is 0.1 bit (rounding/truncation of the printed delta_c),
within the precision implied by the 2^-42.0 entry.

Coefficients for n = 512:
- c_t = 6.4e3 (log2 12.644) for the root target error
- c_z = 3.035e14 (log2 48.109) for the twiddle factors
- c_l = 7.286e8 (log2 29.441) for the tree values

At n = 1024: c_t = 1.28e4 (log2 13.644), c_z = 4.856e15 (log2 52.109),
c_l = 5.829e9 (log2 32.441).

## 2. The 93-bit vs 64.64 gap is real and needs a bridge proof

Using Garg's Lemma 9 with the coarse constants, uniform 64.64 storage
(delta_t = delta_zeta = delta_ell = 2^-64) yields:
- n=512: delta_c <= 2^-15.891
- n=1024: delta_c <= 2^-11.891

That misses the stated requirement delta_c <= 2^-42.5 (n=512) / 2^-43.9
(n=1024) by 26.6 / 32.0 bits.  Yet Hwang's ePrint 2026/2902 proves a 64.64
fixed-point signer retains 126.28 / 248.78 bits (plain center) and
126.70 / 253.53 bits (fractional center), with a 781-page machine-checked
analysis under four code-alignment hypotheses.

This is not necessarily a contradiction: Hwang's analysis uses checked keys
and signing-time tail checks with key-dependent thresholds
(M_n, D_n, B_n ~ 2^-113, 2^-58, 2^-73 at n=512) and a leaf-weighted Rényi
argument. The two papers do not provide a quantitative bridge between
Garg's absolute centre-error statement and Hwang's leaf-perturbation
thresholds.  Open question worth attacking: derive a clean bridge theorem
showing exactly which key/tail checks reduce the coarse Lemma 9 bound to
the fine 64.64 result, or find a parameter regime where the bridge fails.

## 3. Exact reproduction of fixed-point key/target budgets

`src/range_audit.py` reproduces:
- Table 1/2 gamma-induced m budgets (m means |x| < 2^m):
  - Falcon-512 (gamma_fg=255, gamma_hybrid=4, gamma_FG=3500, gamma_root=24):
    f/g = 8, F/G = 12, G00 = 17 (aligned 18), G10 = 21, L10root = 5, Djj = 18.
  - Falcon-1024 tuple B (256, 6.53, 7365, 32):
    f/g = 8, F/G = 13, G00 = 17 (aligned 19), G10 = 22, L10root = 5, Djj = 19.
- Section 3.1 target orders:
  - n=512, gamma_FG=3500: multiply-first m=35 (overflows 32.64),
    scale-first m=23, coefficient-domain m=21.
  - n=1024, gamma_FG=7365: multiply-first m=37, scale-first m=24,
    coefficient-domain m=23.
- The scale-first order's extra budget over coefficient-domain comes from
  materialising c_hat of magnitude <= n(q-1) (m=23/24). This explains the
  2-bit (512) / 1-bit (1024) gap in Section 3.1.

These are exact rational calculations; they can serve as the first
target-order certificate and a template for a full operation-DAG range
analyzer.

## 4. Lean 4 starter checked

`lean/FixedPoint/Basic.lean` builds with Lean 4.36.0 and no Mathlib.
Proved:
- `roundTiesUp_error`: ties-up multiplication rounding has integer error
  at most 2^(f-1) (i.e. at most 1/2 ULP in the scaled representation).
- `mulQ_error_64`: for Q*.64, |mulQ X Y * 2^64 - X*Y| <= 2^63.
- `toSigned_of_representable`: signed w-bit wrap leaves any representable
  integer unchanged.
- `mulQ_agree_width` and `fn_dsa_32_64_vs_64_64`: if the rounded product is
  representable in 96-bit (32.64) and 128-bit (64.64) formats, both widths
  return the same integer as unbounded arithmetic.

This is a small but machine-checked foundation for the format-equivalence
theorem, not a toy experiment: the next step is to extend the same
development to the full pinned operation chain and to an aggressive
range-safety certificate.

## 5. Validation / key-load gap (to test experimentally)

ePrint 2026/954's black-box validation checks the NTRU equation, Gram-Schmidt
norm, ||(F,G)||_inf <= 127, seed regeneration and NTRUSolve agreement, but not
the gamma thresholds. ePrint 2026/2431 states that a key generator skipping
gamma checks passes this validator, while 32.64 range safety relies on gamma.
`Falcon-FxP-M4` has `FNDSA_KGEN_GAMMA` as a compile-time knob. We built it
with `GAMMA=0` (gcc): it compiles cleanly and **passes the entire
`test_fndsa` suite including its KAT-hash check** (exit 0, log in
`artifacts/test_Falcon_FxP_M4_gamma0.log`). A grep of the public NIST
`falcon-validation` Python code (`code/falcon-validation`) finds no gamma /
alpha_hybrid threshold checks. Thus both the local KAT suite and the
published validation path can accept gamma-skipping behaviour; the next step
is to generate keys with it disabled, run the NIST validation logic, and
measure the resulting 32.64 range/precision violations.

## Commands run

- Builds with gcc:
  - `fixed-point-c`: `make CC=gcc LD=gcc CFLAGS='... -DFALCON_FPR_MODE=2'`
  - `c-fn-dsa-fx32.64`: `make CC=gcc LD=gcc`
  - `Falcon-FxP-M4`: `make CC=gcc BACKEND=fxp32.64 test_fndsa`
- All three self-test binaries exited 0; logs in `artifacts/`.
- Lean: `PATH=~/.elan/toolchains/leanprover--lean4---v4.36.0/bin:$PATH lake build`
  -> "Build completed successfully".
