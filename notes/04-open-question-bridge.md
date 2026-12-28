# Open question: the bridge between the 2026 fixed-point analyses

## The gap

- **Garg (2026/3113, Lemma 9)** bounds the absolute centre error delta_c
  entering SamplerZ in terms of stored fixed-point errors, without any
  key/signing-time tail checks. At delta_c = 2^-42.5 (n=512, Qs=2^64) its
  equal-allocation rule requires ~93 fractional bits on twiddle factors.
  With 64.64 (errors 2^-64) it predicts delta_c <= 2^-15.9 (n=512) and
  2^-11.9 (n=1024).
- **Hwang (2026/2902)** proves a 64.64 signer retains 126.28 / 248.78 bits
  (plain centre) and 126.70 / 253.53 bits (fractional centre), conditional on
  four code-alignment hypotheses.
- How can 64.64 work if the coarse worst-case centre error is 26-32 bits
  above Garg's requirement?

## What Hwang adds

Hwang's checked keys pass:

1. the four coefficient checks gamma_fg, gamma_hybrid, gamma_FG, gamma_root
   (ePrint 2026/1531 Algorithm 2), and
2. **three additional signing-time tail checks** on the actual tree/leaf
   perturbations:
   - delta_up <= D_n: leaf standard-deviation relative perturbation
     (D_n = 2^-57.95 at n=512, 2^-57.38 at n=1024),
   - mu_up <= M_n: weighted square sum of the tree-map perturbation
     (M_n = 2^-112.85 / 2^-110.64),
   - B_up <= B_n: weighted square sum of the rounding part of the leaf
     centre shift on the tail-cut event (B_n = 2^-73.16 / 2^-71.19; at the
     fractional centre 2^-82.22 / 2^-79.17).
   Keys failing these checks are rejected/retried at key generation.

Proposition 5.8 / Lemma 5.7 then convert these into worst-case bounds inside
the leaf-weighted Rényi argument; Corollaries I.82/I.86 prove the bit bounds
for *keys that pass the tail checks*. This conditioning is the missing piece
in the coarse Lemma 9 calculation.

## Candidate theorem to prove next

Let K be a key passing the seven checks above at centre c. Show a direct
numerical implication between the checked quantities (D_n, M_n, B_n,
gamma_root, ...) and a bound on the absolute centre error delta_c as it is
defined in Garg's Lemma 9, or show that the leaf-weighted argument is
strictly stronger by a quantified factor. Concretely:

- express W = sup_{z in S} sum_i (Delta_i / sigma_i)^2 in terms of the
  fixed-point operation errors at 64.64;
- bound max_i |Delta_i| <= sigma_max sqrt(W) and compare with Garg's
  delta_c budget;
- identify which of Hwang's three tail checks is responsible for each bit
  of the 26-32 bit gap (e.g., dropping check 2 leaves no security level per
  Hwang's abstract).

Outcome: a bridge theorem/report that explains how much of the 64.64
guarantee comes from the arithmetic format versus the extra key/tail checks,
and therefore which checks FIPS 206 must specify and validate. This is
directly relevant to NIST's plan to allow fixed-point-only FN-DSA with
key-generation checks chosen to support future signing procedures.
