#!/usr/bin/env python3
"""Randomized bit-level check of Falcon-FxP-M4 fpr_inv and fpr_sqrt against
exact integer references over the checked diagonal and wider domains."""
from __future__ import annotations

import math
import random
import subprocess
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
EXE = HERE / "newton_check"
Q = 12289

def raw_from_real(D: Fraction) -> int:
    return (D * (1 << 64)).numerator // (D * (1 << 64)).denominator

def main() -> None:
    rng = random.Random(20261224)
    inputs: list[int] = []
    # Checked diagonal domains for Falcon-512 and 1024.
    for gamma_hyb in (Fraction(4), Fraction("6.53")):
        lo = Fraction(Q) / (gamma_hyb * gamma_hyb)
        hi = Fraction(Q) * gamma_hyb * gamma_hyb
        for _ in range(3000):
            # log-uniform plus uniform samples
            t = Fraction(rng.randrange(1 << 20), 1 << 20)
            if rng.random() < 0.5:
                # bracket via lower/upper geometric-ish grid
                D = lo + (hi - lo) * t
            else:
                D = lo + (hi - lo) * (t * t)
            inputs.append(raw_from_real(D))
        for D in (lo, hi, lo * Fraction(10001, 10000), hi * Fraction(9999, 10000)):
            inputs.append(raw_from_real(D))
    # Wider positive domain and boundary values around powers of two.
    for k in range(1, 31):
        for delta in (-2, -1, 0, 1, 2):
            D = Fraction(2) ** k + delta
            if D > 0:
                inputs.append(raw_from_real(D))
    for _ in range(8000):
        # random real in [4, 2^31)
        D = Fraction(rng.randrange(4 * (1 << 20), (1 << 31) * (1 << 20)), 1 << 20)
        inputs.append(raw_from_real(D))
    inputs.extend([1 << 64, (1 << 64) + 1, (1 << 64) + 2,
                   (1 << 95) - 1])
    inputs = sorted(set(x for x in inputs if (1 << 64) <= x < (1 << 95)))
    # Pair each positive x with numerators a in the tree quotient domain:
    # inner nodes have |a| < x; the root has |a| < gamma_root*x (<=32*x).
    pairs = []
    for x in inputs:
        a_vals = []
        for _ in range(4):
            # inner-quotient domain: |a| < x
            num = rng.randrange(-(1 << 20), 1 << 20)
            a_vals.append((x * num) // (1 << 20))
        for _ in range(4):
            # root-quotient domain: |a| < 32*x
            num = rng.randrange(-32 * (1 << 20), 32 * (1 << 20))
            a_vals.append((x * num) // (1 << 20))
        # wider arbitrary signed 96-bit numerators, including extremes
        for _ in range(4):
            a_vals.append(rng.randrange(-(1 << 95), 1 << 95))
        a_vals.extend([(1 << 95) - 1, -(1 << 95) + 1, 1 << 94, -(1 << 94),
                       0, 1, -1])
        for a in a_vals:
            if -(1 << 95) <= a < (1 << 95):
                pairs.append((a, x))
    def hex96(v: int) -> str:
        return f"{v % (1 << 96):024x}"
    text = "\n".join(f"{hex96(a)} {x:024x}" for a, x in pairs) + "\nEND\n"
    proc = subprocess.run([str(EXE)], input=text, text=True, capture_output=True, check=True)
    lines = proc.stdout.strip().splitlines()
    assert len(lines) == len(pairs), (len(lines), len(pairs))
    bad_inv = []
    bad_sqrt = []
    bad_mulrec = []
    seen_x = set()
    max_inv_err = 0
    max_sqrt_err = 0
    for (a, x), line in zip(pairs, lines):
        if not line.strip():
            continue
        inv_hex, sqrt_hex, mulrec_hex = line.split()
        inv = int(inv_hex, 16)
        sq = int(sqrt_hex, 16)
        mr = int(mulrec_hex, 16)
        if mr >= (1 << 95):
            mr -= (1 << 96)
        if x not in seen_x:
            seen_x.add(x)
            # Reciprocal contract: |out - 2^128/x| <= 1 raw ULP.
            num = 1 << 128
            if not ((inv - 1) * x <= num <= (inv + 1) * x):
                bad_inv.append((x, inv))
            # sqrt contract: |out - sqrt(x*2^64)| <= 2
            N = x << 64
            lo2 = max(0, sq - 2)
            if not (lo2 * lo2 <= N <= (sq + 2) * (sq + 2)):
                bad_sqrt.append((x, sq))
        # Fused multiply-reciprocal contract from ePrint 2026/2431 Section
        # 3.4: reciprocal has relative error <= 2^-65.3; each consumer rounds
        # once. We test a conservative contract:
        #   if |a| < x (result < 1): |out - a*2^64/x| <= 1 raw ULP;
        #   otherwise relative error <= 2^-63 plus 1 raw ULP.
        num = a << 64
        diff = abs(mr * x - num)
        if abs(a) < x:
            if diff > x:
                bad_mulrec.append((a, x, mr, "small"))
        else:
            # 2^63 * diff <= 2^63 * x + |num|  (<= 1 ULP + 2^-63 relative)
            if (diff << 63) > (x << 63) + abs(num):
                bad_mulrec.append((a, x, mr, "relative"))
    print(f"tested {len(inputs)} x values and {len(pairs)} (a,x) pairs")
    print(f"reciprocal contract failures: {len(bad_inv)}")
    print(f"sqrt contract failures: {len(bad_sqrt)}")
    print(f"fused mul-reciprocal contract failures: {len(bad_mulrec)}")
    if bad_inv:
        print("first reciprocal failure:", bad_inv[0])
    if bad_sqrt:
        print("first sqrt failure:", bad_sqrt[0])
    if bad_mulrec:
        print("first fused mul-recip failure:", bad_mulrec[0])
    assert not bad_inv and not bad_sqrt and not bad_mulrec

if __name__ == "__main__":
    main()
