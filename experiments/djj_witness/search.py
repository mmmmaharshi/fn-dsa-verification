#!/usr/bin/env python3
"""Search for an explicit coefficient pair (f,g) with GS norm in range and
small rt3 = |f(zeta)|^2 + |g(zeta)|^2 at a 512-th root of x^n+1.

f is fixed to (x-1)^8, whose squared coefficient norm is binomial(16,8)=12870.
g is 1 + (x-1) q mod (x^n+1) with q_i in {0,1}.  A small NTRU solution (F,G)
for such a pair would give a Djj overflow witness; finding (F,G) is separate.
"""
from __future__ import annotations

import cmath
import json
import math
import random
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
OUT = ROOT / "artifacts" / "djj_witness_candidate.json"


def binom_row(k: int) -> list[int]:
    return [math.comb(k, i) * (-1) ** (k - i) for i in range(k + 1)]


def make_g(qbits: list[int], n: int) -> list[int]:
    g = [0] * n
    for i in range(n):
        prev = qbits[i - 1] if i > 0 else 0
        g[i] = prev - qbits[i]
    g[0] -= qbits[n - 1]
    g[0] += 1
    return g


def eval_poly(coeff: list[int], z: complex) -> complex:
    s = 0j
    for c in reversed(coeff):
        s = s * z + c
    return s


def search(n: int, gamma_fg: float = 1.17) -> dict:
    f = binom_row(8)
    f_norm2 = sum(x * x for x in f)
    q = 12289
    lo = math.ceil(q / (gamma_fg ** 2))
    hi = math.floor((gamma_fg ** 2) * q)
    zeta = cmath.exp(1j * math.pi / n)
    rng = random.Random(1)
    best = None
    for seed in range(1, 20000):
        # deterministic per-seed q bits
        r = random.Random(seed)
        qbits = [r.randint(0, 1) for _ in range(n)]
        g = make_g(qbits, n)
        g_norm2 = sum(x * x for x in g)
        b1sq = f_norm2 + g_norm2
        if not (lo <= b1sq <= hi):
            continue
        if q * q > hi * b1sq:
            continue
        fv = eval_poly(f, zeta)
        gv = eval_poly(g, zeta)
        rt3 = abs(fv) ** 2 + abs(gv) ** 2
        if best is None or rt3 < best["rt3"]:
            best = {
                "n": n,
                "seed": seed,
                "f": f,
                "g": g,
                "qbits": qbits,
                "b1sq": b1sq,
                "f_norm2": f_norm2,
                "g_norm2": g_norm2,
                "abs_f_zeta": abs(fv),
                "abs_g_zeta": abs(gv),
                "rt3": rt3,
                "djj_overflow_threshold": q * q / (1 << 31),
                "rt3_below_overflow_threshold": rt3 < q * q / (1 << 31),
                "djj_upper_real": (q * q) / rt3,
                "djj_upper_raw_log2": math.log2((q * q) / rt3) + 64.0,
                "gs_b1sq_in_range": lo <= b1sq <= hi,
            }
            if rt3 < 1e-3:
                break
    assert best is not None, "no candidate found"
    return best


def main() -> None:
    result = search(512)
    OUT.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({k: v for k, v in result.items() if k not in ("f", "g", "qbits")}, indent=2))
    print(f"wrote {OUT}")


if __name__ == "__main__":
    main()
