#!/usr/bin/env python3
"""Targeted boundary sweep for the Newton reciprocal/sqrt/fused contracts.

Tests dense neighborhoods around domain endpoints and every power of two
in [2^64, 2^95), plus random points, using exact integer checks.
"""
from __future__ import annotations

import random
import subprocess
from pathlib import Path

HERE = Path(__file__).resolve().parent
EXE = HERE / "newton_check"
OUT = HERE.parents[1] / "artifacts" / "newton_sweep.log"
LO = 1 << 64
HI = 1 << 95


def check_chunk(pairs):
    text = "\n".join(f"{a % (1 << 96):024x} {x:024x}" for a, x in pairs) + "\nEND\n"
    out = subprocess.check_output([str(EXE)], input=text, text=True).strip().splitlines()
    assert len(out) == len(pairs)
    bad_inv = bad_sqrt = bad_mr = 0
    first = None
    for (a, x), line in zip(pairs, out):
        inv_s, sq_s, mr_s = line.split()
        inv = int(inv_s, 16); sq = int(sq_s, 16); mr = int(mr_s, 16)
        if mr >= (1 << 95):
            mr -= 1 << 96
        if not ((inv - 1) * x <= (1 << 128) <= (inv + 1) * x):
            bad_inv += 1
            if first is None:
                first = ("recip", a, x, inv)
        N = x << 64
        if not ((max(0, sq - 2)) ** 2 <= N <= (sq + 2) ** 2):
            bad_sqrt += 1
            if first is None:
                first = ("sqrt", a, x, sq)
        num = a << 64
        diff = abs(mr * x - num)
        if abs(a) < x:
            if diff > x:
                bad_mr += 1
                if first is None:
                    first = ("mulrecip-small", a, x, mr)
        else:
            if (diff << 63) > (x << 63) + abs(num):
                bad_mr += 1
                if first is None:
                    first = ("mulrecip-rel", a, x, mr)
    return len(pairs), bad_inv, bad_sqrt, bad_mr, first


def main() -> None:
    rng = random.Random(20261224)
    xs: list[int] = []
    # dense neighborhoods at both domain endpoints (200k each)
    xs.extend(LO + d for d in range(200000))
    xs.extend(HI - d for d in range(1, 200001))
    # every power-of-two neighborhood
    for k in range(64, 96):
        base = 1 << k
        for d in range(-200, 201):
            x = base + d
            if LO <= x < HI:
                xs.append(x)
    # random interior points
    xs.extend(rng.randrange(LO, HI) for _ in range(100000))
    pairs = []
    for i, x in enumerate(xs):
        if i % 4 == 0:
            a = rng.randrange(-(1 << 95), 1 << 95)
        elif i % 4 == 1:
            a = x // 3
        elif i % 4 == 2:
            a = -x // 5
        else:
            a = 0
        pairs.append((a, x))
    totals = [0, 0, 0, 0]
    first = None
    B = 20000
    for i in range(0, len(pairs), B):
        n, bi, bs, bm, f = check_chunk(pairs[i:i+B])
        totals[0] += n; totals[1] += bi; totals[2] += bs; totals[3] += bm
        if first is None and f is not None:
            first = f
    msg = (f"tested {totals[0]} boundary pairs: reciprocal_fail={totals[1]} "
           f"sqrt_fail={totals[2]} fused_fail={totals[3]} first={first}\n")
    OUT.write_text(msg)
    print(msg.strip())
    assert totals[1] == 0 and totals[2] == 0 and totals[3] == 0


if __name__ == "__main__":
    main()
