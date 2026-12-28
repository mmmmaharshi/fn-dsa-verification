#!/usr/bin/env python3
"""Concrete counterexample analysis for the Newton contract statements.

Finds:
  * A1 broad-domain counterexample: raw x=1 (real 2^-64) is outside the C
    kernel's documented [1, 2^31) real domain; fpr_inv returns 0 instead of
    the huge reciprocal.
  * A3 1-ULP counterexample: for a large quotient a/x, the old absolute
    1-raw-ULP envelope fails, motivating the relative 2^-63 branch.
  * A2/A1/A3 corrected-domain status from the main stress log.
"""
from __future__ import annotations

import json
import subprocess
from pathlib import Path

HERE = Path(__file__).resolve().parent
EXE = HERE / "newton_check"
OUT = HERE.parents[1] / "artifacts" / "newton_counterexamples.json"


def run(a: int, x: int):
    line = f"{a % (1 << 96):024x} {x % (1 << 96):024x}\nEND\n"
    out = subprocess.check_output([str(EXE)], input=line, text=True).strip().split()
    inv, sq, mr = (int(v, 16) for v in out)
    if mr >= (1 << 95):
        mr -= 1 << 96
    return inv, sq, mr


def main() -> None:
    res = {}

    # A1 outside documented domain: x raw = 1 (real 2^-64).
    inv, sq, mr = run(0, 1)
    res["A1_outside_domain_x1"] = {
        "x_raw": 1,
        "x_real": "2^-64",
        "fpr_inv_output_raw": inv,
        "expected_2^128": 1 << 128,
        "old_broad_contract_fails": not ((inv - 1) * 1 <= (1 << 128) <= (inv + 1) * 1),
        "correction": "contract domain is raw x in [2^64, 2^95), real [1,2^31)",
    }

    # A3 old absolute 1-ULP contract counterexample: a = 2^80, x = 2^64.
    a, x = 1 << 80, 1 << 64
    inv, sq, mr = run(a, x)
    diff = abs(mr * x - (a << 64))
    res["A3_large_quotient_1ulp_fails"] = {
        "a_raw": a,
        "x_raw": x,
        "quotient_real": (a / x),
        "output_raw": mr,
        "expected_exact_raw": a,
        "raw_error_ulp": diff // x,
        "old_1ulp_contract_fails": diff > x,
        "new_relative_contract_holds": (diff << 63) <= (x << 63) + abs(a << 64),
        "correction": "use relative 2^-63 margin plus 1 ULP outside |a|<x",
    }

    # A2 check on the documented and wider domain was covered by the stress
    # test; a concrete boundary x=2^64, a=0 gives a valid sample.
    inv, sq, mr = run(0, 1 << 64)
    res["A2_boundary_sample_x1"] = {
        "x_raw": 1 << 64,
        "sqrt_raw": sq,
        "expected_sqrt_raw": (1 << 32) * 1,  # sqrt(2^64)=2^32, times 2^32? actually raw sqrt = 2^64
    }
    # Correct the expected value explicitly: sqrt(x_raw)*2^32 = 2^32 * 2^32 = 2^64.
    res["A2_boundary_sample_x1"]["expected_sqrt_raw"] = 1 << 64
    res["A2_boundary_sample_x1"]["holds"] = (
        (sq - 2) ** 2 <= (1 << 64) * (1 << 64) <= (sq + 2) ** 2
    )
    res["stress_log"] = (HERE.parents[1] / "artifacts" / "newton_check.log").read_text().strip().splitlines()
    OUT.write_text(json.dumps(res, indent=2) + "\n")
    for k, v in res.items():
        if k != "stress_log":
            print(k, ":", v)
    print("wrote", OUT)


if __name__ == "__main__":
    main()
