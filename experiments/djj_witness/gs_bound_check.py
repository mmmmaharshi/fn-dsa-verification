#!/usr/bin/env python3
"""Check the validator Gram-Schmidt sum formula and the pointwise Djj bound
on a real Falcon-512 key and on the small-rt3 near-miss pair."""
import cmath
import json
import math
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
Q = 12289
B = 16823
S = 1 << 64


def parse_key(path):
    out = {}
    for line in Path(path).read_text().splitlines():
        parts = line.split()
        if parts and parts[0] in ("f", "g", "F", "G"):
            out[parts[0]] = [int(x) for x in parts[1:]]
    return out


def eval_terms(f, g, n):
    zeta = [cmath.exp(1j * (2 * k + 1) * math.pi / n) for k in range(n)]
    # Horner evaluation for every root; n=512 is small enough.
    terms = []
    for z in zeta:
        fv = 0j
        for c in reversed(f):
            fv = fv * z + c
        gv = 0j
        for c in reversed(g):
            gv = gv * z + c
        rt3 = abs(fv) ** 2 + abs(gv) ** 2
        terms.append((Q * Q) / rt3)
    return terms


def summarize(f, g, n):
    terms = eval_terms(f, g, n)
    t = sum(terms) / n
    mx = max(terms)
    return {
        "n": n,
        "validator_gs_avg": t,
        "validator_passes_16823": t <= B,
        "max_q2_over_rt3": mx,
        "per_root_bound_n_times_16823": n * B,
        "per_root_bound_holds": mx <= n * B,
        "raw_djj_observed_upper_log2": math.log2(mx) + 64.0,
        "raw_djj_validator_bound_log2": math.log2(n * B) + 64.0,
        "below_2_95": (n * B) * S < (1 << 95),
    }


def main():
    key = parse_key(ROOT / "code" / "falcon-validation" / "heatmap_key_512.txt")
    real_key = summarize(key["f"], key["g"], 512)
    out = {"real_falcon512_key": real_key}
    near = ROOT / "artifacts" / "djj_witness_nearmiss.json"
    if near.exists():
        d = json.loads(near.read_text())
        out["small_rt3_nearmiss"] = summarize(
            d["f"] + [0] * (d["n"] - len(d["f"])),
            d["g"] + [0] * (d["n"] - len(d["g"])),
            d["n"],
        )
    (ROOT / "artifacts" / "djj_gs_bound_check.json").write_text(
        json.dumps(out, indent=2) + "\n"
    )
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
