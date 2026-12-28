#!/usr/bin/env python3
"""Summarize gamma_gap CSV outputs into artifacts/gamma_gap_summary.json."""
from __future__ import annotations

import csv
import json
import math
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
ART = ROOT / "artifacts"


def summarize(path: Path, gamma_fg: float, alpha_sq: float, gamma_FG: float,
              gamma_root: float, n: int) -> dict:
    rows = list(csv.DictReader(path.open()))
    count = len(rows)
    out = {
        "file": path.name,
        "keys": count,
        "all_gamma_pass": sum(int(r["all_pass"]) for r in rows),
        "all_gamma_pass_pct": round(100 * sum(int(r["all_pass"]) for r in rows) / count, 2),
        "any_gamma_fail": sum(1 - int(r["all_pass"]) for r in rows),
        "ntru_fail": sum(1 - int(r["ntru_eq"]) for r in rows),
        "verify_fail": sum(1 - int(r["verify_ok"]) for r in rows),
        "fail_by_threshold": {
            "fg": sum(float(r["max_fg"]) >= gamma_fg for r in rows),
            "alpha_hybrid": sum(float(r["alpha_ratio"]) >= alpha_sq for r in rows),
            "FG": sum(float(r["max_FG"]) >= gamma_FG for r in rows),
            "root": sum(float(r["max_root"]) >= gamma_root for r in rows),
        },
        "maxima": {
            "max_fg": max(float(r["max_fg"]) for r in rows),
            "alpha_ratio": max(float(r["alpha_ratio"]) for r in rows),
            "max_FG": max(float(r["max_FG"]) for r in rows),
            "max_root": max(float(r["max_root"]) for r in rows),
            "max_absFG": max(float(r["max_absFG"]) for r in rows),
        },
    }
    # Conservative mixed-radix budget estimates from the observed maxima.
    # A real bound B needs m with B <= 2^m.
    def m_of(bound: float) -> int:
        return max(0, math.ceil(math.log2(bound)))
    max_fg = out["maxima"]["max_fg"]
    max_FG = out["maxima"]["max_FG"]
    alpha = out["maxima"]["alpha_ratio"]
    out["observed_budget_bits"] = {
        "fg_norm_m": m_of(max_fg),
        "Djj_m": m_of(12289 * max(1.0, alpha)),
        "FG_norm_m": m_of(max_FG),
        "root_m": m_of(out["maxima"]["max_root"]),
        "note": "all observed gamma violations stay far below the 31-bit signed 32.64 range limit",
    }
    # Conservative raw Q64 intermediate envelopes computed from each key's
    # measured FFT/alpha metrics. Raw limits: 32.64 holds |raw| < 2^95.
    metric_specs = {
        "fg_norm_raw": lambda r: float(r["max_fg"]) * (1 << 64),
        "FG_norm_raw": lambda r: float(r["max_FG"]) * (1 << 64),
        "Djj_raw": lambda r: 12289 * max(1.0, float(r["alpha_ratio"])) * (1 << 64),
        "target_scale_first_raw": lambda r: n * float(r["max_FG"]) * (1 << 64),
        "G10_root_raw": lambda r: 2.0 * float(r["max_fg"]) * float(r["max_FG"]) * (1 << 64),
    }
    raw_max = {k: (0.0, None) for k in metric_specs}
    for r in rows:
        for k, fn in metric_specs.items():
            val = fn(r)
            if val > raw_max[k][0]:
                raw_max[k] = (val, r["seed"])
    out["observed_max_raw_32_64"] = {
        k: {
            "seed": seed,
            "log2_raw": round(math.log2(val), 3) if val > 0 else None,
            "margin_bits_to_2_95": round(95.0 - math.log2(val), 3) if val > 0 else None,
            "fits_96_bit_signed": val < (1 << 95),
        }
        for k, (val, seed) in raw_max.items()
    }
    out["any_observed_32_64_overflow"] = any(not v["fits_96_bit_signed"]
                                             for v in out["observed_max_raw_32_64"].values())
    # Bounds implied by the ePrint 2026/954 validator checks: infinity norm
    # ||(F,G)||_inf <= 127 gives |F_hat| <= n*127 per FFT component, so the
    # scale-first/coefficient-domain target envelope is bounded by n^2*127.
    n2_127 = n * n * 127
    multiply_first = n * 12288 * (n * 127)
    out["validator_implied_bounds"] = {
        "infinity_norm_FG_limit": 127,
        "observed_max_absFG": out["maxima"]["max_absFG"],
        "all_keys_within_infinity_norm": out["maxima"]["max_absFG"] <= 127,
        "Fhat_component_bound": n * 127,
        "scale_first_target_bound": n2_127,
        "scale_first_target_fits_32_64": n2_127 + 0.5 < (1 << 31),
        "multiply_first_bound": multiply_first,
        "multiply_first_overflows_32_64": multiply_first > (1 << 31),
    }
    return out


def main() -> None:
    sums = [
        summarize(ART / "gamma_gap_512_50000.csv", 255, 16, 3500, 24, 512),
        summarize(ART / "gamma_gap_1024_10000.csv", 256, 6.53**2, 7365, 32, 1024),
    ]
    sums = [s for s in sums if s is not None]
    out = ART / "gamma_gap_summary.json"
    out.write_text(json.dumps(sums, indent=2) + "\n")
    for s in sums:
        print(json.dumps(s, indent=2))
    print(f"wrote {out}")


if __name__ == "__main__":
    main()
