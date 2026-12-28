#!/usr/bin/env python3
"""Exact-arithmetic audit of the fixed-point Falcon precision bound.

Reproduces Lemma 9 of Garg, ePrint 2026/3113:

  delta_c <= c_t * delta_t + c_z * delta_zeta + c_l * delta_ell

with gamma_root = 24, M_z = 363 n^2, M_t = 358.17 n^2, k = log2 n:

  c_t = (1 + gamma_root) * 2^(k - 1)
  c_z = ((1 + 3 gamma_root) / 6) * n^2 * M_z + n * M_t
  c_l = (38 / 7) * n^3

It also checks the paper's Table 4 (equal split of the delta_c budget across
the three stored-error terms) and reports what the coarse worst-case bound
predicts for f = 53, 64, 93, 98 fractional bits.

Run:
  .venv/bin/python src/precision_audit.py
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
import json
import math
from pathlib import Path


def log2_rational(x: Fraction) -> float:
    if x <= 0:
        raise ValueError("log2_rational requires a positive rational")
    return math.log2(x.numerator) - math.log2(x.denominator)


@dataclass(frozen=True)
class Lemma9Coefficients:
    n: int
    gamma_root: Fraction
    M_z: Fraction
    M_t: Fraction
    c_t: Fraction
    c_z: Fraction
    c_l: Fraction

    @classmethod
    def for_degree(cls, n: int) -> "Lemma9Coefficients":
        if n <= 0 or n & (n - 1):
            raise ValueError("n must be a positive power of two")
        gamma_root = Fraction(24)
        M_z = Fraction(363 * n * n)
        M_t = Fraction(35817, 100) * n * n
        k = n.bit_length() - 1
        c_t = (1 + gamma_root) * Fraction(2 ** (k - 1))
        c_z = ((1 + 3 * gamma_root) / 6) * n * n * M_z + n * M_t
        c_l = Fraction(38, 7) * n ** 3
        return cls(n, gamma_root, M_z, M_t, c_t, c_z, c_l)

    def bound(self, delta_t: Fraction, delta_zeta: Fraction, delta_ell: Fraction) -> Fraction:
        return self.c_t * delta_t + self.c_z * delta_zeta + self.c_l * delta_ell

    def equal_allocation(self, delta_c: Fraction) -> dict[str, Fraction]:
        third = delta_c / 3
        deltas = {
            "delta_t": third / self.c_t,
            "delta_zeta": third / self.c_z,
            "delta_ell": third / self.c_l,
        }
        bits = {k.removeprefix("delta_"): -log2_rational(v) for k, v in deltas.items()}
        return {"deltas": deltas, "bits": bits}


# Table 4 of Garg, ePrint 2026/3113:
# n, Qs = 2^q, loss bits, -log2(delta_c), and the paper's -log2 of the
# three tolerated stored errors.
TABLE4 = [
    (512, 64, 0.90, -42.5, 56.7, 92.2, 73.5),
    (512, 58, 0.86, -41.0, 55.2, 90.7, 72.0),
    (1024, 64, 0.99, -43.9, 59.1, 97.6, 77.9),
    (1024, 58, 0.92, -42.0, 57.3, 95.7, 76.1),
]


def main() -> None:
    root = Path(__file__).resolve().parent.parent
    out_dir = root / "artifacts"
    out_dir.mkdir(exist_ok=True)

    report: dict[str, object] = {"table4_reproduction": [], "format_predictions": []}
    print("Reproduction of Garg ePrint 2026/3113 Lemma 9 / Table 4")
    print("=" * 78)
    for n, q, loss, dc_exp, dt_e, dz_e, dl_e in TABLE4:
        coeff = Lemma9Coefficients.for_degree(n)
        # 2^-42.5 etc. is irrational; a rational approximation with ~80 bits
        # of precision is more than enough to determine 0.1-bit printed values.
        delta_c = Fraction(2.0 ** dc_exp).limit_denominator(1 << 80)
        bits = coeff.equal_allocation(delta_c)["bits"]
        pred = {
            "delta_t_bits": round(bits["t"], 1),
            "delta_zeta_bits": round(bits["zeta"], 1),
            "delta_ell_bits": round(bits["ell"], 1),
        }
        paper = {"delta_t_bits": dt_e, "delta_zeta_bits": dz_e, "delta_ell_bits": dl_e}
        max_diff = max(abs(pred[k] - paper[k]) for k in paper)
        assert max_diff <= 0.1 + 1e-9, (n, q, pred, paper)
        report["table4_reproduction"].append(
            {
                "n": n,
                "Qs_log2": q,
                "loss_bits": loss,
                "delta_c_log2": dc_exp,
                **pred,
                "paper": paper,
                "max_abs_diff_bits": round(max_diff, 3),
            }
        )
        print(
            f"n={n:4d} Qs=2^{q:<2d} delta_c=2^{dc_exp:<5}  "
            f"pred={pred['delta_t_bits']:5.1f}/{pred['delta_zeta_bits']:4.1f}/{pred['delta_ell_bits']:4.1f}  "
            f"paper={dt_e:4.1f}/{dz_e:4.1f}/{dl_e:4.1f}  maxdiff={max_diff:.2f}"
        )

    print()
    print("Coefficients and predictions for uniform fractional precision")
    print("=" * 78)
    for n in (512, 1024):
        coeff = Lemma9Coefficients.for_degree(n)
        print(
            f"n={n}: c_t={float(coeff.c_t):.3g} (log2 {log2_rational(coeff.c_t):.3f}), "
            f"c_z={float(coeff.c_z):.4g} (log2 {log2_rational(coeff.c_z):.3f}), "
            f"c_l={float(coeff.c_l):.4g} (log2 {log2_rational(coeff.c_l):.4f})"
        )
        for f in (53, 64, 93, 98):
            d = Fraction(1, 2**f)
            dc = coeff.bound(d, d, d)
            val = log2_rational(dc)
            report["format_predictions"].append(
                {"n": n, "fractional_bits": f, "delta_c_log2": round(val, 3)}
            )
            print(f"  all stored errors = 2^-{f}: delta_c <= 2^{val:.3f}")

    c512 = Lemma9Coefficients.for_degree(512)
    d53 = Fraction(1, 2**53)
    val53 = log2_rational(c512.bound(d53, d53, d53))
    assert abs(val53 - (-4.89)) < 0.02, val53
    report["check_53_bits"] = val53

    (out_dir / "precision_audit.json").write_text(json.dumps(report, indent=2) + "\n")
    print()
    print(f"wrote {out_dir / 'precision_audit.json'}")


if __name__ == "__main__":
    main()
