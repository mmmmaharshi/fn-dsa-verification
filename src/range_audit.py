#!/usr/bin/env python3
"""Exact integer-budget audit for fixed-point FN-DSA key checks and target orders.

Reproduces (and makes exact) the variable m budgets of ePrint 2026/2431:
  * Table 1: bounds induced by the four gamma checks.
  * Section 3.1: the three target-computation orders and their maximal
    intermediate integer budgets.
A value with budget m satisfies |x| < 2^m.

All computations use exact rationals (fractions.Fraction); no floating-point
rounding is involved in the budget decisions.
"""

from __future__ import annotations

from fractions import Fraction
import json
from pathlib import Path


def ceil_log2_bound(bound: Fraction) -> int:
    """Smallest m >= 0 such that bound <= 2^m."""
    if bound <= 0:
        raise ValueError("bound must be positive")
    m = 0
    while bound > (1 << m):
        m += 1
    return m


def fmt_pow2(bound: Fraction) -> str:
    import math

    return f"2^{math.log2(float(bound)):.3f}"


Q = 12289  # Falcon prime q = 12289


def key_budgets(gamma_fg: Fraction, gamma_hyb: Fraction, gamma_FG: Fraction,
                gamma_root: Fraction, n: int) -> dict[str, int]:
    """Table 1 / Table 2 variable budgets induced by the gamma thresholds."""
    g00 = 2 * gamma_fg * gamma_fg
    g10 = 2 * gamma_fg * gamma_FG
    djj = Q * gamma_hyb * gamma_hyb
    raw = {
        "fhat_ghat": gamma_fg,
        "Fhat_Ghat": gamma_FG,
        "G00_root": g00,
        "G10_root": g10,
        "L10_root": gamma_root,
        "Djj": djj,
    }
    budgets = {k: ceil_log2_bound(v) for k, v in raw.items()}
    budgets["G00_root_aligned"] = max(budgets["G00_root"], budgets["Djj"])  # paper aligns to Djj
    return budgets


def target_order_budgets(n: int, gamma_FG: Fraction, q: int = Q) -> dict[str, dict[str, int]]:
    """Section 3.1: maximal intermediate m for each FFT-domain target order.

    c has coefficients in [0, q-1], so |c_hat| <= n(q-1).
    Key check: |F_hat| < gamma_FG.  The scale-first order materialises c_hat
    (budget ceil log2 n(q-1)), which coefficient-domain order avoids by
    transforming c/q directly.
    """
    c_hat = Fraction(n * (q - 1))
    product = c_hat * gamma_FG
    scaled_c = c_hat / q  # <= n roughly

    m_c_hat = ceil_log2_bound(c_hat)
    m1 = ceil_log2_bound(c_hat * gamma_FG)          # multiply-first intermediate
    m2 = max(m_c_hat, ceil_log2_bound(scaled_c * gamma_FG))  # scale-first
    m3 = ceil_log2_bound(Fraction(n) * gamma_FG)    # coefficient-domain FFT(c/q) * F_hat
    return {
        "multiply_first": {"max_m": m1, "c_hat_m": m_c_hat, "product_m": m1},
        "scale_first": {"max_m": m2, "c_hat_m": m_c_hat,
                        "product_m": ceil_log2_bound(scaled_c * gamma_FG)},
        "coefficient_domain": {"max_m": m3},
    }


def main() -> None:
    root = Path(__file__).resolve().parent.parent
    out_dir = root / "artifacts"
    out_dir.mkdir(exist_ok=True)
    report: dict[str, object] = {}

    tuples = {
        "Falcon-512 [DFLP26a]": (255, 4, 3500, 24),
        "Falcon-1024 same": (255, 4, 3500, 24),
        "Falcon-1024 B": (256, 6.53, 7365, 32),
        "Falcon-1024 A": (256, 5.39, 7510, 32),
        "Falcon-1024 C": (512, 6.53, 7365, 32),
    }
    print("Gamma-induced variable budgets (m with |x| < 2^m)")
    print("=" * 78)
    key_rows = {}
    for name, (gfg, ghyb, gFG, gr) in tuples.items():
        n = 512 if "512" in name else 1024
        b = key_budgets(Fraction(gfg), Fraction(str(ghyb)), Fraction(gFG), Fraction(gr), n)
        key_rows[name] = b
        print(f"{name:24s} f/g={b['fhat_ghat']} F/G={b['Fhat_Ghat']} "
              f"G00={b['G00_root']}(aligned {b['G00_root_aligned']}) "
              f"G10={b['G10_root']} L10root={b['L10_root']} Djj={b['Djj']}")
    report["key_budgets"] = key_rows

    print()
    print("Target-order maximal intermediate budgets (Section 3.1)")
    print("=" * 78)
    target_rows = {}
    for label, n, gamma_FG in (
        ("Falcon-512, gamma_FG=3500", 512, 3500),
        ("Falcon-1024, gamma_FG=7365 (tuple B)", 1024, 7365),
    ):
        t = target_order_budgets(n, Fraction(gamma_FG))
        target_rows[label] = t
        print(f"{label}:")
        for order in ("multiply_first", "scale_first", "coefficient_domain"):
            print(f"  {order:20s} max m = {t[order]['max_m']}")
    report["target_orders"] = target_rows

    # Checks against the numbers printed in ePrint 2026/2431.
    b512 = key_budgets(Fraction(255), Fraction(4), Fraction(3500), Fraction(24), 512)
    assert b512["fhat_ghat"] == 8
    assert b512["Fhat_Ghat"] == 12
    assert b512["G00_root"] == 17 and b512["G00_root_aligned"] == 18
    assert b512["G10_root"] == 21
    assert b512["L10_root"] == 5
    assert b512["Djj"] == 18
    bB = key_budgets(Fraction(256), Fraction("6.53"), Fraction(7365), Fraction(32), 1024)
    assert bB["fhat_ghat"] == 8
    assert bB["Djj"] == 19
    assert bB["Fhat_Ghat"] == 13
    assert bB["G10_root"] == 22
    assert target_order_budgets(512, Fraction(3500))["multiply_first"]["max_m"] == 35
    assert target_order_budgets(512, Fraction(3500))["scale_first"]["max_m"] == 23
    assert target_order_budgets(512, Fraction(3500))["coefficient_domain"]["max_m"] == 21
    assert target_order_budgets(1024, Fraction(7365))["multiply_first"]["max_m"] == 37
    assert target_order_budgets(1024, Fraction(7365))["scale_first"]["max_m"] == 24
    assert target_order_budgets(1024, Fraction(7365))["coefficient_domain"]["max_m"] == 23

    # Table 2 t_hat/z_hat budgets need the sigma/tau bound of Eq. (3); record
    # the paper's values separately for later reproduction.
    report["paper_target_hat_z_hat_m"] = {
        "512 [DFLP26a]": "split 18 / non-split 21",
        "1024 same": "split 19 / non-split 22",
        "1024 A": "split 20 / non-split 23",
        "1024 B": "split 20 / non-split 23",
        "1024 C": "split 20 / non-split 23",
    }

    (out_dir / "range_audit.json").write_text(json.dumps(report, indent=2) + "\n")
    print()
    print(f"wrote {out_dir / 'range_audit.json'}")
    print("All checks against printed Table 1/Table 2 and Section 3.1 values passed.")


if __name__ == "__main__":
    main()
