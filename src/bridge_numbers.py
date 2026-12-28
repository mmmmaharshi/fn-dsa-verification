#!/usr/bin/env python3
"""Numerical comparison of the coarse Garg bound and the checked-key Hwang bounds.

Inputs (from the papers):
  * Garg ePrint 2026/3113:
      - required delta_c at n=512 / Qs=2^64: 2^-42.5
      - coarse uniform 64.64 prediction from Lemma 9: 2^-15.891 (our audit)
  * Hwang ePrint 2026/2902, Table 31 (log2 thresholds):
      - W_tail at plain centre t: -73.16 (n=512), -71.19 (n=1024)
      - W_tail at fractional centre tfrac: -82.22 (n=512), -79.17 (n=1024)
      - D_n = -57.95 (512) / -57.38 (1024)
      - M_n = -112.85 (512) / -110.64 (1024)
      - B_n = -73.16 / -71.19 at t; -82.22 / -79.17 at tfrac
  * Falcon maximum standard deviation sigma_max ~= 1.8205.

The leaf weighted sum W = sum_i (Delta_i / sigma_i)^2 bounds each absolute
leaf-centre shift by |Delta_i| <= sigma_max * sqrt(W).
"""

from __future__ import annotations

import json
import math
from pathlib import Path


def main() -> None:
    sigma_max = 1.8205
    data = {
        "garg_delta_c_required_512": -42.5,
        "garg_coarse_64_64_prediction_512": -15.891,
        "hwang_W_tail_512_t": -73.16,
        "hwang_W_tail_512_tfrac": -82.22,
        "hwang_W_tail_1024_t": -71.19,
        "hwang_W_tail_1024_tfrac": -79.17,
        "hwang_Dn_512": -57.95,
        "hwang_Mn_512": -112.85,
    }
    rows = []
    for label, wt in (
        ("n=512, t", data["hwang_W_tail_512_t"]),
        ("n=512, tfrac", data["hwang_W_tail_512_tfrac"]),
        ("n=1024, t", data["hwang_W_tail_1024_t"]),
        ("n=1024, tfrac", data["hwang_W_tail_1024_tfrac"]),
    ):
        max_delta_bits = math.log2(sigma_max) + 0.5 * wt
        rows.append({"case": label, "W_tail_log2": wt, "max_abs_Delta_log2": max_delta_bits})
    data["max_leaf_centre_shift_from_W"] = rows
    data["gap_coarse_64_64_vs_required_bits"] = (
        data["garg_delta_c_required_512"] - data["garg_coarse_64_64_prediction_512"]
    )
    data["gap_checked_W_leaf_shift_vs_garg_required_bits"] = (
        rows[0]["max_abs_Delta_log2"] - data["garg_delta_c_required_512"]
    )

    out = Path(__file__).resolve().parent.parent / "artifacts" / "bridge_numbers.json"
    out.parent.mkdir(exist_ok=True)
    out.write_text(json.dumps(data, indent=2) + "\n")
    print(json.dumps(data, indent=2))
    print(f"wrote {out}")


if __name__ == "__main__":
    main()
