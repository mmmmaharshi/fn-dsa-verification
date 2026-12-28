#!/usr/bin/env python3
"""Certifying interval contracts for fixed-point FN-DSA signing stages.

Covers the stages after the target computation:
  * a radix-2 FFT butterfly (add/sub + fused complex twiddle multiply),
  * positive reciprocal and square-root envelopes used by the LDL tree
    (1/D and sqrt(D) for the checked diagonal range),
  * SamplerZ integer-output bound (-18<=z<=19) plus integer center.

The analyzer certifies conservative envelopes, not bit-level Newton code.
The conservative envelopes are marked with rounding margins of +/-1 raw
unit and are checked independently from the JSON certificate.
"""
from __future__ import annotations

from fractions import Fraction
import json
import math
from pathlib import Path
from typing import Any

from certifying_range import (
    Interval,
    SIGN_LIMIT,
    cmul64,
    raw_abs_bound,
    rdiv_round_ties_up,
)

Q = 12289


def recip_pos_interval(a: Interval) -> Interval:
    """Envelope for raw_out = round(2^128 / raw_in), raw_in > 0."""
    if a.lo <= 0:
        raise ValueError("reciprocal interval needs positive lower bound")
    lo = ((1 << 128) // a.hi) - 1
    hi = -(-(1 << 128) // a.lo) + 1
    return Interval(max(0, lo), hi)


def ceil_isqrt(n: int) -> int:
    if n <= 0:
        return 0
    r = math.isqrt(n)
    return r if r * r == n else r + 1


def sqrt_pos_interval(a: Interval) -> Interval:
    """Envelope for raw_out = round(sqrt(raw_in) * 2^32), raw_in >= 0."""
    if a.lo < 0:
        raise ValueError("sqrt interval needs non-negative lower bound")
    lo = max(0, math.isqrt(a.lo << 64) - 1)
    hi = ceil_isqrt(a.hi << 64) + 1
    return Interval(lo, hi)


def check_node(interval: Interval) -> dict[str, Any]:
    return {
        "interval": [interval.lo, interval.hi],
        "fits_32_64": interval.fits_96(),
        "needed_bits": interval.needed_bits(),
    }


def butterfly_stage(bre: Interval, bim: Interval, wre: Interval,
                    wim: Interval, x0re: Interval, x0im: Interval,
                    x1re: Interval, x1im: Interval):
    y0re = x0re.add(x1re)
    y0im = x0im.add(x1im)
    dr = x0re.sub(x1re)
    di = x0im.sub(x1im)
    p_re = mul64(dr, wre).sub(mul64(di, wim))
    p_im = mul64(dr, wim).add(mul64(di, wre))
    return (y0re, y0im, p_re, p_im)


def mul64(a: Interval, b: Interval) -> Interval:
    return a.mul(b).map_monotone(lambda n: rdiv_round_ties_up(n, 64))


def build_components() -> dict[str, Any]:
    out: dict[str, Any] = {}

    # 1. A radix-2 butterfly on inputs at the normal target budget m=23
    #    (|component| < 2^23 real) and unit-modulus twiddle components <= 1.
    B = Interval(-(1 << (23 + 64)), 1 << (23 + 64))
    W = Interval(-(1 << 64), 1 << 64)
    y0re, y0im, y1re, y1im = butterfly_stage(B, B, W, W, B, B, B, B)
    out["fft_butterfly_m23"] = {
        "inputs": "x0,x1 component bound |.| < 2^(23+64) raw; twiddle |re|,|im| <= 1 raw",
        "outputs": {
            "y0_re": check_node(y0re),
            "y0_im": check_node(y0im),
            "y1_re": check_node(y1re),
            "y1_im": check_node(y1im),
        },
        "fits_32_64": all(n.fits_96() for n in (y0re, y0im, y1re, y1im)),
    }

    # 2. LDL diagonal bounds from Table 1 gamma_hybrid thresholds.
    for label, gamma_hyb in (("512_gamma_hybrid_4", Fraction(4)),
                             ("1024_tupleB_6.53", Fraction("6.53"))):
        lo_real = Fraction(Q) / (gamma_hyb * gamma_hyb)
        hi_real = Fraction(Q) * gamma_hyb * gamma_hyb
        D = Interval(raw_abs_bound(lo_real), raw_abs_bound(hi_real))
        R = recip_pos_interval(D)
        S = sqrt_pos_interval(D)
        out[f"ldl_recip_{label}"] = {
            "D_raw": check_node(D),
            "recip_1_over_D_raw": check_node(R),
            "sqrt_D_raw": check_node(S),
            "fits_32_64": D.fits_96() and R.fits_96() and S.fits_96(),
        }

    # 3. SamplerZ integer output: integer centre |floor(u)| <= 2^23 plus
    #    Falcon BaseSampler-driven z in [-18, 19].
    center = Interval(-(1 << 23), 1 << 23)
    zlo, zhi = -18, 19
    out_iv = Interval(center.lo + zlo, center.hi + zhi)
    out["samplerz_integer_output"] = {
        "center_interval": [center.lo, center.hi],
        "base_sampler_z_support": [zlo, zhi],
        "output_interval": [out_iv.lo, out_iv.hi],
        "fits_signed_32": (-(1 << 31) <= out_iv.lo and out_iv.hi < (1 << 31)),
    }
    return out


def check_components(comp: dict[str, Any]) -> tuple[bool, list[str]]:
    errs: list[str] = []
    B = Interval(-(1 << (23 + 64)), 1 << (23 + 64))
    W = Interval(-(1 << 64), 1 << 64)
    y = butterfly_stage(B, B, W, W, B, B, B, B)
    exp_names = ["y0_re", "y0_im", "y1_re", "y1_im"]
    got = comp["fft_butterfly_m23"]["outputs"]
    for name, iv in zip(exp_names, y):
        rec = got[name]
        if rec["interval"] != [iv.lo, iv.hi] or rec["fits_32_64"] != iv.fits_96() \
                or rec["needed_bits"] != iv.needed_bits():
            errs.append(f"butterfly/{name} mismatch")
    for label, gamma_hyb in (("512_gamma_hybrid_4", Fraction(4)),
                             ("1024_tupleB_6.53", Fraction("6.53"))):
        lo_real = Fraction(Q) / (gamma_hyb * gamma_hyb)
        hi_real = Fraction(Q) * gamma_hyb * gamma_hyb
        D = Interval(raw_abs_bound(lo_real), raw_abs_bound(hi_real))
        R = recip_pos_interval(D)
        S = sqrt_pos_interval(D)
        rec = comp[f"ldl_recip_{label}"]
        for name, iv in (("D_raw", D), ("recip_1_over_D_raw", R), ("sqrt_D_raw", S)):
            n = rec[name]
            if n["interval"] != [iv.lo, iv.hi] or n["fits_32_64"] != iv.fits_96() \
                    or n["needed_bits"] != iv.needed_bits():
                errs.append(f"ldl/{label}/{name} mismatch")
    return (len(errs) == 0), errs


def main() -> None:
    comp = build_components()
    ok, errs = check_components(comp)
    cert = {"components": comp, "checker_ok": ok}
    out = Path(__file__).resolve().parent.parent / "artifacts" / "range_certificate_components.json"
    out.write_text(json.dumps(cert, indent=2) + "\n")
    print("certified component envelopes:")
    print("  FFT butterfly (m=23 inputs):", comp["fft_butterfly_m23"]["fits_32_64"])
    for k in ("ldl_recip_512_gamma_hybrid_4", "ldl_recip_1024_tupleB_6.53"):
        print(f"  {k}:", comp[k]["fits_32_64"], comp[k]["recip_1_over_D_raw"]["needed_bits"],
              comp[k]["sqrt_D_raw"]["needed_bits"])
    print("  samplerz integer output fits signed 32:",
          comp["samplerz_integer_output"]["fits_signed_32"])
    print(f"certificate self-check: {'PASS' if ok else 'FAIL'}")
    if not ok:
        for e in errs:
            print(" ", e)
        raise SystemExit(1)
    # Expected verdicts under the stated inputs.
    assert comp["fft_butterfly_m23"]["fits_32_64"] is True
    assert comp["ldl_recip_512_gamma_hybrid_4"]["fits_32_64"] is True
    assert comp["ldl_recip_1024_tupleB_6.53"]["fits_32_64"] is True
    assert comp["samplerz_integer_output"]["fits_signed_32"] is True
    print(f"wrote {out}")


if __name__ == "__main__":
    main()
