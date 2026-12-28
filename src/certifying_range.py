#!/usr/bin/env python3
"""Certifying interval range analyzer for fixed-point FN-DSA target orders.

Values are Q*.64 raw integers.  The analyzer carries exact integer
intervals [lo, hi] (inclusive) through a small operation language:

  add/sub       exact integer interval addition/subtraction (width checked)
  mul64         Q64 multiply: round_ties_up((x*y) / 2^64)
  divq64        x/q as implemented in Falcon-FxP-M4:
                  round_ties_up((x * INV_Q_Q77) / 2^77)
  cmul64        fused complex multiply of two complex Q64 values:
                  re = round_ties_up((ar*br - ai*bi) / 2^64)
                  im = round_ties_up((ar*bi + ai*br) / 2^64)

The output is a JSON certificate listing every node's interval, whether it
fits a signed 96-bit word, and the resulting verdict for the three target
orders of ePrint 2026/2431.  `check_certificate` re-evaluates every node from
its leaves and checks the recorded intervals and verdicts.
"""

from __future__ import annotations

from dataclasses import dataclass, asdict
from fractions import Fraction
import json
from pathlib import Path
from typing import Any

# 32.64 Falcon-FxP-M4 signed word: |raw| < 2^95.
WORD_BITS = 96
SIGN_LIMIT = 1 << (WORD_BITS - 1)

# round(2^77 / 12289) from fpr/fxp32.64/fxp_const_gen.h.
INV_Q_Q77 = 0xAAA71C84BD3C0EC0
Q = 12289


def rdiv_round_ties_up(n: int, shift: int) -> int:
    """floor((n + 2^(shift-1)) / 2^shift), ties toward +infinity."""
    return (n + (1 << (shift - 1))) // (1 << shift)


@dataclass(frozen=True)
class Interval:
    lo: int
    hi: int

    def __post_init__(self) -> None:
        if self.lo > self.hi:
            raise ValueError("empty interval")

    def add(self, other: "Interval") -> "Interval":
        return Interval(self.lo + other.lo, self.hi + other.hi)

    def sub(self, other: "Interval") -> "Interval":
        return Interval(self.lo - other.hi, self.hi - other.lo)

    def mul(self, other: "Interval") -> "Interval":
        vals = [self.lo * other.lo, self.lo * other.hi,
                self.hi * other.lo, self.hi * other.hi]
        return Interval(min(vals), max(vals))

    def map_monotone(self, fn) -> "Interval":
        return Interval(fn(self.lo), fn(self.hi))

    def fits_96(self) -> bool:
        return -SIGN_LIMIT <= self.lo and self.hi < SIGN_LIMIT

    def needed_bits(self) -> int:
        """Smallest signed-bit width that contains every value in the interval."""
        m = max(abs(self.lo), abs(self.hi))
        # signed w bits covers [-2^(w-1), 2^(w-1)-1]; take strict safe upper.
        bits = 1
        while (1 << (bits - 1)) <= m:
            bits += 1
        return bits


def mul64(a: Interval, b: Interval) -> Interval:
    return a.mul(b).map_monotone(lambda n: rdiv_round_ties_up(n, 64))


def divq64(a: Interval) -> Interval:
    # exact product with the fixed 77-bit constant, then one rounding.
    c = Interval(INV_Q_Q77, INV_Q_Q77)
    return a.mul(c).map_monotone(lambda n: rdiv_round_ties_up(n, 77))


def cmul64(a_re: Interval, a_im: Interval, b_re: Interval,
           b_im: Interval) -> tuple[Interval, Interval]:
    re = mul64(a_re, b_re).sub(mul64(a_im, b_im))
    im = mul64(a_re, b_im).add(mul64(a_im, b_re))
    return re, im


class Graph:
    def __init__(self, order: str):
        self.order = order
        self.nodes: list[dict[str, Any]] = []
        self.current: dict[str, Interval] = {}

    def leaf(self, name: str, interval: Interval) -> None:
        self.current[name] = interval
        self.nodes.append({"name": name, "op": "leaf", "interval": [interval.lo, interval.hi]})

    def unary(self, name: str, src: str, op: str, fn) -> Interval:
        out = fn(self.current[src])
        self.current[name] = out
        self.nodes.append({
            "name": name, "op": op, "inputs": [src],
            "interval": [out.lo, out.hi],
            "fits_32_64": out.fits_96(),
            "needed_bits": out.needed_bits(),
        })
        return out

    def binary(self, name: str, a: str, b: str, op: str, fn) -> Interval:
        out = fn(self.current[a], self.current[b])
        self.current[name] = out
        self.nodes.append({
            "name": name, "op": op, "inputs": [a, b],
            "interval": [out.lo, out.hi],
            "fits_32_64": out.fits_96(),
            "needed_bits": out.needed_bits(),
        })
        return out

    def qmul(self, name: str, a: str, b: str) -> Interval:
        return self.binary(name, a, b, "mul64", mul64)

    def qdiv(self, name: str, a: str) -> Interval:
        return self.unary(name, a, "divq64", divq64)

    def qcmul(self, name: str, ar: str, ai: str, br: str, bi: str) -> tuple[Interval, Interval]:
        # Record the two component outputs as separate nodes, each using
        # four inputs; the checker understands op "cmul64_re/im".
        out_re, out_im = cmul64(self.current[ar], self.current[ai],
                                self.current[br], self.current[bi])
        self.current[name + "_re"] = out_re
        self.current[name + "_im"] = out_im
        self.nodes.append({
            "name": name + "_re", "op": "cmul64_re",
            "inputs": [ar, ai, br, bi],
            "interval": [out_re.lo, out_re.hi],
            "fits_32_64": out_re.fits_96(),
            "needed_bits": out_re.needed_bits(),
        })
        self.nodes.append({
            "name": name + "_im", "op": "cmul64_im",
            "inputs": [ar, ai, br, bi],
            "interval": [out_im.lo, out_im.hi],
            "fits_32_64": out_im.fits_96(),
            "needed_bits": out_im.needed_bits(),
        })
        return out_re, out_im

    def verdict(self) -> dict[str, Any]:
        max_bits = max((n.get("needed_bits", n["interval"][0].bit_length() + 1)
                        for n in self.nodes if n["op"] != "leaf"), default=0)
        return {
            "order": self.order,
            "fits_32_64": all(n.get("fits_32_64", True) for n in self.nodes),
            "max_needed_bits": max_bits,
            "nodes": self.nodes,
        }


def raw_abs_bound(real_bound: Fraction) -> int:
    """Conservative raw integer magnitude bound for a real bound."""
    return (real_bound.numerator * (1 << 64) + real_bound.denominator - 1) // real_bound.denominator


def analyze(n: int, gamma_FG: int) -> list[dict[str, Any]]:
    q = Q
    c_bound = Fraction(n * (q - 1))       # |c_hat|
    F_bound = Fraction(gamma_FG)          # |F_hat|
    c_raw = raw_abs_bound(c_bound)
    F_raw = raw_abs_bound(F_bound)
    # FFT(c/q): coefficients in [0,1) => |FFT| <= n
    cq_fft_raw = raw_abs_bound(Fraction(n))
    # raw symmetric intervals for real/imag parts
    ci = Interval(-c_raw, c_raw)
    Fi = Interval(-F_raw, F_raw)
    cqi = Interval(-cq_fft_raw, cq_fft_raw)

    results = []

    # 1. multiply-first: (c_hat * F_hat) / q
    g = Graph("multiply_first")
    g.leaf("c_re", ci); g.leaf("c_im", ci)
    g.leaf("F_re", Fi); g.leaf("F_im", Fi)
    g.qcmul("prod", "c_re", "c_im", "F_re", "F_im")
    g.qdiv("t_re", "prod_re"); g.qdiv("t_im", "prod_im")
    results.append(g.verdict())

    # 2. scale-first: (-c_hat/q) * F_hat
    g = Graph("scale_first")
    g.leaf("c_re", ci); g.leaf("c_im", ci)
    g.leaf("F_re", Fi); g.leaf("F_im", Fi)
    g.qdiv("cq_re", "c_re"); g.qdiv("cq_im", "c_im")
    g.qcmul("t", "cq_re", "cq_im", "F_re", "F_im")
    results.append(g.verdict())

    # 3. coefficient-domain: FFT(c/q) * F_hat
    g = Graph("coefficient_domain")
    g.leaf("cqhat_re", cqi); g.leaf("cqhat_im", cqi)
    g.leaf("F_re", Fi); g.leaf("F_im", Fi)
    g.qcmul("t", "cqhat_re", "cqhat_im", "F_re", "F_im")
    results.append(g.verdict())
    return results


def check_certificate(cert: dict[str, Any]) -> tuple[bool, list[str]]:
    """Independently re-evaluate every node and verify interval/verdict claims."""
    errors: list[str] = []
    for c in cert["orders"]:
        intervals: dict[str, Interval] = {}
        for node in c["nodes"]:
            op = node["op"]
            lo, hi = node["interval"]
            got = Interval(lo, hi)
            if op == "leaf":
                intervals[node["name"]] = got
                continue
            ins = node["inputs"]
            if op == "mul64":
                calc = mul64(intervals[ins[0]], intervals[ins[1]])
            elif op == "divq64":
                calc = divq64(intervals[ins[0]])
            elif op in ("cmul64_re", "cmul64_im"):
                re, im = cmul64(intervals[ins[0]], intervals[ins[1]],
                                intervals[ins[2]], intervals[ins[3]])
                calc = re if op.endswith("_re") else im
            else:
                errors.append(f"{c['order']}: unknown op {op}")
                continue
            if calc != got:
                errors.append(f"{c['order']}/{node['name']}: interval {got} != {calc}")
            if node.get("fits_32_64") != calc.fits_96():
                errors.append(f"{c['order']}/{node['name']}: wrong fits_32_64")
            if node.get("needed_bits") != calc.needed_bits():
                errors.append(f"{c['order']}/{node['name']}: wrong needed_bits")
            intervals[node["name"]] = calc
        max_bits = max((n["needed_bits"] for n in c["nodes"] if n["op"] != "leaf"), default=0)
        if c["max_needed_bits"] != max_bits:
            errors.append(f"{c['order']}: wrong max_needed_bits")
        fits = all(n.get("fits_32_64", True) for n in c["nodes"])
        if c["fits_32_64"] != fits:
            errors.append(f"{c['order']}: wrong fits verdict")
    return (len(errors) == 0), errors


def main() -> None:
    cases = [(512, 3500), (1024, 7365)]
    cert = {
        "format": "32.64 signed 96-bit Q64 intervals",
        "rounding": "ties-up floor((n + 2^(shift-1))/2^shift)",
        "assumptions": {
            "c_hat components": "|c_hat_re/im| <= n(q-1) real bound -> conservative raw interval",
            "F_hat components": "|F_hat_re/im| < gamma_FG from key check",
            "coefficient-domain": "FFT of coefficients in [0,1): |component| <= n",
        },
        "orders": [],
    }
    for n, gamma in cases:
        for res in analyze(n, gamma):
            res["n"] = n
            res["gamma_FG"] = gamma
            cert["orders"].append(res)
    ok, errors = check_certificate(cert)
    cert["checker_ok"] = ok
    out = Path(__file__).resolve().parent.parent / "artifacts" / "range_certificate_target.json"
    out.write_text(json.dumps(cert, indent=2) + "\n")
    for c in cert["orders"]:
        print(f"n={c['n']:4d} {c['order']:20s} fits_32_64={str(c['fits_32_64']):5s} "
              f"max_needed_bits={c['max_needed_bits']}")
    print(f"certificate self-check: {'PASS' if ok else 'FAIL'}")
    if not ok:
        for e in errors[:20]:
            print("  ", e)
        raise SystemExit(1)
    # Expected outcomes from the exact bound analysis:
    expected = {
        (512, "multiply_first"): False,
        (512, "scale_first"): True,
        (512, "coefficient_domain"): True,
        (1024, "multiply_first"): False,
        (1024, "scale_first"): True,
        (1024, "coefficient_domain"): True,
    }
    for c in cert["orders"]:
        assert c["fits_32_64"] == expected[(c["n"], c["order"])], c
    print(f"wrote {out}")


if __name__ == "__main__":
    main()
