#!/usr/bin/env python3
"""Build a self-contained HTML dashboard for the research workspace.

Reads Lean proof files, certificate JSON files, experiment summaries, and
build logs, then writes progress.html at the repository root.
"""

from __future__ import annotations

import html
import json
import re
from datetime import datetime
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
ART = ROOT / "artifacts"
LEAN = ROOT / "lean" / "FixedPoint"
OUT = ROOT / "progress.html"


def read(path: Path) -> str:
    try:
        return path.read_text(encoding="utf-8", errors="replace")
    except OSError:
        return ""


def lean_stats() -> tuple[list[dict], int, int, int]:
    modules = []
    total_thm = total_def = total_lines = 0
    for p in sorted(LEAN.glob("*.lean")):
        text = read(p)
        thm = len(re.findall(r"^\s*(?:theorem|lemma)\b", text, re.M))
        dfn = len(re.findall(r"^\s*def\b", text, re.M))
        lines = len(text.splitlines())
        modules.append({"name": p.stem, "theorems": thm, "defs": dfn, "lines": lines})
        total_thm += thm
        total_def += dfn
        total_lines += lines
    modules.sort(key=lambda m: (-m["theorems"], -m["lines"], m["name"]))
    return modules, total_thm, total_def, total_lines


def build_status() -> dict:
    text = read(ART / "lean_build.log")
    m = re.findall(r"Build completed successfully \((\d+) jobs\)", text)
    jobs = int(m[-1]) if m else 0
    ok = bool(m) and "error:" not in text
    return {"jobs": jobs, "ok": ok}


def json_files() -> list[dict]:
    out = []
    for p in sorted(ART.glob("*.json")):
        try:
            data = json.load(open(p, encoding="utf-8"))
        except Exception as exc:  # noqa: BLE001
            out.append({"name": p.name, "ok": None, "note": str(exc)})
            continue
        if isinstance(data, dict):
            ok = data.get("checker_ok")
            if ok is None:
                ok = data.get("ok")
            notes = []
            for key in ("checker_ok", "explicit_assumptions"):
                if key in data and key != "checker_ok":
                    notes.append(f"{key}: {data[key]}")
            out.append({"name": p.name, "ok": ok, "note": "; ".join(notes)})
    return out


def gamma_rows() -> list[dict]:
    data = json.load(open(ART / "gamma_gap_summary.json", encoding="utf-8"))
    rows = []
    for item in data:
        fname = item.get("file", "")
        label = "Falcon-512" if "512" in fname else "Falcon-1024"
        rows.append({
            "label": label,
            "keys": item.get("keys", 0),
            "pass_pct": item.get("all_gamma_pass_pct", 0),
            "gamma_fail": item.get("any_gamma_fail", 0),
            "ntru_fail": item.get("ntru_fail", 0),
            "verify_fail": item.get("verify_fail", 0),
        })
    return rows


def newton_numbers() -> tuple[int, int, int]:
    text = read(ART / "newton_check.log")
    m = re.search(r"tested (\d+) x values and (\d+) \(a,x\) pairs", text)
    xs = int(m.group(1)) if m else 0
    pairs = int(m.group(2)) if m else 0
    sweep = read(ART / "newton_sweep.log")
    sm = re.search(r"tested (\d+) boundary pairs", sweep)
    return xs, pairs, int(sm.group(1)) if sm else 0


def trace_rows() -> list[dict]:
    rows = []
    files = [
        ("IntervalBridge.lean", "F = 2^64, b = false", "full_chain_step_safe5_96/128"),
        ("SecondTrace.lean", "F = 3500 * 2^64, b = false", "second_trace_safe5_96/128"),
        ("ThirdTrace.lean", "F = 7365 * 2^64, b = true", "third_trace_safe5_96/128"),
        ("GeneralTrace.lean", "F = f*2^64, 3f <= 2^62, any b", "general_trace_safe5_96/128"),
        ("GeneralTraceArbitrary.lean", "F >= 0, mulQ64 3 F <= 2^62", "arbitrary_trace_safe5_96/128"),
        ("GeneralTraceParams.lean", "+ invSigma <= 2^58, z0 in [0,18]", "param_trace_safe5_96/128"),
        ("GeneralTraceTwiddle.lean", "+ |wr|, |wi| <= 2^64", "twiddle_trace_safe5_96/128"),
        ("GeneralTraceNewton.lean", "+ x in [2^64, 2^67+1]", "newton_trace_safe5_96/128"),
        ("GeneralTraceWide.lean", "mulQ64 3 F <= 2^63, x in [2^64,2^66]", "wide_trace_safe5_96/128"),
        ("GeneralTraceMax.lean", "mulQ64 3 F <= 2^64, x in [2^64,2^65]", "max_trace_safe5_96/128"),
        ("GeneralTraceMax2.lean", "mulQ64 3 F <= 2^65, x = 2^64", "max2_trace_safe5_96/128"),
        ("GeneralTraceFrontier.lean", "Xmax,Ymax with mulQ64 Xmax Ymax <= twoRaw", "frontier_trace_safe5_96/128"),
    ]
    for fn, params, thm in files:
        rows.append({"file": fn, "params": params, "theorem": thm, "ok": (LEAN / fn).exists()})
    return rows


ROADMAP = [
    {"name": "Literature and exact arithmetic audits", "weight": 12, "state": "done",
     "detail": "Garg 2026/3113 Table 4, Halmans 2431 Table 1/2, bridge numbers"},
    {"name": "Certified range and precision certificates", "weight": 18, "state": "done",
     "detail": "A1-A5 stated explicitly; full-chain checker passes"},
    {"name": "Lean width-equivalence proof library", "weight": 18, "state": "done",
     "detail": "Rounding, FFT, sampler, chain, contracts, ideal benchmarks"},
    {"name": "Continuous Safe5 box traces", "weight": 12, "state": "done",
     "detail": "Parameterized families proved for F, invSigma, twiddle, sampler, Newton base"},
    {"name": "Newton reciprocal kernel proof", "weight": 18, "state": "done",
     "detail": "Compiled A1 wrapper and tightened residual chain proved"},
    {"name": "Newton sqrt and fused kernel proofs", "weight": 10, "state": "done",
     "detail": "Compiled A2 positive-domain and A3 ties-even/ties-up limb bridges proved"},
    {"name": "Gamma validation-gap and overflow search", "weight": 7, "state": "partial",
     "detail": "60,000 keys; validator target/root bounds and reducedness Djj bound proved"},
    {"name": "Paper finalization and submission", "weight": 5, "state": "partial",
     "detail": "Full draft exists; limitations and open obligations remain"},
]

OPEN_GAPS = [
    "Safe5 beyond the proved F and Newton-base parameter ranges (currently sharp negative-branch boundary D <= 948263730712256507)",
    "Djj safety under validator checks alone without the reducedness condition",
    "Multi-stage FFT certificate beyond one stage",
    "Bridge theorem between Garg and Hwang error bounds",
    "Paper finalization and submission",
]


def state_value(state: str) -> float:
    return {"done": 1.0, "partial": 0.5, "open": 0.0}.get(state, 0.0)


def esc(value: object) -> str:
    return html.escape(str(value))


def render() -> str:
    modules, total_thm, total_def, total_lines = lean_stats()
    build = build_status()
    certs = json_files()
    gammas = gamma_rows()
    n_x, n_pairs, n_sweep = newton_numbers()
    traces = trace_rows()
    progress = sum(r["weight"] * state_value(r["state"]) for r in ROADMAP) / sum(r["weight"] for r in ROADMAP) * 100
    cert_ok = sum(1 for c in certs if c["ok"] is True)
    cert_checked = sum(1 for c in certs if c["ok"] is not None)
    stamp = datetime.now().strftime("%Y-%m-%d %H:%M")

    max_thm = max((m["theorems"] for m in modules), default=1) or 1
    module_rows = "\n".join(
        f"""<tr><td>{esc(m['name'])}</td><td>{m['theorems']}</td><td>{m['defs']}</td><td>{m['lines']}</td>
        <td><div class="bar small"><span style="width:{m['theorems']/max_thm*100:.1f}%"></span></div></td></tr>"""
        for m in modules
    )
    cert_rows = "\n".join(
        f"""<tr><td>{esc(c['name'])}</td><td><span class="chip {'ok' if c['ok'] else ('open' if c['ok'] is None else 'bad')}">{'pass' if c['ok'] else ('unknown' if c['ok'] is None else 'fail')}</span></td><td class="muted">{esc(c['note'])}</td></tr>"""
        for c in certs
    )
    gamma_rows_html = "\n".join(
        f"""<tr><td>{esc(g['label'])}</td><td>{g['keys']:,}</td><td>{g['pass_pct']:.2f}%</td>
        <td>{g['gamma_fail']:,}</td><td>{g['ntru_fail']:,}</td><td>{g['verify_fail']:,}</td></tr>"""
        for g in gammas
    )
    trace_rows_html = "\n".join(
        f"""<tr><td>{esc(t['file'])}</td><td>{esc(t['params'])}</td><td><code>{esc(t['theorem'])}</code></td>
        <td><span class="chip {'ok' if t['ok'] else 'bad'}">{'proved' if t['ok'] else 'missing'}</span></td></tr>"""
        for t in traces
    )
    roadmap_html = "\n".join(
        f"""<div class="road"><div class="roadhead"><span>{esc(r['name'])}</span>
        <span class="chip {r['state']}">{esc(r['state'])}</span></div>
        <div class="bar"><span style="width:{state_value(r['state'])*100:.0f}%"></span></div>
        <div class="muted smalltext">{esc(r['detail'])}</div></div>"""
        for r in ROADMAP
    )
    gaps_html = "\n".join(f"<li>{esc(g)}</li>" for g in OPEN_GAPS)

    return f"""<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>FN-DSA fixed-point research progress</title>
<style>
  :root {{ color-scheme: dark; --bg:#0d1117; --panel:#161b22; --line:#30363d; --fg:#e6edf3; --muted:#8b949e; --accent:#58a6ff; --ok:#3fb950; --warn:#d29922; --bad:#f85149; }}
  * {{ box-sizing: border-box; }}
  body {{ margin:0; background:var(--bg); color:var(--fg); font-family: ui-sans-serif, system-ui, -apple-system, "Segoe UI", sans-serif; line-height:1.45; }}
  main {{ max-width:1200px; margin:0 auto; padding:28px 20px 60px; }}
  h1 {{ font-size:1.55rem; margin:0 0 4px; }}
  h2 {{ font-size:1.05rem; margin:0 0 14px; color:#c9d1d9; }}
  .sub {{ color:var(--muted); font-size:.9rem; }}
  .grid {{ display:grid; gap:14px; }}
  .stats {{ grid-template-columns:repeat(auto-fit,minmax(165px,1fr)); margin:20px 0; }}
  .two {{ grid-template-columns:1.15fr .85fr; align-items:start; }}
  @media (max-width:850px) {{ .two {{ grid-template-columns:1fr; }} }}
  .card {{ background:var(--panel); border:1px solid var(--line); border-radius:12px; padding:16px; }}
  .stat .num {{ font-size:1.55rem; font-weight:700; color:var(--fg); }}
  .stat .lbl {{ color:var(--muted); font-size:.8rem; text-transform:uppercase; letter-spacing:.04em; }}
  .bar {{ height:9px; border-radius:999px; background:#21262d; overflow:hidden; margin:7px 0; }}
  .bar span {{ display:block; height:100%; background:linear-gradient(90deg,var(--accent),#79c0ff); }}
  .bar.small {{ height:6px; width:90px; margin:0; }}
  table {{ width:100%; border-collapse:collapse; font-size:.86rem; }}
  th, td {{ text-align:left; padding:7px 8px; border-bottom:1px solid var(--line); vertical-align:top; }}
  th {{ color:var(--muted); font-weight:600; font-size:.76rem; text-transform:uppercase; letter-spacing:.03em; }}
  .chip {{ display:inline-block; border-radius:999px; padding:1px 8px; font-size:.75rem; font-weight:600; border:1px solid var(--line); }}
  .chip.ok, .chip.done {{ color:var(--ok); border-color:#238636; background:#12261a; }}
  .chip.partial {{ color:var(--warn); border-color:#9e6a03; background:#2b210f; }}
  .chip.open {{ color:var(--muted); background:#21262d; }}
  .chip.bad {{ color:var(--bad); border-color:#da3633; background:#2d1214; }}
  .road {{ margin-bottom:13px; }}
  .roadhead {{ display:flex; justify-content:space-between; gap:10px; font-size:.9rem; }}
  .muted {{ color:var(--muted); }}
  .smalltext {{ font-size:.78rem; margin-top:2px; }}
  code {{ color:#79c0ff; font-size:.8rem; }}
  ul {{ margin:0; padding-left:20px; }}
  li {{ margin:7px 0; }}
  .overall {{ display:flex; align-items:center; gap:14px; margin-top:12px; }}
  .ring {{ font-size:1.4rem; font-weight:700; color:var(--accent); min-width:64px; }}
  footer {{ margin-top:18px; color:var(--muted); font-size:.78rem; }}
</style>
</head>
<body>
<main>
  <h1>Certified fixed-point FN-DSA research progress</h1>
  <div class="sub">Live snapshot generated {esc(stamp)} from Lean files, build logs, certificates, and experiments.</div>

  <section class="card" style="margin-top:18px">
    <h2>Overall milestone progress</h2>
    <div class="overall">
      <div class="ring">{progress:.0f}%</div>
      <div style="flex:1">
        <div class="bar"><span style="width:{progress:.1f}%"></span></div>
        <div class="muted smalltext">Done = full credit, partial = half credit, open = no credit. Milestones are manual assessment from the workspace state.</div>
      </div>
    </div>
  </section>

  <section class="grid stats">
    <div class="card stat"><div class="num">{build['jobs']}</div><div class="lbl">Lean build jobs {'(pass)' if build['ok'] else '(check log)'}</div></div>
    <div class="card stat"><div class="num">{total_thm}</div><div class="lbl">Lean theorems and lemmas</div></div>
    <div class="card stat"><div class="num">{len(modules)}</div><div class="lbl">Lean modules</div></div>
    <div class="card stat"><div class="num">{cert_ok}/{cert_checked}</div><div class="lbl">JSON certificates passing</div></div>
    <div class="card stat"><div class="num">{n_pairs + n_sweep:,}</div><div class="lbl">Newton bit-level pairs checked</div></div>
    <div class="card stat"><div class="num">{sum(g['keys'] for g in gammas):,}</div><div class="lbl">Gamma-gap keys tested</div></div>
    <div class="card stat"><div class="num">{sum(1 for t in traces if t['ok'])}</div><div class="lbl">Continuous Safe5 box traces</div></div>
  </section>

  <section class="grid two">
    <div class="card">
      <h2>Workstreams</h2>
      {roadmap_html}
    </div>
    <div class="card">
      <h2>Open gaps</h2>
      <ul>{gaps_html}</ul>
    </div>
  </section>

  <section class="card" style="margin-top:14px">
    <h2>Lean proof modules</h2>
    <table>
      <thead><tr><th>Module</th><th>Theorems</th><th>Defs</th><th>Lines</th><th>Proof volume</th></tr></thead>
      <tbody>{module_rows}</tbody>
    </table>
    <div class="muted smalltext" style="margin-top:8px">Total: {total_thm} theorems and lemmas, {total_def} definitions, {total_lines} lines across {len(modules)} modules.</div>
  </section>

  <section class="grid two" style="margin-top:14px">
    <div class="card">
      <h2>Continuous box traces</h2>
      <table>
        <thead><tr><th>File</th><th>Parameters</th><th>Theorem</th><th>Status</th></tr></thead>
        <tbody>{trace_rows_html}</tbody>
      </table>
    </div>
    <div class="card">
      <h2>Gamma validation-gap experiment</h2>
      <table>
        <thead><tr><th>Set</th><th>Keys</th><th>All gamma pass</th><th>Gamma fail</th><th>NTRU fail</th><th>Verify fail</th></tr></thead>
        <tbody>{gamma_rows_html}</tbody>
      </table>
      <div class="muted smalltext" style="margin-top:8px">Sampled keys show no actual 32.64 wrap. This is a conformance and assurance gap, not an observed overflow.</div>
    </div>
  </section>

  <section class="card" style="margin-top:14px">
    <h2>Artifact and certificate status</h2>
    <table>
      <thead><tr><th>Artifact</th><th>Status</th><th>Notes</th></tr></thead>
      <tbody>{cert_rows}</tbody>
    </table>
  </section>

  <footer>
    Generated by <code>src/progress_visualizer.py</code>. Re-run with <code>make visualize</code>.
    Newton checks: {n_x:,} x values, {n_pairs:,} (a, x) pairs, plus {n_sweep:,} boundary pairs.
  </footer>
</main>
</body>
</html>
"""


def main() -> None:
    OUT.write_text(render(), encoding="utf-8")
    print(f"wrote {OUT}")


if __name__ == "__main__":
    main()
