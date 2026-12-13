#!/usr/bin/env python3
"""Label and axiom audit. Run after `lake build`; exit 0 means it passed.

    python3 scripts/audit.py                # run Lean, check, write STATUS.md
    python3 scripts/audit.py --log FILE     # check a saved transcript of scripts/Audit.lean; this
                                            # does not run Lean, so it is only as good as FILE

It runs `lake env lean scripts/Audit.lean` and fails if
* Lean reports an error, or the transcript is incomplete;
* for a label `L` (a `def L : Prop` in `DesignPIR.Statements`), `DesignPIR.L` is missing, is not a
  theorem of type exactly `DesignPIR.Statements.L`, or depends on an axiom other than propext,
  Classical.choice, Quot.sound and sorryAx (a label that depends on sorryAx is open, which passes
  unless the label is listed in proved.txt);
* any other constant of the project (one declared in a module `DesignPIR.*`, whatever its name,
  private helpers included) declares an axiom, depends on an axiom other than those four, or
  contains `sorry` itself, except in a module `DesignPIR.Proofs.*` where the proof of an open label
  uses it (an unfinished proof keeps its named gap lemmas there);
* a label listed in proved.txt is not proved (proved.txt only grows: a filled label stays filled).
Constants of Mathlib and cslib-frontier are checked only through the axioms of the project's
constants that use them.

It writes STATUS.md: every label with its paper label, its status, and the open labels it uses.
"""
import argparse
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
LABEL = re.compile(r"^LABEL (\S+) (\S+) axioms=(\S*) uses=(\S*)\s*$", re.M)
CONST = re.compile(r"^CONST (\S+) (\S+)\s*$", re.M)
ERROR = re.compile(r"^[^\n]*: error\b[^\n]*$", re.M)


def paper_labels() -> dict:
    """Lean name -> paper label, from the docstrings of DesignPIR/Statements/*.lean."""
    out = {}
    for f in sorted((ROOT / "DesignPIR" / "Statements").glob("*.lean")):
        text = f.read_text()
        for m in re.finditer(r"/--\s*`([a-z]+:[A-Za-z0-9-]+)`.*?-/\s*def\s+(\w+)", text, re.S):
            out[m.group(2)] = (m.group(1), f.stem)
    return out


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--log")
    ap.add_argument("--status", default=str(ROOT / "STATUS.md"))
    args = ap.parse_args()
    if args.log:
        out, code = Path(args.log).read_text(), 0
    else:
        run = subprocess.run(["lake", "env", "lean", "scripts/Audit.lean"], cwd=ROOT,
                             stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        out, code = run.stdout, run.returncode
    fails = []
    if code != 0:
        fails.append(f"lean exited with status {code}")
    fails += [f"Lean error: {e}" for e in ERROR.findall(out)]
    if "END" not in out.split():
        fails.append("audit transcript incomplete (no END)")
    labels = {m.group(1): (m.group(2), [a for a in m.group(3).split(",") if a],
                           [u for u in m.group(4).split(",") if u]) for m in LABEL.finditer(out)}
    if not labels:
        fails.append("no labels found")
    for name, (status, axioms, _) in labels.items():
        if status in ("missing", "mismatch", "bad"):
            fails.append(f"{name}: {status} (axioms: {', '.join(axioms) or 'none'})")
    for name, problem in CONST.findall(out):
        fails.append(f"{name}: {problem}")
    must = [l.strip() for l in (ROOT / "proved.txt").read_text().splitlines()
            if l.strip() and not l.startswith("#")]
    for name in must:
        if name not in labels:
            fails.append(f"{name}: listed in proved.txt but not a label")
        elif labels[name][0] != "proved":
            fails.append(f"{name}: listed in proved.txt but {labels[name][0]}")

    # STATUS.md
    paper = paper_labels()
    rows = []
    for name in sorted(labels, key=lambda n: (paper.get(n, ("", "~"))[1], paper.get(n, (n,))[0])):
        status, _, uses = labels[name]
        open_uses = [u for u in uses if labels.get(u, ("?",))[0] != "proved"]
        pl, sec = paper.get(name, ("?", "?"))
        rows.append(f"| `{pl}` | `{name}` | {sec} | {status} | {', '.join(f'`{u}`' for u in open_uses) or '—'} |")
    n_proved = sum(1 for v in labels.values() if v[0] == "proved")
    status_md = "\n".join([
        "# Status of the labels",
        "",
        "Written by `scripts/audit.py`; do not edit by hand.",
        "",
        f"{n_proved} of {len(labels)} labels proved.",
        "",
        "| Paper label | Lean name | Statements file | Status | Open labels its proof uses |",
        "|---|---|---|---|---|",
        *rows,
        "",
    ])
    Path(args.status).write_text(status_md)
    for f in fails:
        print("FAIL", f)
    print(f"audit: {len(labels)} labels, {n_proved} proved, {len(fails)} problems")
    return 1 if fails else 0


if __name__ == "__main__":
    sys.exit(main())
