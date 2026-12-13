#!/usr/bin/env python3
"""Kernel replay of the project: leanchecker re-checks every declaration of every module.

Usage: replay.py [--jobs N] [--cache FILE] [--full] [--root DIR]   (after `lake build`)

Each module of DesignPIR/ is checked by its own `lake env leanchecker <module>` process (one
process given several modules crashed in testing), up to N at a time (default 4). Almost all of
a check's time is spent loading the imported environment, so running checks side by side is
nearly linear in N.

With --cache FILE, a module is skipped when FILE already lists its key, and every module that
passes is added to FILE (also when others fail). The key is the module's Lake dependency hash
(`depHash` in .lake/build/lib/lean/<module>.trace) together with the hash of its built .olean
(.olean.hash). The dependency hash covers the module's source, the toolchain, the options and the
hashes of everything the module imports, Mathlib and cslib-frontier included; so a listed key
means the same module, built to the same .olean against the same imports, already passed the
replay. A module whose trace or hash is missing is always checked. --full checks every module and
still records the keys of those that pass.

Exit status 0 means every module checked in this run passed.
"""

import argparse
import json
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent  # the project; --root overrides it


def lib() -> Path:
    return ROOT / ".lake" / "build" / "lib" / "lean"


def modules() -> list[str]:
    return sorted(".".join(p.relative_to(ROOT).with_suffix("").parts)
                  for p in (ROOT / "DesignPIR").rglob("*.lean"))


def key(module: str) -> str | None:
    """`depHash:oleanHash` of a built module, or None if Lake left no trace for it."""
    base = lib().joinpath(*module.split("."))
    try:
        dep = json.loads(base.with_suffix(".trace").read_text())["depHash"]
        olean = Path(str(base) + ".olean.hash").read_text().strip()
    except (OSError, KeyError, ValueError):
        return None
    return f"{dep}:{olean}"


def check(module: str) -> tuple[str, int, str]:
    run = subprocess.run(["lake", "env", "leanchecker", module], cwd=ROOT,
                         stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    return module, run.returncode, run.stdout


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--jobs", type=int, default=4)
    ap.add_argument("--cache", type=Path)
    ap.add_argument("--full", action="store_true")
    ap.add_argument("--root", type=Path, help="the project (default: this script's)")
    args = ap.parse_args()
    global ROOT
    if args.root:
        ROOT = args.root.resolve()

    passed: set[str] = set()
    if args.cache and args.cache.exists():
        passed = {line.strip() for line in args.cache.read_text().splitlines() if line.strip()}

    todo, skipped, keys = [], 0, {}
    for m in modules():
        k = key(m)
        keys[m] = k
        if not args.full and k is not None and f"{m} {k}" in passed:
            skipped += 1
        else:
            todo.append(m)
    print(f"replay: {len(todo)} modules to check, {skipped} already replayed "
          f"({'full run' if args.full else 'incremental'}), {args.jobs} at a time", flush=True)

    failed = []
    with ThreadPoolExecutor(max_workers=max(1, args.jobs)) as pool:
        for m, code, out in pool.map(check, todo):
            if code == 0:
                print(f"replay ok   {m}", flush=True)
                if keys[m] is not None:
                    passed.add(f"{m} {keys[m]}")
            else:
                failed.append(m)
                print(f"replay FAIL {m} (exit {code})\n{out}", flush=True)

    if args.cache:
        args.cache.parent.mkdir(parents=True, exist_ok=True)
        args.cache.write_text("".join(f"{line}\n" for line in sorted(passed)))
    print(f"replay: {len(todo) - len(failed)} passed, {len(failed)} failed, {skipped} skipped")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
