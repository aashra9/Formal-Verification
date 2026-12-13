#!/usr/bin/env python3
"""Run Tau lab notebooks headlessly and check their expected outcomes.

A ``.tau`` notebook is UTF-8 JSON::

    {"format": "tau", "version": 1, "title": "...",
     "cells": [{"id": "...", "kind": "markdown", "source": "..."}, ...]}

Executable cells (``z3``, ``dafny``, ``verilog``, ``python``) carry an
expectation directive on their first non-empty line::

    ; expect: unsat          Z3: comma-separated sat/unsat/unknown sequence
    // expect: pass          Dafny: verification succeeds (fail: must fail)
    // expect: pass          Verilog: compiles, runs, prints LAB_PASS
    # expect: pass           Python: exits 0

The runner executes each cell the same way the Tau app does, strips the
directive before running, and exits nonzero on any mismatch.  It needs only the
Python standard library plus the ``z3``, ``dafny``, ``iverilog``/``vvp``, and
``python3`` executables.
"""

from __future__ import annotations

import argparse
import json
import re
import subprocess
import sys
import tempfile
from pathlib import Path

DIRECTIVE_RE = re.compile(r"^\s*(?://|;|#)\s*expect:\s*(.+?)\s*$")
STATUS_RE = re.compile(r"^(sat|unsat|unknown)\b")
VERILOG_MARKER = "LAB_PASS"
EXECUTABLE_KINDS = {"z3", "dafny", "verilog", "python"}


class CellFailure(Exception):
    pass


def split_directive(source: str) -> tuple[str | None, str]:
    """Return (expectation, source-without-directive).

    Only the first non-empty line is inspected; a code cell without a directive
    there has no expectation.
    """
    lines = source.splitlines()
    for index, line in enumerate(lines):
        if not line.strip():
            continue
        match = DIRECTIVE_RE.match(line)
        if match:
            return match.group(1).strip().lower(), "\n".join(lines[:index] + lines[index + 1:])
        return None, source
    return None, source


def cell_label(source: str, kind: str) -> str:
    for line in source.splitlines():
        text = line.strip()
        if not text or DIRECTIVE_RE.match(text):
            continue
        if text.startswith(("//", ";", "#", "--")):
            continue
        return text[:64] + ("..." if len(text) > 64 else "")
    return f"<{kind} cell>"


def run_command(command: list[str], **kwargs) -> subprocess.CompletedProcess:
    return subprocess.run(command, capture_output=True, text=True, timeout=kwargs.pop("timeout", 120), **kwargs)


def run_z3(code: str, timeout: int, workdir: Path) -> str:
    result = run_command(["z3", "-in"], input=code, timeout=timeout, cwd=workdir)
    statuses = [m.group(1) for line in result.stdout.splitlines() if (m := STATUS_RE.match(line.strip()))]
    if not statuses:
        raise CellFailure(f"Z3 produced no status line\nstdout:\n{result.stdout}\nstderr:\n{result.stderr}")
    return ",".join(statuses)


def run_dafny(code: str, timeout: int, workdir: Path) -> str:
    path = workdir / "cell.dfy"
    path.write_text(code, encoding="utf-8")
    result = run_command(["dafny", "verify", str(path)], timeout=timeout, cwd=workdir)
    if result.returncode == 0:
        return "pass"
    tail = (result.stdout + result.stderr).strip().splitlines()[-1:] or ["(no output)"]
    return f"fail [{tail[0][:200]}]"


def run_verilog(code: str, timeout: int, workdir: Path) -> str:
    source = workdir / "design.v"
    source.write_text(code, encoding="utf-8")
    image = workdir / "sim.vvp"
    compile_result = run_command(["iverilog", "-g2012", "-o", str(image), str(source)], timeout=timeout, cwd=workdir)
    if compile_result.returncode != 0:
        raise CellFailure(f"Verilog compile failed\n{compile_result.stderr}")
    result = run_command(["vvp", str(image)], timeout=timeout, cwd=workdir)
    if result.returncode != 0:
        raise CellFailure(f"Verilog simulation failed\nstdout:\n{result.stdout}\nstderr:\n{result.stderr}")
    if VERILOG_MARKER not in result.stdout:
        raise CellFailure(
            f"simulation did not print {VERILOG_MARKER}\nstdout:\n{result.stdout}"
        )
    return "pass"


def run_python(code: str, timeout: int, workdir: Path) -> str:
    path = workdir / "cell.py"
    path.write_text(code, encoding="utf-8")
    result = run_command([sys.executable, str(path)], timeout=timeout, cwd=workdir)
    return "pass" if result.returncode == 0 else f"fail [{result.stderr.strip().splitlines()[-1:] or ''}]"


RUNNERS = {
    "z3": run_z3,
    "dafny": run_dafny,
    "verilog": run_verilog,
    "python": run_python,
}


def check_notebook(path: Path, timeout: int, verbose: bool) -> tuple[int, int, int]:
    """Return (checked, skipped, failed) for one notebook."""
    document = json.loads(path.read_text(encoding="utf-8"))
    if document.get("format") != "tau":
        raise SystemExit(f"{path}: not a Tau document (format != 'tau')")
    print(path)
    checked = skipped = failed = 0
    for index, cell in enumerate(document.get("cells", []), start=1):
        kind = cell.get("kind", "text")
        source = cell.get("source", "")
        if kind not in EXECUTABLE_KINDS:
            continue
        expectation, code = split_directive(source)
        label = cell_label(source, kind)
        prefix = f"  cell {index:02d} [{kind:6s}] {label}"
        if expectation is None:
            print(f"{prefix}\n         FAIL missing 'expect:' directive")
            failed += 1
            continue
        if expectation == "skip":
            print(f"{prefix}\n         skip")
            skipped += 1
            continue
        with tempfile.TemporaryDirectory(prefix="tau-lab-") as tmp:
            try:
                actual = RUNNERS[kind](code, timeout, Path(tmp))
            except CellFailure as error:
                print(f"{prefix}\n         FAIL {error}")
                failed += 1
                continue
            except subprocess.TimeoutExpired:
                print(f"{prefix}\n         FAIL timed out after {timeout}s")
                failed += 1
                continue
        if kind == "z3":
            expected = ",".join(part.strip() for part in expectation.split(","))
            ok = actual == expected
            detail = f"{actual} (expected {expected})"
        else:
            ok = actual.split(" ", 1)[0] == expectation
            detail = actual
        checked += 1
        if ok:
            print(f"{prefix}\n         ok   {detail}")
        else:
            print(f"{prefix}\n         FAIL {detail}")
            failed += 1
    if verbose:
        print(f"  -> {checked} checked, {skipped} skipped, {failed} failed")
    return checked, skipped, failed


def main(argv: list[str]) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("paths", nargs="*", default=["labs/tau"], help="notebooks or directories (default: labs/tau)")
    parser.add_argument("--timeout", type=int, default=120, help="per-cell timeout in seconds (default: 120)")
    parser.add_argument("--verbose", action="store_true", help="print per-notebook totals")
    args = parser.parse_args(argv)

    notebooks: list[Path] = []
    for raw in args.paths:
        path = Path(raw)
        if path.is_dir():
            notebooks.extend(sorted(path.glob("*.tau")))
        elif path.is_file():
            notebooks.append(path)
        else:
            raise SystemExit(f"no such notebook or directory: {path}")
    if not notebooks:
        raise SystemExit("no .tau notebooks found")

    totals = [0, 0, 0]
    for notebook in notebooks:
        for index, value in enumerate(check_notebook(notebook, args.timeout, args.verbose)):
            totals[index] += value
    checked, skipped, failed = totals
    print(f"\n{len(notebooks)} notebook(s): {checked} checked, {skipped} skipped, {failed} failed")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
