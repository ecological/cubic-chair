"""Reproduce the cubic chair checks. Run python3 verify.py --help for options."""

import argparse
from hashlib import sha256
import os
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
PAPER = ROOT / "paper"
LEAN = ROOT / "lean"
REAL = ROOT / "lean-real"


def run(folder, *args, **kwargs):
    print("+", *args, flush=True)
    return subprocess.run(args, cwd=folder, check=True, **kwargs)


def verify_manifest(manifest, folder):
    lines = manifest.read_text(encoding="utf-8").splitlines()
    for line in lines:
        digest, name = line.split("  ", 1)
        path = folder / name
        if sha256(path.read_bytes()).hexdigest() != digest:
            raise SystemExit(f"Checksum mismatch for {path}")
    print(f"Verified {len(lines)} files against {manifest.relative_to(ROOT)}", flush=True)


def check_volume():
    with tempfile.TemporaryDirectory() as temp:
        exe = Path(temp) / ("volume.exe" if os.name == "nt" else "volume")
        run(PAPER, os.environ.get("CXX", "g++"), "-std=c++17", "-O3",
            "anc/checks/volume.cpp", "-o", exe)
        result = run(PAPER, exe, stdout=subprocess.PIPE, text=True)
        print(result.stdout, end="")
        expected = (PAPER / "anc/checks/volume.log").read_text(encoding="utf-8")
        if result.stdout.splitlines() != expected.splitlines():
            raise SystemExit("The voxel traversal differs from the published log.")


def build_pdf():
    out = ROOT / "build"
    out.mkdir(exist_ok=True)
    for _ in range(2):
        run(PAPER, "pdflatex", "-interaction=nonstopmode", "-halt-on-error",
            "-no-shell-escape", "-output-directory=../build", "Cubic_Chair.tex")
    log = (out / "Cubic_Chair.log").read_text(encoding="utf-8", errors="replace")
    if "undefined references" in log or "undefined citations" in log:
        raise SystemExit("Unresolved references after two LaTeX passes.")
    print("Built", out / "Cubic_Chair.pdf")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--paper", action="store_true", help="run all Python checks (default with no flags)")
    parser.add_argument("--volume", action="store_true", help="compile and verify the q=11 voxel traversal")
    parser.add_argument("--pdf", action="store_true", help="build the paper in build/ with pdfLaTeX")
    parser.add_argument("--zenodo", type=Path, metavar="DIR", help="check both downloaded Zenodo files in DIR")
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--lean-fast", action="store_true", help="build and audit ordinary Lean proofs and run the compiled shell cross-check")
    group.add_argument("--lean", action="store_true", help="run the full Lean build, axiom audit and replay")
    parser.add_argument("--ball", action="store_true", help="run the compiled 56-cube neighborhood test")
    parser.add_argument("--lean-real", action="store_true",
                        help="build and audit the Euclidean proofs and replay all extension modules")
    options = parser.parse_args()
    if sys.version_info < (3, 10) or not __debug__ or os.environ.get("PYTHONOPTIMIZE"):
        raise SystemExit("Use Python 3.10 or newer without optimization.")
    if options.zenodo:
        verify_manifest(ROOT / "ZENODO.sha256", options.zenodo)
    if options.paper or not any(vars(options).values()):
        verify_manifest(PAPER / "SHA256SUMS.txt", PAPER)
        run(PAPER, sys.executable, "-B", "anc/checks/run.py")
    if options.volume:
        check_volume()
    if options.pdf:
        build_pdf()
    if options.lean or options.lean_fast or options.lean_real or options.ball:
        verify_manifest(LEAN / "SHA256SUMS.txt", LEAN)
    if options.lean or options.lean_fast:
        if options.lean:
            run(LEAN, sys.executable, "audit.py")
        else:
            run(LEAN, sys.executable, "audit.py", "--quick", "--skip-replay")
        # This is a numerical regression test. Its output is never used as a proof.
        run(LEAN, "lake", "exe", "shellcheck")
    if options.lean or options.ball:
        run(LEAN, "lake", "exe", "ballcheck")
    if options.lean_real:
        verify_manifest(REAL / "SHA256SUMS.txt", REAL)
        if (REAL / "lean-toolchain").read_bytes() != (LEAN / "lean-toolchain").read_bytes():
            raise SystemExit("The core and real-space packages require the same Lean toolchain.")
        run(REAL, "lake", "exe", "cache", "get", "--repo=leanprover-community/mathlib4",
            "Mathlib.MeasureTheory.Measure.Lebesgue.Basic",
            "Mathlib.Analysis.InnerProductSpace.PiL2", "Mathlib.Tactic.Linarith",
            "Mathlib.Data.ZMod.Basic", "Mathlib.Data.Int.Interval", "Mathlib.Tactic.Ring")
        run(REAL, sys.executable, "audit.py")


if __name__ == "__main__":
    main()
