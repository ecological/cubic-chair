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


def check_lean_fast():
    # Compile all ordinary proof modules and the census definitions. The
    # 24 costly reductions and the axiom audit are part of the full run.
    os.environ.setdefault("LEAN_NUM_THREADS", "1")
    targets = ["Chair." + path.stem for path in sorted((LEAN / "Chair").glob("*.lean"))
               if not path.stem.startswith("Census") or path.stem == "CensusCore"]
    run(LEAN, "lake", "build", *targets)
    print(f"Built {len(targets)} Lean targets in the quick check.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--paper", action="store_true", help="run all Python checks (default with no flags)")
    parser.add_argument("--volume", action="store_true", help="compile and verify the q=11 voxel traversal")
    parser.add_argument("--pdf", action="store_true", help="build the paper in build/ with pdfLaTeX")
    parser.add_argument("--zenodo", type=Path, metavar="DIR", help="check both downloaded Zenodo files in DIR")
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--lean-fast", action="store_true", help="build ordinary Lean proofs and run the compiled shell cross-check")
    group.add_argument("--lean", action="store_true", help="run the full Lean build, axiom audit and replay")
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
    if options.lean or options.lean_fast:
        verify_manifest(LEAN / "SHA256SUMS.txt", LEAN)
        if options.lean:
            run(LEAN, sys.executable, "audit.py")
        else:
            check_lean_fast()
        # This is a numerical regression test. Its output is never used as a proof.
        run(LEAN, "lake", "exe", "shellcheck")


if __name__ == "__main__":
    main()
