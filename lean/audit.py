"""Rebuild, inspect dependencies of public theorems, and replay the kernel."""
from pathlib import Path
import os
import re
import subprocess
os.chdir(Path(__file__).resolve().parent)
os.environ.setdefault("LEAN_NUM_THREADS", "1")

def run(*cmd):
    p = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                       encoding="utf-8")
    print(p.stdout, end="", flush=True)
    p.check_returncode()
    return p.stdout

version = run("lake", "env", "lean", "--version")
if "version 4.31.0," not in version:
    raise SystemExit("Use the toolchain in lean-toolchain")
# The census checks are deliberately stored in independent modules. Building
# them sequentially keeps trusted kernel reduction below ordinary workstation
# memory limits. Lake will reuse these results in the final project build.
census_chunks = [
    *(f"Chair.CensusFullTouch{i}" for i in range(4)),
    *(f"Chair.CensusFullPool{i}x" for i in range(12)),
    *(f"Chair.CensusBinaryTouch{i}" for i in range(2)),
    *(f"Chair.CensusBinaryPool{i}x" for i in range(6)),
]
for target in census_chunks:
    run("lake", "build", target)
run("lake", "build")
results = run("lake", "env", "lean", "Audit.lean")
checks = Path("Audit.lean").read_text(encoding="utf-8").count("#print axioms")
matches = re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", results)
if len(matches) != checks or len(set(name for name, _ in matches)) != checks:
    raise SystemExit("Unexpected number of axiom reports")
standard = {"propext", "Classical.choice", "Quot.sound"}
for name, ax in matches:
    extra = {x.strip() for x in ax.split(",") if x.strip()} - standard
    if extra:
        raise SystemExit(f"Unexpected dependencies in {name} {extra}")
print(f"Checked {checks} distinct declarations against the standard axiom list.",flush=True)
ordinary_modules = [
    "Chair.BallSteps", "Chair.Contacts", "Chair.Covers", "Chair.Descent",
    "Chair.Dissection", "Chair.Frequencies", "Chair.GroupCells",
    "Chair.Junctions", "Chair.Lifts", "Chair.Offsets", "Chair.Panels",
    "Chair.Rotations", "Chair.Transfers", "Chair.Transmission",
]
replay_modules = ["Chair.CensusCore", *census_chunks, "Chair.Census", *ordinary_modules]
for target in replay_modules:
    run("lake", "env", "leanchecker", "-v", target)
print(f"Kernel replay completed for {len(replay_modules)} modules.")
