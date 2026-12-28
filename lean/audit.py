"""Rebuild, inspect dependencies of public theorems, and replay the kernel."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import argparse
import os
import re
import subprocess
os.chdir(Path(__file__).resolve().parent)
os.environ.setdefault("LEAN_NUM_THREADS", "1")

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--quick", action="store_true",
                    help="omit the 24 standalone placement counts and their summary module")
parser.add_argument("--skip-replay", action="store_true",
                    help="build and inspect axioms without a second kernel pass")
options = parser.parse_args()


def run(*cmd, source=None):
    p = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                       encoding="utf-8", input=source)
    print(p.stdout, end="", flush=True)
    p.check_returncode()
    return p.stdout

version = run("lake", "env", "lean", "--version")
if "version 4.31.0," not in version:
    raise SystemExit("Use the toolchain in lean-toolchain")
# Bound the number of independent census targets in each Lake invocation.
# One is the low-memory default. Use the same limit for concurrent replays.
jobs = int(os.environ.get("CHAIR_AUDIT_JOBS", "1"))
if jobs < 1:
    raise SystemExit("CHAIR_AUDIT_JOBS must be positive")
census_chunks = [
    *(f"Chair.CensusFullTouch{i}" for i in range(4)),
    *(f"Chair.CensusFullPool{i}x" for i in range(12)),
    *(f"Chair.CensusBinaryTouch{i}" for i in range(2)),
    *(f"Chair.CensusBinaryPool{i}x" for i in range(6)),
]
ordinary_modules = sorted(
    "Chair." + p.stem for p in Path("Chair").glob("*.lean")
    if p.stem != "Census" and "Chair." + p.stem not in census_chunks
)
source = Path("Audit.lean").read_text(encoding="utf-8")
if options.quick:
    # Keep the exact same declarations as the full audit apart from
    # the explicitly delimited placement-count section.
    before, rest = source.split("/- Begin standalone placement counts -/")
    counts, after = rest.split("/- End standalone placement counts -/")
    if counts.count("#print axioms") != 30:
        raise SystemExit("Check standalone placement-count audit section")
    imports = "\n".join("import " + mod for mod in ordinary_modules)
    source = before.replace("import Chair\n", imports + "\n", 1) + after
    run("lake", "build", *ordinary_modules)
    replay_modules = ordinary_modules
else:
    for i in range(0, len(census_chunks), jobs):
        run("lake", "build", *census_chunks[i:i+jobs])
    run("lake", "build")
    replay_modules = [*census_chunks, "Chair.Census", *ordinary_modules]

results = run("lake", "env", "lean", "--stdin", source=source)
checks = source.count("#print axioms")
required = {
    "Chair.Census.Junction.theoremD",
    "Chair.Census.Flicker.theoremE",
    "Chair.Census.Shells.seventeen",
    "Chair.Census.Shells.Tower.error",
    "Chair.BallPacking.partition",
    "Chair.BallPacking.restore",
}
matches = re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", results)
if len(matches) != checks or len(set(name for name, _ in matches)) != checks:
    raise SystemExit("Unexpected number of axiom reports")
missing = required - {name for name, _ in matches}
if missing:
    raise SystemExit(f"Missing core declarations from the axiom audit: {sorted(missing)}")
standard = {"propext", "Classical.choice", "Quot.sound"}
for name, ax in matches:
    extra = {x.strip() for x in ax.split(",") if x.strip()} - standard
    if extra:
        raise SystemExit(f"Unexpected dependencies in {name} {extra}")
print(f"Checked {checks} distinct declarations against the standard axiom list.",flush=True)
if not options.skip_replay:
    def replay(target):
        run("lake", "env", "leanchecker", "-v", target)

    with ThreadPoolExecutor(max_workers=jobs) as pool:
        # Consume every result so a failed subprocess fails the audit.
        list(pool.map(replay, replay_modules))
    print(f"Kernel replay completed for {len(replay_modules)} modules.")
