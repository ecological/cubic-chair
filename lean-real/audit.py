"""Build ChairReal, check transitive axiom reports, and replay the new modules."""
from pathlib import Path
import argparse
import os
import re
import subprocess
import sys

root = Path(__file__).resolve().parent
os.chdir(root)
os.environ.setdefault("LEAN_NUM_THREADS", "2")
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--core", action="store_true",
                    help="Replay all built Chair modules in addition to the extension")
args = parser.parse_args()
lake = ["lake"]


def run(*cmd):
    proc = subprocess.run(cmd, encoding="utf-8", stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    print(proc.stdout, end="", flush=True)
    proc.check_returncode()
    return proc.stdout


if "version 4.31.0," not in run(*lake, "env", "lean", "--version"):
    sys.exit("Expected Lean 4.31.0")
run(*lake, "build", "ChairReal")
audit = Path("Audit.lean").read_text(encoding="utf-8")
expected = re.findall(r"^#print axioms (\S+)", audit, flags=re.M)
report = run(*lake, "env", "lean", "-DwarningAsError=true", "Audit.lean")
results = re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", report)
names = [name for name, _ in results]
required = {
    "Chair.Spatial.RealSpace.theoremC",
    "Chair.Network.theoremA",
    "Chair.Network.example_eleven",
    "Chair.Network.propositionThree",
    "Chair.Network.corollaryOne",
    "Chair.Network.recognize",
    "Chair.Network.axis_line",
    "Chair.Network.chart_links",
    "Chair.Network.theoremA_construction",
    "Chair.Network.asymmetric_of_recovered",
    "Chair.Network.group_of_recovery",
    "Chair.BallTopology.theoremB",
    "Chair.BallTopology.theoremB_bound",
    "Chair.BallTopology.Search.initial_choices",
    "Chair.BallTopology.Search.reject_sound",
    "Chair.BallTopology.Search.live30_valid",
    "Chair.BallTopology.Search.final_rule",
    "Chair.BallTopology.theoremB_construction",
    "Chair.BallTopology.theoremB_of_test",
    "Chair.Offsets.proposition_four",
    "Chair.Spatial.RealSpace.Labels.propositionFive",
    "Chair.Census.Shells.propositionSix",
}
if missing := required - set(expected):
    sys.exit(f"Missing extension declarations from the axiom audit: {sorted(missing)}")
if sorted(expected) != sorted(names) or len(names) != len(set(names)):
    sys.exit("The list of checked declarations is incomplete or duplicated")
allowed = {"propext", "Classical.choice", "Quot.sound"}
for name, ax in results:
    extra = {x.strip() for x in ax.split(",") if x.strip()} - allowed
    if extra:
        sys.exit(f"Unexpected dependencies in {name}: {extra}")
print(f"Axiom audit passed for {len(results)} declarations.", flush=True)
modules = sorted("ChairReal." + p.stem for p in Path("ChairReal").glob("*.lean"))
# A single target prefix includes the root and its descendants. Run one module
# per invocation so large Mathlib imports have bounded peak memory.
for mod in modules:
    run(*lake, "env", "leanchecker", "-v", mod)
print(f"Kernel replay passed for {len(modules)} proof modules.", flush=True)
if args.core:
    output = run(*lake, "env", "leanchecker", "-v", "Chair")
    print(f"Kernel replay passed for {output.count('replaying Chair.')} core modules.")
