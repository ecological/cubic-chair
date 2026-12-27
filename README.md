# From the cubic chair to polycubes with only asymmetric tilings

**Randal S. Pope** · 22 December 2026 · [Zenodo DOI 10.5281/zenodo.25548250](https://doi.org/10.5281/zenodo.25548250)

[Read the paper (PDF)](https://zenodo.org/records/25548250/files/Cubic_Chair.pdf?download=1) · [Download the archived sources (ZIP)](https://zenodo.org/records/25548250/files/Cubic_Chair_Source.zip?download=1) · [Browse the manuscript](paper/Cubic_Chair.tex) · [Follow the Lean proof plan](lean/PLAN.md)

An aperiodic tiling can still have a rotation symmetry. Can one solid tile three-dimensional space and force **every** tiling to have no symmetry beyond the identity?

Theorem A constructs an infinite family of such polycubes. Inside each tiling, a hierarchy of cubic chairs rules out translations. The relative positions of the interpenetrating networks then rule out rotations. The first example has 11 networks and 243,509,112 unit cubes.

The paper also gives a 56-cube topological ball whose tilings have at most eight symmetries (Theorem B). The two-color rule for the cubic chair forces the hierarchy by matching equal colors on shared faces (Theorem C). Theorems D and E explain the six extra translation classes that appear when two of the three colors are merged and why the unmarked partitions stay the same.

## Reproduce the finite checks

From the repository root, run the following command with Python 3.10 or later. Only the standard library is needed. Leave assertions enabled.

```sh
python3 verify.py
```

On Windows, use `py -3` in place of `python3`. The script checks the paper's source hashes, runs the finite computations and ends with `All requested checks passed.` See the [guide to the checks](paper/README.md) for the individual programs and [recorded output](paper/anc/verification.txt) for comparison.

| Command from the repository root | What it checks or produces |
| --- | --- |
| `python3 verify.py --volume` | Compiles the independent C++17 traversal for the 11-network example and compares it with [the archived log](paper/anc/checks/volume.log). Requires g++ and about 1 GiB of free memory. |
| `python3 verify.py --pdf` | Runs pdfLaTeX twice and writes `build/Cubic_Chair.pdf`. See the [TeX requirements](paper/README.md#read-or-rebuild). |
| `python3 verify.py --lean-fast` | Builds 66 Lean modules, checks the axiom dependencies of 282 declarations and runs the compiled shell enumeration. Requires Lean 4.31.0 and Lake. |
| `python3 verify.py --lean` | Builds the entire current Lean project, including 24 memory-intensive census computations, audits axiom dependencies and replays the proofs in Lean's kernel. Also runs the executable shell check. |
| `python3 verify.py --zenodo DIR` | Checks both original downloads in `DIR` against [ZENODO.sha256](ZENODO.sha256). Use the downloaded PDF and ZIP with their original names. |

Flags select which checks run. To include the Python suite alongside other checks, add `--paper`.

## Automated checks

[GitHub Actions](https://github.com/ecological/cubic-chair/actions/workflows/verify.yml) runs the Python checks, the C++ traversal, the PDF build and the quick Lean build with the shell check on pushes to `main` and on pull requests. To include the full census and kernel replay, select **Run workflow**, check **Include the full census, axiom audit and kernel replay**, and run it on the desired branch. The full run processes the census in sequence to limit memory use.

The [workflow](.github/workflows/verify.yml) has read-only repository permissions. It never publishes a release or updates Zenodo.

## What Lean verifies

**The registered two-color rule admits a tiling, and every such tiling has an aperiodic unmarked partition.** Lean proves [existence and aperiodicity](lean/Chair/Signed.lean) with reflections allowed. Even the set of chair centers has no nonzero translation period. The [two rules give exactly the same unmarked partitions](lean/Chair/Extension.lean) on the grid.

The [grid model](lean/Chair/Registered.lean) requires one common cubic lattice. All 48 signed frames are allowed. [FrameChoice](lean/Chair/FrameChoice.lean) proves that each binary chair can be converted to a proper frame without changing its footprint or breaking any match.

1. [Lemma 1](lean/Chair/LemmaOne.lean) proves the exact neighborhood counts. There are 154 full-rule shells and 197 binary shells. Reversal leaves 145 binary shells, with 128 outer I, 16 outer II and one core. The core fills the holes of exactly the seven prescribed partners.
2. [Proposition 1](lean/Chair/PropositionOne.lean) proves unique grouping into eight-chair copies of the substitution. The rescaled groups form another legal binary tiling. A period would halve at every scale.
3. [Existence](lean/Chair/Existence.lean) proves that the nested seed covers the infinite grid without overlaps and obeys both matching rules.
4. [ContactClosure](lean/Chair/ContactClosure.lean) derives the 21 sibling, 30 ordinary and 32 extended contacts. Every actual binary contact in proper frames lies in the extended list and passes the full rule.

The [Lean project](lean/README.md) is a partial formalization of the paper. Theorem C also requires passage from arbitrary Euclidean placements to the grid model and the sharp symmetry bounds. No main theorem A–E has a complete Lean proof yet. See the [verification record](lean/verification.txt) and [remaining steps](lean/PLAN.md).

## Citation and provenance

Please cite the [Zenodo preprint](https://doi.org/10.5281/zenodo.25548250) using [CITATION.cff](CITATION.cff). For a specific computation or formal proof, include the Git commit as well.

The [paper directory](paper/) contains the unpacked Zenodo source archive, including its figures, data and scripts. The Lean project is separate, and work on it can continue independently of the archived preprint. The paper's final page and the [Lean notes](lean/README.md) describe the use of AI.
