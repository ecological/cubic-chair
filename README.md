# From the cubic chair to polycubes with only asymmetric tilings

**Randal S. Pope** · 22 December 2026 · [Zenodo DOI 10.5281/zenodo.25548250](https://doi.org/10.5281/zenodo.25548250)

[Read the paper (PDF)](https://zenodo.org/records/25548250/files/Cubic_Chair.pdf?download=1) · [Download the archived sources (ZIP)](https://zenodo.org/records/25548250/files/Cubic_Chair_Source.zip?download=1) · [Browse the manuscript](paper/Cubic_Chair.tex) · [Read Theorem C in Lean](lean-real/ChairReal/TheoremC.lean) · [Follow the Lean proof plan](lean/PLAN.md)

An aperiodic tiling can still have a rotation symmetry. Can one solid tile three-dimensional space and force **every** tiling to have no symmetry beyond the identity?

Theorem A constructs an infinite family of such polycubes. Inside each tiling, a hierarchy of cubic chairs rules out translations. The relative positions of the interpenetrating networks then rule out rotations. The first example has 11 networks and 243,509,112 unit cubes.

The paper also gives a 56-cube topological ball whose tilings have at most eight symmetries (Theorem B). The two-color rule for the cubic chair forces the hierarchy by matching equal colors on shared faces (Theorem C). Theorems D and E explain the six extra translation classes that appear when two of the three colors are merged and why the unmarked partitions stay the same.

## Check Theorem C in Lean

[Theorem C](lean-real/ChairReal/TheoremC.lean) is formalized in real Euclidean three-space. The proof starts with arbitrary isometric copies of the marked chair, including reflections. It derives a common grid, a unique hierarchy of doubled chairs and the absence of nonzero translation periods. One tiling attains all three symmetry bounds.

From the repository root, run the following with Git, Python 3.10 or later and [Lean 4.31.0 with Lake](https://lean-lang.org/install/).

```sh
python3 verify.py --lean-real
```

The command fetches the required Mathlib cache, builds the proof, audits the axiom dependencies of 154 declarations and replays the 12 new proof modules in the kernel. See the [real-space proof guide](lean-real/README.md) for the definitions and audit details.

## Reproduce the finite checks

From the repository root, run the following command with Python 3.10 or later. Only the standard library is needed. Leave assertions enabled.

```sh
python3 verify.py
```

On Windows, use `py -3` in place of `python3`. The script checks the paper's source hashes, runs the finite computations and prints `All requested checks passed.` when the Python suite succeeds. See the [guide to the checks](paper/README.md) for the individual programs and [recorded output](paper/anc/verification.txt) for comparison.

| Command from the repository root | What it checks or produces |
| --- | --- |
| `python3 verify.py --volume` | Compiles the independent C++17 traversal for the 11-network example and compares it with [the archived log](paper/anc/checks/volume.log). Requires g++ and about 1 GiB of free memory. |
| `python3 verify.py --pdf` | Runs pdfLaTeX twice and writes `build/Cubic_Chair.pdf`. See the [TeX requirements](paper/README.md#read-or-rebuild). |
| `python3 verify.py --lean-real` | Builds Theorem C over the reals, audits 154 declarations and replays all 12 extension modules. Requires Lean 4.31.0, Lake and Git. |
| `python3 verify.py --lean-fast` | Builds 147 Lean modules, checks the axiom dependencies of 509 declarations and runs the compiled shell enumeration. Requires Lean 4.31.0 and Lake. |
| `python3 verify.py --lean` | Builds all modules in the standard-library core under `lean/`, including 24 memory-intensive census computations, audits axiom dependencies and replays the proofs in Lean's kernel. Also runs the executable shell check. |
| `python3 verify.py --zenodo DIR` | Checks both original downloads in `DIR` against [ZENODO.sha256](ZENODO.sha256). Use the downloaded PDF and ZIP with their original names. |

Flags select which checks run. Add `--lean-real` for the Mathlib proof of Theorem C or `--paper` for the Python suite.

## Automated checks

[GitHub Actions](https://github.com/ecological/cubic-chair/actions/workflows/verify.yml) runs the Python checks, the C++ traversal, the PDF build, the quick Lean build with the shell check and the Euclidean Theorem C audit on pushes to `main` and on pull requests. To include the full census and kernel replay, select **Run workflow**, check **Include the full census, axiom audit and kernel replay**, and run it on the desired branch. The full run processes the census in sequence to limit memory use.

The [workflow](.github/workflows/verify.yml) has read-only repository permissions. It never publishes a release or updates Zenodo.

## What Lean verifies

**Theorem C in Euclidean space.** The declaration `Chair.Spatial.RealSpace.theoremC` assumes the [closed chairs cover space, have disjoint interiors and agree in color on positive-area overlaps](lean-real/ChairReal/Registration.lean). [Lebesgue](lean-real/ChairReal/Lebesgue.lean) supplies real floors and planar Lebesgue measure to the [spatial registration theorem](lean/Chair/SpatialBinary.lean). [Edges](lean-real/ChairReal/Edges.lean) proves that including or discarding panel edges leaves the matching rule unchanged.

After erasing the colors, [every tile still belongs to a unique group of eight](lean-real/ChairReal/EuclideanHierarchy.lean) at every scale. The proof tests every similarity image of the paper's prescribed substitution, allowing reflections. Two candidate groups sharing one tile have the same eight members. Neither the unmarked partition nor the center set has a nonzero translation period.

The largest orders of the Euclidean symmetry groups are **16** for the [marked family](lean-real/ChairReal/Marked.lean), **8** for its orientation-preserving subgroup and **48** for the [unmarked partition](lean-real/ChairReal/EuclideanSymmetry.lean). A symmetry must permute the individual solids and, in the marked case, carry each solid's ink with it.

### The registered proof

The discrete part starts from a nonempty collection of disjoint chairs on the grid. Require a whole marked partner for every marked square, and require a cell to be occupied whenever it has at least one occupied face neighbor on each of the three axes. [Pairing](lean/Chair/Pairing.lean) proves these local conditions are equivalent to complete coverage with legal binary matches. [FrameChoice](lean/Chair/FrameChoice.lean) and [Stabilizers](lean/Chair/Stabilizers.lean) justify the use of proper representatives for binary chairs, including reflected copies.

1. [Lemma 1](lean/Chair/LemmaOne.lean) proves the exact neighborhood counts. There are 154 full-rule shells and 197 binary shells. Reversal leaves 145 binary shells, with 128 outer I, 16 outer II and one core. The core fills the holes of exactly the seven prescribed partners.
2. [Proposition 1](lean/Chair/PropositionOne.lean) proves unique grouping into eight-chair copies of the substitution. The rescaled groups form another legal binary tiling. A period would halve at every scale.
3. [Existence](lean/Chair/Existence.lean) proves that the nested seed covers the infinite grid without overlaps and obeys both matching rules.
4. [ContactClosure](lean/Chair/ContactClosure.lean) derives the 21 sibling, 30 ordinary and 32 extended contacts. Every actual binary contact in proper frames lies in the extended list and passes the full rule.
5. [TwoHands](lean/Chair/TwoHands.lean) proves that each fixed registered binary tiling has exactly two full directional decorations, one in each hand. No mixture of hands is possible.
6. [Proposition 2](lean/Chair/Sharp.lean) counts all symmetry motions on the grid, including those with a translation component. The [seed](lean/Chair/SeedSymmetry.lean) realizes all three bounds.
7. [GapStats](lean/Chair/GapStats.lean) and [Completion](lean/Chair/Completion.lean) verify both passes of §17 and propagate the 8, then 18, then 22 guaranteed exterior cells to the whole lattice.

**Why the corner condition matters.** A [periodic packing](lean/README.md#why-marked-pairs-alone-do-not-suffice) satisfies every face match and pairs every marked square. All its chairs are connected through marked contacts, yet only 7/9 of the lattice cells are occupied. [PorousSpatial](lean/Chair/PorousSpatial.lean) proves that no spatial tiling can contain this packing, even if additional chairs may be tilted and all color restrictions are dropped.

**Scope of the formalization.** Theorems A, B, D and E and Corollary 1 still have open steps. See the [core proof guide](lean/README.md), [core verification record](lean/verification.txt) and [proof plan](lean/PLAN.md).

## Citation and provenance

Please cite the [Zenodo preprint](https://doi.org/10.5281/zenodo.25548250) using [CITATION.cff](CITATION.cff). For a specific computation or formal proof, include the Git commit as well.

The [paper directory](paper/) contains the unpacked Zenodo source archive, including its figures, data and scripts. The Lean project is separate, and work on it can continue independently of the archived preprint. The paper's final page and the [Lean notes](lean/README.md) describe the use of AI.
