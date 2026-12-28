# From the cubic chair to polycubes with only asymmetric tilings

**Randal S. Pope** · 22 December 2026 · [Zenodo DOI 10.5281/zenodo.25548250](https://doi.org/10.5281/zenodo.25548250)

[Read the paper (PDF)](https://zenodo.org/records/25548250/files/Cubic_Chair.pdf?download=1) · [Download the archived sources (ZIP)](https://zenodo.org/records/25548250/files/Cubic_Chair_Source.zip?download=1) · [Browse the manuscript](paper/Cubic_Chair.tex) · [Read Theorem A in Lean](lean-real/ChairReal/TheoremA.lean) · [Read Theorem B in Lean](lean-real/ChairReal/TheoremB.lean) · [Read Theorem C in Lean](lean-real/ChairReal/TheoremC.lean) · [Follow the Lean proofs](lean/PLAN.md)

An aperiodic tiling can still have a rotation symmetry. Can one solid tile three-dimensional space and force **every** tiling to have no symmetry beyond the identity?

Theorem A constructs an infinite family of such polycubes. Inside each tiling, a hierarchy of cubic chairs rules out translations. The relative positions of the interpenetrating networks then rule out rotations. The first example has 11 networks and 243,509,112 unit cubes.

The paper also gives a 56-cube topological ball whose tilings have at most eight symmetries (Theorem B). The two-color rule for the cubic chair forces the hierarchy by matching equal colors on shared faces (Theorem C). Theorems D and E explain the six extra translation classes that appear when two of the three colors are merged and why the unmarked partitions stay the same.

## What has been formalized?

**[Theorem A](lean-real/ChairReal/TheoremA.lean) is proved for arbitrary Euclidean placements.** For every integer $q>1$ coprime to 210, Lean verifies the $1512q^5$ cubes, whole-face connectivity, existence of a tiling and asymmetry of every tiling. The only geometric hypotheses on a tiling are coverage and disjoint interiors. The common grid and handedness follow from them. The proof allows reflections.

| Result | What Lean checks |
| --- | --- |
| [Proposition 3](lean-real/ChairReal/TheoremA.lean) | A tiling is equivalent, up to one global isometry, to independent chair tilings on the admissible offsets. |
| [Corollary 1](lean-real/ChairReal/NetworkCorollary.lean) | The finite group tile admits left tilings. Every cotiler has trivial left stabilizer. There is a separate proof directly on the lattice. |
| [Theorem B](lean-real/ChairReal/TheoremB.lean) | The 56-cube solid is a face-connected topological ball with no intrinsic symmetry. Every tiling uses one hand and has at most **eight** symmetries, all orientation-preserving. A tiling attains eight. |
| [Theorem C](lean-real/ChairReal/TheoremC.lean) | Real-space registration, unique grouping at every scale, aperiodicity after erasure and sharp symmetry bounds. The matching condition tests positive-area face overlaps. |
| [Theorem D](lean/Chair/TheoremD.lean) and [Theorem E](lean/Chair/TheoremE.lean) | On the registered grid, six exceptional translation classes, the exact lifting criterion and equality of the unmarked partitions. |
| Propositions [4](lean-real/ChairReal/ProjectionBounds.lean), [5](lean-real/ChairReal/EqualityLabels.lean) and [6](lean-real/ChairReal/PropositionSix.lean) | The projection lower bound and cyclic criterion, equality-label classification, and uniform neighborhood frequencies in integral grid-aligned windows. |

**How the 56-cube proof reaches real space.** Start with any one copy. Its cavities [force seven neighboring sites to be filled](lean-real/ChairReal/BallCavity.lean). Lean checks [which placements can fill them](lean-real/ChairReal/BallPrune.lean) and [recovers all 22 sites](lean-real/ChairReal/BallFinal.lean) around the underlying chair. This lets the proof restore a single chair grid throughout space. The [recognition proof](lean/PLAN.md#1-recognizing-the-56-cube-ball) uses no assumption about the output of an external search.

## Check the Lean proofs

From the repository root, run the following with Git, Python 3.10 or later and [Lean 4.31.0 with Lake](https://lean-lang.org/install/).

```sh
python3 verify.py --lean-fast --lean-real
```

This checks 650 declarations in the standard-library core and 437 in the Mathlib extension. It also replays all 84 extension modules in the kernel. For all 188 core modules, the audit of 680 core declarations, the full placement census, both compiled searches and both kernel replays, run `python3 verify.py --lean --lean-real`. See the [real-space proof guide](lean-real/README.md) for the definitions and audit details.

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
| `python3 verify.py --lean-real` | Builds the Euclidean proofs, audits 437 declarations and replays all 84 extension modules. Requires Lean 4.31.0, Lake and Git. |
| `python3 verify.py --lean-fast` | Builds 163 Lean modules, checks the axiom dependencies of 650 declarations and runs the compiled shell enumeration. Requires Lean 4.31.0 and Lake. |
| `python3 verify.py --lean` | Builds all modules in the standard-library core under `lean/`, including 24 memory-intensive census computations, audits axiom dependencies and replays the proofs in Lean's kernel. Audits 680 declarations and runs the shell and ball executables. |
| `python3 verify.py --ball` | Runs the compiled [56-cube search](lean/BallCheck.lean) on its own. Checks the successive counts 645, 163, 67 and 31, the 225 covers, the 21 retained neighborhoods and all 22 sites of the ring. |
| `python3 verify.py --zenodo DIR` | Checks both original downloads in `DIR` against [ZENODO.sha256](ZENODO.sha256). Use the downloaded PDF and ZIP with their original names. |

Flags select which checks run. Add `--lean-real` for the Mathlib proofs or `--paper` for the Python suite.

## Automated checks

[GitHub Actions](https://github.com/ecological/cubic-chair/actions/workflows/verify.yml) runs the Python checks, the C++ traversal, the PDF build, the quick Lean build with the shell check and the Mathlib audit on pushes to `main` and on pull requests. To include the full census and kernel replay, select **Run workflow**, check **Include the full census, axiom audit and kernel replay**, and run it on the desired branch. The full run processes the census in sequence to limit memory use.

The [workflow](.github/workflows/verify.yml) has read-only repository permissions. It never publishes a release or updates Zenodo.

## What Lean verifies

### Why the network tilings have no symmetry

1. [Socket recognition](lean-real/ChairReal/NetworkCavity.lean) starts from one arbitrary tile. A cavity forces another tile onto its grid. The [returning peg](lean-real/ChairReal/NetworkLinks.lean) has to come from the original node, which fixes the matching rule exactly.
2. The links determine a [logical chair tiling](lean-real/ChairReal/NetworkLogical.lean) whose physical copies fill one [periodic region](lean-real/ChairReal/NetworkRegion.lean). This argument initially applies in a different coordinate frame for each network.
3. A [line through a cube](lean-real/ChairReal/NetworkLines.lean) parallel to one of its axes can only meet interiors of cubes sharing that axis. [Projection onto a line](lean-real/ChairReal/NetworkProjection.lean) and [a common interior witness](lean-real/ChairReal/NetworkRecognition.lean) rule out oblique axes in two networks.
4. [Offset alignment](lean-real/ChairReal/NetworkAlignment.lean) forces a common hand and integral offsets. [Intrinsic rigidity](lean-real/ChairReal/NetworkRigid.lean) turns any symmetry of the unmarked solids into a permutation of the actual placements. [The stabilizer proof](lean-real/ChairReal/NetworkStabilizer.lean) shows that only the identity can act this way.

### Theorem C in Euclidean space

The declaration `Chair.Spatial.RealSpace.theoremC` assumes the [closed chairs cover space, have disjoint interiors and agree in color on positive-area overlaps](lean-real/ChairReal/Registration.lean). [Lebesgue](lean-real/ChairReal/Lebesgue.lean) supplies real floors and planar Lebesgue measure to the [spatial registration theorem](lean/Chair/SpatialBinary.lean). [Edges](lean-real/ChairReal/Edges.lean) proves that including or discarding panel edges leaves the matching rule unchanged.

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

### Classification and frequencies

[Theorem D](lean/Chair/TheoremD.lean) gives six exceptional translation classes. In each representative there are four exceptional pairs, two of each type. Their eight endpoints meet at one junction. [Theorem E](lean/Chair/TheoremE.lean) proves that ordinary binary tilings have exactly two lifts under either three-color rule, while exceptional tilings have none. All three models have the same unmarked partitions.

[Proposition 6](lean-real/ChairReal/PropositionSix.lean) counts shells by tile centers in half-open, grid-aligned cubes with integral position and side length. Of the 17 types, 15 occur in every level-three supertile. The other two occur four times each at an exceptional junction and have frequency zero. The convergence threshold is independent of position and tiling.

See the [core proof guide](lean/README.md), [Euclidean proof guide](lean-real/README.md) and [verification history](lean/verification.txt).

## Citation and provenance

Please cite the [Zenodo preprint](https://doi.org/10.5281/zenodo.25548250) using [CITATION.cff](CITATION.cff). For a specific computation or formal proof, include the Git commit as well.

The [paper directory](paper/) contains the unpacked Zenodo source archive, including its figures, data and scripts. The Lean project is separate, and work on it can continue independently of the archived preprint. The paper's final page and the [Lean notes](lean/README.md) describe the use of AI.
