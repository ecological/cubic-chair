# The cubic chair in Lean 4

This directory contains the standard-library core of the formalization of Randal S. Pope, [From the cubic chair to polycubes with only asymmetric tilings](https://doi.org/10.5281/zenodo.25548250), 22 December 2026. The [Mathlib extension](../lean-real/README.md) uses this core to prove Theorems [A](../lean-real/ChairReal/TheoremA.lean), [B](../lean-real/ChairReal/TheoremB.lean) and [C](../lean-real/ChairReal/TheoremC.lean) in Euclidean space and [Corollary 1](../lean-real/ChairReal/NetworkCorollary.lean) on the lattice. The core proves Theorems [D](Chair/TheoremD.lean) and [E](Chair/TheoremE.lean) on the registered grid. The code and accompanying notes were produced with OpenAI Codex.

## Theorem C in real Euclidean space

Start with [`Chair.Spatial.RealSpace.theoremC`](../lean-real/ChairReal/TheoremC.lean). The [input](../lean-real/ChairReal/Registration.lean) allows any family of isometric placements, including reflections. It requires coverage, disjoint interiors and matching colors on exposed squares wherever they overlap in positive planar Lebesgue area. The common grid follows from these hypotheses.

The [geometric hierarchy](../lean-real/ChairReal/EuclideanHierarchy.lean) is unique even after erasure. At scale `2^n` any two copies of the prescribed eight-child substitution that share a tile consist of the same eight closed solids. The [marked](../lean-real/ChairReal/Marked.lean) and [unmarked](../lean-real/ChairReal/EuclideanSymmetry.lean) symmetry correspondences give sharp bounds of 16 for marked isometries, 8 for orientation-preserving marked isometries and 48 after erasure. One infinite seed attains all three.

Run `python3 verify.py --lean-real` from the repository root to build and audit this result. To replay the imported core modules as well, run `python3 audit.py --core` in [`lean-real/`](../lean-real/) after fetching the Mathlib cache.

## From arbitrary placements to a common grid

Start with [SpatialBinary.lean](Chair/SpatialBinary.lean). The theorem `Chair.Spatial.spatial_binary` gives an explicit tiling and a conclusion for **every** tiling in the model. The initial chairs need not share a frame. For each tiling, one chair supplies a frame in which all chairs lie on the same grid. The registered poses have a unique hierarchy. In the original coordinates, neither the center set nor the family of unmarked closed solids has a nonzero translation period.

A [chair](Chair/PlacedChair.lean) consists of seven unit cubes in one orthonormal coordinate system. [RigidSpace](Chair/RigidSpace.lean) characterizes all maps preserving squared distance, including reflections. [SolidTiling](Chair/SolidTiling.lean) asks that the closed solids cover space and have disjoint interiors. [AreaRule](Chair/AreaRule.lean) compares only exposed panel interiors of distinct chairs, allowing a negligible set of disagreements in every plane.

### How the spatial proof works

1. [RealizeGrid](Chair/RealizeGrid.lean) and [RealizeArea](Chair/RealizeArea.lean) turn the infinite seed into closed spatial tiles. Even a single point in two relative panel interiors determines a grid contact, so the seed has no mismatches there.
2. [SeedChart](Chair/SeedChart.lean) uses a chair as the coordinate frame. [OneCube](Chair/OneCube.lean) recovers a signed frame and translation from any single registered unit cube. All seven of its chair's cubes then register.
3. [LocalFinite](Chair/LocalFinite.lean) assigns disjoint cubes meeting an open cell to distinct points of a fixed finite mesh. [Corner](Chair/Corner.lean) and [CellChart](Chair/CellChart.lean) derive the corner rule at all eight corners from coverage and separation.
4. [MarkedSquare](Chair/MarkedSquare.lean) gives a shorter proof for §16. At the intersection of two protected edges, the opposite cube covers an open part of the marked square. Extending across either edge would put that same face over a blank square or enter an occupied wall. This forces a whole matching square. [GuardTransport](Chair/GuardTransport.lean) and [SpatialPairing](Chair/SpatialPairing.lean) apply the argument to all eight marked panels. This route bypasses the planar path and cut argument.
5. [SpatialCompletion](Chair/SpatialCompletion.lean) applies the discrete proof below. [NoExtras](Chair/NoExtras.lean) excludes residual off-grid chairs. [CenterSpace](Chair/CenterSpace.lean) brings aperiodicity back to the original frame. [SolidSpace](Chair/SolidSpace.lean) recovers each center intrinsically from its unmarked solid.

**Scope of the core.** The scalar field has a linear order and integer floors. Negligible sets include the empty set, are closed under taking subsets, and exclude nonempty open rectangles. The concrete theorem `rational_binary` uses rational coordinates and pointwise agreement. [`real_binary`](../lean-real/ChairReal/Lebesgue.lean) applies the same general theorem directly to real coordinates and Lebesgue-null exceptions. [Panels](../lean-real/ChairReal/Panels.lean) and [Edges](../lean-real/ChairReal/Edges.lean) justify the interior and boundary conventions.

## Main registered result

Start with [RegisteredC.lean](Chair/RegisteredC.lean). The theorem `Chair.Census.registered_binary_rule` combines infinite coverage, unique grouping at every level, absence of unmarked periods, sharp symmetry bounds and a single infinite example attaining them. The bounds are 16 for marked grid motions, 8 for orientation-preserving marked motions and 48 after erasure. [Sharp](Chair/Sharp.lean) requires an exhaustive list without repetitions for each group. Motions may have a nonzero translation component.

The input [PartialChair](Chair/Pairing.lean) is a **nonempty disjoint packing** in proper binary representatives on one grid, with two local conditions.

1. Each marked panel has a whole marked partner across it.
2. A site with at least one occupied face neighbor on each of the three axes is occupied.

The theorem `local_iff_grid` proves that this is equivalent to [GridTiling](Chair/Registered.lean) for the binary rule. Pairing and disjointness force agreement even at contacts initially left unspecified. For global coverage, [GapStats](Chair/GapStats.lean) verifies the complete table in §17. [Completion](Chair/Completion.lean) applies the exclusions in every chair's frame and propagates occupancy by lattice connectivity.

| Guaranteed cells | Triples tested | Surviving triples | Distinct possible centers | Next guarantee |
| ---: | ---: | ---: | ---: | ---: |
| 8 | 14 | 6 | 4 | 18 |
| 18 | 4 | 0 | 0 | 22 |

A surviving triple means the finite test admits a witness. It need not extend to an infinite tiling. The certificate for every failed triple checks the whole search, including each neighbor's transported guarantees.

[FrameChoice](Chair/FrameChoice.lean) and [Stabilizers](Chair/Stabilizers.lean) justify unique proper representatives for binary chairs in all 48 signed frames. [Signed](Chair/Signed.lean) and [PropositionOne](Chair/PropositionOne.lean) exclude periods of the unmarked partition and even the center set. [Extension](Chair/Extension.lean) proves that both rules realize the same unmarked partitions. [TwoHands](Chair/TwoHands.lean) proves that each fixed **binary** tiling has exactly two full directional decorations before taking equivalence under motions. This count does not concern the number of binary markings on a given unmarked partition.

## Why marked pairs alone do not suffice

The following example supplements the paper. It tests whether the geometric corner argument could be dropped. [Porous.counterexample](Chair/Porous.lean) proves that the answer is **no** for the local grid criterion. Every marked panel has a whole marked partner. All contacts match, all chairs are disjoint in the cell model, and even the [marked contact graph is connected](Chair/PorousConnected.lean). The packing still has holes.

Use ordinary units for the centers of the bounding boxes. At every point `v = (x,y,z)` satisfying both congruences

* `x − y ≡ 0 (mod 3)`
* `x + y + z ≡ 0 (mod 6)`

place an identity chair at `v` and a second chair at `v + (0,0,2)` with signed row frame `(−2,−1,−3)`. This frame sends `(a,b,c)` to `(−b,−a,−c)` and is proper. [PorousPairs](Chair/PorousPairs.lean) checks the eight partners of each representative and transports them to every translate. The packing repeats every six units along each coordinate axis.

For a **cell lower corner** `(i,j,k)`, the cell is empty precisely when `i − j` is nonzero modulo 3 and `i + j + k` is 2 or 3 modulo 6. [PorousCells](Chair/PorousCells.lean) uses the equivalent doubled-center coordinates `(2i+1,2j+1,2k+1)`. It proves that the two tiles occupy 14 distinct classes out of 18, giving density **7/9**. Each empty cell has exactly two perpendicular empty face neighbors. The other four neighbors supply at least one occupied cell on every axis, so the corner rule fails at every hole.

[PorousSpatial](Chair/PorousSpatial.lean) shows that even arbitrary spatial copies cannot complete this packing. A registered chair needs a cell with three distinct neighbors in that chair. Each vacancy has only two vacant neighbors. Yet the spatial corner rule forces a registered cube into a vacancy, and one such cube registers its whole chair. This contradiction uses no color restrictions. The example was found by a finite periodic search. Its Lean proof checks the explicit construction on the infinite lattice independently of the search.

## Reproduce the core audit

Use the [Lean toolchain](https://lean-lang.org/install/) with Lake. The pinned version is Lean 4.31.0. The proofs import only Lean's standard library and local modules. From this directory run one of the following commands with Python 3.10 or later.

| Command | Scope |
| --- | --- |
| `python3 audit.py --quick` | Build and replay 163 modules, including all dependencies of the registered result, and check 650 declarations. |
| `python3 audit.py` | Also include the 24 standalone placement counts and their summary, for 188 modules and 680 declarations. The wrapper builds those counts sequentially by default to limit memory use. |
| `lake exe shellcheck` | Independently run the [compiled enumeration](ShellCheck.lean). Its output is a regression check. |
| `lake exe ballcheck` | Run the [integer neighborhood search](Chair/BallTest.lean) for the 56-cube ball. See its [soundness proof](../lean-real/ChairReal/BallSearch.lean). |

Use a fresh clone for a clean build. The initial toolchain installation may need network access. The core builds without Mathlib. [Audit.lean](Audit.lean) lists the declarations. The wrapper checks for dependencies outside `propext`, `Classical.choice` and `Quot.sound`, then uses `leanchecker` to replay compiled modules in Lean's kernel. The extra option `--skip-replay` omits only this second pass. See [verification.txt](verification.txt) for the earlier verification checkpoints. No proof uses an admitted goal, custom axiom or `native_decide`.

Each placement count splits a list equality into one `decide +kernel` proof per frame. This limits peak memory without changing the counts or the axiom policy. On machines with spare memory, set `CHAIR_AUDIT_JOBS=2` to batch two independent census modules at a time and run two kernel replays concurrently. The default is one. Lake and Lean use `LEAN_NUM_THREADS` separately.

## Checking the shell census

[LemmaOne.lean](Chair/LemmaOne.lean) proves exact results about the original search. A lower bound comes from lists of valid shells, proved pairwise distinct up to reordering. For the upper bound, each branching certificate chooses an uncovered cell. Lean checks that every possible owner is included and that each skipped option conflicts with a previous choice. The evidence identifies overlapping cells or mismatched panels. A leaf must cover the ring. A dead end has no eligible owner. The two bounds coincide, so each output matches a supplied witness. The reversal test and the structural classification are then transported to the actual search.

The committed certificates suffice to build the proofs. The following optional commands regenerate all ten data and check files from the paper's scripts. Lean checks the resulting terms regardless of how they were produced.

```sh
python3 -B generate_shells.py
python3 -B generate_sparse.py
python3 -B generate_owners.py
python3 -B generate_tree_checks.py
python3 -B generate_gaps.py
```

## Where to start reading

Open [Chair.lean](Chair.lean) for the core imports. Every module includes its scope. In the editor, inspect the formal statements before expanding their proofs. These three illustrate different levels of completion.

* **Chair.Panels.classification** is a conclusion for arbitrary labels on the 24 panels in the prescribed poses. It recovers the graph from placed panels, including multiplicities. A labeling is compatible exactly when it has the value at panel 3 on marked panels and the value at panel 1 elsewhere. These values may coincide. The result concerns the prescribed child frames and contributes to Proposition 5.
* **Chair.Rotations.obstruction** is the final implication of §13. Positions are integer vectors in units of D. The set S can represent the full inverse image of the residue offsets. The theorem requires an odd modulus, a proper rotation, the projection condition, zero and a different residue, forward preservation of the lifts and exclusion of nonzero translation powers. It deduces that the rotation and the displacement are both trivial. [NetworkSymmetry](../lean-real/ChairReal/NetworkSymmetry.lean) applies this obstruction to the registered networks. Separating all offsets is essential, including sets other than the cyclic construction.
* **Chair.BallSteps.ball_reduction** verifies a new finite certificate. It proves that the specified solid with 56 distinct cells reduces in 55 permitted steps to the singleton with lower corner (3,1,2). The meaning of a permitted step is fully defined in the file. [BallReduction](../lean-real/ChairReal/BallReduction.lean) relates the steps to homeomorphisms of unions of closed cubes.

## Module index

| Module in Chair/ | Verified conclusion | Connections and open steps |
| --- | --- | --- |
| Census and CensusCore | Generate all signed-frame placements in the stated displacement box. The full and binary candidate counts are 2,388 to 307 and 1,194 to 572. | The frame counts are separate from the branching certificates. See LemmaOne for the complete shells. |
| Neighbor and Registered | Prove the displacement bound, panel-contact criterion and candidate pool characterizations. Every registered tiling with the root has an exact shell in the search output. | SpatialCompletion supplies a grid in a chosen frame. |
| Pivot and Unique | The implemented search returns each exact cover once up to permutation, for duplicate-free pools and enough fuel. Both concrete pools are duplicate-free. | Applied to both searches in LemmaOne. |
| Frame, Equivariance and Reroot | Changing to a neighboring chair's frame preserves the matching tests. Reversal keeps the shell of every registered binary tiling. | Applied at arbitrary tiles in Outer and Grouping. |
| Witness, Valid, ExampleStats, Branch, BranchSplit, Reject, Owners and CensusTransfer | Validate witnesses, check every omitted branch and transfer counts and predicates to the search up to permutation. | The two bounds meet in LemmaOne. |
| Improper, ShellTypes and LemmaOne | Of 307 full-rule matching poses, 245 are improper. All 34 poses in the 154 shells are proper. The 197 binary shells use 53 poses. Reversal leaves 145 shells and 33 poses. The split is 128, 16 and 1. | A retained shell need not extend to a whole tiling. |
| Axial, Parity, LocalGroup, GroupGeometry, Outer, Grouping and CoreParity | The outer centers form one parity class. Each tile belongs to exactly one prescribed group with a doubled footprint. All group centers have common parity. | ParentDefs, ParentGrid and Seams rescale the groups and recover the binary rule. |
| Period, Erasure and PropositionOne | Center periods halve under grouping. Erased tile periods preserve centers. Every registered binary tiling has an aperiodic unmarked partition. | SolidSpace and SpatialBinary extend the period result to spatial solids. |
| SeedDefs, SeedMotion, SeedChecks, Inflation, SeedLimit and Existence | The nested seed gives a registered tiling obeying both rules. Its level i covers the cube of radius 2^i. | SeedSymmetry and Sharp count the symmetries of this same limit. |
| Dissection | The 56 distinct child cells partition the doubled chair. The eight poses agree with a recentered Chair44 table. | [Hierarchy](../lean-real/ChairReal/Hierarchy.lean) transports the footprints to closed solids, including boundaries. |
| Panels | The 48 internal squares force the two classes of labels, allowing the constant case. | Use the hierarchy to establish the aperiodicity part of Proposition 5. |
| Transmission | Each parent face has four distinct subsquares with the correct number of marks. The marked and full rings have 8 and 22 cells. | Seams uses the counts across actual parent seams. |
| Covers | Generic soundness and completeness up to permutation for finite exact covers with whole-pose compatibility. | Applied in Pivot, Unique and the certified enumeration. |
| Descent | Repeated halving forces the zero period under explicit hierarchy hypotheses. The one-color mod-seven chair construction has a unique owner for every lattice cell and a nonzero period. | PropositionOne applies the descent argument to registered tilings. |
| Contacts | The two appended panel tables have the recorded projection and switch properties. Thirty supplied poses satisfy the full, color and arrow tests in proper frames. The exceptional poses pass the full test but cannot lift. | ContactClosure and Extension prove the contact count and universal inclusion. |
| FrameChoice, Stabilizers and Signed | The full stabilizer is trivial, the binary stabilizer consists of the identity and the exchange J of the first two axes, and reflection preserves the substitution after normalization. Both rules are aperiodic on the grid with all signed frames allowed. | HandLocal and HandPropagation prove the common hand. |
| ContactClosure and Extension | The directed sibling set has size 21. The ordinary and extended lists of sizes 30 and 32 are closed under substitution. Every registered binary tiling in proper frames obeys the full rule. | Classify the global occurrences of the exceptions. |
| MarkedContacts, HandLocal, HandPropagation and TwoHands | Every face contact has a marked pair. The directional rule forces a common hand. Both choices are legal and exhaustive. | These results concern registered chairs. |
| SymDefs, SignedMoves, SymInj, MarkedBound, SeedSymmetry and Sharp | The linear part determines a grid symmetry. Three disjoint translates of the marked frames give the bounds 16 and 8. The erased bound is 48. All three are sharp. | [EuclideanSymmetry](../lean-real/ChairReal/EuclideanSymmetry.lean) and [Marked](../lean-real/ChairReal/Marked.lean) identify the spatial groups with these grid motions. |
| Protected and Cuts | Check the blank panels or walls protecting perpendicular edges. For aligned squares with the stated generic cuts, protection on one side forces identical subdivisions. | SpatialPairing uses the guards directly and bypasses the cut hypotheses. |
| Orthant and Cone | In a cone meeting the positive octant in an open box, exclusion of the adjacent open octants forces containment. The inward cube edges must be the coordinate axes. | Tangent and Corner supply the premises for oriented spatial cubes. |
| PartialGrid, GapDefs, GapTree, GapPass, GapStats, Completion, Pairing and RegisteredC | The two local conditions force all 22 ring cells and then all sites. The legal parent construction iterates to every natural level. | SpatialCompletion supplies both conditions. |
| PorousDefs, PorousCells, PorousPairs, Porous and PorousConnected | An infinite periodic packing with connected marked contacts has density 7/9 and fails the corner rule at every hole. | Supplementary example distinguishing local pairing from coverage. |
| Rotations | All 24 proper signed permutations are covered. A power is a translation. For every nonidentity rotation, one projection is fixed and a fixed difference forces a zero projection. | Prove registration, handedness and the offset assumptions for the solid. |
| Offsets | All lifts of the cyclic construction satisfy the 13 projection tests whenever the modulus is coprime to 210. | [ProjectionBounds](../lean-real/ChairReal/ProjectionBounds.lean) proves necessity and the lower bound. [NetworkRealization](../lean-real/ChairReal/NetworkRealization.lean) constructs the tilings. The converse in Proposition 3 needs geometric recovery. |
| GroupCells | The full-frame product tiling condition is equivalent to a cell partition under the displayed assumptions. A left stabilizer carries the corresponding cell images onto one another. | [LatticeGroup](../lean-real/ChairReal/LatticeGroup.lean) and [GroupBridge](../lean-real/ChairReal/GroupBridge.lean) instantiate the faithful action and the tiling equivalence. The asymmetry input from A remains open. |
| Transfers | Computing the eight moves from marked panels and tangent vectors gives both lists of edits in §14. | Prove cancellation in infinite tilings. |
| BallSteps, BallConnectivity | The exact 56 cubes are connected through faces. A chain of 55 permitted deletions ends at a single cube. | [BallReduction](../lean-real/ChairReal/BallReduction.lean) gives the three-ball homeomorphism. |
| BallPacking, BallRestoration, BallTest | The eight edits are reciprocal on every binary grid. Supplying legal owners of the logical ring recovers a tiling from a nonempty, disjoint component. | [BallPrune](../lean-real/ChairReal/BallPrune.lean) and [BallFinal](../lean-real/ChairReal/BallFinal.lean) certify the required owners. [Theorem B](../lean-real/ChairReal/TheoremB.lean) applies this to arbitrary Euclidean tilings. |
| Junctions, JunctionTable, JunctionDescent, JunctionLimit, TheoremD | Nine possible junctions, six exceptional classes, a unique junction point and four exceptional pairs. | [Theorem D](Chair/TheoremD.lean) includes both existence and exhaustiveness. |
| Lifts, Flicker, TheoremE | The projected color and arrow spaces, two lifts of each ordinary tiling and equality of all unmarked partitions. | [Theorem E](Chair/TheoremE.lean) includes all signed placements on the fixed grid. |
| ShellTable, ShellGeometry, ShellNames, ShellOccurrence | The exhaustive search gives 81 inputs and 18 possible child outputs. The extra shell H cannot occur. | [ShellOccurrence](Chair/ShellOccurrence.lean) proves all 17 remaining shells occur and counts both exceptional types. |
| Frequencies, ShellCounts, ShellDiameter | The table counts actual supertiles. The count error is at most six, and all ordinary counts are positive from level three. | [PropositionSix](../lean-real/ChairReal/PropositionSix.lean) gives the uniform limit in translated grid cubes. |

## Related proofs

The [proof guide](PLAN.md) separates the network and offset arguments of Theorem A, the topology and recognition problems of Theorem B, and the classification and frequency results. The 56-cell doubled chair in the hierarchy and the edited 56-cell ball of Theorem B are different solids.

## Sources and review boundary

The [published files](https://zenodo.org/records/25548250) were corrected in place on version 1.0 after the first Lean checkpoint. [ZENODO.sha256](../ZENODO.sha256) records the SHA-256 digests of both corrected downloads. The [paper source](../paper/) includes the comparison with Kamenetsky's Appendix A. This comparison currently runs in Python. The Lean project has continued independently of the archived sources.

The data in Contacts.lean come from the article and its source scripts. The 30 listed poses form a verified invariant for the seed. ContactClosure also proves equality with the list generated by a substitution step from the sibling contacts. This does not rely on a claim that all locally allowed shells extend to tilings. The cached tables in Panels.lean and Junctions.lean are compared to computations from the definitions by the kernel. ShellNames.lean verifies the 17-name transition table in Frequencies.lean against the geometric substitution. No Python output is imported as a Lean axiom.

The Chair44 comparison in Dissection.lean uses Table 1 of Ioannis Tsiokos, [A Strongly Aperiodic Monotile in Three Dimensions](https://arxiv.org/abs/2609.19214) and the [associated data](https://github.com/ioannist/six-birds-tiles/tree/main/lean/R44), with attribution in the source. The project imports no Chair44 proofs. Its common subdivision does not identify the two sets of matching rules or physical objects.

Consult [Validating a Lean proof](https://lean-lang.org/doc/reference/latest/ValidatingProofs/) for the role of the kernel and axiom audits. Formal validation always leaves a human review of definitions, transcribed inputs and correspondence with the published statements.
