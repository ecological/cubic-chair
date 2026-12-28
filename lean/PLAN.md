# Plan for a complete formalization

[Theorem C](../lean-real/ChairReal/TheoremC.lean) is proved over real Euclidean three-space. The sections below distinguish the checked results from the open work on the other theorems. For each remaining theorem, check both existence and the universal assertions against the preprint.

## Order of work

1. **Checked on the registered grid.** Lemma 1, Propositions 1 and 2, existence, repeated unique grouping, common handedness for the directional rule, and the two passes of §17 are proved. [RegisteredC](Chair/RegisteredC.lean) assembles the grid conclusions of Theorem C.
2. **Checked in spatial coordinates.** [SpatialBinary](Chair/SpatialBinary.lean) proves existence, registration, the hierarchy on the resulting poses, and aperiodicity of unmarked closed solids and centers. Relative placements are arbitrary. The result is parametric in the scalar field and a predicate for negligible sets.
3. **Checked in Euclidean space.** The [Mathlib extension](../lean-real/README.md) instantiates the real-space model, proves physical uniqueness at every scale and identifies the marked and erased symmetry groups in both directions.
4. **Complete the solids and classification.** Give Theorem A a proof uniform in the network parameter, then instantiate its group corollary. Prove the topology and recognition for Theorem B independently. Use the chair hierarchy for Theorems D and E and the frequency results.
5. **Audit the final statements.** Check all quantifiers, hypotheses, existence claims and the particular constructions against the manuscript, then replay the whole formalization from a clean build.

## 1. Reuse the Euclidean model

* [Euclidean](../lean-real/ChairReal/Euclidean.lean) and [Registration](../lean-real/ChairReal/Registration.lean) model arbitrary isometries, closed sets, coverage and disjoint interiors. For A and B extend the model to the edited solids, starting with finite face-connected sets of lower corners. [LocalFinite](Chair/LocalFinite.lean) provides a finite mesh argument for unit cubes in a unit window.
* [Ink](../lean-real/ChairReal/Ink.lean) justifies the unique proper representative of a registered binary chair even when the original placement is improper. Establish the corresponding frame and stabilizer results for the other solids. Derive any common handedness from arbitrary placements.
* Connect lower corners, doubled cell centers, box centers and scaled node coordinates for A and B. Show that the integer footprint results transfer to the corresponding closed solids. Define the induced partitions, symmetries and translation classes for each construction.

## 2. Prove the registered chair results in §§3–6

[Neighbor](Chair/Neighbor.lean) proves the displacement bound, the face-contact criterion and both candidate-pool descriptions on the registered grid. [Pivot](Chair/Pivot.lean) and [Unique](Chair/Unique.lean) prove that the executable search represents each exact cover exactly once up to permutation. [Registered](Chair/Registered.lean) proves that the finite list contains the neighborhood of any tiling satisfying the discrete hypotheses. [Reroot](Chair/Reroot.lean) justifies the reversal filter by changing the reference chair. All of these statements precede numerical evaluation.

| Search | Touching | Compatible | Complete shells | Distinct poses |
| --- | ---: | ---: | ---: | ---: |
| Full | 2,388 | 307 | 154 | 34 |
| Binary | 1,194 | 572 | 197 | 53 |
| Binary after reversal | | | 145 | 33 |

[LemmaOne](Chair/LemmaOne.lean) proves the last two columns and the three structural types with multiplicities 128, 16 and 1. [Improper](Chair/Improper.lean) also verifies the 245 improper matches. No extension assumption enters these results.

### Proposition 1 and existence

[Grouping](Chair/Grouping.lean) proves the unique assignment of each tile to a group. The argument uses a finite packing contradiction for two full parity classes. They would require 245 occupied cells in a window containing only 216 sites. This 245 is unrelated to the number of improper matches. Every core has an outer child with an axial sibling, so the existence of an outer tile follows from the grouping itself. No face-graph connectivity assumption is needed.

[PropositionOne](Chair/PropositionOne.lean) combines parent coverage, separation and mark transmission with descent of center periods. [Existence](Chair/Existence.lean) constructs the increasing seed and proves that the infinite union obeys both rules. The 30-pose table is a closed invariant for this construction.

### Common hand and sharp symmetry bounds

[ContactClosure](Chair/ContactClosure.lean) derives the 21 sibling contacts and both closed lists of sizes 30 and 32. [Extension](Chair/Extension.lean) proves that every registered binary contact in proper frames is in the extended list and that the two rules realize the same unmarked grid partitions. The signed-frame stabilizers, conversion to proper binary poses, and reflection of the substitution are also checked.

[HandLocal](Chair/HandLocal.lean) rules out a mixed pair by taking the proper tile as the reference. [HandPropagation](Chair/HandPropagation.lean) propagates the equality of determinants by walking the lattice. [TwoHands](Chair/TwoHands.lean) verifies reflection invariance of the extended list and classifies the two full decorations of a fixed binary tiling.

[MarkedBound](Chair/MarkedBound.lean) uses one particular coordinate cycle. The linear parts of the symmetries and their two translates by this cycle are disjoint. Otherwise a grid symmetry with that cycle as linear part would cube to a translation, which must vanish. A fixed odd site would then force a fixed proper chair frame. [Sharp](Chair/Sharp.lean) proves upper bounds and exhibits exhaustive lists of sizes 16, 8 and 48 for one seed.

## 3. Remove registration separately in each branch

### C, §§16–17

**Proved for a partial grid.** [Pairing](Chair/Pairing.lean) deduces the initial eight cells and matched colors from whole marked pairs and separation. [GapStats](Chair/GapStats.lean) proves both rows of §17, including the six surviving triples and their four possible centers after the first pass. [Completion](Chair/Completion.lean) transports the guarantees and excludes an absent ring cell, using the corner rule. Axial closure then fills the lattice.

**Why both hypotheses appear.** The [periodic packing](Chair/Porous.lean) is a counterexample to deducing coverage solely from marked pairs and separation, even if the graph of marked contacts is connected. A proof of registration must use some additional consequence of the ambient tiling. The corner rule is sufficient.

**Checked spatial argument.** The [rigid motion theorem](Chair/RigidSpace.lean) represents all distance-preserving placements. [SolidTiling](Chair/SolidTiling.lean) connects closed tiles to constituent cubes. [SpatialPairing](Chair/SpatialPairing.lean) gives a different proof of the marked-square assertion in §16. The opposite cube meets the protected corner, and its bottom face covers an open rectangle there. Agreement forces that face to be marked. A sideways extension across either protected edge would meet a blank panel or a wall. The corner theorem then identifies the entire square. Thus no additional planar path or cut lemmas are needed for this route.

[OneCube](Chair/OneCube.lean) registers the whole chair from one cube and supplies the corner rule. [SpatialCompletion](Chair/SpatialCompletion.lean) obtains the full grid and excludes every residual tile. [SpatialBinary](Chair/SpatialBinary.lean) gives existence from the registered seed and rules out translations of the original centers and unmarked solids. [PorousSpatial](Chair/PorousSpatial.lean) excludes a completion of the 7/9 packing even by arbitrarily oriented chairs without color restrictions.

**Checked Euclidean argument.** [TheoremC](../lean-real/ChairReal/TheoremC.lean) combines the following results.

1. [Lebesgue](../lean-real/ChairReal/Lebesgue.lean) verifies integer floors and the three null-set laws for planar Lebesgue measure. [Panels](../lean-real/ChairReal/Panels.lean) identifies the coordinate interiors with topological interiors in space and in each supporting plane. [Edges](../lean-real/ChairReal/Edges.lean) shows discarding panel edges leaves the area condition unchanged. [Registration](../lean-real/ChairReal/Registration.lean) proves the equivalence between the Euclidean and core hypotheses.
2. [Hierarchy](../lean-real/ChairReal/Hierarchy.lean) recognizes a parent from the unmarked solids and their centers. [EuclideanHierarchy](../lean-real/ChairReal/EuclideanHierarchy.lean) proves that any two similarity images of the prescribed eight-child cluster sharing a tile have the same members up to permutation. Their unions yield a unique sequence of tilings at scales `2^n`.
3. [Symmetry](../lean-real/ChairReal/Symmetry.lean) recovers signed lattice motions from center pairs two units apart. [EuclideanSymmetry](../lean-real/ChairReal/EuclideanSymmetry.lean) and [Marked](../lean-real/ChairReal/Marked.lean) prove both directions for the erased and marked families. A single Euclidean seed attains the bounds of 16 marked, 8 orientation-preserving marked and 48 unmarked symmetries.

### B, §§14–15

A proposed alternative topology proof uses BallSteps.lean. Orient a deletion so its k selected face neighbors are negative, one to three axes. The block is B = [−1,1]^k × [0,1]^(3−k). The retained part B' consists of points with at least one of the first k coordinates nonpositive. It is a union of k boxes containing a common interior point c with first k coordinates −1/2 and remaining coordinates 1/2. On each ray from c compare radial lengths in B and B'. Show positive continuous radial lengths, construct the homeomorphism and its inverse, prove continuity at c and prove it fixes the common part of the two boundaries. The checked contact condition should let it glue to the identity on every other cube. Finish by identifying the final cube with a closed ball. To reproduce the printed argument itself one would also certify the boundary links and surface counts and supply the relevant topological theorems.

Independently prove the frame and cavity lemmas and that the edits match in all legal tilings. Derive the seven distinct filling demands, 645 initial poses and 1,033 with inverses. Prove safety of successive necessary-support eliminations to 237, 76, 33 and 33 poses. Verify 225 root covers, 21 surviving neighborhoods and 32 inverse-closed contacts. Prove all continuations restore the logical ring within one component. Use the registered results to prove existence, common hand and the attained bound of eight.

### A, §§7–13

Define the solid for every natural q greater than one with gcd(q,210)=1. Prove the 216-block field, uniform connectivity and occupancy, reciprocal transfers, the count 1512 q^5, intrinsic frame, tips and singular edge. Supply the cavity proof for arbitrary real placements. Recover the six axial steps, intrinsic networks, their lattice partitions, the full rule, handedness within networks and cancellation of transfers. Check that lifting back to physical space gives existence.

Prove there are exactly q networks and that no nonzero translation preserves a tiling. Prove common unsigned axes and use the block labels to force common hand and offsets in the scaled integer lattice. Prove the disjointness and coverage equivalence with the thirteen projection tests for arbitrary offset sets. Prove independence and reconstruction of networks (Proposition 3) and both parts of Proposition 4, including the lower bound for noncyclic sets. For every candidate symmetry derive the hypotheses of Rotations.obstruction, then transport its conclusion back to the original coordinates. The 11-network voxel traversal is an instance check and cannot prove the quantified statement.

Finally instantiate GroupCells with the full 48-element signed permutation group. Convert registered cube centers to the lattice by the common half-unit shift. Prove faithfulness of the action, existence of a left tiling and triviality of the stabilizer of each left cotiler.

## 4. Finish the classification and frequency arguments

* **Proposition 5 and D.** Apply Theorem C and the periodic one-color example to the label classification. Prove the exceptional child-seam test, persistence through parents and uniqueness of the far corner by repeated halving. Show two expansions force an outward junction and that child zero preserves its word. Classify the nine words into three ordinary and six exceptional, locate the four pairs and prove the extension and translation claims. Check the finite rotation orbits and stabilizers and their passage to the limits.
* **E.** Confirm the transcription of Flicker’s color and arrow rule. Identify the two switch choices with the lifts and derive the contact graph edges and connectivity. Prove every exceptional unmarked partition also has an ordinary realization. Verify the supplementary single-contact census of 611 color and 44 arrow poses and the five tagged panels excluding precisely 14. Derive the coordinate change used in Appendix B and check both sets against Kamenetsky’s Appendix A. The Python comparison is in [classification.py](../paper/anc/checks/classification.py).
* **Proposition 6.** Derive the 81 inputs and 18 child outputs. Exclude H using D, prove realization of the remaining 17, and prove the X and Y multiplicities at exceptional junctions. Identify the geometric substitution with Frequencies.children. Count the supertiles that intersect a window boundary to obtain uniform convergence, with error bounded by 6/8^n plus a constant times 2^n divided by the side length.
* **Appendix D.** Track every printed finite assertion to a theorem or mark it as an independent replication. For optional claims about program output use separate executable checks. Keep proofs about the whole family independent of direct enumeration of the q = 11 example.

## 5. Acceptance

Review the public statements against the published prose before auditing their proofs. Every open bridge above must be proved or replaced by a proved alternative. The final theorem statements should take only the hypotheses in the paper. Run the clean build, dependency audit and replay on the complete declarations. Inspect the definitions for unintended restrictions or vacuous quantification. Historical attribution, correspondence with other authors’ rules and priority are matters for source review.
