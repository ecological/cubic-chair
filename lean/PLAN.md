# Formalization status and remaining proofs

Theorems [A](../lean-real/ChairReal/TheoremA.lean) and [C](../lean-real/ChairReal/TheoremC.lean) are proved for arbitrary real isometric placements. [Corollary 1](../lean-real/ChairReal/NetworkCorollary.lean) also has a direct proof on the lattice. Theorems D and E are proved on the fixed grid of Appendices A and B.

## 1. What remains

The universal conclusion of Theorem B still needs a kernel certificate for the closed Boolean equality

```lean
Chair.BallTopology.Search.test Chair.BallTopology.Search.survivors = true
```

[theoremB_of_test](../lean-real/ChairReal/BallSearch.lean) proves that this equality implies common handedness and at most eight symmetries in **every** Euclidean tiling by the 56-cube ball. Neither a grid nor a local recognition rule must be supplied by the caller.

The [compiled search](BallCheck.lean) and the paper's [independent Python check](../paper/anc/checks/independent56.py) agree. The directed lists have lengths 645, 163, 67 and 31. Of 225 covers, 21 survive the simultaneous completion test. Two rounds of forced additions suffice for all 22 ring sites. Neither program supplies an axiom. A kernel proof may split the computation into certified intermediate lists, as the core already does for Lemma 1.

## 2. Registered chair results in §§3–6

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

## 3. Registration and the edited solids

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

[BallConnectivity](Chair/BallConnectivity.lean) proves face connectivity. [BallReduction](../lean-real/ChairReal/BallReduction.lean) realizes the 55 steps in [BallSteps](Chair/BallSteps.lean) by homeomorphisms. In each elementary box, radial rescaling from a common interior point removes a corner while fixing the overlap with the other cubes. The last cube maps to the Euclidean closed unit ball. This route avoids the surface classification argument in the paper.

[BallPacking](Chair/BallPacking.lean) proves that the eight transfers pair up for any registered binary tiling, including exceptional contacts. [BallRealization](../lean-real/ChairReal/BallRealization.lean) turns the resulting partition into actual closed sets with disjoint interiors. [BallRigidity](../lean-real/ChairReal/BallRigidity.lean) fixes four vertices by their six squared distances. This lets [BallConstruction](../lean-real/ChairReal/BallConstruction.lean) identify the entire symmetry group with the proper marked group of the original tiling. The edited seed has exactly eight symmetries.

For the converse, [BallCavity](../lean-real/ChairReal/BallCavity.lean) derives the seven demands from an arbitrary tiling. The soundness argument for [BallTest](Chair/BallTest.lean) works on directed contacts, like the independent checker. A real completion survives every narrowing pass. At each continuation the intersection of all compatible choices contains only forced poses. The finite test asks for the 22 restored ring sites with legal relative owners. [BallRestoration](Chair/BallRestoration.lean) proves that overlapping restored blocks would share a retained cube. [BallRecognition](../lean-real/ChairReal/BallRecognition.lean) propagates the ring, excludes all other components and transports the symmetry bound back to the original coordinates.

### A, §§7–13

[NetworkField](../lean-real/ChairReal/NetworkField.lean) checks the 216-block label field, its distinguishing probes and the mask partition criterion. [ProjectionBounds](../lean-real/ChairReal/ProjectionBounds.lean) proves Proposition 4 for arbitrary indexed offset sets and the cyclic construction. [NetworkAlignment](../lean-real/ChairReal/NetworkAlignment.lean) proves the normalized classification for **parallel** regions with arbitrary real displacements and either hand. There are exactly $q$ regions, all of one hand, with the required integer offsets and thirteen projection conditions.

[NetworkVolume](../lean-real/ChairReal/NetworkVolume.lean) counts the actual edited set, including its 32 removals and additions. [NetworkNodes](../lean-real/ChairReal/NetworkNodes.lean) verifies proper rotation invariance of nodes. [NetworkPacking](../lean-real/ChairReal/NetworkPacking.lean) partitions sites by unedited chairs. [NetworkTransfers](../lean-real/ChairReal/NetworkTransfers.lean) proves that all exchanges cancel for arbitrary independent registered tilings. [NetworkRealization](../lean-real/ChairReal/NetworkRealization.lean) gives the physical placements and left tilings for the whole family. The [group action](../lean-real/ChairReal/LatticeGroup.lean) is faithful and uses all 48 frames.

[NetworkConnected](../lean-real/ChairReal/NetworkConnected.lean) proves whole-face connectivity uniformly over all admissible parameters. [NetworkRigid](../lean-real/ChairReal/NetworkRigid.lean) recovers the coordinate axes from extreme faces and excludes all nonidentity signed frames by the outer pegs. The singular edge in §9 is verified by [NetworkEdge](../lean-real/ChairReal/NetworkEdge.lean) at the level of actual voxel membership and the local Euclidean boundary.

**Recognition.** [NetworkCavity](../lean-real/ChairReal/NetworkCavity.lean) starts in the grid of one arbitrary physical copy. The socket bottom must be filled by a whole cube from a copy on this grid. [NetworkTips](../lean-real/ChairReal/NetworkTips.lean) identifies the possible donors by their face neighbors. [NetworkLinks](../lean-real/ChairReal/NetworkLinks.lean) uses the return step and the intact central cubes to force a reciprocal match. From the six axial steps, [NetworkLogical](../lean-real/ChairReal/NetworkLogical.lean) recovers an entire legal logical tiling. [NetworkRegion](../lean-real/ChairReal/NetworkRegion.lean) and [NetworkPatch](../lean-real/ChairReal/NetworkPatch.lean) identify the periodic region it fills.

**Common axes.** [NetworkLines](../lean-real/ChairReal/NetworkLines.lean) uses open face patches and local finiteness in place of the almost-everywhere argument of §10. [NetworkProjection](../lean-real/ChairReal/NetworkProjection.lean) projects the interior of a region onto every line. [NetworkCross](../lean-real/ChairReal/NetworkCross.lean) rules out two oblique axes by making their lines intersect. [NetworkRecognition](../lean-real/ChairReal/NetworkRecognition.lean) perturbs the intersection and both starting points together into cube interiors. Their common cube can have only equal, opposite or orthogonal axis directions. After this alignment, either the two networks share a placement or the block-label argument forces a common hand and integral offset.

**Conclusion.** [NetworkSlices](../lean-real/ChairReal/NetworkSlices.lean) partitions the lattice placements into congruence classes. [NetworkCorollary](../lean-real/ChairReal/NetworkCorollary.lean) recovers the admissible offsets and proves the group conclusion for arbitrary left tilings. [NetworkStabilizer](../lean-real/ChairReal/NetworkStabilizer.lean) and [NetworkAsymmetry](../lean-real/ChairReal/NetworkAsymmetry.lean) transport the trivial stabilizer to unmarked Euclidean partitions. [TheoremA](../lean-real/ChairReal/TheoremA.lean) packages the two directions of Proposition 3, the universal statement of Theorem A and the explicit example.

## 4. Classification and frequencies

* [EqualityLabels](../lean-real/ChairReal/EqualityLabels.lean) proves Proposition 5, including the periodic alternative. [TheoremD](Chair/TheoremD.lean) uses persistence, the unique junction and extension of all nine words to classify the six exceptional classes.
* [Flicker](Chair/Flicker.lean) verifies both three-color rules on actual signed poses. [TheoremE](Chair/TheoremE.lean) proves the two lifts, the exact image of the projection and equality after erasure.
* [ShellOccurrence](Chair/ShellOccurrence.lean) derives the 81 inputs, 18 outputs and 17 realized shells. [ShellCounts](Chair/ShellCounts.lean) ties the substitution to actual supertiles. [PropositionSix](../lean-real/ChairReal/PropositionSix.lean) bounds the boundary contribution and proves convergence for all integral half-open cubes in registered coordinates, uniformly in position and tiling.
* The supplementary rotation and tag comparisons, including the 611, 44 and 30 single-contact counts and the comparison with Kamenetsky, have independent [Python checks](../paper/anc/checks/classification.py). These comparisons are separate from the statements of D and E.

## 5. Acceptance

Review the public statements against the published prose before auditing their proofs. Every open bridge above must be proved or replaced by a proved alternative. The final theorem statements should take only the hypotheses in the paper. Run the clean build, dependency audit and replay on the complete declarations. Inspect the definitions for unintended restrictions or vacuous quantification. Historical attribution, correspondence with other authors’ rules and priority are matters for source review.
