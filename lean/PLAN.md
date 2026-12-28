# Guide to the Lean proofs

Theorems [A](../lean-real/ChairReal/TheoremA.lean), [B](../lean-real/ChairReal/TheoremB.lean) and [C](../lean-real/ChairReal/TheoremC.lean) start with arbitrary isometries of real Euclidean space. [Corollary 1](../lean-real/ChairReal/NetworkCorollary.lean) has a direct proof on the lattice. Theorems [D](Chair/TheoremD.lean) and [E](Chair/TheoremE.lean) use the fixed grid of Appendices A and B.

## 1. Recognizing the 56-cube ball

The key finite implication is [NeighborhoodRule](../lean-real/ChairReal/BallNeighborhood.lean). Take a packing in the coordinates of one tile. Suppose every member has the seven fillings forced by the physical cavities. Then every site in the 22-cell ring of the underlying logical chair has a legal owner. No assumption about the rest of the grid is needed.

1. [BallInitialData](../lean-real/ChairReal/BallInitialData.lean) checks $7 \times 48 \times 56 = 18{,}816$ choices of demand, signed frame and filling cube. Each choice gives an entry in the corresponding [list](../lean-real/ChairReal/BallOptions.lean) or a collision with the root. [BallInitial](../lean-real/ChairReal/BallInitial.lean) proves that the lists include every actual owner.
2. To exclude a pair, [BallReject](../lean-real/ChairReal/BallReject.lean) asks who could fill a particular demand on one of its tiles. A witness identifies two overlapping cubes or a previously excluded pair in either order. If an option survives, a second demand can rule out the resulting three-tile patch. [BallRejectSound](../lean-real/ChairReal/BallRejectSound.lean) proves that a real owner survives every such exclusion.
3. [BallStages](../lean-real/ChairReal/BallStages.lean) checks the transition from each set of lists to the next. The [first](../lean-real/ChairReal/BallRound1.lean) through [eighth](../lean-real/ChairReal/BallRound8.lean) rounds use 858 rows. The numbers of distinct poses are 645, 306, 220, 173, 163, 91, 60, 38 and 30. [BallPrune](../lean-real/ChairReal/BallPrune.lean) proves that every actual owner is in the last list.
4. [BallFinal](../lean-real/ChairReal/BallFinal.lean) checks the [branching certificates](../lean-real/ChairReal/BallFinalTables.lean) and proves that one of 21 patches occurs around the root. Thirteen give the entire ring immediately. One needs another case split centered at a patch member, and seven need two. The proof only needs an upper bound on the possibilities. It makes no claim that every listed patch extends to an infinite tiling.

**Why the executable reports 31.** The [compiled search](BallCheck.lean) and the paper's [independent Python check](../paper/anc/checks/independent56.py) follow a different sequence of passes. They keep 645, 163, 67 and 31 directed poses, then retain 21 of 225 covers. The kernel proof can reuse a forbidden pair in either order and branches on individual demands. It proves the ring conclusion directly. [BallSearch](../lean-real/ChairReal/BallSearch.lean) also proves the sufficiency of the executable's Boolean test. [Theorem B](../lean-real/ChairReal/TheoremB.lean) does not assume the result of that test.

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

For the converse, [BallCavity](../lean-real/ChairReal/BallCavity.lean) derives the seven demands from an arbitrary tiling. The [certificates](#1-recognizing-the-56-cube-ball) supply all 22 legal ring owners. [BallRestoration](Chair/BallRestoration.lean) proves that overlapping restored blocks would share a retained cube. [BallRecognition](../lean-real/ChairReal/BallRecognition.lean) propagates the ring, excludes all other components and transports the symmetry bound back to the original coordinates.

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

## 5. Verification and scope

Run `python3 verify.py --lean --lean-real` at the repository root for the full build, axiom audit, compiled cross-checks and kernel replay. The two audit files list the [core](Audit.lean) and [Euclidean](../lean-real/Audit.lean) declarations. Comparing their definitions and hypotheses to the manuscript remains a human review step. Historical attribution, correspondence with other authors’ rules and priority are matters for source review.
