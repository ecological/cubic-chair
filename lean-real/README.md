# Cubic chairs and polycubes in real space

The main entry points are [Chair.Network.theoremA](ChairReal/TheoremA.lean), [Chair.BallTopology.theoremB](ChairReal/TheoremB.lean) and [Chair.Spatial.RealSpace.theoremC](ChairReal/TheoremC.lean). This Lake package uses the [standard-library core](../lean/) from the same checkout. It imports the registration theorem and uses Mathlib for Euclidean space, topology and Lebesgue measure.

## Theorem A and Corollary 1

[TheoremA](ChairReal/TheoremA.lean) proves the general statement and the explicit 11-network instance. The set of unit cubes is [chair q](ChairReal/NetworkVolume.lean). The [tiling predicate](ChairReal/GroupBridge.lean) requires coverage by the images of the closed solid and disjoint interiors. A symmetry permutes these subsets of Euclidean space. In particular it need not come with a choice of frame or a correspondence of ports.

* [NetworkConnected](ChairReal/NetworkConnected.lean) joins the sheets, detours around the removed cells and attaches all the pegs. [NetworkEdge](ChairReal/NetworkEdge.lean) proves the local crossing of the boundary sheets at a singular edge.
* [NetworkCavity](ChairReal/NetworkCavity.lean), [NetworkTips](ChairReal/NetworkTips.lean) and [NetworkLinks](ChairReal/NetworkLinks.lean) force the reciprocal port matches. [NetworkLogical](ChairReal/NetworkLogical.lean) turns these into a full logical chair grid. [NetworkPatch](ChairReal/NetworkPatch.lean) recovers one periodic region from one physical copy.
* [NetworkLines](ChairReal/NetworkLines.lean) propagates a direction by steps of length at most one. Inside each open patch on the outgoing face there is a smaller patch on a single neighboring face. This suffices for propagation through open sets even when the line itself touches an edge. [NetworkCross](ChairReal/NetworkCross.lean) uses [projection surjectivity](ChairReal/NetworkProjection.lean) to test every pair of oblique directions.
* [NetworkRecognition](ChairReal/NetworkRecognition.lean) registers the entire family. Two networks either share a physical copy or have disjoint interiors. In the second case the block labels force the offset. [NetworkCorollary](ChairReal/NetworkCorollary.lean) classifies the resulting lattice tilings and proves the group corollary independently.
* [NetworkRigid](ChairReal/NetworkRigid.lean) proves that the unmarked solid has trivial stabilizer. [NetworkStabilizer](ChairReal/NetworkStabilizer.lean) excludes left symmetries of the registered placements. [NetworkAsymmetry](ChairReal/NetworkAsymmetry.lean) uses both results to exclude every nonidentity isometry of the unmarked partition. [Proposition 3](ChairReal/TheoremA.lean) proves the normal form in both directions.

## Theorem B

[TheoremB](ChairReal/TheoremB.lean) proves that the 56-cube ball admits a tiling with eight symmetries, that every tiling uses a single hand and that its full symmetry group has at most eight elements, all orientation-preserving. The [tiling predicate](ChairReal/BallRealization.lean) permits arbitrary Euclidean isometries. [Symmetries](ChairReal/BallSymmetry.lean) act on sets of unmarked closed solids.

[BallRadial](ChairReal/BallRadial.lean), [BallGeometry](ChairReal/BallGeometry.lean) and [BallReduction](ChairReal/BallReduction.lean) turn the deletion certificate into a homeomorphism to a closed unit ball. [BallRigidity](ChairReal/BallRigidity.lean) fixes four vertices using their six pairwise distances. [BallConstruction](ChairReal/BallConstruction.lean) proves the edited seed has exactly eight symmetries of its unmarked partition.

For the universal bound, [BallCavity](ChairReal/BallCavity.lean) forces seven fillings around a tile. [BallNeighborhood](ChairReal/BallNeighborhood.lean) records what this implies in that tile's coordinates. [BallInitial](ChairReal/BallInitial.lean) accounts for each possible owner. [BallPrune](ChairReal/BallPrune.lean) checks eight rounds of exclusions and [BallFinal](ChairReal/BallFinal.lean) proves that every one of the 22 ring sites has a legal owner. [BallRecognition](ChairReal/BallRecognition.lean) promotes these local choices to the full grid and rules out extra copies.

The [certificate guide](../lean/PLAN.md#1-recognizing-the-56-cube-ball) explains why this proof and the compiled regression check have different intermediate counts.

## Theorem C

Take a family of isometries of real Euclidean three-space. Each carries the same closed chair and the same eight marked unit squares. Assume the images cover space, distinct placements have disjoint interiors, and each pair of exposed squares with positive shared area agrees in color. The orientation and translation of every placement are free. The common grid is a conclusion.

The proof supplies an explicit infinite example. In every admissible family it proves a single cubic grid, unique grouping into doubled chairs at every level, and no nonzero translation period of either the individual unmarked solids or their centers. The group orders are finite. One example attains all three bounds simultaneously.

| Data preserved by an isometry | Universal maximum | Seed order |
| --- | ---: | ---: |
| Individual solids together with their ink | 16 | 16 |
| Same data, orientation preserving | 8 | 8 |
| Individual solids after erasure | 48 | 48 |

**Meaning of uniqueness.** The allowed dissection is the eight-child substitution K in the [manuscript](../paper/Cubic_Chair.tex). A competing group may be any similarity image of that template, including a reflection, at the level's prescribed scale. If two such groups share one physical tile, their eight closed sets agree up to permutation. The proof does not classify unrelated dissections of the same volume or claim that a placement parametrizing a group is unique.

## Read the proof

1. [Lebesgue](ChairReal/Lebesgue.lean) contains the short specialization. Real floors satisfy the two required inequalities. Product Lebesgue measure gives the empty-set law, downward closure and positivity on every nonempty open rectangle. The invocation of `spatial_binary` is direct.
2. [Euclidean](ChairReal/Euclidean.lean) relates the coordinate representation to `EuclideanSpace ℝ (Fin 3)` by a linear homeomorphism and proves the squared-distance identity. Every isometry of the full space is represented. The model is the closed box from −1 to 1 on each axis with the strictly positive octant removed. The center and solid periods are expressed as invariance of sets under translation.
3. [Panels](ChairReal/Panels.lean) proves the neighborhood and relative-interior equivalences. [Edges](ChairReal/Edges.lean) proves that an edge is null in every plane chart. Of two fixed orthogonal coordinates, at least one varies in the chart. Its level set has null one-dimensional sections or lies over one point. Thus replacing the closed panels by their relative interiors preserves the null-disagreement test.
4. [Registration](ChairReal/Registration.lean) defines `EuclideanTiling` and proves the equivalence in both directions. The area comparison uses the exposed-panel list and numbers 3, 6, 8, 10, 14, 18, 23, 24. Colors are constant on each panel, so a mismatch is forbidden exactly when the pair overlaps in positive area. All orthonormal plane charts are tested. `plane_dist_sq` verifies their Euclidean distance formula. The seed satisfies these hypotheses.
5. [Hierarchy](ChairReal/Hierarchy.lean) and [EuclideanHierarchy](ChairReal/EuclideanHierarchy.lean) prove exact closed unions, coverage and disjoint interiors at every scale. The recognition argument uses only the unmarked sets. At scale L a tile whose center has no peer at distance 2L retains its own center as parent center. Otherwise the parent center is the unique tile center at distance √3 L outside that tile's closed solid. The argument applies to any candidate physical image of K. The level families are unique, independently of the grid origins.
6. [Symmetry](ChairReal/Symmetry.lean) and [EuclideanSymmetry](ChairReal/EuclideanSymmetry.lean) recover the lattice action from an isometry of the unmarked partition and prove the converse. One group supplies pairs of centers two units apart on each axis. An integral vector of squared length four is a signed doubled axis. The three pairs therefore force a signed permutation. Changing back to the original chart conjugates the action.
7. [Ink](ChairReal/Ink.lean) and [Marked](ChairReal/Marked.lean) work with pairs of sets consisting of a closed solid and its ink. Two marked sample points, (1/2, 1/2, 0) and (1, −1/2, −1/2), restrict a relative signed frame to the identity or the exchange of the first two coordinates. The exchange preserves all eight closed squares as a family. This proves injectivity on proper representatives and the two-way correspondence for actual marked copies. The proper count uses the determinant of the real linear part.
8. [TheoremC](ChairReal/TheoremC.lean) packages everything in one declaration. Finiteness accompanies every natural cardinality to exclude a vacuous bound for an infinite set.

## Other results

* **The network family.** [NetworkVolume](ChairReal/NetworkVolume.lean) counts the edited lattice set. [NetworkNodes](ChairReal/NetworkNodes.lean) verifies rotations of the mask, [NetworkPacking](ChairReal/NetworkPacking.lean) assigns owners, and [NetworkTransfers](ChairReal/NetworkTransfers.lean) accounts for each reciprocal change. [NetworkRealization](ChairReal/NetworkRealization.lean) proves Euclidean and group tiling existence for every admissible parameter.
* **Offsets and symmetries.** [ProjectionBounds](ChairReal/ProjectionBounds.lean) proves the lower bound 11 for arbitrary offset sets and the exact coprimality criterion for cyclic offsets. [NetworkAlignment](ChairReal/NetworkAlignment.lean) treats real displacements of parallel network regions. [NetworkSymmetry](ChairReal/NetworkSymmetry.lean) uses the 13 projections and the hierarchy to exclude rotations and translations. [NetworkRecovery](ChairReal/NetworkRecovery.lean) records an alternative sufficient condition. Theorem A uses the placement classification directly.
* **Labels and frequencies.** [EqualityLabels](ChairReal/EqualityLabels.lean) proves Proposition 5 over Euclidean space, including the periodic example when the labels coincide. [PropositionSix](ChairReal/PropositionSix.lean) counts centers in half-open, grid-aligned cubes of integral position and side. Its threshold works simultaneously for all tilings, shells and positions. For level $n \ge 2$ and side $N \ge 2^{n+1}$ the proportion error is at most $6/8^n + 256000 \cdot 2^n/N$. The large boundary constant comes from bounding all candidate frames at every boundary site.

## Reproduce

Install Git, Python 3.10 or later and Lean with Lake. Both packages select Lean 4.31.0. The [manifest](lake-manifest.json) pins Mathlib 4.31.0 and its dependencies. The first run needs network access to obtain the sources and the relevant compiled Mathlib imports.

From the repository root, run

```sh
python3 verify.py --lean-real
```

This checks the source manifests and toolchain, fetches the Mathlib artifacts, builds the core dependencies and the extension, checks the axiom reports, and runs Lean's kernel checker separately on all 84 extension modules. The [audit](Audit.lean) covers 437 declarations, including the imported registration theorem. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. The extension treats warnings as errors.

To check all core modules too, including the separate placement census, run the two checks together from the repository root.

```sh
python3 verify.py --lean --lean-real
```

For a closer look after building, run `lake env lean Audit.lean` inside `lean-real/` to see the dependencies of each declaration. In the same directory, `python3 audit.py --core` repeats the extension audit and replays the core modules already built. Use `import ChairReal` in downstream Lean code.

The proof fixes the numbered panels and the substitution explicitly. Checking these definitions against the manuscript remains a human review step. See the [proof guide](../lean/PLAN.md) for the other theorems.
