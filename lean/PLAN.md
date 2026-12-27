# Plan for a complete formalization

The tasks below remain open except where the README records a checked component. A complete result needs the same quantifiers as the preprint, including existence. For each theorem, prove both the construction and the universal assertions. Record any new proof route explicitly.

## Order of work

1. **Checked on the registered grid.** Lemma 1, the unique grouping and aperiodicity in Proposition 1, and existence from the seed are proved. See [Existence](Chair/Existence.lean).
2. **Finish the registered symmetry argument.** Complete the common-hand and symmetry arguments of §§5–6.
3. **Complete Theorem C first.** Prove existence, the sharp symmetry bounds and registration from two colors in Euclidean space. Develop the Euclidean definitions in parallel with the remaining symmetry arguments. The two-color rule must be proved for arbitrary placements.
4. **Complete the solids and classification.** Give Theorem A a proof uniform in the network parameter, then instantiate its group corollary. Prove the topology and recognition for Theorem B independently. Theorems D and E and the frequency results can proceed once the chair hierarchy is available.
5. **Audit the final statements.** Check all quantifiers, hypotheses, existence claims and the particular constructions against the manuscript, then replay the whole formalization from a clean build.

## 1. Choose a common mathematical language

* In a later Mathlib layer use Euclidean three-space, all its isometric equivalences, and finite face-connected sets of lower corners. Represent physical copies by the closed sets that are their images, with the transported markings when needed. A tiling covers all points and distinct copies have disjoint interiors. A symmetry permutes that family. The symmetry of the union alone is irrelevant. Prove local finiteness by placing disjoint interior balls in bounded regions.
* Distinguish signed frames from distinct copies. Prove the ordinary, binary, full-rule, P and Q frame stabilizers needed in each argument. A binary copy has a unique proper representative even when the original placement is improper. A common handedness is a conclusion for the physical solids. Theorems A, B and C must allow arbitrary relative placements at the outset.
* Connect lower corners, doubled cell centers, box centers and scaled node coordinates. Prove the integer footprint results transfer to closed solids, including boundary points. Establish the equivalence between area matching and agreement on whole panels only after registration. Define erasure, the induced partition, symmetry and translation classes precisely.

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

### Next registered targets

[ContactClosure](Chair/ContactClosure.lean) derives the 21 sibling contacts and both closed lists of sizes 30 and 32. [Extension](Chair/Extension.lean) proves that every registered binary contact in proper frames is in the extended list and that the two rules realize the same unmarked grid partitions. The signed-frame stabilizers, conversion to proper binary poses, and reflection of the substitution are also checked.

Prove that all poses in each registered full-rule tiling have a common hand. Verify reflection invariance of the extended contact set. Bound and attain 16 marked, 8 proper marked and 48 unmarked symmetries. Distinguish the symmetry groups of the marked and erased seed.

## 3. Remove registration separately in each branch

### C, §§16–17

Recover exact equality of opposing unions of marked squares from almost-everywhere matching and local finiteness. Use the two protected perpendicular edges and a planar argument to prove coincident unit squares. Establish the forced filling of a missing cell adjacent to registered cells on three axes. Represent transported guaranteed cells in the finite search. Certify the two passes from 8 through 18 to 22 guaranteed cells and propagate by lattice connectivity. Exclude residual off-grid copies.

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
