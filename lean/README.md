# The cubic chair in Lean 4

This is a **partial formalization** of Randal S. Pope, [From the cubic chair to polycubes with only asymmetric tilings](https://doi.org/10.5281/zenodo.25548250), 22 December 2026. It is a separate working project. No end-to-end proof of Theorems A–E or Corollary 1 is claimed. The code and accompanying notes were produced with OpenAI Codex.

## Reproduce the audit

Use the [Lean toolchain](https://lean-lang.org/install/) with Lake. The project pins Lean 4.31.0 and imports only the standard library and its own modules. There are no Mathlib downloads in this snapshot. From this directory, run with Python 3.

    python audit.py

On systems where Python 3 is named python3, use that command instead. Use a fresh clone for a clean build. The first installation of the pinned toolchain may require network access. The proof scripts themselves need no network.

The main Lean commands are shown below. The wrapper builds census chunks sequentially and replays modules one at a time to limit memory use.

    lake build
    lake env lean Audit.lean
    lake env leanchecker -v Chair

The second command prints the dependencies of 145 public theorem declarations. The Python wrapper additionally compares these with the allowed standard list of propext, Classical.choice and Quot.sound. The final command replays compiled declarations with Lean's own kernel. This is a second pass through the same kernel. See [verification.txt](verification.txt) for the build and replay history. No proof uses an admitted goal, a custom axiom or native_decide. The number of declarations measures neither coverage nor effort remaining.

## Run the finite shell calculation

From this directory, run `lake exe shellcheck`. The [program](ShellCheck.lean) counts complete shells and distinct poses, checks the reversal test and the three shell types, and compares the seven partners of the core with the substitution table. It uses the actual definitions from the proof modules. It supplies no facts to the kernel.

## Where to start reading

Open Chair.lean for the imports. Every module includes its scope. In the editor, inspect the formal statements before expanding their proofs. These three illustrate different levels of completion.

* **Chair.Panels.classification** is a conclusion for arbitrary labels on the 24 panels in the prescribed poses. It recovers the graph from placed panels, including multiplicities. A labeling is compatible exactly when it has the value at panel 3 on marked panels and the value at panel 1 elsewhere. These values may coincide. This does not address other child frames or prove Theorem C.
* **Chair.Rotations.obstruction** is the final implication of §13. Positions are integer vectors in units of D. The set S can represent the full inverse image of the residue offsets. The theorem requires an odd modulus, a proper rotation, the projection condition, zero and a different residue, forward preservation of the lifts and exclusion of nonzero translation powers. It deduces that the rotation and the displacement are both trivial. A geometric proof must still supply these inputs for every symmetry of every tiling. Separating all offsets is essential, including sets other than the cyclic construction.
* **Chair.BallSteps.ball_reduction** verifies a new finite certificate. It proves that the specified solid with 56 distinct cells reduces in 55 permitted steps to the singleton with lower corner (3,1,2). The meaning of a permitted step is fully defined in the file. A separate theorem must relate the steps to homeomorphisms of unions of closed cubes.

## Module index

| Module in Chair/ | Verified conclusion | Remaining connection |
| --- | --- | --- |
| Census and CensusCore | Generate all signed-frame placements in the stated displacement box. The full and binary candidate counts are 2,388 to 307 and 1,194 to 572. | Certify the 154, 197 and 145 shell counts and the resulting classifications in the kernel. The frame computations are split across small imported modules for memory control. |
| Neighbor and Registered | Prove the displacement bound, panel-contact criterion and candidate pool characterizations. Every registered tiling with the root has an exact shell in the search output. | Derive the grid model from arbitrary Euclidean placements. |
| Pivot and Unique | The implemented search returns each exact cover once up to permutation, for duplicate-free pools and enough fuel. Both concrete pools are duplicate-free. | Supply certified results for the specific searches in Lemma 1. |
| Frame, Equivariance and Reroot | Changing to a neighboring chair's frame preserves the matching tests. Reversal keeps the shell of every registered binary tiling. | Use the certified shell classification to deduce the grouping. |
| Dissection | The 56 distinct child cells partition the doubled chair. The eight poses agree with a recentered Chair44 table. | Identify discrete footprints with closed Euclidean solids and transformations. |
| Panels | The 48 internal squares force the two classes of labels, allowing the constant case. | Use the hierarchy to establish the aperiodicity part of Proposition 5. |
| Transmission | Each parent face has four distinct subsquares with the correct number of marks. The marked and full rings have 8 and 22 cells. | Force parent grouping and use the count across actual seams. |
| Covers | Generic soundness and completeness up to permutation for finite exact covers with whole-pose compatibility. | Applied in Pivot and Unique. The separate numerical reduction remains open. |
| Descent | Repeated halving forces the zero period under explicit hierarchy hypotheses. The one-color mod-seven chair construction has a unique owner for every lattice cell and a nonzero period. | Deduce the descent hypotheses from all registered binary tilings. |
| Contacts | The two appended panel tables have the recorded projection and switch properties. Thirty supplied poses satisfy the full, color and arrow tests in proper frames. The exceptional poses pass the full test but cannot lift. | Generate the contact list from the substitution and show that all actual contacts lie in its extension by the two exceptions. |
| Rotations | All 24 proper signed permutations are covered. A power is a translation. For every nonidentity rotation, one projection is fixed and a fixed difference forces a zero projection. | Prove registration, handedness and the offset assumptions for the solid. |
| Offsets | All lifts of the cyclic construction satisfy the 13 projection tests whenever the modulus is coprime to 210. | Show placements realize a tiling, establish Proposition 3 and prove the necessity and lower bound in Proposition 4. |
| GroupCells | The full-frame product tiling condition is equivalent to a cell partition under the displayed assumptions. A left stabilizer carries the corresponding cell images onto one another. | Instantiate the action, prove faithfulness, relate the cell partition to Euclidean tilings and apply A. |
| Transfers | Computing the eight moves from marked panels and tangent vectors gives both lists of edits in §14. | Prove cancellation in infinite tilings. |
| BallSteps | A certificate of 55 permitted deletions reduces the actual 56-cell list to one cube. | Prove the homeomorphism lemma, then independently prove the tiling and recognition claims. |
| Junctions | Derive the twelve adjacency tests from 24 proper frames. Filter all 6,561 outward words to the nine listed words. | Prove persistence, extension and classification by translation. |
| Lifts | On a connected graph with the specified ordinary contacts, the only legal switch functions are the two distinct constant choices. An exceptional contact excludes any lift. | Identify switches with the geometric frame choices and prove equality of unmarked partitions. |
| Frequencies | Starting from the 17-name table, prove all depth counts for n at least 2, error at most six and positivity of the ordinary counts for n at least 3. | Derive the table from geometry, exclude H and prove uniform convergence for spatial windows. |

## The next proof

Aim for **Lemma 1, then Proposition 1**. See PLAN.md for the obligations of each later result, including the supplementary tables. The project currently uses triples with named coordinates for poses, a three-coordinate function for descent, and lower-corner records for the ball certificate. Prove conversion lemmas before connecting these representations. The two different uses of 56 cells, the doubled chair and the edited ball, are intentionally distinct.

## Sources and review boundary

The [published files](https://zenodo.org/records/25548250) were corrected in place on version 1.0 after the first Lean checkpoint. [ZENODO.sha256](../ZENODO.sha256) records the SHA-256 digests of both corrected downloads. The [paper source](../paper/) includes the comparison with Kamenetsky's Appendix A. This comparison currently runs in Python. The Lean project has continued independently of the archived sources.

The data in Contacts.lean come from the article and its source scripts. Treat the 30 listed poses as a checked input, pending a proof that the list equals the geometrically defined C. In contrast the cached tables in Panels.lean and Junctions.lean are compared to computations from the definitions by the kernel. The 17-name transition table is an input to Frequencies.lean. It must eventually be derived. No Python output is imported as a Lean axiom.

The Chair44 comparison in Dissection.lean uses Table 1 of Ioannis Tsiokos, [A Strongly Aperiodic Monotile in Three Dimensions](https://arxiv.org/abs/2609.19214) and the [associated data](https://github.com/ioannist/six-birds-tiles/tree/main/lean/R44), with attribution in the source. The project imports no Chair44 proofs. Its common subdivision does not identify the two sets of matching rules or physical objects.

Consult [Validating a Lean proof](https://lean-lang.org/doc/reference/latest/ValidatingProofs/) for the role of the kernel and axiom audits. Formal validation always leaves a human review of definitions, transcribed inputs and correspondence with the published statements.
