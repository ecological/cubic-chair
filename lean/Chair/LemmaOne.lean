import Chair.Valid
import Chair.FullOwners
import Chair.BinaryOwners
import Chair.FullTreeCheck
import Chair.BinaryTreeCheck
import Chair.ShellTypes

/-!
# Lemma 1. Exhaustive shell classification on the registered grid

Two independent bounds meet. Valid, pairwise inequivalent witnesses give the
lower bound. A checked branching tree, with a conflict for each skipped
candidate, gives the upper bound. The conclusions concern the original
search and arbitrary registered tilings. No list of witnesses, numerical
bound, or assumption about extendability is an input to Lemma 1.
-/

namespace Chair.Census
open Chair.Dissection Chair.Contacts Chair.Rotations

theorem full_upper : fullShells.length ≤ Examples.full.length := by
  have h := shell_upper_bound fullPool_nodup Sparse.full_owners
    rejectFull_safe Sparse.full_tree_check
  rw [Sparse.full_leaf_count] at h
  rw [Examples.full_sizes.1]
  exact h

theorem binary_upper : binaryShells.length ≤ Examples.binary.length := by
  have h := shell_upper_bound binaryPool_nodup Sparse.binary_owners
    rejectBinary_safe Sparse.binary_tree_check
  rw [Sparse.binary_leaf_count] at h
  rw [Examples.binary_sizes.1]
  exact h

theorem full_exhaustive : Represents fullShells Examples.full :=
  Examples.full_valid.converse Examples.full_distinct full_upper

theorem binary_exhaustive : Represents binaryShells Examples.binary :=
  Examples.binary_valid.converse Examples.binary_distinct binary_upper

/-- The shell and distinct-pose columns, including the reversal test. -/
theorem shell_counts :
    fullShells.length = 154 ∧ (used fullShells).length = 34 ∧
    binaryShells.length = 197 ∧ (used binaryShells).length = 53 ∧
    (retained binaryShells).length = 145 ∧
    (used (retained binaryShells)).length = 33 := by
  obtain ⟨hf,hfu,_,_⟩ := shell_exact_counts Examples.full_distinct fullShells_unique
    Examples.full_valid full_upper
  obtain ⟨hb,hbu,hr,hru⟩ := shell_exact_counts Examples.binary_distinct binaryShells_unique
    Examples.binary_valid binary_upper
  obtain ⟨a,b⟩ := Examples.full_sizes
  obtain ⟨c,d,e,f⟩ := Examples.binary_sizes
  exact ⟨hf.trans a, hfu.trans b, hb.trans c, hbu.trans d, hr.trans e, hru.trans f⟩

/-- The second table of §4, on the filtered output of the actual search. -/
theorem type_counts :
    countSignature (retained binaryShells) (6,1,0) = 128 ∧
    countSignature (retained binaryShells) (6,2,1) = 16 ∧
    countSignature (retained binaryShells) (0,8,7) = 1 :=
  type_counts_of_represents binary_exhaustive.reversal Examples.binary_valid.reversal

/-- Every full-rule shell is proper. Every retained binary shell has the
stated displacements and one of the three signatures. In the core case the
root fills precisely the holes of the seven noncentral children of K. -/
theorem lemma_one :
    (∀ s ∈ fullShells, ∀ p ∈ s, determinant p.h = 1) ∧
    (∀ s ∈ retained binaryShells, Classified s) ∧
    (∀ s ∈ retained binaryShells, shellSignature s = (0,8,7) →
      (s.filter fillsHole).Perm (K.erase root)) := by
  have hc := classified_of_represents binary_exhaustive.reversal
  exact ⟨full_proper_of_represents full_exhaustive, hc,
    fun s hs => (hc s hs).core_partners⟩

/-- Actual neighborhoods in any registered binary tiling containing the root. -/
theorem GridTiling.binary_classification {T : Pose → Prop}
    (t : GridTiling rotations binaryBetween T) (hr : T root) :
    ∃ s, Classified s ∧ ∀ p, p ∈ s ↔ T p ∧ FaceNeighbor p :=
  t.classified_shell hr binary_exhaustive.reversal

theorem GridTiling.full_proper {T : Pose → Prop}
    (t : GridTiling allFrames fullBetween T) (hr : T root)
    {p : Pose} (ht : T p) (hp : FaceNeighbor p) : determinant p.h = 1 :=
  t.proper_neighbor hr full_exhaustive ht hp

end Chair.Census
