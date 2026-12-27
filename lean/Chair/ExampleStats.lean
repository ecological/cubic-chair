import Chair.CensusTransfer
import Chair.ShellData

/-!
# Distinctness and the inverse test on the proposed shell lists

The auxiliary numerical code only distinguishes rows. Equality of pose
multisets implies equality of their sums for any code. We check that
the actual sums are distinct on the data.
-/

namespace Chair.Census.Examples
open Chair.Dissection Chair.Panels Chair.Contacts

private def code (p : Pose) : Nat :=
  let h := (p.h.x + 3) * 49 + (p.h.y + 3) * 7 + p.h.z + 3
  let d := (p.d.x + 2) * 25 + (p.d.y + 2) * 5 + p.d.z + 2
  (125*h + d).toNat ^ 3

set_option maxRecDepth 100000
set_option maxHeartbeats 60000000

theorem full_distinct : full.Pairwise (fun p q => ¬ p.Perm q) :=
  distinct_of_codes code (by decide +kernel)

theorem binary_distinct : binary.Pairwise (fun p q => ¬ p.Perm q) :=
  distinct_of_codes code (by decide +kernel)

theorem full_sizes : full.length = 154 ∧ (used full).length = 34 := by
  decide +kernel

theorem binary_sizes : binary.length = 197 ∧ (used binary).length = 53 ∧
    (retained binary).length = 145 ∧ (used (retained binary)).length = 33 := by
  decide +kernel

end Chair.Census.Examples
