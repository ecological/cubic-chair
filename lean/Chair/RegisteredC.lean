import Chair.Pairing
import Chair.Sharp
import Chair.MarkedContacts
import Chair.TwoHands

/-!
# The registered part of Theorem C

The input on the left of local_iff_grid is a nonempty, disjoint packing
in proper binary representatives, with paired whole marks and the corner
rule. No global covering axiom is included. SpatialCompletion recovers this input
from spatial placements. The identification of grid motions with
spatial symmetries is a separate step.
-/

namespace Chair.Census
open Chair.Dissection Chair.Panels Chair.Contacts Chair.Rotations

variable {T : Pose → Prop}

/-- Each level groups uniquely, shares a parity class of centers and
gives the next level by rescaling. The choice of origin within that
class need not be unique. -/
def Hierarchy (T : Pose → Prop) : Prop :=
  ∃ (F : Nat → Pose → Prop) (a : Nat → Vec), F 0 = T ∧ ∀ n,
    GridTiling rotations binaryBetween (F n) ∧
    Grouping (F n) (GroupAt (F n)) ∧
    (∀ S, Grouping (F n) S → S = GroupAt (F n)) ∧
    (∀ c, GroupAt (F n) c → SameParity (a n) c.d) ∧
    F (n+1) = Parent (F n) (a n)

theorem GridTiling.hierarchy (t : GridTiling rotations binaryBetween T) : Hierarchy T := by
  let Legal := {U : Pose → Prop // GridTiling rotations binaryBetween U}
  let origin (u : Legal) := Classical.choose u.property.common_parity
  have co (u : Legal) : ∀ c, GroupAt u.val c → SameParity (origin u) c.d :=
    Classical.choose_spec u.property.common_parity
  let up (u : Legal) : Legal := ⟨Parent u.val (origin u),u.property.parent_grid (co u)⟩
  let levels : Nat → Legal := Nat.rec (motive := fun _ => Legal) ⟨T,t⟩ (fun _ => up)
  refine ⟨fun n => (levels n).val, fun n => origin (levels n), rfl, fun n => ?_⟩
  have h := (levels n).property
  exact ⟨h,h.grouping,fun _ => h.grouping_unique,co (levels n),rfl⟩

/-- Existence, repeated unique grouping, absence of unmarked periods
and the three sharp symmetry bounds, all on the grid. -/
theorem registered_binary_rule :
    (∀ T, PartialChair T →
      GridTiling rotations binaryBetween T ∧ Hierarchy T ∧
      (∀ v, UnmarkedPeriod T v → v = zero) ∧
      (∃ ms ps bs, SymmetryLists T ms ps bs ∧
        ms.length ≤ 16 ∧ ps.length ≤ 8 ∧ bs.length ≤ 48)) ∧
    PartialChair limitTiling ∧
    (∃ ms ps bs, SymmetryLists limitTiling ms ps bs ∧
      ms.length = 16 ∧ ps.length = 8 ∧ bs.length = 48) := by
  refine ⟨?_,local_iff_grid.mpr seed_tiling.1,proposition_two.2.2⟩
  intro T ht
  have h := ht.complete
  exact ⟨h,h.hierarchy,fun _ => h.no_unmarked_period,symmetry_bounds h⟩

end Chair.Census
