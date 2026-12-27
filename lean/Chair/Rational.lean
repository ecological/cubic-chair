import Chair.NoExtras

/-!
# A concrete ordered field for the grid argument

Rational coordinates admit all scalar operations used in the corner
and cell proofs, including the floor property. This specialization
makes no claim about transferring results from rational to real
placements.
-/

namespace Chair.Spatial

theorem rational_floor : HasFloor Rat := by
  intro a
  refine ⟨a.floor,Rat.floor_le a,?_⟩
  simpa only [Rat.intCast_add,Rat.intCast_one] using Rat.lt_floor_add_one a

end Chair.Spatial
