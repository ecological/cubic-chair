import Chair.SpatialCompletion
import Chair.RealizeGrid
import Chair.RealizeArea
import Chair.SolidTiling
import Chair.Rational

/-!
# The two-color rule in space

The coordinates range over an ordered field with integer floors.
The negligible sets in any panel plane must be closed under taking
subsets, include the empty set, and exclude nonempty open rectangles.

The seed supplies existence. For an arbitrary tiling the grid is a
conclusion. The hierarchy and the symmetry lists in CompleteChart
refer to the registered poses in the resulting chart. The translation
statements refer directly to the original centers and unmarked solids.
-/

namespace Chair.Spatial
open Lean.Grind Std Chair.Orthant
universe u
variable {R : Type u} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

open Chair.Dissection Chair.Census Chair.Panels Chair.Rotations

/-- No common frame, local finiteness, or whole-face matching is assumed. -/
def BinaryTiling (null : (R × R → Prop) → Prop) (H : Cube R → Prop) : Prop :=
  SolidTiling H ∧ AreaRule null H

/-- The universal part of the spatial result, with no prescribed origin. -/
def SpatialConclusions (H : Cube R → Prop) : Prop :=
  (∃ s, H s ∧ CompleteChart (seedFamily s H)) ∧
  (∀ v : Ray R, (∀ x, Center H x ↔ Center H (fun i => x i + v i)) → v = origin) ∧
  (∀ v, SolidPeriod H v → v = origin)

theorem spatial_binary {null : (R × R → Prop) → Prop} (floor : HasFloor R)
    (law : PlaneNull null) (empty : null (fun _ => False)) :
    BinaryTiling null (Realized R limitTiling) ∧
    ∀ H : Cube R → Prop, BinaryTiling null H → SpatialConclusions H := by
  constructor
  · exact ⟨solid_tiling_iff.mpr ⟨realized_separated seed_tiling.1,realized_cover floor seed_tiling.1⟩,
      realized_area seed_tiling.1 empty⟩
  rintro H ⟨solid,area⟩
  obtain ⟨sep,cover⟩ := solid_tiling_iff.mp solid
  have rule := area.exposed law
  exact ⟨spatial_registration floor sep cover rule,
    fun _ per => spatial_center_aperiodic floor sep cover rule per,
    fun _ per => spatial_center_aperiodic floor sep cover rule per.centers⟩

/-- Pointwise agreement on common relative interiors is a concrete
special case. The universal theorem also allows negligible exceptions. -/
def noPoints (S : R × R → Prop) : Prop := ∀ z, ¬ S z

theorem noPoints_law : PlaneNull (noPoints (R := R)) := by
  constructor
  · exact fun _ _ h sub z hz => h z (sub z hz)
  · intro a b c d ab cd h
    obtain ⟨x,hx,kx⟩ := field_laws.between a b ab
    obtain ⟨y,hy,ky⟩ := field_laws.between c d cd
    exact h (x,y) ⟨⟨hx,kx⟩,⟨hy,ky⟩⟩

/-- A concrete check of the parameters without any imported analysis library. -/
theorem rational_binary :
    BinaryTiling noPoints (Realized Rat limitTiling) ∧
    ∀ H : Cube Rat → Prop, BinaryTiling noPoints H → SpatialConclusions H :=
  spatial_binary rational_floor noPoints_law (fun _ h => h)

end Chair.Spatial
