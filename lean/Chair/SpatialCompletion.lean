import Chair.SpatialPairing
import Chair.RectangleChange
import Chair.ExposedRule
import Chair.CenterSpace
import Chair.RegisteredC

/-!
# From spatial placements to the binary hierarchy (§§16–17)

Choose a chair and work in its coordinates. In that chart, the registered
subfamily contains a tile, satisfies both local conditions, and therefore
covers the grid. The floor property rules out any leftover spatial tile.
The last theorem transfers aperiodicity of the centers to the original frame.
-/

namespace Chair.Spatial
open Lean.Grind Std Chair.Orthant
universe u
variable {R : Type u} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

open Chair.Dissection Chair.Census Chair.Panels Chair.Rotations Chair.Contacts
variable {H : Cube R → Prop}

/-- All chairs are accounted for, including the ones initially allowed to
have arbitrary positions and orientations relative to the chosen tile. -/
def CompleteChart (H : Cube R → Prop) : Prop :=
  (∀ a, H a → ∃ p, RepresentsPose a p) ∧
  GridTiling rotations binaryBetween (Registered H) ∧ Hierarchy (Registered H) ∧
  (∀ v, UnmarkedPeriod (Registered H) v → v = zero) ∧
  (∃ ms ps bs, SymmetryLists (Registered H) ms ps bs ∧
    ms.length ≤ 16 ∧ ps.length ≤ 8 ∧ bs.length ≤ 48)

theorem complete_chart (floor : HasFloor R) (sep : Separated H)
    (cover : CoversSpace (Parts H)) (rule : RectangleRule H)
    (seed : ∃ x, Site x ∧ HasCell (Parts H) (lower R x)) : CompleteChart H := by
  obtain ⟨x,hx,h⟩ := seed
  obtain ⟨p,hp,_⟩ := (registered_embedded H x hx).mpr h
  have localRule : PartialChair (Registered H) :=
    ⟨⟨p,hp⟩,fun _ t => registered_rotation t,registered_sep sep,
      rectangle_paired sep cover rule,registered_corner sep cover⟩
  have result := registered_binary_rule.1 _ localRule
  have all := no_extras floor (Parts H) (parts_disjoint sep)
    (fun z hz => (registered_embedded H z hz).mp (result.1.cover z hz))
  refine ⟨?_,result⟩
  intro a ha
  have hv : (⟨-1,-1,-1⟩ : Vec) ∈ V := by decide
  obtain ⟨y,hy,hit⟩ := all _ ⟨a,ha,_,hv,rfl⟩
  obtain ⟨q,hq,_⟩ := register_one hy hv hit
  exact ⟨q,hq⟩

theorem spatial_registration (floor : HasFloor R) (sep : Separated H)
    (cover : CoversSpace (Parts H)) (rule : ExposedRule H) :
    ∃ s, H s ∧ CompleteChart (seedFamily s H) := by
  obtain ⟨s,hs,disjoint,cov,seed⟩ := seed_chart H sep cover
  exact ⟨s,hs,complete_chart floor disjoint cov ((rule.rectangles sep).change s) seed⟩

theorem spatial_center_aperiodic (floor : HasFloor R) (sep : Separated H)
    (cover : CoversSpace (Parts H)) (rule : ExposedRule H) {v : Ray R}
    (per : ∀ x, Center H x ↔ Center H (fun i => x i + v i)) : v = origin := by
  obtain ⟨s,_,reg,grid,_⟩ := spatial_registration floor sep cover rule
  exact chart_no_center_period s reg grid per

end Chair.Spatial
