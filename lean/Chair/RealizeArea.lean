import Chair.AreaRule
import Chair.PanelTouch
import Chair.RealizeGrid

/-!
# The area rule for a spatial realization of a grid tiling

Two exposed panels of distinct realized chairs agree at every common
relative interior point. The mismatch set is therefore empty in every
plane, so this implication needs only negligibility of the empty set.
-/

namespace Chair.Spatial
open Lean.Grind Std Chair.Orthant Chair.Dissection Chair.Census Chair.Panels Chair.Rotations

universe u
variable {R : Type u} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]
variable {null : (R × R → Prop) → Prop} {T : Pose → Prop}

theorem realized_colors (grid : GridTiling rotations binaryBetween T)
    {a a' : Cube R} (ha : Realized R T a) (ha' : Realized R T a') (ne : a ≠ a')
    {v w : Vec} {k j : Fin 3} {b d : Bool} {i l : Nat}
    (hv : ((v,down k b),i) ∈ panels.zipIdx 1) (hw : ((w,down j d),l) ∈ panels.zipIdx 1)
    {y : Ray R} (hit : FaceInterior (part a v) k b y) (hit' : FaceInterior (part a' w) j d y) :
    marked i = marked l := by
  obtain ⟨p,hp,ap⟩ := ha
  obtain ⟨q,hq,aq⟩ := ha'
  have diff : p ≠ q := by
    rintro rfl
    exact ne (pose_unique ap aq)
  have inV : ∀ e ∈ panels.zipIdx 1, e.1.1 ∈ V := by decide +kernel
  have disj : cell p v ≠ cell q w := by
    intro e
    exact grid.separate p hp q hq diff _
      (List.mem_map.mpr ⟨v,inV _ hv,rfl⟩) (List.mem_map.mpr ⟨w,inV _ hw,e.symm⟩)
  have color := grid.matchFaces p hp q hq diff
  simp only [binaryBetween,List.all_eq_true,beq_iff_eq] at color
  exact color _ (point_across ap aq hv hw disj hit hit')

theorem realized_area (grid : GridTiling rotations binaryBetween T)
    (empty : null (fun _ => False)) : AreaRule null (Realized R T) := by
  have vacuous (S : R × R → Prop) (no : ∀ z, S z → False) : null S := by
    have e : S = (fun _ => False) := funext fun z => propext ⟨no z,False.elim⟩
    rwa [e]
  intro s a ha a' ha' ne v k b i hv w j d l hw
  apply vacuous
  rintro z ⟨hit,hit',diff⟩
  simp only [FaceInterior,toSeed_coord] at hit hit'
  exact diff (realized_colors grid ha ha' ne hv hw hit hit')

end Chair.Spatial
