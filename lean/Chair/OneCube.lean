import Chair.PartCoordinates
import Chair.ShiftPart
import Chair.EncodeFrame
import Chair.RegisteredSep
import Chair.CellChart
import Chair.Corner

/-!
# One registered cube determines the entire chair

The signed permutation and the translation are recovered from a single
labeled cube. This identifies exactly the registered sites, even before
the registered subfamily is known to cover space.
-/

namespace Chair.Spatial
open Lean.Grind Std Chair.Orthant
universe u
variable {R : Type u} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

open Chair.Dissection Chair.Census Chair.Panels

/-- The same signed permutation acts on the cell offsets and the panel
normals. Keep the coordinate formula for each axis for use on a face. -/
theorem register_frame {a : Cube R} {x v : Vec} (hx : Site x) (hv : v ∈ V)
    (hit : AtCell (part a v) (lower R x)) :
    ∃ p, RepresentsPose a p ∧ cell p v = x ∧
      ∀ k, ∃ t : Fin 3, ∃ b : Bool,
        (∀ n ∈ normals, component (act p.h n) t =
          if b then -component n k else component n k) ∧
        ∀ y : Ray R, (part a v).coord y k =
          if b then 1 - (y t - lower R x t) else y t - lower R x t := by
  obtain ⟨σ,inj,sur,f,coord⟩ := part_alignment hit
  obtain ⟨r,hr,rot⟩ := encode_frame σ inj f
  obtain ⟨d,e⟩ := place_frame r hr hx hv
  refine ⟨⟨r,d⟩,⟨hr,?_⟩,e,fun k =>
    ⟨σ k,f k,fun n hn => rot k n (List.mem_append_right _ hn),coord k⟩⟩
  intro w hw
  apply coords_cell sur f
  intro i y
  refine transport_part (p := ⟨r,d⟩) (a := a) hv hw i (σ i) (f i)
    (rot i v (List.mem_append_left _ hv)) (rot i w (List.mem_append_left _ hw)) y ?_
  rw [e]
  exact coord i y

theorem register_one {a : Cube R} {x v : Vec} (hx : Site x) (hv : v ∈ V)
    (hit : AtCell (part a v) (lower R x)) :
    ∃ p, RepresentsPose a p ∧ cell p v = x := by
  obtain ⟨p,h,e,_⟩ := register_frame hx hv hit
  exact ⟨p,h,e⟩

theorem registered_embedded (H : Cube R → Prop) : Embedded (Parts H) (Registered H) := by
  intro x hx
  constructor
  · rintro ⟨_,⟨a,ha,r,h,rfl⟩,hm⟩
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ((proper_cells r).mem_iff.mp hm)
    exact ⟨_,⟨a,ha,v,hv,rfl⟩,h.2 v hv⟩
  · rintro ⟨_,⟨a,ha,v,hv,rfl⟩,hit⟩
    obtain ⟨p,h,e⟩ := register_one hx hv hit
    exact ⟨_,⟨a,ha,p,h,rfl⟩,(proper_cells p).mem_iff.mpr (List.mem_map.mpr ⟨v,hv,e⟩)⟩

theorem registered_corner {H : Cube R → Prop} (sep : Separated H)
    (cover : CoversSpace (Parts H)) : CornerRule (Registered H) := by
  intro x hx adj
  apply (registered_embedded H _ hx).mpr
  apply corner_transport corner_at_origin _ (parts_disjoint sep) cover x
  intro n hn
  rcases adj n hn with h | h
  · exact .inl ((registered_embedded H _ (by simp only [Site,add,twice] at hx ⊢; omega)).mp h)
  · exact .inr ((registered_embedded H _ (by simp only [Site,sub,twice,add] at hx ⊢; omega)).mp h)

end Chair.Spatial
