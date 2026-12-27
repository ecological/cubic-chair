import Chair.GuardTransport
import Chair.Pairing

/-!
# Whole marked partners for the registered subfamily (§16)

Only the original label on each exposed unit square is prescribed.
The two protected edges determine a chart for the geometric argument.
The opposite cube found there recovers a registered chair, and its
color is read in the same chart.
-/

namespace Chair.Spatial
open Lean.Grind Std Chair.Orthant
universe u
variable {R : Type u} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

open Chair.Dissection Chair.Census Chair.Panels Chair.Rotations

theorem rectangle_paired {H : Cube R → Prop} (sep : Separated H)
    (cover : CoversSpace (Parts H)) (rule : RectangleRule H) : Paired (Registered H) := by
  apply paired_of_steps (fun _ hp => registered_rotation hp) (registered_sep sep)
  intro p hp v n i he mark
  obtain ⟨hv,_,_,⟨a,ha,b,hb,_,perp⟩,_⟩ := protected_edges _ he mark
  have ga := mem_edgeGuards.mp ha
  have gb := mem_edgeGuards.mp hb
  let x := add (cell p v) (twice (act p.h n))
  obtain ⟨s,d,ax,left,front,dir⟩ :=
    choose_axes (R := R) (registered_rotation hp) he ga gb perp x
  obtain ⟨ink,matchInk,read⟩ := rule s
  obtain ⟨base,red,guards⟩ :=
    guard_transport ax read hp he hv mark dir rfl ga gb left front
  have disjoint := chart_sep (parts_disjoint sep) s
  obtain ⟨c,hc,_,h,k,g,face,hit,_⟩ :=
    marked_square disjoint (fun y _ => chart_cover cover s y) matchInk base red guards
  constructor
  · have site := site_of_mem (registered_rotation hp)
      (show cell p v ∈ cells p from List.mem_map.mpr ⟨v,hv,rfl⟩)
    have sx : Site x := by
      simp only [x,Site,twice,add] at site ⊢
      omega
    apply (registered_embedded H x sx).mpr
    obtain ⟨u,hu,rfl⟩ := hc
    exact ⟨u,hu,(axis_target ax).mp h⟩
  · intro q hq w m j hj atSite op
    have direction : d 2 = act q.h m := by
      rw [dir]
      generalize act p.h n = u at *
      generalize act q.h m = z at *
      cases z
      simp only [zero,sub,add,Vec.mk.injEq] at op ⊢
      omega
    exact (read_above disjoint ax read hc h face hq hj atSite direction).symm.trans hit

end Chair.Spatial
