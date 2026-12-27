import Chair.PanelCoord
import Chair.PanelHeight
import Chair.LayerCells
import Chair.RectangleRule

/-!
# Reading an exposed panel in the plane of a contact (§16)

The protected square and either blank guard face upward. Any opposing
panel faces downward. The two tests below identify the ink in that
plane with the original panel number, including for reflected copies.
-/

namespace Chair.Spatial
open Lean.Grind Std Chair.Orthant
universe u
variable {R : Type u} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

open Chair.Dissection Chair.Census Chair.Panels Chair.Rotations
variable {H : Cube R → Prop} {p : Pose} {s : Cube R} {x : Vec} {d : Fin 3 → Vec}
  {v n : Vec} {i : Nat} {ink : Paint R}

private theorem local_paint {c : Cube R} {k : Fin 3} {b : Bool} {j : Nat}
    (read : ReadPanels H s ink) (loc : LocalFace H c k b j) :
    ink (toSeed s c) k b = marked j := by
  obtain ⟨a,ha,w,hw,rfl⟩ := loc
  exact read a ha w k b j hw

private theorem down_neg (t : Fin 3) (g : Bool) : sub zero (down t g) = down t (!g) :=
  (show ∀ a b, sub zero (down a b) = down a (!b) by decide +kernel) t g

def footprint (j : Option (Fin 3)) (y : Ray R) : Prop :=
  match j with
  | none => PositiveUnit y
  | some k => Neighbor k y

private theorem footprint_point (j : Option (Fin 3)) : ∃ y : Ray R, footprint j y := by
  obtain ⟨m,hm,h⟩ := (field_laws (R := R)).between 0 1 OrderedRing.zero_lt_one
  cases j with
  | none => exact ⟨fun _ => m,fun _ => ⟨hm,h⟩⟩
  | some k =>
    refine ⟨fun i => if i = k then -m else m,?_,?_,fun i e => ?_⟩ <;> grind

theorem read_below (ax : PanelAxes s x d) (read : ReadPanels H s ink)
    (hp : Registered H p) (he : ((v,n),i) ∈ panels.zipIdx 1)
    (dir : d 2 = sub zero (act p.h n)) (j : Option (Fin 3)) (ne : j ≠ some 2)
    (atLayer : ∀ c, AtCell c (lower R (cell p v)) → AtCell (toSeed s c) (under R j)) :
    Below (seedFamily s (Parts H)) ink (footprint j) (marked i) := by
  obtain ⟨c,hc,h,k,b,t,g,l,loc,mark,eq,coord⟩ := panel_coord hp he
  have low := atLayer c h
  obtain ⟨neg,u,f,patch⟩ := under_face ne low
  refine ⟨_,⟨c,hc,rfl⟩,neg,u,f,?_,patch⟩
  obtain ⟨y,hy⟩ := footprint_point (R := R) j
  have hd : d 2 = down t (!g) := by rw [dir,eq,down_neg]
  obtain ⟨rfl,rfl⟩ := face_slot ax coord false hd low (by rfl)
    (w := ground y) rfl (patch y hy)
  exact (local_paint read loc).trans mark

theorem read_above {c : Cube R} {k : Fin 3} {b : Bool}
    (sep : DisjointCubes (seedFamily s (Parts H))) (ax : PanelAxes s x d)
    (read : ReadPanels H s ink) (hc : seedFamily s (Parts H) c)
    (cellHit : AtCell c origin) (base : Bottom c k b)
    (hp : Registered H p) (he : ((v,n),i) ∈ panels.zipIdx 1)
    (atSite : cell p v = x) (dir : d 2 = act p.h n) :
    ink c k b = marked i := by
  obtain ⟨a,ha,h,j,e,t,g,l,loc,mark,eq,coord⟩ := panel_coord hp he
  have target : AtCell (toSeed s a) origin :=
    (axis_target ax).mpr (by rwa [← atSite])
  obtain ⟨u,hu⟩ := c.inhabited_inside
  have id : c = toSeed s a := by
    apply Classical.byContradiction
    intro ne
    exact sep c hc _ ⟨a,ha,rfl⟩ ne u hu ((target.2 u).mpr ((cellHit.2 u).mp hu))
  subst c
  obtain ⟨rfl,rfl⟩ := face_slot ax coord true (dir.trans eq) target (by rfl)
    (w := ground u) rfl (bottom_projection base hu)
  exact (local_paint read loc).trans mark

end Chair.Spatial
