import Chair.OneCube
import Chair.PanelAxes

/-!
# Recovering the physical face of a registered panel (§16)

The choice of a proper representative can renumber the exposed panels.
Recover the original index and check its binary mark. The coordinate
along the outward normal is then determined by the two signs, one in
the chair's own coordinates and one in the grid.
-/

namespace Chair.Spatial
open Lean.Grind Std Chair.Orthant Chair.Dissection Chair.Census Chair.Panels

universe u
variable {R : Type u} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

/-- In the original chair frame, panel i of the piece c has local
outward direction down k b. -/
def LocalFace (H : Cube R → Prop) (c : Cube R) (k : Fin 3) (b : Bool) (i : Nat) : Prop :=
  ∃ a, H a ∧ ∃ v, ((v,down k b),i) ∈ panels.zipIdx 1 ∧ part a v = c

private theorem panel_axis : ∀ e ∈ panels.zipIdx 1,
    e.1.1 ∈ V ∧ e.1.2 ∈ normals ∧ ∃ k b, e.1.2 = down k b := by
  decide +kernel

private theorem image_axis : ∀ r ∈ allFrames, ∀ k t : Fin 3, ∀ b f : Bool,
    component (act r (down k b)) t =
      (if f then -component (down k b) k else component (down k b) k) →
    act r (down k b) = down t (if f then !b else b) := by
  decide +kernel

theorem panel_coord {H : Cube R → Prop} {p : Pose} {v n : Vec} {i : Nat}
    (hp : Registered H p) (he : ((v,n),i) ∈ panels.zipIdx 1) :
    ∃ c, Parts H c ∧ AtCell c (lower R (cell p v)) ∧
      ∃ k b t g j, LocalFace H c k b j ∧ marked j = marked i ∧ act p.h n = down t g ∧
        ∀ y, c.coord y k = if b = g then y t - lower R (cell p v) t
          else 1 - (y t - lower R (cell p v) t) := by
  obtain ⟨a,ha,q,hq,rfl⟩ := hp
  obtain ⟨w,m,j,hj,mark,ec,en⟩ := proper_panel q he
  rw [← ec,← en]
  obtain ⟨hw,hm,k,b,eq⟩ := panel_axis _ hj
  change m = down k b at eq
  subst m
  have site : Site (cell q w) := site_of_mem (proper_frame hq.1)
    ((proper_cells q).mem_iff.mpr (List.mem_map.mpr ⟨w,hw,rfl⟩))
  obtain ⟨r,hr,_,coord⟩ := register_frame site hw (hq.2 w hw)
  have er := represents_unique hr hq
  subst r
  obtain ⟨t,f,rot,axisCoord⟩ := coord k
  refine ⟨part a w,⟨a,ha,w,hw,rfl⟩,hq.2 w hw,k,b,t,if f then !b else b,j,
    ⟨a,ha,w,hj,rfl⟩,mark,image_axis _ hq.1 k t b f (rot _ hm),?_⟩
  intro y
  rw [axisCoord]
  cases f <;> cases b <;> rfl

end Chair.Spatial
