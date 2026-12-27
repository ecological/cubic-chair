import Chair.PartCoordinates
import Chair.SeedChart
import Chair.PanelAxes
import Chair.OneCube
import Chair.ComposeChart

/-!
# Realizing a grid pose by a spatial chair

Read the signed axes of the grid frame by applying it to the three
positive unit normals. The inverse change of coordinates subtracts
the translation and reads each of these axes with its sign. The seven
closed cells and their interiors agree with the prescribed grid sites.
Conversely these labeled sites determine the spatial chair uniquely.
-/

namespace Chair.Spatial
open Lean.Grind Std Chair.Orthant Chair.Dissection Chair.Census Chair.Panels
open Chair.Rotations (rotations)
universe u

def Realized (R : Type u) [Field R] [LE R] [LT R] (T : Pose → Prop) (a : Cube R) : Prop :=
  ∃ p, T p ∧ RepresentsPose a p

/-- The grid axis corresponding to an input axis of the chair. -/
def poseAxis (r : Vec) (k : Fin 3) : Fin 3 :=
  let n := act r (axial k)
  if n.x ≠ 0 then 0 else if n.y ≠ 0 then 1 else 2

def poseFlip (r : Vec) (k : Fin 3) : Bool :=
  component (act r (axial k)) (poseAxis r k) == -1

private theorem pose_axes : ∀ r ∈ allFrames,
    (∀ i j, poseAxis r i = poseAxis r j → i = j) ∧
    (∀ j, ∃ i, poseAxis r i = j) ∧
    (∀ k, ∀ v ∈ V, component (act r v) (poseAxis r k) =
      if poseFlip r k then -component v k else component v k) := by
  decide +kernel

private theorem axis_unique : ∀ r ∈ allFrames, ∀ k j, ∀ f : Bool,
    component (act r (axial k)) j =
      (if f then -component (axial k) k else component (axial k) k) →
    poseAxis r k = j ∧ poseFlip r k = f := by
  decide +kernel

theorem pose_normal {r : Vec} (hr : r ∈ allFrames) (k : Fin 3) (b : Bool) :
    act r (down k b) = down (poseAxis r k) (if poseFlip r k then !b else b) :=
  (show ∀ s ∈ allFrames, ∀ i d,
    act s (down i d) = down (poseAxis s i) (if poseFlip s i then !d else d)
      by decide +kernel) r hr k b

variable {R : Type u} [Field R]
attribute [local instance] Lean.Grind.Ring.intCast

private def poseRow (r : Vec) (i : Fin 3) : Ray R :=
  if poseFlip r i then opposite (axis (poseAxis r i)) else axis (poseAxis r i)

private theorem pose_dot (r : Vec) (i : Fin 3) (x : Ray R) :
    dot (poseRow r i) x = if poseFlip r i then -x (poseAxis r i) else x (poseAxis r i) := by
  have neg (z : Ray R) : dot (opposite z) x = -dot z x := by
    simp only [opposite,dot,Ring.neg_mul]
    grind
  unfold poseRow
  split <;> simp only [neg,dot_axis]

private def spatialPose (R : Type u) [Field R] (p : Pose) (fr : p.h ∈ allFrames) : Cube R where
  p := fun i => if poseFlip p.h i then (component p.d (poseAxis p.h i) : R)
    else -(component p.d (poseAxis p.h i) : R)
  A := poseRow p.h
  orth := by
    intro i j
    rw [pose_dot]
    by_cases e : i = j
    · subst j
      cases q : poseFlip p.h i <;> simp [poseRow,q,opposite,axis] <;> grind
    · have ne : poseAxis p.h i ≠ poseAxis p.h j := fun t => e ((pose_axes _ fr).1 _ _ t)
      cases q : poseFlip p.h j <;> simp [poseRow,q,opposite,axis,ne,e] <;> grind

variable [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

theorem pose_exists (R : Type u) [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedRing R] {p : Pose} (fr : p.h ∈ rotations) : ∃ a : Cube R, RepresentsPose a p := by
  have h : p.h ∈ allFrames := (show ∀ r ∈ rotations, r ∈ allFrames by decide +kernel) _ fr
  refine ⟨spatialPose R p h,h,?_⟩
  intro v hv
  apply coords_cell (σ := poseAxis p.h) (pose_axes _ h).2.1 (poseFlip p.h)
  intro i y
  rw [lower_oriented (p := p) hv i _ _ ((pose_axes _ h).2.2 i v hv)]
  simp only [Cube.coord,part,spatialPose,pose_dot]
  cases f : poseFlip p.h i <;> simp <;> grind

theorem pose_part_coord {p : Pose} {a : Cube R} (ha : RepresentsPose a p) {v : Vec}
    (hv : v ∈ V) (k : Fin 3) (y : Ray R) :
    (part a v).coord y k =
      if poseFlip p.h k then 1 - (y (poseAxis p.h k) - lower R (cell p v) (poseAxis p.h k))
      else y (poseAxis p.h k) - lower R (cell p v) (poseAxis p.h k) := by
  have site : Site (cell p v) := site_of_mem (proper_frame ha.1)
    ((proper_cells p).mem_iff.mpr (List.mem_map.mpr ⟨v,hv,rfl⟩))
  obtain ⟨q,hq,_,coords⟩ := register_frame site hv (ha.2 v hv)
  have eq := represents_unique hq ha
  subst q
  obtain ⟨j,f,rot,coord⟩ := coords k
  obtain ⟨e,g⟩ := axis_unique _ ha.1 k j f (rot _ (axial_normal k))
  rw [e,g,coord]

theorem pose_unique {p : Pose} {a b : Cube R}
    (ha : RepresentsPose a p) (hb : RepresentsPose b p) : a = b := by
  apply cube_of_coord
  intro x
  funext i
  have hv : (⟨-1,-1,-1⟩ : Vec) ∈ V := by decide
  have h := (pose_part_coord ha hv i x).trans (pose_part_coord hb hv i x).symm
  simp only [Cube.coord,part] at h ⊢
  grind

end Chair.Spatial
