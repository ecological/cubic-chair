import Chair.PanelAxes
import Chair.Protected
import Chair.CornerCell

/-!
# Choosing coordinates at a protected panel corner (§16)

Select the two outward edge directions and the inward face direction
as the three negative axes of the new chart. Their unsigned indices
are distinct, so the chart is a signed permutation followed by a shift.
-/

namespace Chair.Spatial
open Lean.Grind Std Chair.Orthant Chair.Dissection Chair.Census Chair.Panels
open Chair.Contacts Chair.Rotations

private def indexOf (v : Vec) : Fin 3 :=
  if v.x ≠ 0 then 0 else if v.y ≠ 0 then 1 else 2

private def positive (v : Vec) : Bool := component v (indexOf v) == 1

private theorem normal_sign : ∀ v ∈ normals, v = down (indexOf v) (positive v) := by
  decide +kernel

private theorem rotated_normal : ∀ r ∈ rotations, ∀ v ∈ normals,
    act r v ∈ normals ∧ sub zero (act r v) ∈ normals ∧
    indexOf (sub zero (act r v)) = indexOf (act r v) := by
  rw [catalogue_correct.1]
  decide +kernel

private theorem rotated_distinct : ∀ r ∈ rotations, ∀ v ∈ normals, ∀ w ∈ normals,
    Chair.Rotations.dot v w = 0 → indexOf (act r v) ≠ indexOf (act r w) := by
  rw [catalogue_correct.1]
  decide +kernel

private theorem perm (σ : Fin 3 → Fin 3)
    (a : σ 0 ≠ σ 1) (b : σ 0 ≠ σ 2) (c : σ 1 ≠ σ 2) :
    Function.Injective σ ∧ Function.Surjective σ := by
  let t (i j k z : Fin 3) := if z = 0 then i else if z = 1 then j else k
  have table : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
      (∀ u v, t i j k u = t i j k v → u = v) ∧ (∀ u, ∃ v, t i j k v = u) := by
    unfold t
    decide +kernel
  have eq : t (σ 0) (σ 1) (σ 2) = σ := by
    funext i
    rcases (show ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 by decide) i with rfl|rfl|rfl <;> rfl
  have h := table _ _ _ a b c
  rw [eq] at h
  exact ⟨fun i j => h.1 i j,h.2⟩

universe u
variable {R : Type u} [Field R]

private def row (i : Fin 3) (b : Bool) : Ray R :=
  if b then opposite (axis i) else axis i

private theorem row_dot (i : Fin 3) (b : Bool) (x : Ray R) :
    Chair.Orthant.dot (row i b) x = if b then -x i else x i := by
  have neg : Chair.Orthant.dot (opposite (axis i)) x = -Chair.Orthant.dot (axis i) x := by
    simp only [Chair.Orthant.dot,opposite,Ring.neg_mul]
    grind
  unfold row
  split <;> simp only [neg,dot_axis]

private def placeAxes (l : Ray R) (σ : Fin 3 → Fin 3) (h : Function.Injective σ)
    (f : Fin 3 → Bool) : Cube R where
  p := fun i => if f i then l (σ i) + 1 else -l (σ i)
  A := fun i => row (σ i) (f i)
  orth := by
    intro i j
    rw [row_dot]
    by_cases e : i = j
    · subst j
      cases q : f i <;> simp [row,q,opposite,axis] <;> grind
    · have ne : σ i ≠ σ j := fun k => e (h k)
      cases q : f j <;> simp [row,q,opposite,axis,ne,e] <;> grind

theorem choose_axes {p : Pose} {v n a b : Vec} {i j k : Nat}
    (fr : p.h ∈ rotations) (he : ((v,n),i) ∈ panels.zipIdx 1)
    (ha : GuardsEdge v n a j) (hb : GuardsEdge v n b k)
    (perp : Chair.Rotations.dot a b = 0) (x : Vec) :
    ∃ (s : Cube R) (d : Fin 3 → Vec), PanelAxes s x d ∧
      d 0 = act p.h a ∧ d 1 = act p.h b ∧ d 2 = sub zero (act p.h n) := by
  have hn : n ∈ normals :=
    (show ∀ y ∈ panels.zipIdx 1, y.1.2 ∈ normals by decide +kernel) _ he
  let d := fun z : Fin 3 => if z = 0 then act p.h a else if z = 1 then act p.h b
    else sub zero (act p.h n)
  let σ := fun z => indexOf (d z)
  let f := fun z => positive (d z)
  have all (z) : d z ∈ normals := by
    unfold d
    split
    · exact (rotated_normal _ fr _ ha.1).1
    split
    · exact (rotated_normal _ fr _ hb.1).1
    · exact (rotated_normal _ fr _ hn).2.1
  have neg : σ 2 = indexOf (act p.h n) := (rotated_normal _ fr _ hn).2.2
  have diff : σ 0 ≠ σ 1 := rotated_distinct _ fr _ ha.1 _ hb.1 perp
  have left : σ 0 ≠ σ 2 := by
    rw [neg]
    exact Ne.symm (rotated_distinct _ fr _ hn _ ha.1 ha.2.1)
  have right : σ 1 ≠ σ 2 := by
    rw [neg]
    exact Ne.symm (rotated_distinct _ fr _ hn _ hb.1 hb.2.1)
  obtain ⟨inj,sur⟩ := perm σ diff left right
  refine ⟨placeAxes (lower R x) σ inj f,d,
    ⟨σ,inj,sur,f,fun z => normal_sign _ (all z),?_⟩,rfl,rfl,rfl⟩
  intro y z
  simp only [Cube.coord,placeAxes,row_dot]
  split <;> grind

end Chair.Spatial
