import Chair.PanelAxes
import Chair.SeedChart
import Chair.LayerFaces

/-!
# Grid cells in the chart of a protected corner (§16)

Measure every lower corner relative to the target cell, reversing the
difference on reflected axes. A step in direction d j decreases exactly
the j-th coordinate. This identifies both kinds of guards in one chart.
-/

namespace Chair.Spatial
open Lean.Grind Std Chair.Orthant Chair.Dissection Chair.Rotations

universe u
variable {R : Type u} [Field R]

private def relative (R : Type u) [Field R] (x : Vec) (σ : Fin 3 → Fin 3)
    (f : Fin 3 → Bool) (z : Vec) : Ray R :=
  fun i => if f i then lower R x (σ i) - lower R z (σ i)
    else lower R z (σ i) - lower R x (σ i)

private theorem relative_self (x : Vec) (σ : Fin 3 → Fin 3) (f : Fin 3 → Bool) (i : Fin 3) :
    relative R x σ f x i = 0 := by
  unfold relative
  grind

private theorem relative_step {σ : Fin 3 → Fin 3} {f : Fin 3 → Bool} {d : Fin 3 → Vec}
    (inj : Function.Injective σ) (dirs : ∀ i, d i = down (σ i) (f i))
    (x z : Vec) (j i : Fin 3) :
    relative R x σ f (add z (twice (d j))) i =
      if i = j then relative R x σ f z i - 1 else relative R x σ f z i := by
  have neg (v : Vec) : add z (twice (sub zero v)) = sub z (twice v) := by
    simp only [add,twice,sub,zero,Vec.mk.injEq]
    omega
  rw [dirs,down]
  by_cases eq : i = j
  · subst i
    cases e : f j <;> simp [relative,e,neg,lower_plus,lower_minus] <;> grind
  · have diff : σ i ≠ σ j := fun e => eq (inj e)
    cases f j <;> simp [relative,neg,lower_plus,lower_minus,diff,eq]

private theorem reindex {α : Type u} {σ : α → α} (sur : Function.Surjective σ)
    (P : α → Prop) : (∀ i, P i) ↔ ∀ i, P (σ i) := by
  refine ⟨fun h i => h (σ i),?_⟩
  intro h k
  obtain ⟨i,rfl⟩ := sur k
  exact h i

variable [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]
variable {s c : Cube R} {x : Vec} {d : Fin 3 → Vec}

private theorem relative_cell {σ : Fin 3 → Fin 3} {f : Fin 3 → Bool}
    (sur : Function.Surjective σ)
    (coord : ∀ y i, s.coord y i = if f i then lower R x (σ i) + 1 - y (σ i)
      else y (σ i) - lower R x (σ i)) (z : Vec) :
    AtCell (toSeed s c) (relative R x σ f z) ↔ AtCell c (lower R z) := by
  have onto : Function.Surjective s.coord := fun y => ⟨_,coord_seedInv s y⟩
  unfold AtCell
  apply and_congr
  · rw [reindex onto]
    apply forall_congr'
    intro y
    rw [Cube.contains,toSeed_coord,seedInv_coord]
    apply iff_congr Iff.rfl
    rw [reindex sur (fun k => lower R z k ≤ y k ∧ y k ≤ lower R z k + 1)]
    apply forall_congr'
    intro i
    rw [coord]
    unfold relative
    split <;> grind
  · rw [reindex onto]
    apply forall_congr'
    intro y
    rw [Cube.inside,toSeed_coord,seedInv_coord]
    apply iff_congr Iff.rfl
    rw [reindex sur (fun k => lower R z k < y k ∧ y k < lower R z k + 1)]
    apply forall_congr'
    intro i
    rw [coord]
    unfold relative
    split <;> grind

theorem axis_target (ax : PanelAxes s x d) :
    AtCell (toSeed s c) origin ↔ AtCell c (lower R x) := by
  obtain ⟨σ,_,sur,f,_,coord⟩ := ax
  have e : relative R x σ f x = origin := funext (relative_self _ _ _)
  rw [← e,relative_cell sur coord]

theorem axis_neighbor (ax : PanelAxes s x d) (j : Fin 3)
    (h : AtCell c (lower R (add x (twice (d j))))) :
    AtCell (toSeed s c) (layer R (some j)) := by
  obtain ⟨σ,inj,sur,f,dirs,coord⟩ := ax
  have e : relative R x σ f (add x (twice (d j))) = layer R (some j) := by
    funext i
    rw [relative_step inj dirs,relative_self]
    simp only [layer,Option.some.injEq]
    grind
  rwa [← e,relative_cell sur coord]

theorem axis_below (ax : PanelAxes s x d) (j : Fin 3) (ne : j ≠ 2)
    (h : AtCell c (lower R (add (add x (twice (d 2))) (twice (d j))))) :
    AtCell (toSeed s c) (under R (some j)) := by
  obtain ⟨σ,inj,sur,f,dirs,coord⟩ := ax
  have e : relative R x σ f (add (add x (twice (d 2))) (twice (d j))) = under R (some j) := by
    funext i
    simp only [relative_step inj dirs,relative_self,under,layer,Option.some.injEq]
    grind
  rwa [← e,relative_cell sur coord]

end Chair.Spatial
