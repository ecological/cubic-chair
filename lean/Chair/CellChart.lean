import Chair.CellSpace
import Chair.Chart
import Chair.GridPoints

/-!
# Transport of the spatial corner condition (§16)

Choose the incident corner by inspecting the two possible neighbors on
each axis independently. The chart reflects precisely the axes for which
we choose the positive neighbor. In this chart the three selected cells
are the negative neighbors at the origin. The inverse change of coordinates
recovers both the closed cell and its interior.
-/

namespace Chair.Spatial
open Lean.Grind Std Chair.Orthant Chair.Dissection Chair.Census Chair.Panels

universe u
variable {R : Type u} [Field R]

private def pulled (T : Cube R → Prop) (l : Ray R) (f : Fin 3 → Bool) (c : Cube R) : Prop :=
  ∃ d, T d ∧ pull l f d = c

private theorem pull_sep [LT R] {T : Cube R → Prop} (sep : DisjointCubes T)
    (l : Ray R) (f : Fin 3 → Bool) : DisjointCubes (pulled T l f) := by
  rintro _ ⟨c,hc,rfl⟩ _ ⟨d,hd,rfl⟩ ne x h k
  exact sep c hc d hd (fun e => ne (congrArg (pull l f) e)) (chart l f x)
    ((pull_inside _ _ _ _).mp h) ((pull_inside _ _ _ _).mp k)

private theorem pull_cover [LE R] {T : Cube R → Prop} (cover : CoversSpace T)
    (l : Ray R) (f : Fin 3 → Bool) : CoversSpace (pulled T l f) := by
  intro x
  obtain ⟨c,hc,h⟩ := cover (chart l f x)
  exact ⟨_,⟨c,hc,rfl⟩,(pull_contains _ _ _ _).mpr h⟩

variable [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

private theorem recover {T : Cube R → Prop} {l : Ray R} {f : Fin 3 → Bool}
    (h : HasCell (pulled T l f) origin) : HasCell T l := by
  obtain ⟨_,⟨c,hc,rfl⟩,closedCell,openCell⟩ := h
  refine ⟨c,hc,?_,?_⟩
  · intro x
    obtain ⟨y,rfl⟩ := chart_onto l f x
    rw [← pull_contains,closedCell]
    apply forall_congr'
    intro i
    unfold origin chart
    split <;> grind
  · intro x
    obtain ⟨y,rfl⟩ := chart_onto l f x
    rw [← pull_inside,openCell]
    apply forall_congr'
    intro i
    unfold origin chart
    split <;> grind

private def beside (l : Ray R) (f : Fin 3 → Bool) (j : Fin 3) : Ray R :=
  fun i => if i = j then (if f j then l i + 1 else l i - 1) else l i

private theorem beside_inside {l : Ray R} {f : Fin 3 → Bool} {j : Fin 3} {c : Cube R}
    (h : AtCell c (beside l f j)) (x : Ray R) :
    (pull l f c).inside x ↔ Neighbor j x := by
  rw [pull_inside,h.2]
  have axis_j : (beside l f j j < chart l f x j ∧
      chart l f x j < beside l f j j + 1) ↔ -1 < x j ∧ x j < 0 := by
    simp only [beside,chart]
    split <;> grind
  have other (i : Fin 3) (ne : i ≠ j) :
      (beside l f j i < chart l f x i ∧ chart l f x i < beside l f j i + 1) ↔
      0 < x i ∧ x i < 1 := by
    simp only [beside,if_neg ne,chart]
    split <;> grind
  constructor
  · intro a
    obtain ⟨neg,pos⟩ := axis_j.mp (a j)
    exact ⟨neg,pos,fun i ne => (other i ne).mp (a i)⟩
  · rintro ⟨neg,pos,rest⟩ i
    by_cases e : i = j
    · subst i
      exact axis_j.mpr ⟨neg,pos⟩
    · exact (other i e).mpr (rest i e)

theorem corner_transport
    (base : ∀ T : Cube R → Prop, DisjointCubes T → CoversSpace T →
      (∀ j, ∃ c, T c ∧ ∀ x, c.inside x ↔ Neighbor j x) → HasCell T origin)
    (T : Cube R → Prop) (sep : DisjointCubes T) (cover : CoversSpace T)
    (x : Vec) (adj : ∀ n ∈ normals, HasCell T (lower R (add x (twice n))) ∨
      HasCell T (lower R (sub x (twice n)))) : HasCell T (lower R x) := by
  classical
  let f := fun j => decide (HasCell T (lower R (add x (twice (axial j)))))
  apply recover (f := f)
  apply base _ (pull_sep sep _ f) (pull_cover cover _ f)
  intro j
  have hit : HasCell T (beside (lower R x) f j) := by
    by_cases h : HasCell T (lower R (add x (twice (axial j))))
    · have e : beside (lower R x) f j = lower R (add x (twice (axial j))) := by
        funext i
        simp only [beside,f,decide_eq_true h,if_true,lower_plus]
      rwa [e]
    · have e : beside (lower R x) f j = lower R (sub x (twice (axial j))) := by
        funext i
        simp only [beside,f,decide_eq_false h,Bool.false_eq_true,if_false,lower_minus]
      rw [e]
      exact (adj _ (axial_normal j)).resolve_left h
  obtain ⟨c,hc,h⟩ := hit
  exact ⟨_,⟨c,hc,rfl⟩,beside_inside h⟩

end Chair.Spatial
