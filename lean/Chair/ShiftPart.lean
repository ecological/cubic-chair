import Chair.PlacedChair
import Chair.CornerCell
import Chair.Chart

/-!
# The coordinate frame of a registered unit cube (§16)

Translate the cell's lower corner to the origin. The cell contains
a positive box and misses each open negative face neighbor, so the
corner argument recovers the orientation of its defining coordinates.
Conversely the resulting signed coordinate formulas identify both the
closed and the open cell.
-/

namespace Chair.Spatial
open Lean.Grind Std Chair.Orthant Chair.Dissection

universe u
variable {R : Type u} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

private theorem pull_aligned {c : Cube R} {l : Ray R} (h : AtCell c l) :
    AlignedAtOrigin (pull l (fun _ => false) c) := by
  have one : (0:R) < 1 := OrderedRing.zero_lt_one
  apply corner_alignment
  · rw [pull_contains,h.1]
    intro i
    simp only [chart,origin,Bool.false_eq_true,↓reduceIte]
    grind
  · obtain ⟨m,hm,k⟩ := (field_laws (R := R)).between 0 1 one
    refine ⟨origin,fun _ => m,fun _ => 1,fun _ => ⟨hm,hm,k⟩,?_⟩
    intro y hy
    rw [pull_contains,h.1]
    intro i
    have g := hy i
    simp only [chart,origin,Bool.false_eq_true,↓reduceIte] at g ⊢
    grind
  · intro j x hx hin
    rw [pull_inside,h.2] at hin
    have low := (hin j).1
    have neg := hx.2.1
    simp only [chart,Bool.false_eq_true,↓reduceIte] at low
    grind

/-- Signed permutation coordinates are intrinsic to a cube occupying
a unit lattice cell, regardless of the signs of its initial frame. -/
theorem cell_alignment {c : Cube R} {l : Ray R} (h : AtCell c l) :
    ∃ σ : Fin 3 → Fin 3, Function.Injective σ ∧ Function.Surjective σ ∧
    ∃ f : Fin 3 → Bool, ∀ i, ∀ x : Ray R, c.coord x i =
      if f i then 1 - (x (σ i) - l (σ i)) else x (σ i) - l (σ i) := by
  let d := pull l (fun _ => false) c
  obtain ⟨σ,inj,sur,axes⟩ := (show AlignedAtOrigin d from pull_aligned h)
  have flags (i) : ∃ b : Bool, ∀ y : Ray R, d.coord y i =
      if b then 1 - y (σ i) else y (σ i) := by
    rcases axes i with ⟨p,a⟩ | ⟨p,a⟩
    · refine ⟨false,fun y => ?_⟩
      rw [Cube.coord,p,a,dot_axis,field_laws.zero_add]
      rfl
    · refine ⟨true,fun y => ?_⟩
      have e : dot (opposite (d.A i)) y = -dot (d.A i) y := by
        simp only [opposite,dot,Ring.neg_mul]
        grind
      rw [a,dot_axis] at e
      rw [Cube.coord,p]
      change 1 + dot (d.A i) y = 1 - y (σ i)
      grind
  refine ⟨σ,inj,sur,fun i => Classical.choose (flags i),?_⟩
  intro i x
  obtain ⟨y,rfl⟩ := chart_onto l (fun _ => false) x
  rw [← pull_coord,show (pull l (fun _ => false) c).coord y i = _ from Classical.choose_spec (flags i) y]
  have eq : chart l (fun _ => false) y (σ i) - l (σ i) = y (σ i) := by
    simp only [chart,Bool.false_eq_true,↓reduceIte]
    grind
  rw [eq]

theorem part_alignment {a : Cube R} {v : Vec} {l : Ray R} (h : AtCell (part a v) l) :
    ∃ σ : Fin 3 → Fin 3, Function.Injective σ ∧ Function.Surjective σ ∧
    ∃ f : Fin 3 → Bool, ∀ i, ∀ x : Ray R, (part a v).coord x i =
      if f i then 1 - (x (σ i) - l (σ i)) else x (σ i) - l (σ i) :=
  cell_alignment h

theorem coords_cell {c : Cube R} {l : Ray R} {σ : Fin 3 → Fin 3}
    (sur : Function.Surjective σ) (f : Fin 3 → Bool)
    (e : ∀ i, ∀ x : Ray R, c.coord x i =
      if f i then 1 - (x (σ i) - l (σ i)) else x (σ i) - l (σ i)) :
    AtCell c l := by
  constructor
  · intro x
    constructor
    · intro inside j
      obtain ⟨i,rfl⟩ := sur j
      have g := inside i
      rw [e] at g
      split at g <;> grind
    · intro hx i
      have g := hx (σ i)
      rw [e]
      split <;> grind
  · intro x
    constructor
    · intro inside j
      obtain ⟨i,rfl⟩ := sur j
      have g := inside i
      rw [e] at g
      split at g <;> grind
    · intro hx i
      have g := hx (σ i)
      rw [e]
      split <;> grind

end Chair.Spatial
