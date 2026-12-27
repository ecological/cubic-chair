import Chair.SpaceDefs

/-!
# Choosing the incident corner of a unit cell (§16)

The three reflection flags choose which end of each coordinate
interval is the origin of the local chart. Translating and reflecting
the coordinates preserves unit cubes and both membership tests.
-/

namespace Chair.Spatial
open Lean.Grind Std Chair.Orthant

universe u
variable {R : Type u} [Field R]

def chart (l : Ray R) (f : Fin 3 → Bool) (x : Ray R) : Ray R :=
  fun i => if f i then l i + 1 - x i else l i + x i

private def reflect (f : Fin 3 → Bool) (a : Ray R) : Ray R :=
  fun i => if f i then -(a i) else a i

private theorem reflect_mul (f : Fin 3 → Bool) (a b : Ray R) (j : Fin 3) :
    reflect f a j * reflect f b j = a j * b j := by
  unfold reflect
  split <;> grind

def pull (l : Ray R) (f : Fin 3 → Bool) (c : Cube R) : Cube R where
  p := c.coord (chart l f origin)
  A := fun i => reflect f (c.A i)
  orth := by
    intro i j
    have e := c.orth i j
    simp only [dot,reflect_mul] at ⊢
    exact e

theorem chart_onto (l : Ray R) (f : Fin 3 → Bool) (y : Ray R) :
    ∃ x, chart l f x = y := by
  refine ⟨fun i => if f i then l i + 1 - y i else y i - l i,?_⟩
  funext i
  unfold chart
  split <;> grind

private theorem chart_term (l : Ray R) (f : Fin 3 → Bool) (a x : Ray R) (j : Fin 3) :
    a j * chart l f origin j + reflect f a j * x j = a j * chart l f x j := by
  unfold chart reflect origin
  split <;> grind

theorem pull_coord (l : Ray R) (f : Fin 3 → Bool) (c : Cube R) (x : Ray R) :
    (pull l f c).coord x = c.coord (chart l f x) := by
  funext i
  simp only [Cube.coord,pull,dot]
  rw [← chart_term l f _ x 0, ← chart_term l f _ x 1, ← chart_term l f _ x 2]
  grind

theorem pull_contains [LE R] (l : Ray R) (f : Fin 3 → Bool) (c : Cube R) (x : Ray R) :
    (pull l f c).contains x ↔ c.contains (chart l f x) := by
  unfold Cube.contains
  rw [pull_coord]

theorem pull_inside [LT R] (l : Ray R) (f : Fin 3 → Bool) (c : Cube R) (x : Ray R) :
    (pull l f c).inside x ↔ c.inside (chart l f x) := by
  unfold Cube.inside
  rw [pull_coord]

end Chair.Spatial
