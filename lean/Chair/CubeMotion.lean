import Chair.SpaceDefs
import Chair.OrderField

/-!
# Coordinates and displacement in a unit cube

A displacement in the row directions changes local coordinates by
the prescribed amounts.
-/

namespace Chair.Spatial
open Lean.Grind Std Chair.Orthant
universe u
variable {R : Type u} [Field R]

def move (x d : Ray R) (t : R) : Ray R := fun j => x j + d j * t

def Cube.expand (c : Cube R) (w : Ray R) : Ray R :=
  fun j => c.A 0 j * w 0 + c.A 1 j * w 1 + c.A 2 j * w 2

theorem dot_move (a x d : Ray R) (t : R) :
    dot a (move x d t) = dot a x + dot a d * t := by
  simp only [dot,move]
  grind

theorem dot_expand (c : Cube R) (w : Ray R) (i : Fin 3) :
    dot (c.A i) (c.expand w) = w i := by
  have e : dot (c.A i) (c.expand w) = dot (c.A i) (c.A 0) * w 0 +
      dot (c.A i) (c.A 1) * w 1 + dot (c.A i) (c.A 2) * w 2 := by
    simp only [dot,Cube.expand]
    grind
  rw [e,c.orth,c.orth,c.orth]
  rcases (show ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 by decide) i with rfl|rfl|rfl <;>
    simp [Semiring.zero_mul,Semiring.one_mul,Semiring.add_zero,show ∀ t : R, 0 + t = t by intros; grind]

theorem coord_move (c : Cube R) (x d : Ray R) (t : R) (i : Fin 3) :
    c.coord (move x d t) i = c.coord x i + dot (c.A i) d * t := by
  simp only [Cube.coord,dot_move,Semiring.add_assoc]

theorem coord_origin (c : Cube R) (i : Fin 3) : c.coord origin i = c.p i := by
  simp [Cube.coord,dot,origin,Semiring.mul_zero,Semiring.add_zero]

end Chair.Spatial
