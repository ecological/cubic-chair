import Chair.Cone

/-!
# Coordinates for oriented unit cubes (§16)

In a chart with the prospective grid corner at zero, the three rows of
an orthonormal matrix give the cube's local coordinate functionals.
The offset records the local coordinates of the chart origin. It need
not lie in the cube.
-/

namespace Chair.Spatial
open Lean.Grind Std Chair.Orthant

universe u
variable {R : Type u} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

def Box (l h x : Ray R) : Prop := ∀ i, l i < x i ∧ x i < h i

def Closed (S : Ray R → Prop) : Prop :=
  ∀ x, ¬ S x → ∃ l h, Box l h x ∧ ∀ y, Box l h y → ¬ S y

def PositiveUnit (x : Ray R) : Prop := ∀ i, 0 < x i ∧ x i < 1

structure Cube (R : Type u) [Field R] where
  p : Ray R
  A : Fin 3 → Ray R
  orth : Orthonormal A

def Cube.coord (c : Cube R) (x : Ray R) (i : Fin 3) : R := c.p i + dot (c.A i) x

def Cube.contains (c : Cube R) (x : Ray R) : Prop :=
  ∀ i, 0 ≤ c.coord x i ∧ c.coord x i ≤ 1

def Cube.inside (c : Cube R) (x : Ray R) : Prop :=
  ∀ i, 0 < c.coord x i ∧ c.coord x i < 1

def Neighbor (j : Fin 3) (x : Ray R) : Prop :=
  -1 < x j ∧ x j < 0 ∧ ∀ i, i ≠ j → 0 < x i ∧ x i < 1

def origin : Ray R := fun _ => 0

end Chair.Spatial
