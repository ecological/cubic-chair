import Chair.SpaceDefs

/-! # Cells and cube families in one spatial coordinate chart -/

namespace Chair.Spatial
open Lean.Grind Std Chair.Orthant
universe u
variable {R : Type u} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

/-- The closed cube and the open cube coincide with the cell at l.
There is no requirement on the ordering or signs of the three axes. -/
def AtCell (c : Cube R) (l : Ray R) : Prop :=
  (∀ x, c.contains x ↔ ∀ i, l i ≤ x i ∧ x i ≤ l i + 1) ∧
  (∀ x, c.inside x ↔ ∀ i, l i < x i ∧ x i < l i + 1)

def DisjointCubes (T : Cube R → Prop) : Prop :=
  ∀ c, T c → ∀ d, T d → c ≠ d → ∀ x, c.inside x → ¬ d.inside x

def CoversSpace (T : Cube R → Prop) : Prop :=
  ∀ x, ∃ c, T c ∧ c.contains x

def HasCell (T : Cube R → Prop) (l : Ray R) : Prop :=
  ∃ c, T c ∧ AtCell c l

end Chair.Spatial
