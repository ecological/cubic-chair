import Chair.GridPoints

/-! # Coordinates at a protected corner of a marked panel -/

namespace Chair.Spatial
open Lean.Grind Std Chair.Orthant
universe u
variable {R : Type u} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

open Chair.Dissection Chair.Census Chair.Panels Chair.Contacts Chair.Rotations

def down (k : Fin 3) (flip : Bool) : Vec :=
  if flip then axial k else sub zero (axial k)

/-- The cell x becomes the positive unit cube. d i is the direction
in the original grid which becomes the negative i direction. -/
def PanelAxes (s : Cube R) (x : Vec) (d : Fin 3 → Vec) : Prop :=
  ∃ σ : Fin 3 → Fin 3, Function.Injective σ ∧ Function.Surjective σ ∧
    ∃ f : Fin 3 → Bool, (∀ i, d i = down (σ i) (f i)) ∧ ∀ y i,
      s.coord y i = if f i then lower R x (σ i) + 1 - y (σ i)
        else y (σ i) - lower R x (σ i)

end Chair.Spatial
