import Chair.GridPoints
import Chair.CellSpace
import Chair.Signed

/-!
# A spatial chair and its registered representatives

A pose in space uses a single orthonormal coordinate system centered
at the center of the bounding box. The seven cubes are obtained by
choosing either the negative or positive unit interval on each axis.
The missing corner is the all-positive one.
-/

namespace Chair.Spatial
open Lean.Grind Std Chair.Orthant
universe u
variable {R : Type u} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

open Chair.Census Chair.Dissection Chair.Panels

def part (a : Cube R) (v : Vec) : Cube R :=
  { a with p := fun i => a.p i + (if component v i = -1 then 1 else 0) }

def Parts (H : Cube R → Prop) (c : Cube R) : Prop :=
  ∃ a, H a ∧ ∃ v ∈ V, part a v = c

def Separated (H : Cube R → Prop) : Prop :=
  ∀ a, H a → ∀ b, H b → ∀ v ∈ V, ∀ w ∈ V, ∀ x,
    (part a v).inside x → (part b w).inside x → a = b ∧ v = w

def RepresentsPose (a : Cube R) (p : Pose) : Prop :=
  p.h ∈ allFrames ∧ ∀ v ∈ V, AtCell (part a v) (lower R (cell p v))

def Registered (H : Cube R → Prop) (p : Pose) : Prop :=
  ∃ a, H a ∧ ∃ r, RepresentsPose a r ∧ properPose r = p

def Embedded (T : Cube R → Prop) (P : Pose → Prop) : Prop :=
  ∀ x, Site x → (Occupied P x ↔ HasCell T (lower R x))

end Chair.Spatial
