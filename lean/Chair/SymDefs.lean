import Chair.Signed
import Chair.Stabilizers

/-!
# Symmetries on the common cubic grid (§6)

A grid motion acts on a pose by left composition. For binary markings
the image has a unique proper representative. After erasure the image
is determined by the seven occupied cell centers up to reordering.
-/

namespace Chair.Census
open Chair.Dissection Chair.Panels Chair.Contacts Chair.Rotations

def MarkedSym (T : Pose → Prop) (g : Pose) : Prop :=
  g.h ∈ allFrames ∧ ∀ p, T p ↔ ∃ q, T q ∧ properPose (composePose g q) = p

def BareSym (T : Pose → Prop) (g : Pose) : Prop :=
  g.h ∈ allFrames ∧ ∀ xs : List Vec, (∃ p, T p ∧ (cells p).Perm xs) ↔
    (∃ q, T q ∧ (cells q).Perm (xs.map (cell g)))

end Chair.Census
