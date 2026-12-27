import Chair.Pairing

/-!
# A periodic packing with every marked square paired

This example tests the role of the corner rule in §16. There are two
chairs per fundamental region of an index-18 translation lattice.
-/

namespace Chair.Census.Porous
open Chair.Dissection Chair.Panels Chair.Contacts Chair.Rotations

def anchor (v : Vec) : Prop :=
  (v.x - v.y) % 3 = 0 ∧ (v.x + v.y + v.z) % 6 = 0

instance (v : Vec) : Decidable (anchor v) := by
  unfold anchor
  exact inferInstance

def A : Pose := root
def B : Pose := ⟨⟨-2,-1,-3⟩,⟨0,0,2⟩⟩
def shift (v : Vec) (p : Pose) : Pose := ⟨p.h,add v p.d⟩
def tiles (p : Pose) : Prop := ∃ v, anchor v ∧ ∃ q ∈ [A,B], shift v q = p

end Chair.Census.Porous
