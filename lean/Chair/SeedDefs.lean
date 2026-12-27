import Chair.ParentGrid

/-! # The seed and inflation of §6 -/

namespace Chair.Census
open Chair.Dissection Chair.Panels Chair.Contacts Chair.Rotations

def adjacent (p q : Pose) : Bool :=
  (cells p).any fun x => normals.any fun n => (cells q).contains (add x (twice n))

def relative (p q : Pose) := composePose (inversePose p) q

def inflate (p k : Pose) := composePose (expand zero p) k

def seedPose (d : Vec) : Pose :=
  let r : Vec := ⟨d.x,2*d.y,3*d.z⟩
  ⟨if determinant r = 1 then r else act r J, d⟩

def seed : List Pose := corners.map seedPose

def level : Nat → List Pose
  | 0 => seed
  | j + 1 => (level j).flatMap fun p => K.map (inflate p)

def limitTiling (p : Pose) : Prop := ∃ j, p ∈ level j

end Chair.Census
