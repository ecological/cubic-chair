import Chair.GroupGeometry

/-! # Locations in a parent tiling, with common origin a -/

namespace Chair.Census
open Chair.Dissection Chair.Rotations

/-- A parent in the rescaled grid corresponds to a core in the child grid. -/
def expand (a : Vec) (p : Pose) : Pose := ⟨p.h, add a (twice p.d)⟩

def Parent (T : Pose → Prop) (a : Vec) (p : Pose) : Prop := GroupAt T (expand a p)

end Chair.Census
