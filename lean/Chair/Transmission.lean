import Chair.Panels

/-!
# Transmission of binary marks (§5)

For every panel check that its four subsquares are present exactly once in
the list of child panels with outward orientation, and that they carry the
correct number of marks. This is the finite part of reading the parent
color from a face. Grouping of a general tiling is a separate obligation.
-/

namespace Chair.Transmission
open Chair.Dissection Chair.Panels

/-- Subtract n from the four sign triples on the n side of the cube. -/
def tangents (n : Vec) : List Vec :=
  (corners.filter fun c => c.x*n.x + c.y*n.y + c.z*n.z == 1).map fun c => sub c n

def squares (v n : Vec) : List Vec :=
  (tangents n).map fun t => add (twice (add v n)) t

def onPanel (v n : Vec) : List Face :=
  (K.flatMap place).filter fun f => f.normal == n && (squares v n).contains f.center

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem transmission : ∀ e ∈ panels.zipIdx 1,
    let v := e.1.1
    let n := e.1.2
    let fs := onPanel v n
    (squares v n).length = 4 ∧ (squares v n).Nodup ∧
    (fs.map Face.center).Perm (squares v n) ∧
    (fs.filter fun f => marked f.num).length = (if marked e.2 then 2 else 1) := by
  decide +kernel

/-- The outside ring and the two-color rule's initial guaranteed cells. -/
def ring (cut : Nat → Bool) : List Vec :=
  ((panels.zipIdx 1).filterMap fun ((v,n),i) =>
    if cut i then some (add v (twice n)) else none).eraseDups

theorem ring_sizes : (ring marked).length = 8 ∧ (ring fun _ => true).length = 22 := by
  decide +kernel

end Chair.Transmission
