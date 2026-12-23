import Chair.Contacts
import Chair.BallSteps

/-!
# The eight marked transfers of §14

Convert the signed tangent vectors in the table into actual lower corners.
This checks the physical edits of P against the binary panels and the full
table. The calculation is local to one copy.
-/

namespace Chair.Transfers
open Chair.Dissection Chair.Panels Chair.Contacts

def moved (fromInside : Bool) : List Vec :=
  (panels.zipIdx 1).filterMap fun ((v,n),i) =>
    if marked i then
      let m := add (twice ones) (add v n)
      let step := add (beta i) n
      some (if fromInside then sub (twice m) step else add (twice m) step)
    else none

def center (c : Chair.BallSteps.Cell) : Vec :=
  add (twice ⟨c.x,c.y,c.z⟩) ones

theorem transfers :
    (moved true).Perm (Chair.BallSteps.removed.map center) ∧
    (moved false).Perm (Chair.BallSteps.added.map center) := by
  decide +kernel

end Chair.Transfers
