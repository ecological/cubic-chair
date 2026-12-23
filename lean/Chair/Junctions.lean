import Chair.Rotations
import Chair.Panels

/-!
# Outward junctions (Appendix A)

Construct the three proper choices per octant. For the twelve adjacent
octant pairs, test every digit pair against the binary face rule. The
finite enumeration concerns only outward junctions at a single vertex.
It does not force a junction from an exceptional contact in infinite space.
-/

namespace Chair.Junctions
open Chair.Dissection Chair.Rotations Chair.Panels

/-- Sorting by unsigned row triple, encoded as a three-digit number. -/
def rank (r : Vec) := r.x.natAbs*100 + r.y.natAbs*10 + r.z.natAbs

private def insertFrame (r : Vec) : List Vec → List Vec
  | [] => [r]
  | b::bs => if rank r ≤ rank b then r::b::bs else b :: insertFrame r bs

def choices (d : Vec) : List Pose :=
  (((rotations.filter fun r => act r ones == d).foldr insertFrame []).map fun r => ⟨r,d⟩)

def frames := corners.map choices

set_option maxHeartbeats 6000000 in
theorem three_each : frames.length = 8 ∧ ∀ os ∈ frames, os.length = 3 ∧ os.Nodup := by
  decide +kernel

def adjacent (a b : Vec) : Bool :=
  let d := sub a b
  d.x.natAbs + d.y.natAbs + d.z.natAbs == 2

def interfaces : List (Nat × Nat) :=
  corners.zipIdx.flatMap fun (a,i) =>
    corners.zipIdx.filterMap fun (b,j) =>
      if i < j && adjacent a b then some (i,j) else none

def allowed (a b : Pose) : Bool :=
  let es := across a b
  !es.isEmpty && es.all fun (i,j) => marked i == marked j

abbrev Constraint := Nat × Nat × List (Nat × Nat)
def constraint (ij : Nat × Nat) : Constraint :=
  let (i,j) := ij
  let xs := (frames[i]?.getD []).zipIdx
  let ys := (frames[j]?.getD []).zipIdx
  (i, j, xs.flatMap fun (a,u) =>
    ys.filterMap fun (b,v) => if allowed a b then some (u,v) else none)

def rules := interfaces.map constraint

def cached : List Constraint := [(0, 1, [(0, 1), (0, 2), (1, 0), (2, 1), (2, 2)]),
 (0, 2, [(0, 1), (1, 0), (1, 2), (2, 0), (2, 2)]),
 (0, 4, [(0, 0), (0, 1), (1, 0), (1, 1), (2, 2)]),
 (1, 3, [(0, 1), (0, 2), (1, 0), (2, 1), (2, 2)]),
 (1, 5, [(0, 0), (0, 1), (1, 0), (1, 1), (2, 2)]),
 (2, 3, [(0, 1), (1, 0), (1, 2), (2, 0), (2, 2)]),
 (2, 6, [(0, 0), (0, 1), (1, 0), (1, 1), (2, 2)]),
 (3, 7, [(0, 0), (0, 1), (1, 0), (1, 1), (2, 2)]),
 (4, 5, [(0, 1), (1, 0), (1, 2), (2, 0), (2, 2)]),
 (4, 6, [(0, 1), (0, 2), (1, 0), (2, 1), (2, 2)]),
 (5, 7, [(0, 1), (1, 0), (1, 2), (2, 0), (2, 2)]),
 (6, 7, [(0, 1), (0, 2), (1, 0), (2, 1), (2, 2)])]

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 40000 in
theorem rules_correct : rules = cached := by decide +kernel

def words : Nat → List (List Nat)
  | 0 => [[]]
  | n+1 => [0,1,2].flatMap fun i => (words n).map (i :: ·)

def legal (cs : List Constraint) (word : List Nat) : Bool :=
  cs.all fun (i,j,ps) => ps.contains (word[i]?.getD 3, word[j]?.getD 3)

def nine : List (List Nat) := [
  [0,1,1,0,0,1,1,0], [0,1,1,0,1,0,0,1], [0,2,1,2,1,2,0,2],
  [1,0,0,1,0,1,1,0], [1,0,0,1,1,0,0,1], [1,0,2,2,0,1,2,2],
  [2,1,2,0,2,0,2,1], [2,2,0,1,2,2,1,0], [2,2,2,2,2,2,2,2]]

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 40000 in
theorem outward_words : (words 8).length = 6561 ∧ (words 8).filter (legal rules) = nine := by
  rw [rules_correct]
  decide +kernel

end Chair.Junctions
