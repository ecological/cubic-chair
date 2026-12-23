import Std

/-!
# A finite reduction for the 56-cube polycube of Section 14

`ball_reduction` checks 55 elementary deletions from the exact list specified by the
paper. Each deletion replaces a small rectangular box by the same box with one
corner cube removed. Other cubes only meet that corner cube on the faces along
which it is attached. The last remaining cube has lower corner (3, 1, 2).

The geometric interpretation remains to be proved. Orient the attached faces
as the first k negative faces of [0,1]³. The box is B = [-1,1]ᵏ × [0,1]^(3-k).
The union B' of the remaining closed cubes in this box consists of points in B
with at least one of the first k coordinates ≤ 0. It is a union of k boxes sharing
an interior point. Rescaling rays about this point should give a homeomorphism B → B'
fixing the intersection of the boundary of B with B'. The contact condition
allows this map to be joined to the identity on the other cubes. A proof of
this lemma and the homeomorphism from a cube to a closed ball would complete
this route to the topology assertion of Theorem B.
-/

namespace Chair.BallSteps

/-- Lower corners of unit cubes. We also use these triples as integer vectors. -/
structure Cell where
  x : Int
  y : Int
  z : Int
  deriving DecidableEq, Repr

/-- The 4 × 4 × 4 box minus its upper 2 × 2 × 2 corner. -/
def base : List Cell :=
  let coords : List Int := [0, 1, 2, 3]
  coords.flatMap fun x => coords.flatMap fun y => coords.flatMap fun z =>
    if min x (min y z) < 2 then [⟨x, y, z⟩] else []

def removed : List Cell :=
  [⟨0, 1, 0⟩, ⟨0, 3, 1⟩, ⟨0, 3, 2⟩, ⟨1, 0, 3⟩,
   ⟨2, 0, 3⟩, ⟨3, 1, 0⟩, ⟨3, 2, 0⟩, ⟨3, 2, 1⟩]

def added : List Cell :=
  [⟨-1, 2, 3⟩, ⟨0, 1, 4⟩, ⟨1, 0, -1⟩, ⟨1, 4, 0⟩,
   ⟨2, 3, -1⟩, ⟨2, 3, 2⟩, ⟨3, -1, 2⟩, ⟨4, 0, 1⟩]

/-- The exact solid P in Section 14. -/
def paper : List Cell := base.filter (fun c => c ∉ removed) ++ added

private def choices (i : Int) : List Int := if i = 0 then [0] else [0, i]

/-- The box consists of every subset sum of the chosen axial steps, based at a. -/
def box (a d : Cell) : List Cell :=
  (choices d.x).flatMap fun i => (choices d.y).flatMap fun j =>
    (choices d.z).map fun k => ⟨a.x + i, a.y + j, a.z + k⟩

/-- A contact of closed cubes, allowing a single point or an edge. -/
def Touch (a b : Cell) : Prop :=
  -1 ≤ b.x - a.x ∧ b.x - a.x ≤ 1 ∧
  -1 ≤ b.y - a.y ∧ b.y - a.y ≤ 1 ∧
  -1 ≤ b.z - a.z ∧ b.z - a.z ≤ 1

/-- The contact lies on a face directed toward one of the selected neighbors. -/
def OnFace (a d b : Cell) : Prop :=
  (d.x ≠ 0 ∧ b.x - a.x = d.x) ∨
  (d.y ≠ 0 ∧ b.y - a.y = d.y) ∨
  (d.z ≠ 0 ∧ b.z - a.z = d.z)

/-- Each nonzero component of d selects one face neighbor of a.
At least one neighbor is selected, with at most one per axis. All cubes of
the box are present, including diagonal neighbors. Every touching cube
meets a only along selected faces. -/
def CanDelete (a d : Cell) (rest : List Cell) : Prop :=
  d ≠ ⟨0, 0, 0⟩ ∧
  -1 ≤ d.x ∧ d.x ≤ 1 ∧ -1 ≤ d.y ∧ d.y ≤ 1 ∧ -1 ≤ d.z ∧ d.z ≤ 1 ∧
  a ∉ rest ∧
  (∀ b ∈ box a d, b ∈ a :: rest) ∧
  (∀ b ∈ rest, Touch a b → OnFace a d b)

instance (a d : Cell) (rest : List Cell) : Decidable (CanDelete a d rest) := by
  unfold CanDelete Touch OnFace
  infer_instance

/-- A successful reduction of exactly n deletions to the specified singleton.
The permutation at each step permits any ordering of the current cubes. -/
inductive Reduces (last : Cell) : Nat → List Cell → Prop where
  | done : Reduces last 0 [last]
  | step {n : Nat} {cubes rest : List Cell} {a d : Cell}
      (split : cubes.Perm (a :: rest)) (safe : CanDelete a d rest)
      (next : Reduces last n rest) : Reduces last (n + 1) cubes

private def order (steps : List (Cell × Cell)) (last : Cell) :=
  steps.map Prod.fst ++ [last]

private def check (last : Cell) : List (Cell × Cell) → Bool
  | [] => true
  | (a, d) :: tail =>
      decide (CanDelete a d (order tail last)) && check last tail

private theorem check_sound {last : Cell} {steps : List (Cell × Cell)}
    {cubes : List Cell} (p : cubes.Perm (order steps last))
    (ok : check last steps = true) : Reduces last steps.length cubes := by
  induction steps generalizing cubes with
  | nil =>
    have eq : cubes = [last] := List.perm_singleton.mp p
    subst cubes
    exact .done
  | cons head tail ih =>
    obtain ⟨a, d⟩ := head
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at ok
    exact .step p ok.1 (ih (List.Perm.refl _) ok.2)

/-- Entries pair the removed cube with the directions of its attached faces. -/
def certificate : List (Cell × Cell) :=
  [(⟨-1, 2, 3⟩, ⟨1, 0, 0⟩),
   (⟨0, 1, 4⟩, ⟨0, 0, -1⟩),
   (⟨1, 0, -1⟩, ⟨0, 0, 1⟩),
   (⟨1, 4, 0⟩, ⟨0, -1, 0⟩),
   (⟨2, 3, -1⟩, ⟨0, 0, 1⟩),
   (⟨3, -1, 2⟩, ⟨0, 1, 0⟩),
   (⟨4, 0, 1⟩, ⟨-1, 0, 0⟩),
   (⟨0, 0, 0⟩, ⟨1, 0, 1⟩),
   (⟨0, 0, 3⟩, ⟨0, 1, -1⟩),
   (⟨0, 3, 0⟩, ⟨1, -1, 0⟩),
   (⟨0, 2, 0⟩, ⟨1, 0, 1⟩),
   (⟨0, 3, 3⟩, ⟨1, -1, 0⟩),
   (⟨1, 3, 3⟩, ⟨0, -1, -1⟩),
   (⟨2, 3, 2⟩, ⟨-1, 0, -1⟩),
   (⟨1, 3, 2⟩, ⟨0, -1, -1⟩),
   (⟨3, 0, 0⟩, ⟨-1, 0, 1⟩),
   (⟨3, 0, 3⟩, ⟨0, 1, -1⟩),
   (⟨3, 1, 3⟩, ⟨-1, 0, -1⟩),
   (⟨2, 1, 3⟩, ⟨-1, 0, -1⟩),
   (⟨3, 3, 0⟩, ⟨-1, 0, 1⟩),
   (⟨3, 3, 1⟩, ⟨-1, 0, 0⟩),
   (⟨0, 0, 1⟩, ⟨1, 1, 1⟩),
   (⟨0, 0, 2⟩, ⟨1, 1, 0⟩),
   (⟨0, 1, 1⟩, ⟨1, 1, 1⟩),
   (⟨0, 2, 1⟩, ⟨1, 0, 1⟩),
   (⟨0, 1, 2⟩, ⟨1, 1, 1⟩),
   (⟨0, 1, 3⟩, ⟨1, 1, 0⟩),
   (⟨0, 2, 2⟩, ⟨1, 0, 1⟩),
   (⟨0, 2, 3⟩, ⟨1, 0, 0⟩),
   (⟨1, 1, 3⟩, ⟨0, 1, -1⟩),
   (⟨1, 2, 3⟩, ⟨0, 0, -1⟩),
   (⟨1, 2, 2⟩, ⟨0, -1, -1⟩),
   (⟨1, 0, 0⟩, ⟨1, 1, 1⟩),
   (⟨2, 0, 0⟩, ⟨0, 1, 1⟩),
   (⟨1, 0, 1⟩, ⟨1, 1, 1⟩),
   (⟨1, 0, 2⟩, ⟨1, 1, 0⟩),
   (⟨1, 1, 2⟩, ⟨1, 0, -1⟩),
   (⟨1, 1, 0⟩, ⟨1, 1, 1⟩),
   (⟨1, 1, 1⟩, ⟨1, 1, 0⟩),
   (⟨2, 1, 0⟩, ⟨0, 1, 1⟩),
   (⟨1, 2, 0⟩, ⟨1, 1, 1⟩),
   (⟨1, 2, 1⟩, ⟨1, 1, 0⟩),
   (⟨1, 3, 0⟩, ⟨1, 0, 1⟩),
   (⟨1, 3, 1⟩, ⟨1, 0, 0⟩),
   (⟨2, 2, 0⟩, ⟨0, 1, 1⟩),
   (⟨2, 3, 0⟩, ⟨0, 0, 1⟩),
   (⟨2, 3, 1⟩, ⟨0, -1, 0⟩),
   (⟨2, 2, 1⟩, ⟨0, -1, 0⟩),
   (⟨2, 0, 1⟩, ⟨1, 1, 1⟩),
   (⟨2, 0, 2⟩, ⟨1, 1, 0⟩),
   (⟨2, 1, 1⟩, ⟨1, 0, 1⟩),
   (⟨2, 1, 2⟩, ⟨1, 0, 0⟩),
   (⟨3, 0, 1⟩, ⟨0, 1, 1⟩),
   (⟨3, 0, 2⟩, ⟨0, 1, 0⟩),
   (⟨3, 1, 1⟩, ⟨0, 0, 1⟩)]

def lastCube : Cell := ⟨3, 1, 2⟩

set_option maxHeartbeats 4000000 in
theorem ball_reduction :
    paper.length = 56 ∧ paper.Nodup ∧ Reduces lastCube 55 paper := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  exact check_sound (steps := certificate) (by decide +kernel) (by decide +kernel)

end Chair.BallSteps
