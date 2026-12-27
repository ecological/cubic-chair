import Chair.Branch

/-!
# Splitting a large branching certificate

Kernel reduction of the whole tree can require substantial memory.
The splitting lemma lets us check smaller closed subtrees separately.
It also checks that every required child appears in the correct position.
-/

namespace Chair.Census
open Chair.Dissection

/-- Pointwise checks, with a separate proof for each child. -/
def childChecks (ownersFor : Vec → List Pose) (reject : List Pose → Pose → Nat → Bool)
    (fuel : Nat) (path : List Pose) : List Pose → List Tree → Prop
  | [], [] => True
  | p :: ps, t :: ts =>
    branchCheck ownersFor reject fuel (p :: path) t = true ∧
      childChecks ownersFor reject fuel path ps ts
  | _, _ => False

variable {ownersFor : Vec → List Pose} {reject : List Pose → Pose → Nat → Bool}
    {fuel : Nat} {path ps : List Pose} {kids : List Tree}

private theorem childChecks_spec (hc : childChecks ownersFor reject fuel path ps kids) :
    ps.length = kids.length ∧
    (ps.zip kids).all (fun z => branchCheck ownersFor reject fuel (z.1 :: path) z.2) = true := by
  induction ps generalizing kids with
  | nil => cases kids <;> simp_all [childChecks]
  | cons p ps ih =>
    cases kids with
    | nil => simp [childChecks] at hc
    | cons t ts =>
      rw [childChecks] at hc
      obtain ⟨hlen, hcheck⟩ := ih hc.2
      simp [hlen, hc.1, hcheck]

theorem branchCheck_of_children {x : Vec} {h : Nat}
    (skip : (ring.contains x && !sharesCell path x &&
      checkSkips reject path (ownersFor x) h) = true)
    (chosen : branchOwners (ownersFor x) h = ps)
    (hc : childChecks ownersFor reject fuel path ps kids) :
    branchCheck ownersFor reject (fuel + 1) path (.branch x h kids) = true := by
  obtain ⟨hlen, hcheck⟩ := childChecks_spec hc
  simp only [branchCheck, chosen, skip, hcheck, hlen, beq_self_eq_true, Bool.true_and]

end Chair.Census
