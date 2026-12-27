import Chair.GapPass
import Chair.Witness

/-!
# Exact triple counts for the registration test (§17)

Passes one and two already prove the forced occupancies. To check the
reported numbers of *surviving* triples too, exhibit six compatible
partial covers. Such witnesses make no assertion of global extendability.
-/

namespace Chair.Census
open Chair.Dissection Chair.Panels

/-- Count each line direction once. A triple meeting V or D is skipped. -/
def gapTests (D : List Vec) : List (List Vec) :=
  ring.flatMap fun x =>
    ([⟨-1,0,0⟩,⟨0,-1,0⟩,⟨0,0,-1⟩] : List Vec).filterMap fun n =>
      let H := triple x n
      if (V ++ D).any fun y => H.contains y then none else some H

open Classical in
noncomputable def gapSurvivors (D : List Vec) : List (List Vec) :=
  (gapTests D).filter fun H => decide (¬ Impossible D H)

def gapCenters (tests : List (List Vec)) := (tests.filterMap List.head?).eraseDups

private def accepts (D H : List Vec) (s : List Pose) : Bool :=
  (D.all fun x => s.any fun p => (cells p).contains x) &&
    s.all fun p => binaryCandidate p &&
      (s.all fun q => p == q || binaryPair p q) &&
      ((V ++ D).all fun y => !H.contains (cell p y))

private theorem possible {D H : List Vec} {s : List Pose}
    (hc : accepts D H s = true) : ¬ Impossible D H := by
  simp only [accepts, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem, Bool.not_eq_true'] at hc
  intro hi
  refine hi (fun p => p ∈ s) hc.1 (fun p hp => binaryCandidate_sound (hc.2 p hp).1.1)
    (fun p hp q hq hne => binaryPair_sound (((hc.2 p hp).1.2 q hq).resolve_left hne)) ?_
  intro p hp y hy h
  exact Bool.noConfusion (((hc.2 p hp).2 y hy).symm.trans (List.contains_iff_mem.mpr h))

set_option Elab.async false
set_option maxHeartbeats 60000000
set_option maxRecDepth 60000

private theorem examples_ok : ∀ z ∈ gapExamples, accepts initial z.1 z.2 = true := by
  decide +kernel

private theorem tests_one :
    gapTests initial = (gapExamples.map Prod.fst) ++ blocked_one := by
  decide +kernel

private theorem tests_two : gapTests middle = blocked_two := by
  decide +kernel

theorem surviving_one : gapSurvivors initial = gapExamples.map Prod.fst := by
  classical
  unfold gapSurvivors
  rw [tests_one,List.filter_append]
  have ok : ∀ H ∈ gapExamples.map Prod.fst, ¬ Impossible initial H := by
    intro H hH
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hH
    exact possible (examples_ok z hz)
  have reject : (blocked_one.filter fun H => decide (¬ Impossible initial H)) = [] :=
    List.filter_eq_nil_iff.mpr (fun x hx e => of_decide_eq_true e (blocked_one_sound _ hx))
  rw [List.filter_eq_self.mpr (fun x hx => decide_eq_true (ok x hx)),reject,List.append_nil]

theorem surviving_two : gapSurvivors middle = [] := by
  classical
  unfold gapSurvivors
  rw [tests_two]
  exact List.filter_eq_nil_iff.mpr (fun x hx e => of_decide_eq_true e (blocked_two_sound _ hx))

/-- The paper's complete table, including the actual surviving triples,
their distinct middle cells, and the remaining guaranteed lists. -/
theorem gap_counts :
    initial.length = 8 ∧ (gapTests initial).length = 14 ∧
    (gapSurvivors initial).length = 6 ∧ (gapCenters (gapSurvivors initial)).length = 4 ∧
    (ring.filter fun x => !(gapCenters (gapSurvivors initial)).contains x) = middle ∧
    middle.length = 18 ∧ (gapTests middle).length = 4 ∧
    (gapSurvivors middle).length = 0 ∧ (gapCenters (gapSurvivors middle)).length = 0 ∧
    (ring.filter fun x => !(gapCenters (gapSurvivors middle)).contains x) = ring ∧
    ring.length = 22 := by
  rw [surviving_one,surviving_two]
  decide +kernel

end Chair.Census
