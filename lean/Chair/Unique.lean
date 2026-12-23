import Chair.Pivot

/-!
# No repeated answers in the shell search

The search fixes its pivot before branching. Distinct branches choose
different owners of that same cell, and all later choices are disjoint
from the owner. Thus a permutation can never identify two branches.
The argument is independent of the matching rule and the fuel bound.
-/

namespace Chair.Census
open Chair.Dissection Chair.Rotations

/-- With a duplicate-free candidate pool, each permutation class of
solutions appears at most once in the actual optimized search. -/
theorem search_unique (fuel : Nat) (rule : Pose → Pose → Bool)
    (need : List Vec) {pool : List Pose} (hd : pool.Nodup) :
    (search fuel rule need pool).Pairwise (fun ps qs => ¬ ps.Perm qs) := by
  induction fuel generalizing need pool with
  | zero =>
    rw [search]
    split <;> simp
  | succ fuel ih =>
    rw [search]
    cases he : pivot need pool with
    | none => simp
    | some x =>
      simp only
      apply List.pairwise_flatMap.mpr
      constructor
      · intro p _
        apply List.pairwise_map.mpr
        have hsub : (allowed rule pool p).Nodup := List.Pairwise.filter _ hd
        exact (ih (remaining need p) hsub).imp (fun h e => h e.cons_inv)
      · apply (List.Pairwise.filter _ hd).imp_of_mem
        intro p q hp hq hpq a ha b hb e
        obtain ⟨ps, hps, rfl⟩ := List.mem_map.mp ha
        obtain ⟨qs, _, rfl⟩ := List.mem_map.mp hb
        have hmem := e.mem_iff.mpr (List.mem_cons_self (a := q) (l := qs))
        rcases List.mem_cons.mp hmem with heq | htail
        · exact hpq heq.symm
        · have ho := (List.mem_filter.mp ((search_sound hps).available q htail)).2
          exact (compatible_iff.mp ho).2.2 x
            (List.contains_iff_mem.mp (List.mem_filter.mp hp).2)
            (List.contains_iff_mem.mp (List.mem_filter.mp hq).2)

/-- The number of answer positions representing a specified collection
of poses is exactly one if and only if it is an exact cover. -/
theorem search_exactly_once {fuel : Nat} {rule : Pose → Pose → Bool}
    {need : List Vec} {pool ps : List Pose} (hd : pool.Nodup) (hf : need.length ≤ fuel) :
    Covers.Cover cells (fun p q => rule p q = true) need pool ps ↔
      ((search fuel rule need pool).filter (fun qs => decide (ps.Perm qs))).length = 1 := by
  let answers := search fuel rule need pool
  let keep := fun qs => decide (ps.Perm qs)
  have hm : ∀ qs, qs ∈ answers.filter keep ↔ qs ∈ answers ∧ ps.Perm qs := by
    intro qs
    simp [keep]
  have hp : (answers.filter keep).Pairwise (fun _ _ => False) := by
    apply ((search_unique fuel rule need hd).filter keep).imp_of_mem
    intro a b ha hb hn
    exact hn (((hm a).mp ha).2.symm.trans ((hm b).mp hb).2)
  rw [search_spec hf]
  change (∃ qs ∈ answers, ps.Perm qs) ↔ (answers.filter keep).length = 1
  simp only [← hm, ← List.length_pos_iff_exists_mem]
  generalize answers.filter keep = xs at hp ⊢
  match xs with
  | [] => simp
  | [_] => simp
  | a :: b :: bs => exact False.elim ((List.pairwise_cons.mp hp).1 b (by simp))

private theorem shifts_nodup : shifts.Nodup := by decide +kernel

private theorem frame_nodup (h : Vec) : (placements [h]).Nodup := by
  simp only [placements, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  apply List.pairwise_flatMap.mpr
  constructor
  · intro x _
    apply List.pairwise_flatMap.mpr
    constructor
    · intro y _
      apply List.pairwise_map.mpr
      exact shifts_nodup.imp (fun hn e => hn (congrArg (fun p : Pose => p.d.z) e))
    · apply shifts_nodup.imp
      intro y y' hn p hp q hq e
      obtain ⟨z, _, rfl⟩ := List.mem_map.mp hp
      obtain ⟨z', _, rfl⟩ := List.mem_map.mp hq
      exact hn (congrArg (fun r : Pose => r.d.y) e)
  · apply shifts_nodup.imp
    intro x x' hn p hp q hq e
    obtain ⟨y, _, hp'⟩ := List.mem_flatMap.mp hp
    obtain ⟨y', _, hq'⟩ := List.mem_flatMap.mp hq
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp hp'
    obtain ⟨z', _, rfl⟩ := List.mem_map.mp hq'
    exact hn (congrArg (fun r : Pose => r.d.x) e)

private theorem frame_fixed {h : Vec} {p : Pose} (hp : p ∈ touchingFor h) : p.h = h := by
  have hm := (List.mem_filter.mp hp).1
  simp only [placements, List.flatMap_cons, List.flatMap_nil, List.append_nil,
             List.mem_flatMap, List.mem_map] at hm
  obtain ⟨_, _, _, _, _, _, rfl⟩ := hm
  rfl

private theorem pool_nodup {fs : List Vec} (hd : fs.Nodup) (keep : Pose → Bool) :
    (fs.flatMap fun h => (touchingFor h).filter keep).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro h _
    exact List.Pairwise.filter _ (List.Pairwise.filter _ (frame_nodup h))
  · apply hd.imp
    intro h h' hn p hp q hq e
    subst q
    exact hn ((frame_fixed (List.mem_filter.mp hp).1).symm.trans
      (frame_fixed (List.mem_filter.mp hq).1))

theorem fullPool_nodup : fullPool.Nodup :=
  pool_nodup (fs := allFrames) (by decide +kernel) (fullBetween Contacts.root)

theorem binaryPool_nodup : binaryPool.Nodup :=
  pool_nodup (fs := rotations) (by decide +kernel) (binaryBetween Contacts.root)

/-- No two answer positions in the full-rule census can encode the same
collection of poses, regardless of order. -/
theorem fullShells_unique :
    fullShells.Pairwise (fun ps qs => ¬ ps.Perm qs) :=
  search_unique ring.length fullBetween ring fullPool_nodup

/-- The binary census also counts each collection of poses at most once. -/
theorem binaryShells_unique :
    binaryShells.Pairwise (fun ps qs => ¬ ps.Perm qs) :=
  search_unique ring.length binaryBetween ring binaryPool_nodup

end Chair.Census
