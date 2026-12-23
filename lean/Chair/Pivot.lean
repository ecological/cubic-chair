import Chair.CensusCore

/-!
# Correctness of the pivot search for shells

The executable census chooses a cell by comparing numbers of owners.
Correctness only requires that the pivot is among the uncovered cells.
The proof moves that cell to the front, applies the exact-cover branch
lemma, and restores the order of the residual problem. Thus a zero-owner
cell, ties between cells, and empty residual rings all work uniformly.

The results refer to the specified finite pools. They do not identify
those pools with all geometric neighbors or count the complete shells.
-/

namespace Chair.Census
open Chair.Dissection

variable {rule : Pose → Pose → Bool} {need : List Vec} {pool ps : List Pose}
  {x : Vec} {fuel : Nat}

private theorem fold_mem (f : Vec → Vec → Vec)
    (hf : ∀ a b, f a b = a ∨ f a b = b) (a : Vec) (l : List Vec) :
    l.foldl f a ∈ a :: l := by
  induction l generalizing a with
  | nil => simp
  | cons b rest ih =>
    rw [List.foldl_cons]
    rcases List.mem_cons.mp (ih (f a b)) with he | hm
    · rw [he]
      rcases hf a b with h | h <;> simp [h]
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)

/-- The optimizing fold can only select one of the uncovered cells. -/
theorem pivot_mem (hx : pivot need pool = some x) : x ∈ need := by
  cases need with
  | nil => simp [pivot] at hx
  | cons a l =>
    let choose := fun b c => if owners (a :: l) pool c < owners (a :: l) pool b then c else b
    change some (l.foldl choose a) = some x at hx
    rw [← Option.some.inj hx]
    apply fold_mem
    intro b c
    unfold choose
    split <;> simp

theorem pivot_none_iff : pivot need pool = none ↔ need = [] := by
  cases need <;> simp [pivot]

/-- Expose the actual branches, including the filtered tail pool. -/
theorem mem_search_pivot (hx : pivot need pool = some x) :
    ps ∈ search (fuel+1) rule need pool ↔
      ∃ p, (p ∈ pool ∧ x ∈ cells p) ∧
        ∃ qs ∈ search fuel rule (remaining need p) (allowed rule pool p), p :: qs = ps := by
  rw [search, hx]
  simp only [List.mem_flatMap, List.mem_filter, List.contains_iff_mem, List.mem_map]

theorem compatible_iff {p q : Pose} :
    compatible rule p q = true ↔
      Covers.compatible cells (fun u v => rule u v = true) p q := by
  simp only [compatible, disjoint, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
    Bool.eq_false_iff, ne_eq, List.contains_iff_mem, Covers.compatible]
  exact ⟨fun ⟨⟨hd, h⟩, h'⟩ => ⟨h, h', hd⟩, fun ⟨h, h', hd⟩ => ⟨⟨hd, h⟩, h'⟩⟩

private theorem allowed_eq (rule : Pose → Pose → Bool) (pool : List Pose) (p : Pose) :
    allowed rule pool p = Covers.allowed cells (fun u v => rule u v = true) pool p := by
  apply List.filter_congr
  intro q _
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  exact compatible_iff

private theorem remaining_perm {rest : List Vec} {p : Pose}
    (e : need.Perm (x :: rest)) (hp : x ∈ cells p) :
    (remaining need p).Perm (Covers.remaining cells rest p) := by
  have h := e.filter (fun y => !(cells p).contains y)
  rw [List.filter_cons_of_neg (by simp [hp])] at h
  apply h.trans
  apply List.Perm.of_eq
  apply List.filter_congr
  intro y _
  apply Bool.eq_iff_iff.mpr
  simp

private theorem split_at {α : Type} {need : List α} {x : α} (h : x ∈ need) :
    ∃ rest, need.Perm (x :: rest) := by
  obtain ⟨a, b, rfl⟩ := List.mem_iff_append.mp h
  exact ⟨a ++ b, List.perm_middle⟩

private theorem pivot_branch {p : Pose} {qs : List Pose} (hx : x ∈ need) (hp : x ∈ cells p) :
    Covers.Cover cells (fun u v => rule u v = true) need pool (p :: qs) ↔
      p ∈ pool ∧ Covers.Cover cells (fun u v => rule u v = true)
        (remaining need p) (allowed rule pool p) qs := by
  obtain ⟨rest, e⟩ := split_at hx
  have er := remaining_perm e hp
  rw [allowed_eq]
  constructor
  · intro h
    obtain ⟨ha, ht⟩ := (Covers.branch_iff hp).mp (h.reorder e)
    exact ⟨ha, ht.reorder er.symm⟩
  · rintro ⟨ha, ht⟩
    exact ((Covers.branch_iff hp).mpr ⟨ha, ht.reorder er⟩).reorder e.symm

private theorem shorter {p : Pose} (hx : x ∈ need) (hp : x ∈ cells p) :
    (remaining need p).length < need.length := by
  obtain ⟨rest, e⟩ := split_at hx
  rw [(remaining_perm e hp).length_eq, e.length_eq]
  exact Nat.lt_succ_of_le (List.length_filter_le _ _)

/-- Even an insufficient fuel budget cannot create a spurious solution. -/
theorem search_sound (h : ps ∈ search fuel rule need pool) :
    Covers.Cover cells (fun p q => rule p q = true) need pool ps := by
  induction fuel generalizing need pool ps with
  | zero =>
    cases need with
    | nil =>
      simp [search] at h
      subst ps
      exact ⟨by simp, by simp, by simp, by simp⟩
    | cons => simp [search] at h
  | succ fuel ih =>
    cases hx : pivot need pool with
    | none =>
      have hn := pivot_none_iff.mp hx
      subst need
      simp [search, pivot] at h
      subst ps
      exact ⟨by simp, by simp, by simp, by simp⟩
    | some x =>
      obtain ⟨p, ⟨ha, hp⟩, qs, ht, rfl⟩ := (mem_search_pivot hx).mp h
      exact (pivot_branch (pivot_mem hx) hp).mpr ⟨ha, ih ht⟩

private theorem empty_cover (fuel : Nat)
    (h : Covers.Cover cells (fun p q => rule p q = true) [] pool ps) :
    ∃ qs ∈ search fuel rule [] pool, ps.Perm qs := by
  cases ps with
  | nil => exact ⟨[], by cases fuel <;> simp [search, pivot], List.Perm.refl _⟩
  | cons p qs =>
    obtain ⟨x, hx, _⟩ := h.relevant p (by simp)
    simp at hx

/-- Each chosen owner removes the pivot, so the initial number of cells
is a sufficient recursion budget. Every exact cover has a representative. -/
theorem search_complete (hf : need.length ≤ fuel)
    (h : Covers.Cover cells (fun p q => rule p q = true) need pool ps) :
    ∃ qs ∈ search fuel rule need pool, ps.Perm qs := by
  induction fuel generalizing need pool ps with
  | zero =>
    have hn : need = [] := by simpa using hf
    subst need
    exact empty_cover _ h
  | succ fuel ih =>
    cases hx : pivot need pool with
    | none =>
      have hn := pivot_none_iff.mp hx
      subst need
      exact empty_cover _ h
    | some x =>
      have hm := pivot_mem hx
      obtain ⟨p, ha, hp⟩ := h.covered x hm
      obtain ⟨rest, e⟩ := split_at ha
      obtain ⟨ha', ht⟩ := (pivot_branch hm hp).mp (h.perm e)
      have hs := shorter hm hp
      obtain ⟨qs, hqs, eqs⟩ := ih (by omega) ht
      exact ⟨p :: qs, (mem_search_pivot hx).mpr ⟨p, ⟨ha', hp⟩, qs, hqs, rfl⟩,
        e.trans (List.Perm.cons p eqs)⟩

/-- The executable search represents precisely the exact covers, up to
permutation of the poses selected. -/
theorem search_spec (hf : need.length ≤ fuel) :
    Covers.Cover cells (fun p q => rule p q = true) need pool ps ↔
      ∃ qs ∈ search fuel rule need pool, ps.Perm qs := by
  refine ⟨search_complete hf, ?_⟩
  rintro ⟨qs, hqs, e⟩
  exact (search_sound hqs).perm e.symm

/-- The optimal-pivot and first-cell algorithms have the same solutions
up to permutation. Neither the branch order nor the list order matters. -/
theorem search_equiv_first (hf : need.length ≤ fuel) :
    (∃ qs ∈ search fuel rule need pool, ps.Perm qs) ↔
      ∃ qs ∈ Covers.search cells (fun p q => rule p q = true) need pool, ps.Perm qs := by
  rw [← search_spec hf, ← Covers.search_spec]

theorem fullShells_spec :
    Covers.Cover cells (fun p q => fullBetween p q = true) ring fullPool ps ↔
      ∃ qs ∈ fullShells, ps.Perm qs :=
  search_spec (Nat.le_refl _)

theorem binaryShells_spec :
    Covers.Cover cells (fun p q => binaryBetween p q = true) ring binaryPool ps ↔
      ∃ qs ∈ binaryShells, ps.Perm qs :=
  search_spec (Nat.le_refl _)

end Chair.Census
