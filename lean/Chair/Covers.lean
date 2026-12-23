import Std

/-!
# Exact covers of a finite ring of cells

`search` branches on the first uncovered cell. A pose may extend beyond the
requested ring, but it must meet the ring. Distinct poses must be disjoint
even outside the ring. The extra decidable relation can impose panel tests.

The theorem `search_spec` treats covers up to permutation. The pool and
ring need not be duplicate-free, so the result list may repeat answers.
This file does not establish a geometric bound on candidate poses, identify
the paper's tables, or certify any particular shell census.
-/

namespace Chair.Covers

variable {Cell Pose : Type _} (cells : Pose → List Cell) (ok : Pose → Pose → Prop)

/-- Both directions of the supplied relation are required. Disjointness
is checked on the full lists of occupied cells. -/
def compatible (p q : Pose) : Prop :=
  ok p q ∧ ok q p ∧ ∀ x ∈ cells p, x ∉ cells q

theorem compatible_symm {p q : Pose} (h : compatible cells ok p q) :
    compatible cells ok q p :=
  ⟨h.2.1, h.1, fun x hx hp => h.2.2 x hp hx⟩

/-- Every selected pose comes from the pool and contributes a cell.
Coverage and pairwise compatibility together give exactly one owner. -/
structure Cover (need : List Cell) (pool chosen : List Pose) : Prop where
  available : ∀ p ∈ chosen, p ∈ pool
  relevant : ∀ p ∈ chosen, ∃ x ∈ need, x ∈ cells p
  covered : ∀ x ∈ need, ∃ p ∈ chosen, x ∈ cells p
  pairs : chosen.Pairwise (compatible cells ok)

variable {cells ok} {need : List Cell} {pool ps qs : List Pose}

theorem Cover.perm (h : Cover cells ok need pool ps) (e : ps.Perm qs) :
    Cover cells ok need pool qs where
  available p hp := h.available p (e.mem_iff.mpr hp)
  relevant p hp := h.relevant p (e.mem_iff.mpr hp)
  covered x hx := by
    obtain ⟨p, hp, hpx⟩ := h.covered x hx
    exact ⟨p, e.mem_iff.mp hp, hpx⟩
  pairs := h.pairs.perm e (compatible_symm cells ok)

/-- A checker may move any desired pivot cell to the head before using
`branch_iff`, for example one with the fewest available owners. -/
theorem Cover.reorder {need' : List Cell} (h : Cover cells ok need pool ps)
    (e : need.Perm need') : Cover cells ok need' pool ps where
  available := h.available
  relevant p hp := by
    obtain ⟨x, hx, hxp⟩ := h.relevant p hp
    exact ⟨x, e.mem_iff.mp hx, hxp⟩
  covered x hx := h.covered x (e.mem_iff.mpr hx)
  pairs := h.pairs

/-- No successful cover uses a pose twice, even with repeated candidates. -/
theorem Cover.nodup (h : Cover cells ok need pool ps) : ps.Nodup := by
  apply h.pairs.imp_of_mem
  intro p q hp _ hc he
  subst q
  obtain ⟨x, _, hx⟩ := h.relevant p hp
  exact hc.2.2 x hx hx

/-- Each required cell has a unique owner in a successful cover. -/
theorem Cover.unique_owner (h : Cover cells ok need pool ps) {x : Cell} (hx : x ∈ need) :
    ∃ p ∈ ps, x ∈ cells p ∧ ∀ q ∈ ps, x ∈ cells q → q = p := by
  obtain ⟨p, hp, hpx⟩ := h.covered x hx
  refine ⟨p, hp, hpx, ?_⟩
  obtain ⟨a, b, rfl⟩ := List.mem_iff_append.mp hp
  have h' := h.perm (List.perm_middle (l₁ := a) (l₂ := b) (a := p))
  intro q hq hqx
  rcases List.mem_cons.mp (List.perm_middle.mem_iff.mp hq) with he | hq'
  · exact he
  · have hc := (List.pairwise_cons.mp h'.pairs).1 q hq'
    exact absurd hqx (hc.2.2 x hpx)

variable (cells ok) [DecidableEq Cell] [DecidableRel ok]

instance : DecidableRel (compatible cells ok) := by
  intro p q
  unfold compatible
  infer_instance

/-- Uncovered cells after accepting `p` as the owner of the head. -/
def remaining (rest : List Cell) (p : Pose) : List Cell :=
  rest.filter fun x => decide (x ∉ cells p)

/-- Future candidates must be compatible with every choice already made. -/
def allowed (pool : List Pose) (p : Pose) : List Pose :=
  pool.filter fun q => decide (compatible cells ok p q)

private theorem shorter (x : Cell) (rest : List Cell) (p : Pose) :
    (remaining cells rest p).length < (x :: rest).length :=
  Nat.lt_succ_of_le (List.length_filter_le _ _)

/-- Enumerate the possible owner of the head and recursively fill the
uncovered part. Each branch removes at least the head of the ring. -/
def search : List Cell → List Pose → List (List Pose)
  | [], _ => [[]]
  | x :: rest, pool =>
    (pool.filter fun p => decide (x ∈ cells p)).flatMap fun p =>
      (search (remaining cells rest p) (allowed cells ok pool p)).map (p :: ·)
termination_by need _ => need.length
decreasing_by exact shorter cells x rest p

variable {cells ok} {x : Cell} {rest : List Cell} {p : Pose}

private theorem mem_remaining {y : Cell} :
    y ∈ remaining cells rest p ↔ y ∈ rest ∧ y ∉ cells p := by
  simp [remaining]

private theorem mem_allowed {q : Pose} :
    q ∈ allowed cells ok pool p ↔ q ∈ pool ∧ compatible cells ok p q := by
  simp [allowed]

/-- Specifying the next cell's owner reduces the exact-cover problem in
both directions. In particular, disjointness ensures that every remaining
pose still contributes some cell after the reduction. -/
theorem branch_iff (hx : x ∈ cells p) :
    Cover cells ok (x :: rest) pool (p :: qs) ↔
      p ∈ pool ∧ Cover cells ok (remaining cells rest p) (allowed cells ok pool p) qs := by
  constructor
  · intro h
    obtain ⟨hc, htail⟩ := List.pairwise_cons.mp h.pairs
    refine ⟨h.available p (by simp), ?_, ?_, ?_, htail⟩
    · intro q hq
      exact mem_allowed.mpr ⟨h.available q (by simp [hq]), hc q hq⟩
    · intro q hq
      obtain ⟨y, hy, hyq⟩ := h.relevant q (by simp [hq])
      have hyp : y ∉ cells p := fun hp => (hc q hq).2.2 y hp hyq
      rcases List.mem_cons.mp hy with rfl | hyr
      · exact absurd hx hyp
      · exact ⟨y, mem_remaining.mpr ⟨hyr, hyp⟩, hyq⟩
    · intro y hy
      obtain ⟨hyr, hyp⟩ := mem_remaining.mp hy
      obtain ⟨q, hq, hyq⟩ := h.covered y (by simp [hyr])
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact absurd hyq hyp
      · exact ⟨q, hq', hyq⟩
  · rintro ⟨hp, h⟩
    refine ⟨?_, ?_, ?_, List.pairwise_cons.mpr ⟨?_, h.pairs⟩⟩
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact hp
      · exact (mem_allowed.mp (h.available q hq')).1
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact ⟨x, by simp, hx⟩
      · obtain ⟨y, hy, hyq⟩ := h.relevant q hq'
        exact ⟨y, List.mem_cons_of_mem _ (mem_remaining.mp hy).1, hyq⟩
    · intro y hy
      by_cases hyp : y ∈ cells p
      · exact ⟨p, by simp, hyp⟩
      rcases List.mem_cons.mp hy with rfl | hyr
      · exact absurd hx hyp
      obtain ⟨q, hq, hyq⟩ := h.covered y (mem_remaining.mpr ⟨hyr, hyp⟩)
      exact ⟨q, List.mem_cons_of_mem _ hq, hyq⟩
    · intro q hq
      exact (mem_allowed.mp (h.available q hq)).2

private theorem mem_search_cons :
    ps ∈ search cells ok (x :: rest) pool ↔
      ∃ p, (p ∈ pool ∧ x ∈ cells p) ∧
        ∃ qs, qs ∈ search cells ok (remaining cells rest p) (allowed cells ok pool p) ∧
          p :: qs = ps := by
  rw [search]
  simp only [List.mem_flatMap, List.mem_filter, decide_eq_true_eq, List.mem_map]

/-- Every answer is a cover of the given ring by the given pool. -/
theorem search_sound {need : List Cell} {pool ps : List Pose}
    (h : ps ∈ search cells ok need pool) : Cover cells ok need pool ps := by
  cases need with
  | nil =>
    simp [search] at h
    subst ps
    exact ⟨by simp, by simp, by simp, by simp⟩
  | cons x rest =>
    obtain ⟨p, ⟨hp, hx⟩, qs, hqs, rfl⟩ := mem_search_cons.mp h
    exact (branch_iff hx).mpr ⟨hp, search_sound hqs⟩
termination_by need.length
decreasing_by
  subst need
  exact shorter cells x rest p

/-- The first uncovered cell has an owner in any cover. Permuting that
owner to the front gives one of the branches of `search`. -/
theorem search_complete {need : List Cell} {pool ps : List Pose}
    (h : Cover cells ok need pool ps) :
    ∃ qs ∈ search cells ok need pool, ps.Perm qs := by
  cases need with
  | nil =>
    cases ps with
    | nil => exact ⟨[], by simp [search], List.Perm.refl _⟩
    | cons p rest =>
      obtain ⟨x, hx, _⟩ := h.relevant p (by simp)
      simp at hx
  | cons x rest =>
    obtain ⟨p, hp, hx⟩ := h.covered x (by simp)
    obtain ⟨a, b, rfl⟩ := List.mem_iff_append.mp hp
    have e := List.perm_middle (l₁ := a) (l₂ := b) (a := p)
    obtain ⟨hp', htail⟩ := (branch_iff hx).mp (h.perm e)
    obtain ⟨qs, hqs, hperm⟩ := search_complete htail
    refine ⟨p :: qs, mem_search_cons.mpr ?_, e.trans (.cons p hperm)⟩
    exact ⟨p, ⟨hp', hx⟩, qs, hqs, rfl⟩
termination_by need.length
decreasing_by
  subst need
  exact shorter cells x rest p

/-- Search represents all and only the covers, up to ordering the poses. -/
theorem search_spec :
    Cover cells ok need pool ps ↔ ∃ qs ∈ search cells ok need pool, ps.Perm qs := by
  refine ⟨search_complete, ?_⟩
  rintro ⟨qs, hqs, he⟩
  exact (search_sound hqs).perm he.symm

/-- An empty answer list rules out every cover from this pool. -/
theorem search_empty_iff :
    search cells ok need pool = [] ↔ ¬ ∃ ps, Cover cells ok need pool ps := by
  constructor
  · rintro he ⟨ps, h⟩
    obtain ⟨qs, hqs, _⟩ := search_complete h
    simp [he] at hqs
  · intro h
    cases he : search cells ok need pool with
    | nil => rfl
    | cons ps _ => exact False.elim (h ⟨ps, search_sound (by simp [he])⟩)

/-- Excluding poses (for example those hitting a forbidden triple) is
sound for precisely the covers obeying the exclusion. The geometric
argument must separately show why the exclusion holds. -/
theorem filtered_empty_iff (keep : Pose → Bool) :
    search cells ok need (pool.filter keep) = [] ↔
      ¬ ∃ ps, Cover cells ok need pool ps ∧ ∀ p ∈ ps, keep p = true := by
  rw [search_empty_iff]
  apply not_congr
  constructor
  · rintro ⟨ps, h⟩
    exact ⟨ps, ⟨fun p hp => (List.mem_filter.mp (h.available p hp)).1,
      h.relevant, h.covered, h.pairs⟩,
      fun p hp => (List.mem_filter.mp (h.available p hp)).2⟩
  · rintro ⟨ps, h, hk⟩
    exact ⟨ps, ⟨fun p hp => List.mem_filter.mpr ⟨h.available p hp, hk p hp⟩,
      h.relevant, h.covered, h.pairs⟩⟩

end Chair.Covers
