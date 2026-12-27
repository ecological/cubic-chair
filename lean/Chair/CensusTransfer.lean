import Chair.Reroot

/-!
# Counting shell witnesses (§4)

The search outputs ordered lists, while a shell is a collection of poses.
The direction of the comparison matters. Verified examples give lower
bounds on shell and pose counts, even after the inverse test. An independent
upper bound on the number of shells suffices to make all four counts exact.
-/

namespace Chair.Census
open Chair.Dissection

/-- Each row of the first list appears in the second, modulo pose order. -/
def Represents (ws ss : List (List Pose)) : Prop :=
  ∀ s ∈ ws, ∃ t ∈ ss, s.Perm t

variable {ws ss : List (List Pose)}

private theorem sum_perm {a b : List Nat} (h : a.Perm b) : a.sum = b.sum := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [List.sum_cons, ih]
  | swap x y l => simp only [List.sum_cons]; omega
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

/-- A collision in a sum of codes would only cause the test to reject.
The proof does not assume that codes are injective. -/
theorem distinct_of_codes (f : Pose → Nat)
    (h : (ws.map (fun s => (s.map f).sum)).Nodup) :
    ws.Pairwise (fun p q => ¬ p.Perm q) := by
  have hd := List.pairwise_map.mp h
  exact hd.imp (fun e hp => e (sum_perm (hp.map f)))

/-- Remove one matched position at a time. Equal lengths force a match
in the other direction as well. -/
private theorem matched {α : Type} (R : α → α → Prop)
    (common : ∀ {a b c}, R a c → R b c → R a b) {xs ys : List α}
    (hd : xs.Pairwise (fun a b => ¬ R a b)) (h : ∀ a ∈ xs, ∃ b ∈ ys, R a b) :
    xs.length ≤ ys.length ∧
      (ys.length ≤ xs.length → ∀ b ∈ ys, ∃ a ∈ xs, R a b) := by
  induction xs generalizing ys with
  | nil =>
    refine ⟨Nat.zero_le _, ?_⟩
    intro hl
    have he : ys = [] := List.eq_nil_of_length_eq_zero (by simpa using hl)
    simp [he]
  | cons x xs ih =>
    obtain ⟨hn, ht⟩ := List.pairwise_cons.mp hd
    obtain ⟨y, hy, he⟩ := h x (by simp)
    obtain ⟨u, v, rfl⟩ := List.mem_iff_append.mp hy
    have tail : ∀ a ∈ xs, ∃ b ∈ u ++ v, R a b := by
      intro a ha
      obtain ⟨b, hb, hab⟩ := h a (List.mem_cons_of_mem x ha)
      refine ⟨b, ?_, hab⟩
      rcases List.mem_append.mp hb with hu | hv
      · exact List.mem_append.mpr (.inl hu)
      rcases List.mem_cons.mp hv with rfl | hv
      · exact False.elim (hn a ha (common he hab))
      exact List.mem_append.mpr (.inr hv)
    obtain ⟨hle, hrev⟩ := ih ht tail
    constructor
    · simp only [List.length_append, List.length_cons] at hle ⊢
      omega
    · intro hl b hb
      have hlt : (u ++ v).length ≤ xs.length := by
        simp only [List.length_append, List.length_cons] at hl ⊢
        omega
      by_cases eq : b = y
      · subst b
        exact ⟨x, by simp, he⟩
      have hb' : b ∈ u ++ v := by
        simpa [eq] using hb
      obtain ⟨a, ha, hab⟩ := hrev hlt b hb'
      exact ⟨a, List.mem_cons_of_mem x ha, hab⟩

private theorem used_nodup (l : List Pose) : l.eraseDups.Nodup := by
  cases l with
  | nil => simp
  | cons p ps =>
    rw [List.eraseDups_cons, List.nodup_cons]
    refine ⟨by simp, used_nodup _⟩
termination_by l.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

theorem Represents.used_subset (h : Represents ws ss) : used ws ⊆ used ss := by
  intro p hp
  obtain ⟨s, hs, hps⟩ := List.mem_flatten.mp (List.mem_eraseDups.mp hp)
  obtain ⟨t, ht, e⟩ := h s hs
  exact List.mem_eraseDups.mpr (List.mem_flatten.mpr ⟨t,ht,e.mem_iff.mp hps⟩)

theorem Represents.used_le (h : Represents ws ss) :
    (used ws).length ≤ (used ss).length :=
  (matched Eq (fun a b => a.trans b.symm) (used_nodup ws.flatten)
    (ys := used ss) (fun p hp => ⟨p,h.used_subset hp,rfl⟩)).1

/-- Every inverse witness in the smaller table is still present in the
larger one. New inverse witnesses may also appear. -/
theorem Represents.reversal (h : Represents ws ss) :
    Represents (retained ws) (retained ss) := by
  intro s hs
  obtain ⟨hs, hi⟩ := List.mem_filter.mp hs
  obtain ⟨t, ht, e⟩ := h s hs
  refine ⟨t, List.mem_filter.mpr ⟨ht,List.all_eq_true.mpr ?_⟩,e⟩
  intro p hp
  exact List.contains_iff_mem.mpr (h.used_subset (List.contains_iff_mem.mp
    (List.all_eq_true.mp hi p (e.mem_iff.mpr hp))))

theorem Represents.length_le (h : Represents ws ss)
    (hd : ws.Pairwise (fun p q => ¬ p.Perm q)) : ws.length ≤ ss.length :=
  (matched List.Perm (fun a b => a.trans b.symm) hd h).1

theorem Represents.converse (h : Represents ws ss)
    (hd : ws.Pairwise (fun p q => ¬ p.Perm q))
    (hu : ss.length ≤ ws.length) : Represents ss ws := by
  intro t ht
  obtain ⟨s, hs, e⟩ := (matched List.Perm (fun a b => a.trans b.symm) hd h).2 hu t ht
  exact ⟨s,hs,e.symm⟩

theorem shell_lower_bounds (hd : ws.Pairwise (fun p q => ¬ p.Perm q))
    (h : Represents ws ss) :
    ws.length ≤ ss.length ∧ (used ws).length ≤ (used ss).length ∧
    (retained ws).length ≤ (retained ss).length ∧
    (used (retained ws)).length ≤ (used (retained ss)).length :=
  ⟨h.length_le hd, h.used_le, h.reversal.length_le (hd.filter _), h.reversal.used_le⟩

/-- After proving a shell upper bound, the pose counts and reversal counts
need no further upper bounds. -/
theorem shell_exact_counts (hd : ws.Pairwise (fun p q => ¬ p.Perm q))
    (hs : ss.Pairwise (fun p q => ¬ p.Perm q)) (h : Represents ws ss)
    (hu : ss.length ≤ ws.length) :
    ss.length = ws.length ∧ (used ss).length = (used ws).length ∧
    (retained ss).length = (retained ws).length ∧
    (used (retained ss)).length = (used (retained ws)).length := by
  obtain ⟨a,b,c,d⟩ := shell_lower_bounds hd h
  obtain ⟨e,f,g,i⟩ := shell_lower_bounds hs (h.converse hd hu)
  exact ⟨Nat.le_antisymm e a, Nat.le_antisymm f b, Nat.le_antisymm g c, Nat.le_antisymm i d⟩

end Chair.Census
