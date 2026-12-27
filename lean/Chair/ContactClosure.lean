import Chair.SeedMotion
import Chair.SeedChecks
import Chair.ShellTypes

/-!
# Exact contact closures (§5)

A contact is a pair of children sharing a face, expressed in the frame
of the first child. The box test only prunes pairs which cannot share a
face. Every inclusion in the reverse direction uses actual face contacts.
-/

namespace Chair.Census
open Chair.Dissection Chair.Panels Chair.Rotations Chair.Contacts

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 60000000

private def extra : Pose := ⟨⟨-2,-1,-3⟩,⟨0,0,-2⟩⟩

private theorem retained_table :
    (used (retained Examples.binary)).Perm ((ordinary ++ exceptional) ++ [extra]) := by
  decide +kernel

private theorem retained_upper :
    used (retained binaryShells) ⊆ (ordinary ++ exceptional) ++ [extra] :=
  fun _ h => retained_table.mem_iff.mp (binary_exhaustive.reversal.used_subset h)

private theorem retained_lower :
    ordinary ++ exceptional ⊆ used (retained binaryShells) :=
  fun _ h => Examples.binary_valid.reversal.used_subset
    (retained_table.mem_iff.mpr (List.mem_append_left _ h))

private theorem other_boxes : ∀ r ∈ exceptional ++ [extra], ∀ k ∈ K, ∀ l ∈ K,
    near k (inflate r l) = true → relative k (inflate r l) ∈ ordinary ++ exceptional := by
  decide +kernel

theorem retained_seam_closed : ∀ r ∈ used (retained binaryShells), ∀ k ∈ K, ∀ l ∈ K,
    adjacent k (inflate r l) = true → relative k (inflate r l) ∈ ordinary ++ exceptional := by
  intro r hr k hk l hl ha
  have h := retained_upper hr
  rw [List.append_assoc] at h
  rcases List.mem_append.mp h with ho|he
  · exact List.mem_append_left _ (seam_closed _ ho k hk l hl ha)
  · exact other_boxes _ he k hk l hl (near_of_adjacent ha)

/-- The directed sibling contacts C₀, with duplicates removed. -/
def siblingContacts : List Pose :=
  (K.flatMap fun k =>
    (K.filter fun l => k != l && near k l && adjacent k l).map (relative k)).eraseDups

private def seamContacts (r : Pose) : List Pose :=
  K.flatMap fun k =>
    (K.filter fun l => near k (inflate r l) && adjacent k (inflate r l)).map
      (fun l => relative k (inflate r l))

/-- One application of E to a collection of parent contacts. -/
def contactStep (rs : List Pose) : List Pose :=
  (siblingContacts ++ rs.flatMap seamContacts).eraseDups

theorem mem_siblingContacts (p : Pose) :
    p ∈ siblingContacts ↔ ∃ k ∈ K, ∃ l ∈ K, k ≠ l ∧ adjacent k l = true ∧ relative k l = p := by
  simp only [siblingContacts, List.mem_eraseDups, List.mem_flatMap, List.mem_map,
    List.mem_filter, Bool.and_eq_true, bne_iff_ne]
  constructor
  · rintro ⟨k,hk,l,⟨hl,⟨ne,_⟩,ha⟩,e⟩
    exact ⟨k,hk,l,hl,ne,ha,e⟩
  · rintro ⟨k,hk,l,hl,ne,ha,e⟩
    exact ⟨k,hk,l,⟨hl,⟨ne,near_of_adjacent ha⟩,ha⟩,e⟩

theorem mem_contactStep (rs : List Pose) (p : Pose) :
    p ∈ contactStep rs ↔ p ∈ siblingContacts ∨
    ∃ r ∈ rs, ∃ k ∈ K, ∃ l ∈ K,
      adjacent k (inflate r l) = true ∧ relative k (inflate r l) = p := by
  simp only [contactStep, seamContacts, List.mem_eraseDups, List.mem_append, List.mem_flatMap,
    List.mem_map, List.mem_filter, Bool.and_eq_true]
  apply or_congr_right
  constructor
  · rintro ⟨r,hr,k,hk,l,⟨hl,_,ha⟩,e⟩
    exact ⟨r,hr,k,hk,l,hl,ha,e⟩
  · rintro ⟨r,hr,k,hk,l,hl,ha,e⟩
    exact ⟨r,hr,k,hk,l,⟨hl,near_of_adjacent ha,ha⟩,e⟩

-- These three siblings already yield all nine other ordinary poses.
private def sources : List Pose :=
  [ordinary[16], ordinary[17], ordinary[23]]

private theorem sources_in : ∀ p ∈ sources, p ∈ siblingContacts := by decide +kernel
private theorem generated : ∀ p ∈ ordinary, p ∈ contactStep sources := by decide +kernel
private theorem exceptional_generated : ∀ p ∈ exceptional, p ∈ contactStep exceptional := by
  decide +kernel

private theorem monotone_step {rs ts : List Pose} (h : rs ⊆ ts) :
    contactStep rs ⊆ contactStep ts := by
  intro p hp
  apply (mem_contactStep _ _).mpr
  rcases (mem_contactStep _ _).mp hp with hs|⟨r,hr,he⟩
  · exact .inl hs
  · exact .inr ⟨r,h hr,he⟩

private theorem siblings_ordinary : siblingContacts ⊆ ordinary := by
  intro p hp
  obtain ⟨k,hk,l,hl,ne,ha,rfl⟩ := (mem_siblingContacts _).mp hp
  exact sibling_closed k hk l hl ne ha

private theorem ordinary_upper : contactStep ordinary ⊆ ordinary := by
  intro p hp
  rcases (mem_contactStep _ _).mp hp with hs|⟨r,hr,k,hk,l,hl,ha,rfl⟩
  · exact siblings_ordinary hs
  · exact seam_closed r hr k hk l hl ha

private theorem ordinary_lower : ordinary ⊆ contactStep siblingContacts :=
  fun p hp => monotone_step (fun q hq => sources_in q hq) (generated p hp)

private theorem large_upper :
    contactStep (used (retained binaryShells)) ⊆ ordinary ++ exceptional := by
  intro p hp
  rcases (mem_contactStep _ _).mp hp with hs|⟨r,hr,k,hk,l,hl,ha,rfl⟩
  · exact List.mem_append_left _ (siblings_ordinary hs)
  · exact retained_seam_closed r hr k hk l hl ha

private theorem large_lower : ordinary ++ exceptional ⊆ contactStep (ordinary ++ exceptional) := by
  intro p hp
  rcases List.mem_append.mp hp with ho|he
  · exact monotone_step (fun _ h => List.mem_append_left _ (siblings_ordinary h)) (ordinary_lower ho)
  · exact monotone_step (fun _ h => List.mem_append_right _ h) (exceptional_generated p he)

private theorem dedup (xs : List Pose) : xs.eraseDups.Nodup := by
  cases xs with
  | nil => simp
  | cons x xs =>
    rw [List.eraseDups_cons, List.nodup_cons]
    exact ⟨by simp, dedup _⟩
termination_by xs.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

private theorem exact_step {rs ts : List Pose} (hd : ts.Nodup)
    (hu : contactStep rs ⊆ ts) (hl : ts ⊆ contactStep rs) :
    (contactStep rs).Perm ts := by
  have hn : (contactStep rs).Nodup := dedup _
  apply List.perm_iff_count.mpr
  intro p
  rw [hn.count, hd.count]
  by_cases h : p ∈ ts
  · rw [if_pos h, if_pos (hl h)]
  · rw [if_neg h, if_neg (fun hp => h (hu hp))]

private theorem large_nodup : (ordinary ++ exceptional).Nodup := by decide +kernel

/-- The four equalities of §5, up to order of enumeration. The third
uses the filtered shells from the actual binary search. -/
theorem contact_closure :
    (contactStep siblingContacts).Perm ordinary ∧
    (contactStep ordinary).Perm ordinary ∧
    (contactStep (used (retained binaryShells))).Perm (ordinary ++ exceptional) ∧
    (contactStep (ordinary ++ exceptional)).Perm (ordinary ++ exceptional) := by
  have h := monotone_step siblings_ordinary
  have g := monotone_step retained_lower
  exact ⟨exact_step ordinary_check.2.1 (h.trans ordinary_upper) ordinary_lower,
    exact_step ordinary_check.2.1 ordinary_upper (ordinary_lower.trans h),
    exact_step large_nodup large_upper (large_lower.trans g),
    exact_step large_nodup (g.trans large_upper) large_lower⟩

theorem contact_counts :
    siblingContacts.length = 21 ∧
    (contactStep siblingContacts).length = 30 ∧
    (contactStep (used (retained binaryShells))).length = 32 := by
  exact ⟨by decide +kernel, contact_closure.1.length_eq.trans ordinary_check.1,
    contact_closure.2.2.1.length_eq.trans (by decide +kernel)⟩

end Chair.Census
