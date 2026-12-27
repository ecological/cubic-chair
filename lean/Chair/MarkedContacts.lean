import Chair.Extension

/-!
# Every actual face contact includes a marked square

Both the thirty ordinary directed contacts and the two exceptions
have at least one pair of coincident marked panels. The extension
theorem puts each actual contact in this finite list after changing
to the first chair's frame. The panel numbers survive this change.
-/

namespace Chair.Census
open Chair.Dissection Chair.Panels Chair.Contacts Chair.Rotations

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem marked_extension : ∀ r ∈ ordinary ++ exceptional,
    ∃ e ∈ across root r, marked e.1 = true ∧ marked e.2 = true := by
  decide +kernel

variable {T : Pose → Prop} {p q : Pose}

/-- For distinct chairs present in a proper registered binary tiling,
any shared face implies at least one shared marked square. -/
theorem GridTiling.marked_contact (t : GridTiling rotations binaryBetween T)
    (hp : T p) (hq : T q) (ne : p ≠ q) (h : adjacent p q = true) :
    ∃ i j, (i,j) ∈ across p q ∧ marked i = true ∧ marked j = true := by
  obtain ⟨⟨i,j⟩,hm,hi,hj⟩ := marked_extension _ (t.contact_in_extension hp hq ne h)
  have hf := t.frame p hp
  rw [← across_move hf,compose_root hf,show composePose p (relative p q) = q from undo_pose hf q] at hm
  exact ⟨i,j,hm,hi,hj⟩

/-- The marked panels detect the entire face-neighbor graph. -/
theorem GridTiling.adjacent_iff_marked (t : GridTiling rotations binaryBetween T)
    (hp : T p) (hq : T q) (ne : p ≠ q) :
    adjacent p q = true ↔
      ∃ i j, (i,j) ∈ across p q ∧ marked i = true ∧ marked j = true := by
  refine ⟨t.marked_contact hp hq ne,?_⟩
  rintro ⟨_,_,hm,_⟩
  exact adjacent_of_across (t.frame p hp) hm

end Chair.Census
