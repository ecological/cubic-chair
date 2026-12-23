import Chair.Frame

/-!
# Moving the matching tests to another chair frame

A common translation and proper rotation preserve the entire ordered list
of coincident, oppositely facing panel pairs. Panel numbers travel with
the chairs. The full rule also requires that the two transported tangent
vectors add to zero, which is invariant under the same change of frame.
-/

namespace Chair.Census
open Chair.Dissection Chair.Panels Chair.Rotations Chair.Contacts

private def moveFace (g : Pose) (f : Face) : Face :=
  ⟨cell g f.center, act g.h f.normal, f.num⟩

private theorem place_move (g p : Pose) :
    place (composePose g p) = (place p).map (moveFace g) := by
  unfold place
  rw [List.map_map]
  apply List.map_inj_left.mpr
  rintro ⟨⟨v,n⟩,i⟩ _
  change (⟨cell (composePose g p) (add v n), act (act g.h p.h) n, i⟩ : Face) =
    ⟨cell g (cell p (add v n)), act g.h (act p.h n), i⟩
  rw [compose_cell, act_compose]

private theorem cell_eq_iff {g : Pose} (hg : g.h ∈ rotations) (a b : Vec) :
    cell g a = cell g b ↔ a = b := ⟨cell_inj hg, congrArg (cell g)⟩

private theorem opposite_iff {r : Vec} (hr : r ∈ rotations) (a b : Vec) :
    add (act r a) (act r b) = (⟨0,0,0⟩ : Vec) ↔ add a b = (⟨0,0,0⟩ : Vec) := by
  rw [← act_add]
  exact ⟨fun h => act_inj hr (h.trans (act_zero r).symm),
    fun h => (congrArg (act r) h).trans (act_zero r)⟩

/-- Coincidence and opposition hold before a move exactly when they hold
afterward, with no change to the order or multiplicity of panel pairs. -/
theorem across_move {g : Pose} (hg : g.h ∈ rotations) (p q : Pose) :
    across (composePose g p) (composePose g q) = across p q := by
  unfold across
  rw [place_move, place_move, List.flatMap_map]
  apply congrArg (fun f => (place p).flatMap f)
  funext x
  rw [List.filterMap_map]
  apply congrArg (fun f => (place q).filterMap f)
  funext y
  simp only [Function.comp_apply, moveFace, cell_eq_iff hg, opposite_iff hg]

theorem binary_move_eq {g : Pose} (hg : g.h ∈ rotations) (p q : Pose) :
    binaryBetween (composePose g p) (composePose g q) = binaryBetween p q := by
  unfold binaryBetween
  rw [across_move hg]

theorem move_binary {g : Pose} (hg : g.h ∈ rotations) {p q : Pose}
    (h : binaryBetween p q = true) :
    binaryBetween (composePose g p) (composePose g q) = true :=
  (binary_move_eq hg p q).trans h

theorem full_move_eq {g : Pose} (hg : g.h ∈ rotations) (p q : Pose) :
    fullBetween (composePose g p) (composePose g q) = fullBetween p q := by
  unfold fullBetween
  apply List.all_congr (across_move hg p q)
  rintro ⟨i,j⟩
  apply Bool.eq_iff_iff.mpr
  simp only [composePose, act_compose, Bool.and_eq_true, beq_iff_eq, opposite_iff hg]

theorem move_full {g : Pose} (hg : g.h ∈ rotations) {p q : Pose}
    (h : fullBetween p q = true) :
    fullBetween (composePose g p) (composePose g q) = true :=
  (full_move_eq hg p q).trans h

end Chair.Census
