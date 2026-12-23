import Chair.CensusCore

/-!
# Recentring registered poses

A signed row index records both an input axis and a sign. Acting on the
three row indices of a second frame composes the two frames. Displacements
are measured in grid units, while the action on cells uses doubled centers.
-/

namespace Chair.Census
open Chair.Dissection Chair.Rotations Chair.Contacts Chair.Panels

/-- Locate the row that uses a given positive axis, retaining its sign. -/
private def column (r : Vec) (i : Int) : Int :=
  if r.x = i then 1 else if r.x = -i then -1 else
  if r.y = i then 2 else if r.y = -i then -2 else
  if r.z = i then 3 else if r.z = -i then -3 else 0

def transposeFrame (r : Vec) : Vec := ⟨column r 1, column r 2, column r 3⟩

def inversePose (p : Pose) : Pose :=
  ⟨transposeFrame p.h, sub zero (act (transposeFrame p.h) p.d)⟩

def composePose (g p : Pose) : Pose :=
  ⟨act g.h p.h, add g.d (act g.h p.d)⟩

set_option maxHeartbeats 4000000 in
theorem transpose_spec : ∀ r ∈ rotations,
    transposeFrame r ∈ rotations ∧
    act (transposeFrame r) r = identity ∧ act r (transposeFrame r) = identity ∧
    ∀ n ∈ normals, sub zero (act (transposeFrame r) n) ∈ normals := by
  rw [catalogue_correct.1]
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem rotation_product : ∀ r ∈ rotations, ∀ s ∈ rotations, act r s ∈ rotations := by
  rw [catalogue_correct.1]
  decide +kernel

private theorem coord_add (i : Int) (a b : Vec) :
    coord i (add a b) = coord i a + coord i b := by
  simp only [coord, add]
  repeat' first | split | omega

theorem act_add (r a b : Vec) : act r (add a b) = add (act r a) (act r b) := by
  simp only [act, coord_add]
  rfl

theorem act_zero (r : Vec) : act r zero = zero := by
  simp [act, coord, zero]

private theorem coord_neg (i : Int) (v : Vec) : coord (-i) v = -coord i v := by
  unfold coord
  repeat' first | omega | split

private theorem coord_compose (i : Int) (s v : Vec) :
    coord (coord i s) v = coord i (act s v) := by
  let test := fun j : Int => j = 1 ∨ j = -1 ∨ j = 2 ∨ j = -2 ∨ j = 3 ∨ j = -3
  by_cases h : test i
  · rcases h with (rfl|rfl|rfl|rfl|rfl|rfl)
    · rfl
    · exact coord_neg _ _
    · rfl
    · exact coord_neg _ _
    · rfl
    · exact coord_neg _ _
  · simp [test] at h
    simp [coord, h]

theorem act_compose (r s v : Vec) : act (act r s) v = act r (act s v) := by
  simp only [act, Vec.mk.injEq]
  exact ⟨coord_compose _ s _, coord_compose _ s _, coord_compose _ s _⟩

theorem undo_act {r : Vec} (hr : r ∈ rotations) (v : Vec) :
    act (transposeFrame r) (act r v) = v := by
  rw [← act_compose, (transpose_spec r hr).2.1]
  rfl

theorem act_inj {r : Vec} (hr : r ∈ rotations) {x y : Vec} (h : act r x = act r y) : x = y := by
  rw [← undo_act hr x, h, undo_act hr y]

theorem cell_inj {g : Pose} (hg : g.h ∈ rotations) {x y : Vec} (h : cell g x = cell g y) :
    x = y := by
  apply act_inj hg
  simp [cell, add] at h
  change (⟨(act g.h x).x, (act g.h x).y, (act g.h x).z⟩ : Vec) = act g.h y
  rw [h.1, h.2.1, h.2.2]

theorem compose_cell (g p : Pose) (v : Vec) : cell (composePose g p) v = cell g (cell p v) := by
  simp only [cell, composePose, twice, act_add, act_compose]
  simp only [add, Vec.mk.injEq]
  exact ⟨by omega, by omega, by omega⟩

theorem inverse_left {p : Pose} (hp : p.h ∈ rotations) : composePose (inversePose p) p = root := by
  simp only [composePose, inversePose, (transpose_spec p.h hp).2.1]
  simp [root, identity, add, sub, zero]
  omega

theorem compose_root {g : Pose} (hg : g.h ∈ rotations) : composePose g root = g := by
  have h : act g.h identity = g.h := by
    rw [← (transpose_spec g.h hg).2.1, ← act_compose, (transpose_spec g.h hg).2.2.1]
    rfl
  change (⟨act g.h identity, add g.d (act g.h zero)⟩ : Pose) = g
  rw [h, act_zero]
  simp [add, zero]

end Chair.Census
