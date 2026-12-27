import Chair.SymDefs

/-! # Signed grid motions (§6) -/

namespace Chair.Census
open Chair.Dissection Chair.Panels Chair.Contacts Chair.Rotations

set_option maxHeartbeats 12000000
set_option maxRecDepth 10000
set_option Elab.async false

private theorem signed_products :
    ∀ r ∈ allFrames, ∀ s ∈ allFrames, act r s ∈ allFrames := by
  decide +kernel

theorem signed_product (r : Vec) (hr : r ∈ allFrames) (s : Vec) (hs : s ∈ allFrames) :
    act r s ∈ allFrames := signed_products r hr s hs

private theorem signed_transpose : ∀ r ∈ allFrames,
    transposeFrame r ∈ allFrames ∧ act (transposeFrame r) r = identity ∧
      act r (transposeFrame r) = identity := by
  decide +kernel

theorem signed_undo {g : Pose} (hg : g.h ∈ allFrames) (x : Vec) :
    cell (inversePose g) (cell g x) = x := by
  rw [← compose_cell]
  have eq : composePose (inversePose g) g = root := by
    simp only [composePose,inversePose,(signed_transpose _ hg).2.1]
    simp [root,identity,add,sub,zero]
    omega
  rw [eq]
  simp [cell,root,add,twice,act,coord]

theorem signed_redo {g : Pose} (hg : g.h ∈ allFrames) (x : Vec) :
    cell g (cell (inversePose g) x) = x := by
  have hi : (inversePose g).h ∈ allFrames := (signed_transpose _ hg).1
  have e := signed_undo hg (cell (inversePose g) x)
  have ee := congrArg (cell (inversePose (inversePose g))) e
  rw [signed_undo hi,signed_undo hi] at ee
  exact ee

private theorem sign_table : ∀ r ∈ rotations, ∀ s ∈ allFrames,
    determinant (act r s) = determinant s := by
  decide +kernel

theorem proper_move {g : Pose} (hg : g.h ∈ rotations) (p : Pose) (hp : p.h ∈ allFrames) :
    properPose (composePose g p) = composePose g (properPose p) := by
  simp only [properPose,composePose,sign_table _ hg _ hp]
  split <;> simp only [act_compose]

end Chair.Census
