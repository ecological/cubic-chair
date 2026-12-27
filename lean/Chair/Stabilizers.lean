import Chair.Frame
import Chair.FrameChoice

/-!
# Stabilizers of the marked chair (§3)

Work at a fixed box center. The occupied cells and the list of marked
boundary panels must each be preserved up to permutation. The panel
coordinates are the incident cell center and the outward normal. In the
full table the frame also carries the tangent vector.
-/

namespace Chair.Census
open Chair.Dissection Chair.Panels Chair.Contacts Chair.Rotations

def binaryTable (r : Vec) : List (Vec × Vec × Bool) :=
  (panels.zipIdx 1).map fun ((v,n),i) => (act r v, act r n, marked i)

def fullTable (r : Vec) : List (Vec × Vec × Nat × Vec) :=
  (panels.zipIdx 1).map fun ((v,n),i) => (act r v, act r n, depth i, act r (beta i))

def SameBinary (r s : Vec) : Prop :=
  (V.map (act r)).Perm (V.map (act s)) ∧ (binaryTable r).Perm (binaryTable s)

def SameFull (r s : Vec) : Prop :=
  (V.map (act r)).Perm (V.map (act s)) ∧ (fullTable r).Perm (fullTable s)

set_option Elab.async false
set_option maxHeartbeats 10000000
set_option maxRecDepth 10000

/-- Among the 48 signed frames, only the identity and the exchange of
the first two coordinates preserve the binary chair. -/
theorem binary_stabilizer : ∀ r ∈ allFrames, SameBinary r identity ↔ r = identity ∨ r = J := by
  unfold SameBinary
  decide +kernel

/-- The full table distinguishes the two binary representatives. -/
theorem full_stabilizer : ∀ r ∈ allFrames, SameFull r identity ↔ r = identity := by
  unfold SameFull
  decide +kernel

/-- Reflecting all eight children and converting each to its proper
representative recovers the same list up to permutation. -/
theorem reflected_substitution :
    (K.map fun k => properPose (composePose ⟨J,zero⟩ k)).Perm K := by
  decide +kernel

private theorem rotate_table (g r : Vec) :
    binaryTable (act g r) =
      (binaryTable r).map fun e => (act g e.1, act g e.2.1, e.2.2) := by
  unfold binaryTable
  rw [List.map_map]
  apply List.map_inj_left.mpr
  rintro ⟨⟨v,n⟩,i⟩ _
  simp only [Function.comp_apply, act_compose]

private theorem same_rotate (g : Vec) {r s : Vec} (h : SameBinary r s) :
    SameBinary (act g r) (act g s) := by
  constructor
  · have eq (x : Vec) : act (act g x) = act g ∘ act x := funext (act_compose g x)
    rw [eq r,eq s,← List.map_map,← List.map_map]
    exact h.1.map (act g)
  · rw [rotate_table, rotate_table]
    exact h.2.map _

private theorem proper_same {p : Pose} (hp : p.h ∈ allFrames) :
    SameBinary p.h (properPose p).h := by
  unfold properPose
  split
  · exact ⟨.refl _,.refl _⟩
  · have id : ∀ r ∈ allFrames, act r identity = r := by decide +kernel
    have h := (binary_stabilizer J (by decide +kernel)).mpr (.inr rfl)
    have h' := same_rotate p.h h
    rw [id p.h hp] at h'
    exact ⟨h'.1.symm,h'.2.symm⟩

private theorem proper_equal {r s : Vec} (hr : r ∈ rotations) (hs : s ∈ rotations)
    (h : SameBinary r s) : r = s := by
  have t := transpose_spec s hs
  have prod := rotation_product _ t.1 _ hr
  have hw := same_rotate (transposeFrame s) h
  rw [t.2.1] at hw
  have mem := (mem_allFrames_iff _).mpr (.inl ((mem_rotations_iff _).mp prod))
  rcases (binary_stabilizer _ mem).mp hw with e | e
  · exact act_inj t.1 (e.trans t.2.1.symm)
  · rw [e] at prod
    exact False.elim ((show J ∉ rotations by decide +kernel) prod)

/-- At the same center a candidate represents the given binary placement
in a proper frame exactly when it is the canonical representative. -/
theorem proper_representative {p q : Pose} (hp : p.h ∈ allFrames) :
    q.h ∈ rotations ∧ q.d = p.d ∧ SameBinary p.h q.h ↔ q = properPose p := by
  have h := proper_same hp
  constructor
  · rintro ⟨hq,hd,hs⟩
    have he := proper_equal hq (proper_frame hp)
      ⟨hs.1.symm.trans h.1,hs.2.symm.trans h.2⟩
    have ed := hd.trans (proper_center p).symm
    change Pose.mk q.h q.d = Pose.mk (properPose p).h (properPose p).d
    rw [he,ed]
  · rintro rfl
    exact ⟨proper_frame hp,proper_center p,h⟩

end Chair.Census
