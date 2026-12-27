import Chair.ShellTypes

/-!
# Detecting outer tiles by centers (§5)

A pair at axial distance two always touches, regardless of orientation.
A classified neighborhood contains all six axial neighbors or none.
This criterion can be read after erasing labels.
-/

namespace Chair.Census
open Chair.Dissection Chair.Panels Chair.Contacts Chair.Rotations

def around (T : Pose → Prop) (p : Pose) := move (inversePose p) T

/-- An occupied center with at least one axial neighbor. -/
def OuterAt (T : Pose → Prop) (a : Vec) : Prop :=
  (∃ p, T p ∧ p.d = a) ∧ ∃ d ∈ axialSteps, ∃ q, T q ∧ q.d = add a d

private theorem vec_eq {a b : Vec} (x : a.x = b.x) (y : a.y = b.y) (z : a.z = b.z) : a = b := by
  cases a
  cases b
  simp_all

private theorem pose_eq {a b : Pose} (x : a.h = b.h) (y : a.d = b.d) : a = b := by
  cases a
  cases b
  simp_all

theorem relative_offset {p q : Pose} {d : Vec}
    (h : q.d = add p.d d) :
    (composePose (inversePose p) q).d = act (transposeFrame p.h) d := by
  simp only [composePose, inversePose, h, act_add]
  apply vec_eq <;> simp only [add, sub, zero] <;> omega

theorem undo_pose {p : Pose} (hp : p.h ∈ rotations) (q : Pose) :
    composePose p (composePose (inversePose p) q) = q := by
  have h : q.d = add p.d (sub q.d p.d) := by apply vec_eq <;> simp only [add, sub] <;> omega
  apply pose_eq
  · change act p.h (act (transposeFrame p.h) q.h) = _
    rw [← act_compose, (transpose_spec _ hp).2.2.1]
    rfl
  · change add p.d (act p.h (composePose (inversePose p) q).d) = _
    rw [relative_offset h, ← act_compose, (transpose_spec _ hp).2.2.1]
    exact h.symm

theorem around_original {T : Pose → Prop} {p q : Pose} (hp : p.h ∈ rotations)
    (hq : around T p q) : T (composePose p q) := by
  obtain ⟨q,hq,rfl⟩ := hq
  rw [undo_pose hp]
  exact hq

set_option maxHeartbeats 4000000 in
theorem axial_facts :
    (∀ h ∈ rotations, ∀ d ∈ axialSteps,
      act h d ∈ axialSteps ∧ touchesRoot ⟨h,d⟩ = true) ∧
    (∀ d ∈ axialSteps, sub zero d ∈ axialSteps ∧ d ∉ corners) := by
  rw [catalogue_correct.1]
  decide +kernel

variable {T : Pose → Prop} {p : Pose} {s : List Pose}

theorem GridTiling.around_root (t : GridTiling rotations binaryBetween T)
    (hp : T p) : GridTiling rotations binaryBetween (around T p) ∧ around T p root :=
  ⟨t.move_binary_grid (transpose_spec _ (t.frame p hp)).1,
   p,hp,inverse_left (t.frame p hp)⟩

/-- A physical axial pair is represented in the normalized shell. -/
theorem axial_in_shell (t : GridTiling rotations binaryBetween T) (hp : T p)
    (hm : ∀ q, q ∈ s ↔ around T p q ∧ FaceNeighbor q) (ho : OuterAt T p.d) :
    ∃ d ∈ axialSteps, d ∈ s.map Pose.d := by
  obtain ⟨_,d,hd,q,hq,e⟩ := ho
  let r := composePose (inversePose p) q
  have hr : around T p r := ⟨q,hq,rfl⟩
  have hf := (t.around_root hp).1.frame r hr
  have he : r.d ∈ axialSteps := by
    rw [show r.d = _ from relative_offset e]
    exact (axial_facts.1 _ (transpose_spec _ (t.frame p hp)).1 _ hd).1
  exact ⟨_,he,List.mem_map.mpr ⟨r,(hm r).mpr ⟨hr,(touchesRoot_iff r).mp
    (axial_facts.1 _ hf _ he).2⟩,rfl⟩⟩

theorem outer_step_of_shell (t : GridTiling rotations binaryBetween T) (hp : T p)
    (hc : Classified s) (hm : ∀ q, q ∈ s ↔ around T p q ∧ FaceNeighbor q)
    (ho : OuterAt T p.d) (d : Vec) (hd : d ∈ axialSteps) :
    OuterAt T (add p.d d) := by
  rcases hc.2.2 with ⟨_,hs,_⟩ | ⟨_,he,_⟩
  · have hf := t.frame p hp
    have hi := (axial_facts.1 _ (transpose_spec _ hf).1 _ hd).1
    obtain ⟨q,hq,eq⟩ := List.mem_map.mp (hs _ hi)
    refine ⟨⟨_,around_original hf ((hm q).mp hq).1,?_⟩,_,(axial_facts.2 d hd).1,p,hp,?_⟩
    · change add p.d (act p.h q.d) = _
      rw [eq, ← act_compose, (transpose_spec _ hf).2.2.1]
      rfl
    · apply vec_eq <;> simp only [add, sub, zero] <;> omega
  · obtain ⟨x,hx,hs⟩ := axial_in_shell t hp hm ho
    exact False.elim ((axial_facts.2 x hx).2 (he.mem_iff.mp hs))

theorem core_of_no_axis (t : GridTiling rotations binaryBetween T) (hp : T p)
    (hc : Classified s) (hm : ∀ q, q ∈ s ↔ around T p q ∧ FaceNeighbor q)
    (ho : ¬ OuterAt T p.d) : shellSignature s = (0,8,7) := by
  rcases hc.2.2 with ⟨_,hs,_⟩ | ⟨he,_,_⟩
  · have hf := t.frame p hp
    have hi : (⟨2,0,0⟩ : Vec) ∈ axialSteps := by decide +kernel
    obtain ⟨q,hq,eq⟩ := List.mem_map.mp (hs _ hi)
    have hq' : q.d ∈ axialSteps := by rw [eq]; exact hi
    exact False.elim (ho ⟨⟨p,hp,rfl⟩,_,(axial_facts.1 _ hf _ hq').1,
      _,around_original hf ((hm q).mp hq).1,rfl⟩)
  · exact he

end Chair.Census
