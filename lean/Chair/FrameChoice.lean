import Chair.CensusCore
import Chair.Frame
import Chair.Neighbor

/-!
# Proper representatives for binary chairs (§3)

Right multiplication by J exchanges two local coordinate axes. It
permutes the seven cells and the 24 exposed panels, preserving the
binary mark of every panel. This change may be made separately on each
chair. There is no analogous claim here for the directional markings.
-/

namespace Chair.Census
open Chair.Dissection Chair.Panels Chair.Contacts Chair.Rotations

def properPose (p : Pose) : Pose :=
  if determinant p.h = 1 then p else ⟨act p.h J,p.d⟩

theorem proper_frame {p : Pose} (hp : p.h ∈ allFrames) : (properPose p).h ∈ rotations := by
  have table : ∀ r ∈ allFrames, (if determinant r = 1 then r else act r J) ∈ rotations := by
    rw [catalogue_correct.1]
    decide +kernel
  simpa only [properPose, apply_ite Pose.h] using table _ hp

theorem proper_center (p : Pose) : (properPose p).d = p.d := by
  unfold properPose
  split <;> rfl

private theorem swap_cell (p : Pose) (v : Vec) :
    cell ⟨act p.h J,p.d⟩ v = cell p (act J v) := by
  simp only [cell,act_compose]

theorem proper_cells (p : Pose) : (cells (properPose p)).Perm (cells p) := by
  unfold properPose
  split
  · exact .refl _
  · have e : (V.map (act J)).Perm V := by decide +kernel
    have h := e.map (cell p)
    rw [List.map_map] at h
    simpa only [cells,funext (swap_cell p), Function.comp_def] using h

private theorem swap_panels : ∀ e ∈ panels.zipIdx 1, ∃ f ∈ panels.zipIdx 1,
    f.1 = (act J e.1.1,act J e.1.2) ∧ marked f.2 = marked e.2 := by
  decide +kernel

/-- Recover the original occupied cell, outward normal and mark of
a panel given in the proper frame. -/
private theorem proper_panel (p : Pose) {v n : Vec} {i : Nat}
    (h : ((v,n),i) ∈ panels.zipIdx 1) :
    ∃ u m j, ((u,m),j) ∈ panels.zipIdx 1 ∧ marked j = marked i ∧
      cell p u = cell (properPose p) v ∧ act p.h m = act (properPose p).h n := by
  unfold properPose
  split
  · exact ⟨v,n,i,h,rfl,rfl,rfl⟩
  · obtain ⟨⟨⟨u,m⟩,j⟩,hf,eq,hm⟩ := swap_panels _ h
    change (u,m) = (act J v,act J n) at eq
    cases eq
    exact ⟨_,_,j,hf,hm,(swap_cell p v).symm,(act_compose p.h J n).symm⟩

theorem proper_binary {p q : Pose} (h : binaryBetween p q = true) :
    binaryBetween (properPose p) (properPose q) = true := by
  simp only [binaryBetween,List.all_eq_true,beq_iff_eq] at h ⊢
  rintro ⟨i,j⟩ he
  obtain ⟨v,n,w,m,a,b,hn,hd⟩ := (mem_across_iff _ _ _ _).mp he
  obtain ⟨v',n',i',a',mi,hv,en⟩ := proper_panel p a
  obtain ⟨w',m',j',b',mj,hw,em⟩ := proper_panel q b
  have e : (i',j') ∈ across p q :=
    (mem_across_iff _ _ _ _).mpr ⟨v',n',w',m',a',b',by rw [en,em,hn],by rw [hw,hv,en,hd]⟩
  exact mi.symm.trans ((h _ e).trans mj)

end Chair.Census
