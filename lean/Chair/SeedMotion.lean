import Chair.SeedDefs

/-!
# Comparing contacts before and after inflation

A pair of children in adjacent groups can be expressed in the frame
of the first group. This turns the separation of group centers into
twice the relative displacement of their parents.
-/

namespace Chair.Census
open Chair.Dissection Chair.Panels Chair.Contacts Chair.Rotations

variable {g p q : Pose}

theorem relative_move (hg : g.h ∈ rotations) (hp : p.h ∈ rotations) (q : Pose) :
    relative (composePose g p) (composePose g q) = relative p q := by
  have hf : (composePose g p).h ∈ rotations := rotation_product _ hg _ hp
  have e : composePose (composePose g p) (relative p q) = composePose g q := by
    rw [pose_assoc,relative,undo_pose hp]
  rw [show relative (composePose g p) (composePose g q) =
    composePose (inversePose (composePose g p)) (composePose g q) by rfl,
    ← e,pose_cancel hf]

theorem inflate_relative (hp : p.h ∈ rotations) (q k : Pose) :
    composePose (expand zero p) (inflate (relative p q) k) = inflate q k := by
  have mul (a b : Pose) :
      composePose (expand zero a) (expand zero b) = expand zero (composePose a b) := by
    simp only [expand,composePose,twice,act_add,act_zero]
    simp only [zero,add,Pose.mk.injEq,Vec.mk.injEq]
    exact ⟨True.intro,by omega,by omega,by omega⟩
  rw [inflate, ← pose_assoc, mul, relative, undo_pose hp]
  rfl

theorem adjacent_spec (p q : Pose) :
    adjacent p q = true ↔ ∃ v ∈ V, ∃ n ∈ normals, ∃ w ∈ V,
      cell q w = add (cell p v) (twice n) := by
  simp only [adjacent,cells,List.any_eq_true,List.contains_iff_mem,List.mem_map]
  constructor
  · rintro ⟨_,⟨v,hv,rfl⟩,n,hn,w,hw,e⟩
    exact ⟨v,hv,n,hn,w,hw,e⟩
  · rintro ⟨v,hv,n,hn,w,hw,e⟩
    exact ⟨_,⟨v,hv,rfl⟩,n,hn,w,hw,e⟩

private theorem normal_image : ∀ h ∈ rotations, ∀ n ∈ normals, act h n ∈ normals := by
  decide +kernel

theorem adjacent_unmove (hg : g.h ∈ rotations)
    (h : adjacent (composePose g p) (composePose g q) = true) :
    adjacent p q = true := by
  obtain ⟨v,hv,n,hn,w,hw,e⟩ := (adjacent_spec _ _).mp h
  rw [compose_cell,compose_cell] at e
  refine (adjacent_spec p q).mpr ⟨v,hv,_,normal_image _ (transpose_spec _ hg).1 _ hn,w,hw,?_⟩
  apply cell_inj hg
  rw [e]
  have shift (x y : Vec) : cell g (add x (twice y)) = add (cell g x) (twice (act g.h y)) := by
    simp only [cell,twice,act_add]
    simp only [add,Int.add_assoc]
  rw [shift, ← act_compose,(transpose_spec _ hg).2.2.1]
  rfl

private theorem panel_index : ∀ e ∈ panels.zipIdx 1, e.1.1 ∈ V ∧ e.1.2 ∈ normals := by
  decide +kernel

theorem adjacent_of_across (hp : p.h ∈ rotations) {i j : Nat} (h : (i,j) ∈ across p q) :
    adjacent p q = true := by
  obtain ⟨v,n,w,m,a,b,_,e⟩ := (mem_across_iff _ _ _ _).mp h
  exact (adjacent_spec p q).mpr ⟨v,(panel_index _ a).1,_,
    normal_image _ hp _ (panel_index _ a).2,w,(panel_index _ b).1,e⟩

/-- Ordinary contacts obey both rules, since the full rule implies the
binary rule for the given panel table. -/
theorem ordinary_matches (hp : p.h ∈ rotations)
    (hc : adjacent p q = true → relative p q ∈ ordinary) :
    fullBetween p q = true ∧ binaryBetween p q = true := by
  suffices hf : fullBetween p q = true from ⟨hf,fullBetween_implies_binaryBetween hf⟩
  by_cases h : adjacent p q = true
  · have hi : (inversePose p).h ∈ rotations := (transpose_spec _ hp).1
    rw [← full_move_eq hi, inverse_left hp, fullBetween_root]
    exact (ordinary_check.2.2 _ (hc h)).2.1
  · apply List.all_eq_true.mpr
    rintro ⟨i,j⟩ hm
    exact False.elim (h (adjacent_of_across hp hm))

end Chair.Census
