import Chair.HandPropagation
import Chair.SeedMotion
import Chair.SignedMoves

/-!
# The full matching rule forces a common hand (§5)

If a face joins chairs of different hands, take the proper one as
the root. A proper change of coordinates preserves the vector rule.
The exhaustive full shell census then forces its neighbor to be proper
too. Connectivity of the grid propagates the result to every chair.
-/

namespace Chair.Census
open Chair.Dissection Chair.Panels Chair.Contacts Chair.Rotations

variable {T : Pose → Prop} {p q : Pose}

/-- Proper motions of a full-rule tiling preserve the full rule, even
when the tiling is initially allowed to use both hands. -/
theorem GridTiling.move_full_grid (t : GridTiling allFrames fullBetween T)
    {g : Pose} (hg : g.h ∈ rotations) : GridTiling allFrames fullBetween (move g T) := by
  constructor
  · rintro _ ⟨p,hp,rfl⟩
    exact signed_product _ ((mem_allFrames_iff _).mpr (.inl ((mem_rotations_iff _).mp hg)))
      _ (t.frame p hp)
  · -- For coverage alone we can use the same cells in proper representatives.
    intro x hx
    obtain ⟨_,⟨_,⟨p,hp,rfl⟩,rfl⟩,hm⟩ :=
      (t.forget_vectors.normalize_binary.move_binary_grid hg).cover x hx
    rw [← proper_move hg p (t.frame p hp)] at hm
    exact ⟨_,⟨p,hp,rfl⟩,(proper_cells _).mem_iff.mp hm⟩
  · rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩ ne x hx hy
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
    obtain ⟨w,hw,e⟩ := List.mem_map.mp hy
    rw [compose_cell,compose_cell] at e
    exact t.separate p hp q hq (fun h => ne (congrArg (composePose g) h)) _
      (List.mem_map.mpr ⟨v,hv,rfl⟩) (List.mem_map.mpr ⟨w,hw,cell_inj hg e⟩)
  · rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩ ne
    exact move_full hg (t.matchFaces p hp q hq (fun h => ne (congrArg (composePose g) h)))

private theorem proper_across_face (t : GridTiling allFrames fullBetween T)
    (hp : T p) (hq : T q) (ne : p ≠ q) (ha : adjacent p q = true)
    (hd : determinant p.h = 1) : determinant q.h = 1 := by
  have hf := (mem_rotations_iff _).mpr hd
  have hi : (inversePose p).h ∈ rotations := (transpose_spec _ hf).1
  have u := t.move_full_grid hi
  have hr : move (inversePose p) T root := ⟨p,hp,inverse_left hf⟩
  have hx : move (inversePose p) T (relative p q) := ⟨q,hq,rfl⟩
  have eq : composePose p (relative p q) = q := undo_pose hf q
  have no : root ≠ relative p q := fun e => ne ((compose_root hf).symm.trans
    ((congrArg (composePose p) e).trans eq))
  have sep := u.separate root hr _ hx no
  have face : adjacent root (relative p q) = true := by
    apply adjacent_unmove hf
    rw [compose_root hf,eq]
    exact ha
  rw [show cells root = V by decide +kernel] at sep
  simp only [adjacent,List.any_eq_true,List.contains_iff_mem,
    show cells root = V by decide +kernel] at face
  have hrel := (mem_rotations_iff _).mpr (u.full_proper hr hx ⟨sep,face⟩)
  have hq' : (composePose p (relative p q)).h ∈ rotations :=
    rotation_product _ hf _ hrel
  rw [eq] at hq'
  exact (mem_rotations_iff _).mp hq'

private theorem reverse_face (ha : adjacent p q = true) : adjacent q p = true := by
  have neg : ∀ n ∈ normals, sub zero n ∈ normals := by decide +kernel
  obtain ⟨v,hv,n,hn,w,hw,e⟩ := (adjacent_spec _ _).mp ha
  refine (adjacent_spec _ _).mpr ⟨w,hw,_,neg _ hn,v,hv,?_⟩
  rw [e]
  generalize cell p v = x
  cases x
  simp only [twice,add,sub,zero,Vec.mk.injEq]
  omega

/-- All face neighbors have equal determinants. -/
theorem GridTiling.hand_local (t : GridTiling allFrames fullBetween T)
    (hp : T p) (hq : T q) (ne : p ≠ q) (ha : adjacent p q = true) :
    determinant p.h = determinant q.h := by
  rcases (mem_allFrames_iff _).mp (t.frame p hp) with a|a
  · exact a.trans (proper_across_face t hp hq ne ha a).symm
  rcases (mem_allFrames_iff _).mp (t.frame q hq) with b|b
  · exact (proper_across_face t hq hp ne.symm (reverse_face ha) b).trans b.symm
  · exact a.trans b.symm

/-- Every pair of chairs in a registered full-rule tiling has the same hand. -/
theorem GridTiling.common_hand (t : GridTiling allFrames fullBetween T)
    (hp : T p) (hq : T q) : determinant p.h = determinant q.h :=
  t.propagate_hand (fun _ ha _ hb => t.hand_local ha hb) hp hq

end Chair.Census
