import Chair.Registered
import Chair.Equivariance

/-!
# Reversal at a neighboring chair (§4)

In a registered binary tiling, express everything in a neighboring chair's
coordinates. The old root occurs in the new shell with the inverse pose.
This justifies deleting shells that fail the reversal test, without
assuming the survivors can all be extended to tilings.
-/

namespace Chair.Census
open Chair.Dissection Chair.Panels Chair.Contacts Chair.Rotations

/-- Move all poses by the same rigid motion. -/
def move (g : Pose) (T : Pose → Prop) (q : Pose) : Prop :=
  ∃ p, T p ∧ composePose g p = q

private theorem mem_image {g p : Pose} {x : Vec} :
    x ∈ cells (composePose g p) ↔ ∃ v ∈ cells p, cell g v = x := by
  simp only [cells, List.mem_map, compose_cell]
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact ⟨_, ⟨a,ha,rfl⟩, rfl⟩
  · rintro ⟨_, ⟨a,ha,rfl⟩, rfl⟩
    exact ⟨a,ha,rfl⟩

private theorem site_coord {r x : Vec} (hr : r ∈ rotations) (hx : Site x) :
    Site (act r x) := by
  have one (i : Int) (hi : i ∈ [1,-1,2,-2,3,-3]) : coord i x % 2 = 1 := by
    unfold Site at hx
    simp at hi
    rcases hi with (rfl|rfl|rfl|rfl|rfl|rfl) <;> simp [coord] <;> omega
  have hm := (List.mem_filter.mp hr).1
  simp only [rows, List.mem_flatMap, List.mem_map] at hm
  obtain ⟨a,ha,b,hb,c,hc,rfl⟩ := hm
  exact ⟨one a ha,one b hb,one c hc⟩

private theorem cell_onto {g : Pose} (hg : g.h ∈ rotations) {x : Vec} (hx : Site x) :
    ∃ y, Site y ∧ cell g y = x := by
  let w := sub x (twice g.d)
  have hw : Site w := by
    simp only [w, Site, sub, twice, add] at hx ⊢
    omega
  refine ⟨act (transposeFrame g.h) w, site_coord (transpose_spec _ hg).1 hw, ?_⟩
  rw [cell, ← act_compose, (transpose_spec _ hg).2.2.1]
  change add (twice g.d) (sub x (twice g.d)) = x
  cases x
  simp only [add, sub, Vec.mk.injEq]
  omega

theorem GridTiling.move_binary_grid {T : Pose → Prop} (t : GridTiling rotations binaryBetween T)
    {g : Pose} (hg : g.h ∈ rotations) : GridTiling rotations binaryBetween (move g T) := by
  constructor
  · rintro _ ⟨p,hp,rfl⟩
    exact rotation_product _ hg _ (t.frame p hp)
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := cell_onto hg hx
    obtain ⟨p,hp,hy'⟩ := t.cover _ hy
    exact ⟨_,⟨p,hp,rfl⟩,mem_image.mpr ⟨_,hy',rfl⟩⟩
  · rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩ hne x hx hx'
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨v,hv,he⟩ := mem_image.mp hx'
    exact t.separate p hp q hq (fun e => hne (congrArg (composePose g) e))
      u hu (cell_inj hg he ▸ hv)
  · rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩ hne
    exact move_binary hg (t.matchFaces p hp q hq (fun e => hne (congrArg (composePose g) e)))

private theorem undo_cell {p : Pose} (hp : p.h ∈ rotations) (x : Vec) :
    cell (inversePose p) (cell p x) = x := by
  rw [← compose_cell, inverse_left hp]
  simp [cell, root, add, twice, act, coord]

/-- Face contact is mutual when viewed in the two respective frames. -/
theorem FaceNeighbor.inverse {p : Pose} (h : FaceNeighbor p) (hp : p.h ∈ rotations) :
    FaceNeighbor (inversePose p) := by
  have hi : (inversePose p).h ∈ rotations := (transpose_spec _ hp).1
  constructor
  · intro x hx hm
    obtain ⟨v,hv,he⟩ := List.mem_map.mp hm
    exact h.1 v hv (List.mem_map.mpr ⟨x,hx,cell_inj hi ((undo_cell hp x).trans he.symm)⟩)
  · obtain ⟨v,hv,n,hn,hm⟩ := h.2
    obtain ⟨w,hw,he⟩ := List.mem_map.mp hm
    have eq := undo_cell hp w
    rw [he] at eq
    refine ⟨w,hw,_,(transpose_spec _ hp).2.2.2 n hn,List.mem_map.mpr ⟨v,hv,?_⟩⟩
    change cell (inversePose p) v = add w (twice (sub zero (act (inversePose p).h n)))
    rw [← eq]
    simp only [cell, twice, act_add]
    simp only [add, sub, zero, Vec.mk.injEq]
    omega

/-- A directed pose must have an inverse somewhere in the unfiltered
output. Its witness may be a different shell. -/
theorem GridTiling.inverse_used {T : Pose → Prop} (t : GridTiling rotations binaryBetween T)
    (hr : T root) {p : Pose} (ht : T p) (hf : FaceNeighbor p) :
    inversePose p ∈ used binaryShells := by
  have hp := t.frame p ht
  have hi : (inversePose p).h ∈ rotations := (transpose_spec _ hp).1
  have h := t.move_binary_grid hi
  have hroot : move (inversePose p) T root := ⟨p,ht,inverse_left hp⟩
  obtain ⟨s,hs,hm⟩ := h.binary_shell hroot
  exact List.mem_eraseDups.mpr (List.mem_flatten.mpr
    ⟨s,hs,(hm _).mpr ⟨⟨root,hr,compose_root hi⟩,hf.inverse hp⟩⟩)

/-- The reversal filter of Lemma 1. The list of inverse witnesses is
computed once from the original, unfiltered shells. -/
def retained (ss : List (List Pose)) : List (List Pose) :=
  let seen := used ss
  ss.filter fun s => s.all fun p => seen.contains (inversePose p)

/-- Every registered binary tiling containing the root has its exact
neighborhood represented in the retained list. -/
theorem GridTiling.retained_shell {T : Pose → Prop} (t : GridTiling rotations binaryBetween T)
    (hr : T root) :
    ∃ s ∈ retained binaryShells, ∀ p, p ∈ s ↔ T p ∧ FaceNeighbor p := by
  obtain ⟨s,hs,hm⟩ := t.binary_shell hr
  refine ⟨s, List.mem_filter.mpr ⟨hs,List.all_eq_true.mpr ?_⟩,hm⟩
  intro p hx
  obtain ⟨ht,hf⟩ := (hm p).mp hx
  exact List.contains_iff_mem.mpr (t.inverse_used hr ht hf)

end Chair.Census
