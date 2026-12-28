import Chair.BallPacking

/-!
# From local recognition of P to a binary tiling

Here the input is a nonempty part of a tiling on the even grid, with
one legal witness per ring site at each tile in that part. No global
coverage, separation of logical blocks, or other contacts are assumed.
-/
namespace Chair.BallPacking
open Chair.Dissection Chair.Contacts Chair.Rotations Chair.Census
open Chair.BallSteps (paper)

set_option maxRecDepth 20000
set_option maxHeartbeats 20000000 in
private theorem common : ∀ v ∈ V, ∀ w ∈ V, ∀ r ∈ rotations, ∃ s ∈ corners,
    add (twice v) (act r s) ∈ paper.map small ∧
    add (twice w) s ∈ paper.map small := by
  decide +kernel

private theorem split_block (p : Pose) (v s : Vec) :
    atSite p (add (twice v) s) = add (twice (cell p v)) (act p.h s) := by
  simp only [atSite,doubled,cell,twice,act_add]
  simp only [add,Vec.mk.injEq]
  omega

variable {p q : Pose} {T : Pose → Prop}

/-- If two restored blocks overlap, their retained cubes already overlap. -/
theorem restored_overlap (hp : p.h ∈ rotations) (hq : q.h ∈ rotations)
    {x : Vec} (a : x ∈ cells p) (b : x ∈ cells q) :
    ∃ y, after p y ∧ after q y := by
  obtain ⟨v,hv,ev⟩ := List.mem_map.mp a
  obtain ⟨w,hw,ew⟩ := List.mem_map.mp b
  let r := act (transposeFrame p.h) q.h
  have hr := rotation_product _ (transpose_spec _ hp).1 _ hq
  obtain ⟨s,_,l,m⟩ := common v hv w hw _ hr
  obtain ⟨i,hi,ei⟩ := List.mem_map.mp l
  obtain ⟨j,hj,ej⟩ := List.mem_map.mp m
  refine ⟨_,⟨i,hi,rfl⟩,j,hj,?_⟩
  have e : act p.h r = q.h := by
    rw [show r = act (transposeFrame p.h) q.h from rfl,← act_compose,(transpose_spec _ hp).2.2.1]
    simp [act,identity,coord]
  rw [ei,ej,split_block,split_block,ev,ew,← act_compose p.h r,e]

def RingOwners (T : Pose → Prop) : Prop :=
  ∀ p, T p → ∀ x ∈ ring, ∃ r ∈ ordinary ++ exceptional,
    x ∈ cells r ∧ T (composePose p r)

private theorem lift_mem (p : Pose) {r : Pose} {x : Vec} (h : x ∈ cells r) :
    cell p x ∈ cells (composePose p r) := by
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
  exact List.mem_map.mpr ⟨_,hv,compose_cell p r v⟩


private theorem agrees : ∀ r ∈ ordinary ++ exceptional, binaryBetween root r := by
  decide +kernel

theorem restore (ne : ∃ p, T p) (fr : ∀ p, T p → p.h ∈ rotations)
    (sep : ∀ p, T p → ∀ q, T q → ∀ y, after p y → after q y → p = q)
    (get : RingOwners T) : GridTiling rotations binaryBetween T := by
  have apart : ∀ p, T p → ∀ q, T q → p ≠ q → ∀ x ∈ cells p, x ∉ cells q := by
    intro p hp q hq pq x hx hy
    obtain ⟨y,a,b⟩ := restored_overlap (fr p hp) (fr q hq) hx hy
    exact pq (sep p hp q hq y a b)
  have guarantee : Guaranteed T ring := by
    intro p hp x hx
    obtain ⟨r,_,m,n⟩ := get p hp x hx
    exact ⟨_,n,lift_mem _ m⟩
  have pack : Packing T := by
    refine ⟨fr,apart,?_⟩
    intro p hp q hq diff
    have fp := fr p hp
    let u := relative p q
    have fu : u.h ∈ rotations := rotation_product _ (transpose_spec _ fp).1 _ (fr q hq)
    have signed := (mem_allFrames_iff _).mpr (.inl ((mem_rotations_iff _).mp fu))
    have eq : composePose p u = q := undo_pose fp q
    have dis : ∀ v ∈ V, v ∉ cells u := by
      intro v hv m
      exact apart p hp q hq diff _ (List.mem_map.mpr ⟨v,hv,rfl⟩)
        (eq ▸ lift_mem p m)
    have change := binary_move_eq (g := p) fp root u
    rw [compose_root fp,eq] at change
    rw [change]
    apply (binaryBetween_iff_depth _ _).mpr
    rintro ⟨i,j⟩ h
    obtain ⟨_,v,hv,n,hn,m⟩ := (across_root_iff signed dis).mp ⟨i,j,h⟩
    have hx := (mem_ring_iff _).mpr ⟨fun a => dis _ a m,v,hv,n,hn,rfl⟩
    obtain ⟨r,hr,mr,tr⟩ := get p hp _ hx
    have same : composePose p r = q := by
      apply Classical.byContradiction
      intro hne
      exact apart _ tr _ hq hne _ (lift_mem p mr) (eq ▸ lift_mem p m)
    have ru : r = u := (pose_cancel fp r).symm.trans
      ((congrArg (composePose (inversePose p)) (same.trans eq.symm)).trans (pose_cancel fp u))
    exact (binaryBetween_iff_depth _ _).mp (agrees u (ru ▸ hr)) _ h
  obtain ⟨p,hp⟩ := ne
  have hx : cell p ⟨-1,-1,-1⟩ ∈ cells p := List.mem_map.mpr ⟨_,by decide,rfl⟩
  have hs := site_of_mem (fr _ hp) hx
  refine ⟨fr,?_,apart,pack.matchFaces⟩
  intro y hy
  apply axial_closure (pack.neighbor guarantee) (show Occupied T _ from ⟨p,hp,hx⟩)
  unfold Site at hs hy
  unfold SameParity
  omega

end Chair.BallPacking
