import Chair.CensusCore

/-!
# Registered neighbors of the root (§4)

The coordinates of every occupied cell are twice its center. A full unit face
therefore separates centers by twice a coordinate unit vector. First recover the
outside ring from this condition. Then prove that the finite displacement box
loses no neighbors, and characterize the two candidate pools without using
that box in the hypotheses. This is a statement on the registered grid only.
-/

namespace Chair.Census
open Chair.Dissection Chair.Panels Chair.Contacts Chair.Rotations

/-- No shared occupied cell and at least one pair of face-adjacent cells. -/
def FaceNeighbor (p : Pose) : Prop :=
  (∀ v ∈ V, v ∉ cells p) ∧ ∃ v ∈ V, ∃ n ∈ normals, add v (twice n) ∈ cells p

private theorem ring_eq :
    ring = (V.flatMap fun v => normals.filterMap fun n =>
      if add v (twice n) ∈ V then none else some (add v (twice n))).eraseDups := by
  decide +kernel

theorem ring_nodup : ring.Nodup ∧ ring.length = 22 := by
  decide +kernel

theorem mem_ring_iff (x : Vec) :
    x ∈ ring ↔ x ∉ V ∧ ∃ v ∈ V, ∃ n ∈ normals, add v (twice n) = x := by
  rw [ring_eq]
  simp only [List.mem_eraseDups, List.mem_flatMap, List.mem_filterMap]
  constructor
  · rintro ⟨v, hv, n, hn, h⟩
    split at h
    · contradiction
    · cases h
      exact ⟨by assumption, v, hv, n, hn, rfl⟩
  · rintro ⟨hx, v, hv, n, hn, rfl⟩
    exact ⟨v, hv, n, hn, if_neg hx⟩

theorem touchesRoot_iff (p : Pose) : touchesRoot p = true ↔ FaceNeighbor p := by
  have hroot : cells root = V := by decide +kernel
  simp [touchesRoot, disjoint, hroot]
  constructor
  · rintro ⟨hd, x, hx, hr⟩
    obtain ⟨_, v, hv, n, hn, rfl⟩ := (mem_ring_iff x).mp hr
    exact ⟨hd, v, hv, n, hn, hx⟩
  · rintro ⟨hd, v, hv, n, hn, hx⟩
    exact ⟨hd, _, hx, (mem_ring_iff _).mpr ⟨fun h => hd _ h hx, v, hv, n, hn, rfl⟩⟩

private theorem coord_small (i : Int) {v : Vec} (hv : v ∈ V) :
    -1 ≤ coord i v ∧ coord i v ≤ 1 := by
  have bounds : ∀ w ∈ V, -1 ≤ w.x ∧ w.x ≤ 1 ∧ -1 ≤ w.y ∧ w.y ≤ 1 ∧
      -1 ≤ w.z ∧ w.z ≤ 1 := by decide +kernel
  have h := bounds v hv
  unfold coord
  repeat' first | split | omega

/-- Any face neighbor of the reference chair has box center in [-2,2]³. -/
theorem displacement_bound {p : Pose} (h : FaceNeighbor p) :
    -2 ≤ p.d.x ∧ p.d.x ≤ 2 ∧ -2 ≤ p.d.y ∧ p.d.y ≤ 2 ∧ -2 ≤ p.d.z ∧ p.d.z ≤ 2 := by
  have bounds : ∀ w ∈ ring, -3 ≤ w.x ∧ w.x ≤ 3 ∧ -3 ≤ w.y ∧ w.y ≤ 3 ∧
      -3 ≤ w.z ∧ w.z ≤ 3 := by decide +kernel
  have hx := (touchesRoot_iff p).mpr h
  simp only [touchesRoot, Bool.and_eq_true, List.any_eq_true, List.contains_iff_mem] at hx
  obtain ⟨x, hxc, hxr⟩ := hx.2
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hxc
  have hb := bounds _ hxr
  simp only [cell, add, twice, act] at hb
  have hx' := coord_small p.h.x hv
  have hy' := coord_small p.h.y hv
  have hz' := coord_small p.h.z hv
  omega

private theorem off_index {i : Int} (hi : i ∉ [1,-1,2,-2,3,-3]) (v : Vec) :
    coord i v = 0 := by
  simp at hi
  simp [coord, hi]

private theorem rows_of_det {h : Vec} (hdet : determinant h ≠ 0) : h ∈ rows := by
  have hx : h.x ∈ [1,-1,2,-2,3,-3] := by
    apply Classical.byContradiction
    intro hc
    exact hdet (by simp [determinant, act, off_index hc])
  have hy : h.y ∈ [1,-1,2,-2,3,-3] := by
    apply Classical.byContradiction
    intro hc
    exact hdet (by simp [determinant, act, off_index hc])
  have hz : h.z ∈ [1,-1,2,-2,3,-3] := by
    apply Classical.byContradiction
    intro hc
    exact hdet (by simp [determinant, act, off_index hc])
  simp only [rows, List.mem_flatMap, List.mem_map]
  exact ⟨_, hx, _, hy, _, hz, rfl⟩

theorem mem_allFrames_iff (h : Vec) :
    h ∈ allFrames ↔ determinant h = 1 ∨ determinant h = -1 := by
  simp only [allFrames, List.mem_filter, Bool.or_eq_true, beq_iff_eq]
  exact ⟨And.right, fun hd => ⟨rows_of_det (by omega), hd⟩⟩

theorem mem_rotations_iff (h : Vec) : h ∈ rotations ↔ determinant h = 1 := by
  simp only [rotations, List.mem_filter, beq_iff_eq]
  exact ⟨And.right, fun hd => ⟨rows_of_det (by omega), hd⟩⟩

private theorem mem_shifts {x : Int} (lo : -2 ≤ x) (hi : x ≤ 2) : x ∈ shifts := by
  simp [shifts]
  omega

theorem mem_touchingFor_iff (p : Pose) (h : Vec) :
    p ∈ touchingFor h ↔ p.h = h ∧ FaceNeighbor p := by
  simp only [touchingFor, List.mem_filter, placements, List.mem_flatMap,
    List.mem_singleton, List.mem_map, touchesRoot_iff]
  constructor
  · rintro ⟨⟨_, rfl, _, _, _, _, _, _, rfl⟩, hn⟩
    exact ⟨rfl, hn⟩
  · rintro ⟨rfl, hn⟩
    obtain ⟨xl, xu, yl, yu, zl, zu⟩ := displacement_bound hn
    exact ⟨⟨_, rfl, _, mem_shifts xl xu, _, mem_shifts yl yu, _, mem_shifts zl zu, rfl⟩, hn⟩

theorem mem_fullTouching_iff (p : Pose) :
    p ∈ fullTouching ↔ (determinant p.h = 1 ∨ determinant p.h = -1) ∧ FaceNeighbor p := by
  simp only [fullTouching, List.mem_flatMap, mem_touchingFor_iff]
  constructor
  · rintro ⟨_, he, rfl, hn⟩
    exact ⟨(mem_allFrames_iff _).mp he, hn⟩
  · rintro ⟨he, hn⟩
    exact ⟨_, (mem_allFrames_iff _).mpr he, rfl, hn⟩

theorem mem_binaryTouching_iff (p : Pose) :
    p ∈ binaryTouching ↔ determinant p.h = 1 ∧ FaceNeighbor p := by
  simp only [binaryTouching, List.mem_flatMap, mem_touchingFor_iff]
  constructor
  · rintro ⟨_, he, rfl, hn⟩
    exact ⟨(mem_rotations_iff _).mp he, hn⟩
  · rintro ⟨he, hn⟩
    exact ⟨_, (mem_rotations_iff _).mpr he, rfl, hn⟩

theorem fullBetween_root (p : Pose) : fullBetween root p = fullMatch p := by
  rfl

theorem mem_fullPool_iff (p : Pose) :
    p ∈ fullPool ↔ (determinant p.h = 1 ∨ determinant p.h = -1) ∧
      FaceNeighbor p ∧ fullMatch p = true := by
  simp only [fullPool, fullFor, List.mem_flatMap, List.mem_filter, mem_touchingFor_iff,
    fullBetween_root]
  constructor
  · rintro ⟨_, he, ⟨rfl, hn⟩, hm⟩
    exact ⟨(mem_allFrames_iff _).mp he, hn, hm⟩
  · rintro ⟨he, hn, hm⟩
    exact ⟨_, (mem_allFrames_iff _).mpr he, ⟨rfl, hn⟩, hm⟩

theorem mem_binaryPool_iff (p : Pose) :
    p ∈ binaryPool ↔ determinant p.h = 1 ∧ FaceNeighbor p ∧ binaryBetween root p = true := by
  simp only [binaryPool, binaryFor, List.mem_flatMap, List.mem_filter, mem_touchingFor_iff]
  constructor
  · rintro ⟨_, he, ⟨rfl, hn⟩, hm⟩
    exact ⟨(mem_rotations_iff _).mp he, hn, hm⟩
  · rintro ⟨he, hn, hm⟩
    exact ⟨_, (mem_rotations_iff _).mpr he, ⟨rfl, hn⟩, hm⟩

private theorem face_index {p : Pose} {f : Face} (hf : f ∈ place p) :
    f.num ∈ indices := by
  obtain ⟨⟨⟨v,n⟩, i⟩, hi, rfl⟩ := List.mem_map.mp hf
  exact List.mem_map.mpr ⟨_, hi, rfl⟩

theorem across_indices {p q : Pose} {e : Nat × Nat} (he : e ∈ across p q) :
    e.1 ∈ indices ∧ e.2 ∈ indices := by
  obtain ⟨f, hf, h⟩ := List.mem_flatMap.mp he
  obtain ⟨g, hg, eq⟩ := List.mem_filterMap.mp h
  split at eq
  · cases eq
    exact ⟨face_index hf, face_index hg⟩
  · contradiction

/-- The two marks on a shared panel agree exactly when the printed
depth labels agree. The default labels for invalid indices are never used. -/
theorem binaryBetween_iff_depth (p q : Pose) :
    binaryBetween p q = true ↔ ∀ e ∈ across p q, depth e.1 = depth e.2 := by
  simp only [binaryBetween, List.all_eq_true, beq_iff_eq]
  apply forall_congr'
  intro e
  apply forall_congr'
  intro he
  obtain ⟨hi, hj⟩ := across_indices he
  have hd := panel_data.2.2.2.2.1
  rw [(hd _ hi).2, (hd _ hj).2]
  cases marc : marked e.1 <;> cases mark : marked e.2 <;> decide

theorem fullBetween_implies_binaryBetween {p q : Pose} (h : fullBetween p q = true) :
    binaryBetween p q = true := by
  rw [binaryBetween_iff_depth]
  intro e he
  have hm := List.all_eq_true.mp h e he
  exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp hm).1

theorem proper_full_mem_binary {p : Pose} (hp : p ∈ fullPool) (hd : determinant p.h = 1) :
    p ∈ binaryPool := by
  obtain ⟨_, hn, hm⟩ := (mem_fullPool_iff _).mp hp
  exact (mem_binaryPool_iff _).mpr ⟨hd, hn, fullBetween_implies_binaryBetween hm⟩

private theorem coord_add (i : Int) (v w : Vec) :
    coord i (add v w) = coord i v + coord i w := by
  unfold coord
  simp only [add]
  repeat' first | split | omega

private theorem cell_add (p : Pose) (v n : Vec) :
    cell p (add v n) = add (cell p v) (act p.h n) := by
  simp only [cell, act, coord_add]
  simp only [add, Int.add_assoc]

private theorem mem_panel_iff (v n : Vec) :
    (∃ i, ((v,n),i) ∈ panels.zipIdx 1) ↔
      v ∈ V ∧ n ∈ normals ∧ add v (twice n) ∉ V := by
  have hmap : (panels.zipIdx 1).map Prod.fst = panels := by decide +kernel
  have index : (∃ i, ((v,n),i) ∈ panels.zipIdx 1) ↔ (v,n) ∈ panels := by
    rw [← hmap]
    simp only [List.mem_map]
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨_, hi, rfl⟩
    · rintro ⟨⟨e,i⟩, hi, he⟩
      cases he
      exact ⟨i, hi⟩
  rw [index]
  simp only [panels, List.mem_flatMap, List.mem_filterMap]
  constructor
  · rintro ⟨w, hw, m, hm, he⟩
    split at he
    · contradiction
    · cases he
      exact ⟨hw, hm, by assumption⟩
  · rintro ⟨hv, hn, he⟩
    exact ⟨v, hv, n, hn, if_neg he⟩

private theorem vec_eq (a b : Vec) : a = b ↔ a.x = b.x ∧ a.y = b.y ∧ a.z = b.z := by
  cases a
  cases b
  simp only [Vec.mk.injEq]

/-- The panel comparison identifies exactly the indexed pairs with opposing
normals and the required unit step between their occupied cells. -/
theorem mem_across_iff (p q : Pose) (i j : Nat) :
    (i,j) ∈ across p q ↔ ∃ v n w m,
      ((v,n),i) ∈ panels.zipIdx 1 ∧ ((w,m),j) ∈ panels.zipIdx 1 ∧
      add (act p.h n) (act q.h m) = zero ∧
      cell q w = add (cell p v) (twice (act p.h n)) := by
  simp only [across, List.mem_flatMap, List.mem_filterMap]
  constructor
  · rintro ⟨f, hf, g, hg, he⟩
    obtain ⟨⟨⟨v,n⟩, a⟩, ha, rfl⟩ := List.mem_map.mp hf
    obtain ⟨⟨⟨w,m⟩, b⟩, hb, rfl⟩ := List.mem_map.mp hg
    simp only at he
    split at he
    · rename_i eq
      cases he
      refine ⟨v,n,w,m,ha,hb,eq.2,?_⟩
      simp only [cell_add] at eq
      simp only [vec_eq, add, twice] at eq ⊢
      omega
    · contradiction
  · rintro ⟨v,n,w,m,ha,hb,hop,hstep⟩
    refine ⟨_, List.mem_map.mpr ⟨_, ha, rfl⟩, _, List.mem_map.mpr ⟨_, hb, rfl⟩, ?_⟩
    simp only
    apply if_pos
    refine ⟨?_, hop⟩
    simp only [cell_add]
    simp only [vec_eq, add, zero, twice] at hop hstep ⊢
    omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 5000 in
private theorem opposite_normals :
    ∀ h ∈ allFrames, ∀ n ∈ normals, ∃ m ∈ normals, add n (act h m) = zero := by
  decide +kernel

/-- For disjoint registered chairs the panel matcher detects face adjacency.
Every occupied neighbor across a face supplies a pair of panel indices. -/
theorem across_root_iff {p : Pose} (hf : p.h ∈ allFrames) (hd : ∀ v ∈ V, v ∉ cells p) :
    (∃ i j, (i,j) ∈ across root p) ↔ FaceNeighbor p := by
  constructor
  · rintro ⟨i,j,h⟩
    obtain ⟨v,n,w,m,ha,hb,_,he⟩ := (mem_across_iff _ _ _ _).mp h
    obtain ⟨hv,hn,_⟩ := (mem_panel_iff v n).mp ⟨i,ha⟩
    have hw := ((mem_panel_iff w m).mp ⟨j,hb⟩).1
    refine ⟨hd,v,hv,n,hn,List.mem_map.mpr ⟨w,hw,?_⟩⟩
    simpa [root, cell, act, coord, add, twice] using he
  · rintro ⟨_,v,hv,n,hn,hu⟩
    obtain ⟨i,ha⟩ := (mem_panel_iff v n).mpr ⟨hv,hn,fun h => hd _ h hu⟩
    obtain ⟨w,hw,he⟩ := List.mem_map.mp hu
    obtain ⟨m,hm,hop⟩ := opposite_normals p.h hf n hn
    have hback : cell p (add w (twice m)) = v := by
      rw [cell_add, he]
      have hdouble : act p.h (twice m) = twice (act p.h m) := by
        simp only [twice, act, coord_add]
        rfl
      rw [hdouble]
      simp only [vec_eq, add, twice, zero] at hop ⊢
      omega
    have hout : add w (twice m) ∉ V := fun h => hd v hv (List.mem_map.mpr ⟨_,h,hback⟩)
    obtain ⟨j,hb⟩ := (mem_panel_iff w m).mpr ⟨hw,hm,hout⟩
    refine ⟨i,j,(mem_across_iff _ _ _ _).mpr ⟨v,n,w,m,ha,hb,hop,?_⟩⟩
    simpa [root, cell, act, coord, add, twice] using he

end Chair.Census
