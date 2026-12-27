import Chair.ShellTypes

/-!
# The hole of the root and the core shell

In doubled coordinates the hole at the root has center (1,1,1).
The displacement restriction on a classified shell fixes the center of
its owner. Conversely, the seven prescribed partners force the core case
because in an outer shell the root fills at most one other chair's hole.
-/

namespace Chair.Census
open Chair.Dissection Chair.Panels Chair.Contacts Chair.Rotations

variable {T : Pose → Prop} {s : List Pose}

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
private theorem hole_positions :
    ∀ d ∈ axialSteps ++ corners, ∀ h ∈ rotations,
      ones ∈ cells ⟨h,d⟩ → d = ones := by
  decide +kernel

/-- A tile covering the missing corner meets the root along a face. -/
theorem GridTiling.hole_neighbor (t : GridTiling rotations binaryBetween T)
    (hr : T root) {p : Pose} (hp : T p) (hx : ones ∈ cells p) : FaceNeighbor p := by
  have hn : root ≠ p := by
    intro e
    exact (show ones ∉ cells root by decide +kernel) (e.symm ▸ hx)
  have hd := t.separate root hr p hp hn
  rw [show cells root = V by decide +kernel] at hd
  obtain ⟨_,v,hv,n,hn',he⟩ := (mem_ring_iff ones).mp (by decide +kernel)
  exact ⟨hd,v,hv,n,hn',he.symm ▸ hx⟩

theorem GridTiling.hole_displacement (t : GridTiling rotations binaryBetween T)
    (hr : T root) (hs : Classified s) (hm : ∀ q, q ∈ s ↔ T q ∧ FaceNeighbor q)
    {p : Pose} (hp : T p) (hx : ones ∈ cells p) : p.d = ones := by
  have hm' := (hm p).mpr ⟨hp,t.hole_neighbor hr hp hx⟩
  exact hole_positions _ (List.mem_append.mpr (hs.2.1 p hm')) _ (t.frame p hp) hx

theorem GridTiling.hole_owner (t : GridTiling rotations binaryBetween T)
    (hr : T root) (hs : Classified s) (hm : ∀ q, q ∈ s ↔ T q ∧ FaceNeighbor q) :
    ∃ p, T p ∧ ones ∈ cells p ∧ p.d = ones ∧ ∀ q, T q → ones ∈ cells q → q = p := by
  obtain ⟨p,hp,hx⟩ := t.cover ones (by unfold Site; decide)
  refine ⟨p,hp,hx,t.hole_displacement hr hs hm hp hx,?_⟩
  intro q hq hy
  exact Classical.byContradiction fun e => t.separate q hq p hp e ones hy hx

/-- Every prescribed partner has its missing cell occupied by the root. -/
theorem partner_hole : ∀ p ∈ K.erase root, cell p ones ∈ V := by
  decide +kernel

theorem Classified.core_of_partners (hs : Classified s)
    (ha : ∀ p ∈ K.erase root, p ∈ s) : shellSignature s = (0,8,7) := by
  rcases hs.2.2 with ⟨sig,_,_⟩ | ⟨sig,_,_⟩
  · have mem (p) (hp : p ∈ K.erase root) : p ∈ s.filter fillsHole :=
      List.mem_filter.mpr ⟨ha p hp,List.contains_iff_mem.mpr (partner_hole p hp)⟩
    obtain ⟨p,hp,q,hq,ne⟩ : ∃ p ∈ K.erase root, ∃ q ∈ K.erase root, p ≠ q := by
      decide +kernel
    have ht : (s.filter fillsHole).length ≤ 1 := by
      change (shellSignature s).2.2 ≤ 1
      rcases sig with sig | sig <;> rw [sig] <;> decide
    have a := mem p hp
    have b := mem q hq
    generalize s.filter fillsHole = xs at ht a b
    match xs with
    | [] => contradiction
    | [_] =>
      simp only [List.mem_singleton] at a b
      exact False.elim (ne (a.trans b.symm))
    | _ :: _ :: _ => simp at ht
  · exact sig

/-- Every noncentral child actually touches the central chair. -/
theorem partner_neighbor : ∀ p ∈ K.erase root, FaceNeighbor p := by
  have ht : ∀ p ∈ K.erase root, touchesRoot p = true := by decide +kernel
  exact fun p hp => (touchesRoot_iff p).mp (ht p hp)

/-- At a registered root, the core signature is equivalent to the presence
of the entire prescribed eight-chair group. -/
theorem Classified.core_iff_group (hs : Classified s) (hr : T root)
    (hm : ∀ q, q ∈ s ↔ T q ∧ FaceNeighbor q) :
    shellSignature s = (0,8,7) ↔ ∀ p ∈ K, T p := by
  constructor
  · intro sig p hp
    by_cases e : p = root
    · exact e.symm ▸ hr
    have hm' := (hs.core_partners sig).mem_iff.mpr ((List.mem_erase_of_ne e).mpr hp)
    exact ((hm p).mp (List.mem_filter.mp hm').1).1
  · intro group
    apply hs.core_of_partners
    intro p hp
    exact (hm p).mpr ⟨group p (List.mem_of_mem_erase hp),partner_neighbor p hp⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
private theorem beside_hole :
    ∀ h ∈ rotations, ∃ w ∈ V, ∃ n ∈ normals, act h w = add (act h ones) (twice n) := by
  decide +kernel

/-- The root meets every chair whose hole it occupies. -/
theorem GridTiling.filled_neighbor (t : GridTiling rotations binaryBetween T)
    (hr : T root) {p : Pose} (hp : T p) (hx : cell p ones ∈ V) : FaceNeighbor p := by
  have hn : root ≠ p := by
    intro e
    exact (show cell root ones ∉ V by decide +kernel) (e.symm ▸ hx)
  have hd := t.separate root hr p hp hn
  rw [show cells root = V by decide +kernel] at hd
  obtain ⟨w,hw,n,hn',e⟩ := beside_hole p.h (t.frame p hp)
  refine ⟨hd,cell p ones,hx,n,hn',List.mem_map.mpr ⟨w,hw,?_⟩⟩
  rw [cell, e, cell]
  simp only [add, Int.add_assoc]

end Chair.Census
