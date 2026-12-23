import Chair.Neighbor
import Chair.Unique

/-!
# From a registered tiling to a shell at the origin (§4)

A tiling is any predicate on lattice poses. There is no periodicity,
finite-support assumption or a priori bound on the centers. The finiteness
and extent of the actual set of neighbors are consequences of the grid
conditions. Doubled cell centers are precisely the triples of odd integers.
-/

namespace Chair.Census
open Chair.Dissection Chair.Panels Chair.Contacts Chair.Rotations

def Site (x : Vec) : Prop :=
  x.x % 2 = 1 ∧ x.y % 2 = 1 ∧ x.z % 2 = 1

/-- Discrete tilings in a fixed frame, before choosing a root. -/
structure GridTiling (frames : List Vec) (rule : Pose → Pose → Bool)
    (T : Pose → Prop) : Prop where
  frame : ∀ p, T p → p.h ∈ frames
  cover : ∀ x, Site x → ∃ p, T p ∧ x ∈ cells p
  separate : ∀ p, T p → ∀ q, T q → p ≠ q → ∀ x ∈ cells p, x ∉ cells q
  matchFaces : ∀ p, T p → ∀ q, T q → p ≠ q → rule p q = true

private theorem outside : ∀ x ∈ ring, Site x ∧ x ∉ cells root := by
  unfold Site
  decide +kernel

variable {T : Pose → Prop} {frames : List Vec} {rule : Pose → Pose → Bool}
    {pool : List Pose}

/-- Registered neighbors are read off from a finite shell. The chosen
subset of a finite pool need not be computable from the tiling. -/
theorem GridTiling.shell (h : GridTiling frames rule T) (hr : T root)
    (hn : pool.Nodup)
    (hp : ∀ p, p ∈ pool ↔ p.h ∈ frames ∧ FaceNeighbor p ∧ rule root p = true) :
    ∃ s ∈ search ring.length rule ring pool,
      ∀ p, p ∈ s ↔ T p ∧ FaceNeighbor p := by
  classical
  let S := pool.filter (fun p => decide (T p))
  have hroot : cells root = V := by decide +kernel
  have mem (p) : p ∈ S ↔ T p ∧ FaceNeighbor p := by
    simp only [S, List.mem_filter, decide_eq_true_eq, hp]
    constructor
    · rintro ⟨⟨_, hf, _⟩, ht⟩
      exact ⟨ht, hf⟩
    · rintro ⟨ht, hf⟩
      have hne : root ≠ p := by
        rintro rfl
        have hV : (⟨-1,-1,-1⟩ : Vec) ∈ V := by decide
        exact hf.1 _ hV (hroot.symm ▸ hV)
      exact ⟨⟨h.frame _ ht, hf, h.matchFaces _ hr _ ht hne⟩, ht⟩
  have valid : Covers.Cover cells (fun p q => rule p q = true) ring pool S := by
    constructor
    · exact fun p hmem => (List.mem_filter.mp hmem).1
    · intro p hmem
      obtain ⟨_,hd,v,hv,n,hn',hx⟩ := (mem p).mp hmem
      exact ⟨_, (mem_ring_iff _).mpr ⟨fun hv' => hd _ hv' hx,v,hv,n,hn',rfl⟩,hx⟩
    · intro x hx
      obtain ⟨p,ht,hx'⟩ := h.cover x (outside x hx).1
      have hne : root ≠ p := fun e => (outside x hx).2 (e.symm ▸ hx')
      obtain ⟨_, v, hv, n, hn', rfl⟩ := (mem_ring_iff _).mp hx
      have hd := h.separate root hr p ht hne
      rw [hroot] at hd
      exact ⟨p,(mem p).mpr ⟨ht,hd,v,hv,n,hn',hx'⟩,hx'⟩
    · have nd : S.Nodup := hn.sublist List.filter_sublist
      apply List.Pairwise.imp_of_mem _ nd
      intro p q ha hb hne
      have a := ((mem p).mp ha).1
      have b := ((mem q).mp hb).1
      exact ⟨h.matchFaces p a q b hne,h.matchFaces q b p a (Ne.symm hne),
        h.separate p a q b hne⟩
  obtain ⟨s, hs, he⟩ := (search_spec (Nat.le_refl _)).mp valid
  exact ⟨s,hs,fun p => he.mem_iff.symm.trans (mem p)⟩

theorem GridTiling.full_shell (h : GridTiling allFrames fullBetween T) (hr : T root) :
    ∃ s ∈ fullShells, ∀ p, p ∈ s ↔ T p ∧ FaceNeighbor p := by
  apply h.shell hr fullPool_nodup
  intro p
  rw [mem_fullPool_iff, mem_allFrames_iff, fullBetween_root]

theorem GridTiling.binary_shell (h : GridTiling rotations binaryBetween T) (hr : T root) :
    ∃ s ∈ binaryShells, ∀ p, p ∈ s ↔ T p ∧ FaceNeighbor p := by
  apply h.shell hr binaryPool_nodup
  intro p
  rw [mem_binaryPool_iff, mem_rotations_iff]

end Chair.Census
