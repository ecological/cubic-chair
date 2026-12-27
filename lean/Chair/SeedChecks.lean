import Chair.SeedDefs

/-!
# Ordinary contacts are closed under inflation (§6)

If two cells share a face, their chairs' box centers differ by at most
two grid units on the normal axis and at most one on each tangent axis.
Checking this necessary condition instead of searching pairs of cells
covers every possible contact. In the two finite tables below even this
larger set of candidates consists entirely of ordinary relative poses.
-/

namespace Chair.Census
open Chair.Dissection Chair.Contacts Chair.Panels Chair.Rotations

private def near (p q : Pose) : Bool :=
  let w := sub q.d p.d
  let x := w.x.natAbs
  let y := w.y.natAbs
  let z := w.z.natAbs
  x ≤ 2 && y ≤ 2 && z ≤ 2 && x+y ≤ 3 && x+z ≤ 3 && y+z ≤ 3

private theorem small_offset (r : Vec) {v : Vec} (hv : v ∈ V) :
    -1 ≤ (act r v).x ∧ (act r v).x ≤ 1 ∧
    -1 ≤ (act r v).y ∧ (act r v).y ≤ 1 ∧
    -1 ≤ (act r v).z ∧ (act r v).z ≤ 1 := by
  have bounds : ∀ u ∈ V, -1 ≤ u.x ∧ u.x ≤ 1 ∧ -1 ≤ u.y ∧ u.y ≤ 1 ∧
      -1 ≤ u.z ∧ u.z ≤ 1 := by decide +kernel
  have h := bounds v hv
  have one (i : Int) : -1 ≤ coord i v ∧ coord i v ≤ 1 := by
    unfold coord
    repeat' first | split | omega
  exact ⟨(one _).1,(one _).2,(one _).1,(one _).2,one _⟩

private theorem near_of_adjacent {p q : Pose} (h : adjacent p q = true) : near p q = true := by
  simp only [adjacent, List.any_eq_true, List.contains_iff_mem, cells, List.mem_map] at h
  obtain ⟨_,⟨v,hv,rfl⟩,n,hn,w,hw,e⟩ := h
  have hv' := small_offset p.h hv
  have hw' := small_offset q.h hw
  simp only [near, sub, Bool.and_eq_true, decide_eq_true_eq]
  simp only [normals,List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with (rfl|rfl|rfl|rfl|rfl|rfl) <;>
    simp only [cell, twice, add, Vec.mk.injEq] at e <;> omega

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 30000000

private theorem box_siblings : ∀ k ∈ K, ∀ l ∈ K, k ≠ l → near k l = true →
    relative k l ∈ ordinary := by
  decide +kernel

private theorem box_seams : ∀ r ∈ ordinary, ∀ k ∈ K, ∀ l ∈ K,
    near k (inflate r l) = true → relative k (inflate r l) ∈ ordinary := by
  decide +kernel

/-- Contacts between distinct children of one parent. -/
theorem sibling_closed : ∀ k ∈ K, ∀ l ∈ K, k ≠ l → adjacent k l = true →
    relative k l ∈ ordinary :=
  fun k hk l hl ne h => box_siblings k hk l hl ne (near_of_adjacent h)

/-- Contacts between children across an ordinary parent seam. -/
theorem seam_closed : ∀ r ∈ ordinary, ∀ k ∈ K, ∀ l ∈ K,
    adjacent k (inflate r l) = true → relative k (inflate r l) ∈ ordinary :=
  fun r hr k hk l hl h => box_seams r hr k hk l hl (near_of_adjacent h)

/-- Ordinary contacts obey the binary rule by the full-rule check. -/
theorem ordinary_binary : ∀ r ∈ ordinary, binaryBetween root r = true := by
  intro r hr
  exact fullBetween_implies_binaryBetween (ordinary_check.2.2 r hr).2.1

end Chair.Census
