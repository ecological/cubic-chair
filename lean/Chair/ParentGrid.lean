import Chair.ParentDefs
import Chair.Grouping

/-!
# Coverage and separation after rescaling a grouping

In doubled center coordinates a parent cell at x becomes eight cells at
2a + 2x + s, one for each sign vector s. Sampling the positive corner
of each block suffices to recover occupancy of the parent grid.
-/

namespace Chair.Census
open Chair.Dissection Chair.Rotations

theorem expand_inj {a : Vec} {p q : Pose} (h : expand a p = expand a q) : p = q := by
  obtain ⟨f,⟨i,j,k⟩⟩ := p
  obtain ⟨g,⟨l,m,n⟩⟩ := q
  simp only [expand, twice, add, Pose.mk.injEq, Vec.mk.injEq] at h ⊢
  exact ⟨h.1, by omega, by omega, by omega⟩

/-- Every core in the chosen parity class comes from a parent pose. -/
theorem expand_of_parity {a : Vec} {c : Pose} (h : SameParity a c.d) :
    ∃ p, expand a p = c := by
  obtain ⟨f,⟨i,j,k⟩⟩ := c
  refine ⟨⟨f,⟨(i-a.x)/2,(j-a.y)/2,(k-a.z)/2⟩⟩,?_⟩
  simp only [SameParity] at h
  simp only [expand, twice, add, Pose.mk.injEq, Vec.mk.injEq]
  exact ⟨True.intro, by omega, by omega, by omega⟩

private theorem corner_perm : ∀ h ∈ rotations, (corners.map (act h)).Perm corners := by
  rw [catalogue_correct.1]
  decide +kernel

private theorem scale_cell (a : Vec) (p : Pose) (v w : Vec) :
    cell (expand a p) (add (twice v) w) =
    add (twice a) (add (twice (cell p v)) (act p.h w)) := by
  simp only [expand, cell, twice, act_add]
  simp only [add, Vec.mk.injEq]
  exact ⟨by omega, by omega, by omega⟩

/-- The children of a scaled pose occupy exactly the eight subcells
of each of its occupied cells. -/
theorem expanded_group_footprint (a : Vec) {p : Pose} (hf : p.h ∈ rotations) (y : Vec) :
    (∃ q, Child (expand a p) q ∧ y ∈ cells q) ↔
    ∃ x ∈ cells p, ∃ s ∈ corners, add (twice a) (add (twice x) s) = y := by
  rw [← group_footprint]
  constructor
  · intro hy
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hy
    obtain ⟨v,hv,hmap⟩ := List.mem_flatMap.mp hu
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hmap
    exact ⟨_,List.mem_map.mpr ⟨v,hv,rfl⟩,_,
      (corner_perm _ hf).mem_iff.mp (List.mem_map.mpr ⟨w,hw,rfl⟩),(scale_cell a p v w).symm⟩
  · rintro ⟨x,hx,s,hs,rfl⟩
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp ((corner_perm _ hf).mem_iff.mpr hs)
    exact List.mem_map.mpr ⟨_,List.mem_flatMap.mpr ⟨v,hv,List.mem_map.mpr ⟨w,hw,rfl⟩⟩,
      scale_cell a p v w⟩

theorem site_of_mem {p : Pose} (hf : p.h ∈ rotations) {x : Vec} (hx : x ∈ cells p) :
    Site x := by
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
  have hc : act p.h v ∈ corners :=
    (corner_perm _ hf).mem_iff.mp (List.mem_map.mpr ⟨v,List.mem_of_mem_erase hv,rfl⟩)
  have odd : ∀ s ∈ corners, Site s := by unfold Site; decide
  have ho := odd _ hc
  simp only [Site, cell, twice, add] at ho ⊢
  exact ⟨by omega, by omega, by omega⟩

private def sample (a x : Vec) := add (twice a) (add (twice x) ones)

private theorem sample_site (a x : Vec) : Site (sample a x) := by
  simp only [Site, sample, twice, add, ones]
  exact ⟨by omega, by omega, by omega⟩

private theorem sample_eq {a x z s : Vec} (hx : Site x) (hz : Site z) (hs : s ∈ corners)
    (h : add (twice a) (add (twice z) s) = sample a x) : z = x := by
  have bounds : ∀ t ∈ corners,
      (-1 ≤ t.x ∧ t.x ≤ 1) ∧ (-1 ≤ t.y ∧ t.y ≤ 1) ∧ (-1 ≤ t.z ∧ t.z ≤ 1) := by decide
  have hb := bounds _ hs
  cases x
  cases z
  simp only [Site, sample, twice, add, ones, Vec.mk.injEq] at hx hz h ⊢
  exact ⟨by omega, by omega, by omega⟩

private theorem sample_mem (a : Vec) {p : Pose} (hf : p.h ∈ rotations)
    {x : Vec} (hx : x ∈ cells p) :
    ∃ q, Child (expand a p) q ∧ sample a x ∈ cells q :=
  (expanded_group_footprint a hf _).mpr ⟨x,hx,ones,by decide,rfl⟩

/-- Core centers in a common parity class yield a covering of the
rescaled grid with no overlaps. -/
theorem parent_occupancy {a : Vec} {T : Pose → Prop} (t : GridTiling rotations binaryBetween T)
    (co : ∀ c, GroupAt T c → SameParity a c.d) :
    (∀ x, Site x → ∃ p, Parent T a p ∧ x ∈ cells p) ∧
    (∀ p, Parent T a p → ∀ q, Parent T a q → p ≠ q → ∀ x ∈ cells p, x ∉ cells q) := by
  constructor
  · intro x hx
    obtain ⟨u,hu,hm⟩ := t.cover _ (sample_site a x)
    obtain ⟨c,hc,hcu,_⟩ := t.unique_group hu
    obtain ⟨p,rfl⟩ := expand_of_parity (co c hc)
    have hf : p.h ∈ rotations := t.frame (expand a p) hc.1
    obtain ⟨z,hz,s,hs,he⟩ := (expanded_group_footprint a hf _).mp ⟨u,hcu,hm⟩
    exact ⟨p,hc,sample_eq hx (site_of_mem hf hz) hs he ▸ hz⟩
  · intro p hp q hq hne x hx hy
    obtain ⟨u,hpu,hu⟩ := sample_mem (p := p) a (t.frame (expand a p) hp.1) hx
    obtain ⟨v,hqv,hv⟩ := sample_mem (p := q) a (t.frame (expand a q) hq.1) hy
    have tu := GroupAt.mem hp hpu
    have tv := GroupAt.mem hq hqv
    have e : u = v := Classical.byContradiction fun ne => t.separate u tu v tv ne _ hu hv
    subst v
    obtain ⟨c,_,_,unique⟩ := t.unique_group tu
    exact hne (expand_inj ((unique _ hp hpu).trans (unique _ hq hqv).symm))

end Chair.Census
