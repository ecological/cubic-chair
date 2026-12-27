import Chair.SeedDefs

/-!
# Geometry of one inflation step (§6)

The eight children subdivide the scaled cells. Equal subcells have
the same parent cell. Subcells sharing a face belong either to the
same parent cell or to parent cells sharing a face in that direction.
-/

namespace Chair.Census
open Chair.Dissection Chair.Panels Chair.Rotations

private theorem subcells {p : Pose} (hp : p.h ∈ rotations) (y : Vec) :
    (∃ k ∈ K, y ∈ cells (inflate p k)) ↔
    ∃ x ∈ cells p, ∃ s ∈ corners, add (twice x) s = y := by
  have h := expanded_group_footprint zero hp y
  have hz (u : Vec) : add (twice zero) u = u := by simp [add,twice,zero]
  simp only [hz] at h
  rw [← h]
  constructor
  · rintro ⟨k,hk,hy⟩
    exact ⟨_,⟨k,hk,rfl⟩,hy⟩
  · rintro ⟨_,⟨k,hk,rfl⟩,hy⟩
    exact ⟨k,hk,hy⟩

theorem inflate_covers {p : Pose} (hp : p.h ∈ rotations) {x : Vec} (hx : x ∈ cells p)
    {w : Vec} (hw : w ∈ corners) :
    ∃ k ∈ K, add (twice x) w ∈ cells (inflate p k) :=
  (subcells hp _).mpr ⟨x,hx,w,hw,rfl⟩

/-- This is the separation part of the eight-child dissection, transported
by the injective action of the scaled parent. -/
theorem inflate_siblings {p k l : Pose} (hp : p.h ∈ rotations) (hk : k ∈ K) (hl : l ∈ K)
    (ne : k ≠ l) : ∀ x ∈ cells (inflate p k), x ∉ cells (inflate p l) := by
  intro x hx hy
  obtain ⟨v,hv,ev⟩ := List.mem_map.mp hx
  obtain ⟨w,hw,ew⟩ := List.mem_map.mp hy
  have eq : cell k v = cell l w := by
    apply cell_inj (g := expand zero p) hp
    rw [← compose_cell, ← compose_cell]
    exact ev.trans ew.symm
  have hd : (K.flatMap cells).Nodup := children_partition.2.2.2.1
  have sep := List.pairwise_iff_getElem.mp (List.pairwise_flatMap.mp hd).2
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hk
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hl
  have hv' : cell K[i] v ∈ cells K[i] := List.mem_map.mpr ⟨v,hv,rfl⟩
  have hw' : cell K[j] w ∈ cells K[j] := List.mem_map.mpr ⟨w,hw,rfl⟩
  rcases Nat.lt_trichotomy i j with h|rfl|h
  · exact sep i j hi hj h _ hv' _ hw' eq
  · exact ne rfl
  · exact sep j i hj hi h _ hw' _ hv' eq.symm

private theorem corner_bounds : ∀ s ∈ corners,
    (-1 ≤ s.x ∧ s.x ≤ 1) ∧ (-1 ≤ s.y ∧ s.y ≤ 1) ∧ (-1 ≤ s.z ∧ s.z ≤ 1) := by decide

-- Include the zero step to handle overlaps and face contacts together.
private theorem project_step {x y s t n : Vec} (hx : Site x) (hy : Site y)
    (hs : s ∈ corners) (ht : t ∈ corners) (hn : n ∈ zero :: normals)
    (e : add (twice y) t = add (add (twice x) s) (twice n)) :
    y = x ∨ y = add x (twice n) := by
  have bs := corner_bounds _ hs
  have bt := corner_bounds _ ht
  cases x
  cases y
  simp only [Site] at hx hy
  simp only [normals, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with (rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;>
    simp only [zero, twice, add, Vec.mk.injEq] at e ⊢ <;> omega

/-- Inflating disjoint parents preserves disjointness, and every
face contact across two such groups descends to a parent contact. -/
theorem inflate_pair {p q k l : Pose} (hp : p.h ∈ rotations) (hq : q.h ∈ rotations)
    (hd : ∀ x ∈ cells p, x ∉ cells q) (hk : k ∈ K) (hl : l ∈ K) :
    (∀ x ∈ cells (inflate p k), x ∉ cells (inflate q l)) ∧
    (adjacent (inflate p k) (inflate q l) = true → adjacent p q = true) := by
  have step {z n : Vec} (hz : z ∈ cells (inflate p k))
      (hn : n ∈ zero :: normals) (hw : add z (twice n) ∈ cells (inflate q l)) :
      ∃ x ∈ cells p, add x (twice n) ∈ cells q := by
    obtain ⟨x,hx,s,hs,rfl⟩ := (subcells hp _).mp ⟨k,hk,hz⟩
    obtain ⟨y,hy,t,ht,e⟩ := (subcells hq _).mp ⟨l,hl,hw⟩
    rcases project_step (site_of_mem hp hx) (site_of_mem hq hy) hs ht hn e with rfl|rfl
    · exact False.elim (hd _ hx hy)
    · exact ⟨x,hx,hy⟩
  constructor
  · intro z hz hw
    have ez (u : Vec) : add u (twice zero) = u := by simp [twice,add,zero]
    obtain ⟨x,hx,hy⟩ := step (n := zero) hz List.mem_cons_self (by rwa [ez])
    exact hd x hx (by rwa [ez] at hy)
  · intro h
    obtain ⟨z,hz,hn⟩ := List.any_eq_true.mp h
    obtain ⟨n,hn,hw⟩ := List.any_eq_true.mp hn
    obtain ⟨x,hx,hy⟩ := step hz (List.mem_cons_of_mem _ hn) (List.contains_iff_mem.mp hw)
    exact List.any_eq_true.mpr ⟨x,hx,List.any_eq_true.mpr ⟨n,hn,List.contains_iff_mem.mpr hy⟩⟩

end Chair.Census
