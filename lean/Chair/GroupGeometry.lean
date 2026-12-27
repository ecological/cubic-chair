import Chair.Axial
import Chair.LocalGroup

/-!
# The geometry of a group of eight chairs (§5)

The central chair fixes the group's frame and center. Each of the other
seven children has an axial sibling and has its hole filled by the
central chair. The group's footprint is a doubled chair in that frame.
-/

namespace Chair.Census
open Chair.Dissection Chair.Panels Chair.Contacts Chair.Rotations

def Child (c p : Pose) : Prop := ∃ k ∈ K, composePose c k = p

def GroupAt (T : Pose → Prop) (c : Pose) : Prop :=
  T c ∧ ∀ k ∈ K, T (composePose c k)

theorem GroupAt.mem {T : Pose → Prop} {c p : Pose}
    (g : GroupAt T c) (h : Child c p) : T p := by
  obtain ⟨k,hk,rfl⟩ := h
  exact g.2 k hk

private theorem axial_sibling : ∀ k ∈ K.erase root,
    ∃ j ∈ K, ∃ d ∈ axialSteps, j.d = add k.d d := by
  decide +kernel

theorem GroupAt.child_outer {T : Pose → Prop} {c p : Pose}
    (g : GroupAt T c) (hc : c.h ∈ rotations) (h : Child c p) (hne : p ≠ c) :
    OuterAt T p.d ∧ cell p ones ∈ cells c := by
  obtain ⟨k,hk,rfl⟩ := h
  have ne : k ≠ root := by
    rintro rfl
    exact hne (compose_root hc)
  have partner := (List.mem_erase_of_ne ne).mpr hk
  obtain ⟨j,hj,d,hd,he⟩ := axial_sibling k partner
  constructor
  · refine ⟨⟨_,g.2 k hk,rfl⟩,_,(axial_facts.1 _ hc _ hd).1,_,g.2 j hj,?_⟩
    simp only [composePose, he, act_add]
    simp only [add, Int.add_assoc]
  · rw [compose_cell]
    exact List.mem_map.mpr ⟨_,partner_hole k partner,rfl⟩

theorem group_footprint (c : Pose) (x : Vec) :
    x ∈ doubledChair.map (cell c) ↔ ∃ p, Child c p ∧ x ∈ cells p := by
  constructor
  · intro hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    obtain ⟨k,hk,v,hv,rfl⟩ := (covered_iff y).mp hy
    exact ⟨_,⟨k,hk,rfl⟩,List.mem_map.mpr ⟨v,hv,compose_cell c k v⟩⟩
  · rintro ⟨_,⟨k,hk,rfl⟩,hx⟩
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
    exact List.mem_map.mpr ⟨_,(covered_iff _).mpr ⟨k,hk,v,hv,rfl⟩,(compose_cell c k v).symm⟩

end Chair.Census
