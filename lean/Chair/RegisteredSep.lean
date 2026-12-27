import Chair.PlacedChair
import Chair.NoExtras

/-!
# Uniqueness and separation of registered chairs (§16)

The lower corner of a closed unit cell is intrinsic. Knowing which
cell represents each of four specified pieces of a chair recovers its
signed frame and translation. Disjoint spatial interiors therefore
give disjoint discrete chairs after conversion to proper poses.
-/

namespace Chair.Spatial
open Lean.Grind Std Chair.Orthant Chair.Census Chair.Dissection Chair.Panels

universe u
variable {R : Type u} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

theorem AtCell.unique_lower {c : Cube R} {l h : Ray R} (hl : AtCell c l) (hh : AtCell c h) :
    l = h := by
  have one : (0:R) < 1 := OrderedRing.zero_lt_one
  have lo := (hl.1 h).mp ((hh.1 h).mpr (fun _ => by grind))
  have hi := (hh.1 l).mp ((hl.1 l).mpr (fun _ => by grind))
  exact funext fun i => le_antisymm (lo i).1 (hi i).1

/-- Use weights 1, 2, 3 on the three edge differences to recover
twice the signed row indices. The common translation cancels. -/
private def rowCode (f : Vec → Vec) : Vec :=
  let o := f ⟨-1,-1,-1⟩
  let u := sub (f ⟨1,-1,-1⟩) o
  let v := sub (f ⟨-1,1,-1⟩) o
  let w := sub (f ⟨-1,-1,1⟩) o
  add (add u (twice v)) (add w (twice w))

private theorem rowCode_cell {p : Pose} (hp : p.h ∈ allFrames) :
    rowCode (cell p) = twice p.h := by
  have table : ∀ r ∈ allFrames, rowCode (act r) = twice r := by decide +kernel
  rw [← table _ hp]
  simp only [rowCode,cell,twice,sub,add,Vec.mk.injEq]
  omega

private theorem pose_from_cells {p q : Pose} (hp : p.h ∈ allFrames) (hq : q.h ∈ allFrames)
    (h : ∀ v ∈ V, cell p v = cell q v) : p = q := by
  have e : rowCode (cell p) = rowCode (cell q) := by
    unfold rowCode
    rw [h ⟨-1,-1,-1⟩ (by decide),h ⟨1,-1,-1⟩ (by decide),
      h ⟨-1,1,-1⟩ (by decide),h ⟨-1,-1,1⟩ (by decide)]
  rw [rowCode_cell hp,rowCode_cell hq] at e
  have a := h ⟨-1,-1,-1⟩ (by decide)
  have frame : p.h = q.h := by
    obtain ⟨⟨_,_,_⟩,_⟩ := p
    obtain ⟨⟨_,_,_⟩,_⟩ := q
    simp only [twice,add,Vec.mk.injEq] at e ⊢
    omega
  rw [cell,cell,frame] at a
  obtain ⟨_,⟨_,_,_⟩⟩ := p
  obtain ⟨_,⟨_,_,_⟩⟩ := q
  simp only [twice,add,Vec.mk.injEq,Pose.mk.injEq] at a frame ⊢
  exact ⟨frame,by omega⟩

private theorem site_at {p : Pose} (hp : p.h ∈ allFrames) {v : Vec} (hv : v ∈ V) :
    Site (cell p v) :=
  site_of_mem (proper_frame hp) ((proper_cells p).mem_iff.mpr (List.mem_map.mpr ⟨v,hv,rfl⟩))

theorem represents_unique {a : Cube R} {p q : Pose}
    (hp : RepresentsPose a p) (hq : RepresentsPose a q) : p = q := by
  apply pose_from_cells hp.1 hq.1
  intro v hv
  exact lower_injective (site_at hp.1 hv) (site_at hq.1 hv)
    ((hp.2 v hv).unique_lower (hq.2 v hv))

omit [LE R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
theorem parts_disjoint {H : Cube R → Prop} (sep : Separated H) : DisjointCubes (Parts H) := by
  rintro _ ⟨a,ha,v,hv,rfl⟩ _ ⟨b,hb,w,hw,rfl⟩ ne x h k
  obtain ⟨rfl,rfl⟩ := sep a ha b hb v hv w hw x h k
  exact ne rfl

theorem registered_sep {H : Cube R → Prop} (sep : Separated H) :
    ∀ p, Registered H p → ∀ q, Registered H q → p ≠ q → ∀ x ∈ cells p, x ∉ cells q := by
  rintro _ ⟨a,ha,p,hp,rfl⟩ _ ⟨b,hb,q,hq,rfl⟩ ne x hx hy
  obtain ⟨v,hv,e⟩ := List.mem_map.mp ((proper_cells p).mem_iff.mp hx)
  obtain ⟨w,hw,f⟩ := List.mem_map.mp ((proper_cells q).mem_iff.mp hy)
  obtain ⟨y,inside⟩ := (part a v).inhabited_inside
  have h := ((hp.2 v hv).2 y).mp inside
  rw [e.trans f.symm] at h
  obtain ⟨rfl,_⟩ := sep a ha b hb v hv w hw y inside (((hq.2 w hw).2 y).mpr h)
  exact ne (congrArg properPose (represents_unique hp hq))

end Chair.Spatial
