import Chair.PanelRead
import Chair.ChooseAxes

/-! # From the two edge guards in the panel table to the two spatial guards -/

namespace Chair.Spatial
open Lean.Grind Std Chair.Orthant
universe u
variable {R : Type u} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

open Chair.Dissection Chair.Census Chair.Panels Chair.Rotations
variable {H : Cube R → Prop} {p : Pose} {s : Cube R} {x : Vec} {d : Fin 3 → Vec}
  {v n : Vec} {i : Nat} {ink : Paint R}

omit [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
theorem registered_rotation (hp : Registered H p) : p.h ∈ rotations := by
  obtain ⟨_,_,_,h,rfl⟩ := hp
  exact proper_frame h.1

private theorem step (p : Pose) (v e : Vec) :
    cell p (add v (twice e)) = add (cell p v) (twice (act p.h e)) := by
  simp only [cell,twice,act_add]
  simp only [add,Int.add_assoc]

private theorem neighbor_of_member (ax : PanelAxes s x d) (hp : Registered H p)
    {w : Vec} (hw : w ∈ V) (j : Fin 3) (eq : cell p w = add x (twice (d j))) :
    ∃ a, seedFamily s (Parts H) a ∧ ∀ y, a.inside y ↔ Neighbor j y := by
  have mem : cell p w ∈ cells p := List.mem_map.mpr ⟨w,hw,rfl⟩
  have site := site_of_mem (registered_rotation hp) mem
  obtain ⟨a,ha,h⟩ := (registered_embedded H _ site).mp ⟨p,hp,mem⟩
  rw [eq] at h
  exact ⟨_,⟨a,ha,rfl⟩,layer_inside (axis_neighbor ax j h)⟩

private theorem guard_of_edge (ax : PanelAxes s x d) (read : ReadPanels H s ink)
    (hp : Registered H p) (dir : d 2 = sub zero (act p.h n))
    (target : add (cell p v) (twice (act p.h n)) = x)
    (back : cell p v = add x (twice (d 2)))
    {e : Vec} {r : Nat} (guard : GuardsEdge v n e r)
    (j : Fin 3) (ne : j ≠ 2) (edge : d j = act p.h e) :
    Guard (seedFamily s (Parts H)) ink j := by
  rcases guard.2.2.2 with ⟨_,wall⟩ | ⟨_,_,blank,noMark⟩
  · apply Or.inr
    apply neighbor_of_member ax hp wall j
    rw [step,step,edge,← target]
    simp only [add,Vec.mk.injEq]
    omega
  · apply Or.inl
    have h := read_below ax read hp blank dir (some j) (by simp [ne]) (by
      intro c hit
      apply axis_below ax j ne
      rwa [step,back,← edge] at hit)
    rw [noMark] at h
    exact h

theorem guard_transport (ax : PanelAxes s x d) (read : ReadPanels H s ink)
    (hp : Registered H p) (he : ((v,n),i) ∈ panels.zipIdx 1) (hv : v ∈ V)
    (mark : marked i = true) (dir : d 2 = sub zero (act p.h n))
    (target : add (cell p v) (twice (act p.h n)) = x)
    {a b : Vec} {r t : Nat} (ha : GuardsEdge v n a r) (hb : GuardsEdge v n b t)
    (left : d 0 = act p.h a) (front : d 1 = act p.h b) :
    (∃ c, seedFamily s (Parts H) c ∧ ∀ y, c.inside y ↔ Neighbor 2 y) ∧
    Below (seedFamily s (Parts H)) ink PositiveUnit true ∧
    (∀ j, j ≠ 2 → Guard (seedFamily s (Parts H)) ink j) := by
  have back : cell p v = add x (twice (d 2)) := by
    rw [dir,← target]
    generalize cell p v = y
    cases y
    simp only [add,twice,sub,zero,Vec.mk.injEq]
    omega
  refine ⟨neighbor_of_member ax hp hv 2 back,?_,?_⟩
  · have eq : under R none = layer R (some 2) := by
      funext k
      simp only [under,layer,Option.some.injEq]
      split <;> grind
    have h := read_below ax read hp he dir none (by decide) (by
      intro c hit
      rw [eq]
      rw [back] at hit
      exact axis_neighbor ax 2 hit)
    rw [mark] at h
    exact h
  · intro j ne
    rcases (show ∀ k : Fin 3, k ≠ 2 → k = 0 ∨ k = 1 by decide) j ne with rfl|rfl
    · exact guard_of_edge ax read hp dir target back ha 0 ne left
    · exact guard_of_edge ax read hp dir target back hb 1 ne front

end Chair.Spatial
