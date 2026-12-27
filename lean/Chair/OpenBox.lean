import Chair.CubeClosed

/-! # Small open boxes inside a cube and a test region -/

namespace Chair.Spatial
open Lean.Grind Std Chair.Orthant
universe u
variable {R : Type u} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

omit [Field R] [OrderedRing R] in
private theorem common_interval {a b l h x : R} (ax : a < x ∧ x < b) (lx : l < x ∧ x < h) :
    ∃ u v, u < x ∧ x < v ∧ ∀ y, u < y ∧ y < v → (a < y ∧ y < b) ∧ (l < y ∧ y < h) := by
  rcases le_total (a := a) (b := l) with e|e <;>
    rcases le_total (a := h) (b := b) with f|f
  · exact ⟨l,h,lx.1,lx.2,fun _ t => ⟨⟨lt_of_le_of_lt e t.1,lt_of_lt_of_le t.2 f⟩,t⟩⟩
  · exact ⟨l,b,lx.1,ax.2,fun _ t => ⟨⟨lt_of_le_of_lt e t.1,t.2⟩,t.1,lt_of_lt_of_le t.2 f⟩⟩
  · exact ⟨a,h,ax.1,lx.2,fun _ t => ⟨⟨t.1,lt_of_lt_of_le t.2 f⟩,lt_of_le_of_lt e t.1,t.2⟩⟩
  · exact ⟨a,b,ax.1,ax.2,fun _ t => ⟨t,lt_of_le_of_lt e t.1,lt_of_lt_of_le t.2 f⟩⟩

def Near (P : Ray R → Prop) (x : Ray R) : Prop :=
  ∃ l h, Box l h x ∧ ∀ y, Box l h y → P y

omit [Field R] [OrderedRing R] in
theorem Near.inter {P Q : Ray R → Prop} {x : Ray R} (hp : Near P x) (hq : Near Q x) :
    Near (fun y => P y ∧ Q y) x := by
  obtain ⟨a,b,ab,p⟩ := hp
  obtain ⟨l,h,lh,q⟩ := hq
  have intervals (i) := common_interval (ab i) (lh i)
  let u (i) := Classical.choose (intervals i)
  let v (i) := Classical.choose (Classical.choose_spec (intervals i))
  have spec (i) := Classical.choose_spec (Classical.choose_spec (intervals i))
  refine ⟨u,v,fun i => ⟨(spec i).1,(spec i).2.1⟩,?_⟩
  intro y hy
  exact ⟨p y (fun i => ((spec i).2.2 (y i) (hy i)).1),
    q y (fun i => ((spec i).2.2 (y i) (hy i)).2)⟩

theorem inside_near {c : Cube R} {x : Ray R} (h : c.inside x) : Near c.inside x := by
  let P := fun i (y : Ray R) => 0 < c.coord y i ∧ c.coord y i < 1
  have k (i) : Near (P i) x := coord_box (h i).1 (h i).2
  obtain ⟨l,r,m,t⟩ := (k 0).inter ((k 1).inter (k 2))
  refine ⟨l,r,m,?_⟩
  intro y hy i
  have a := t y hy
  rcases (show ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 by decide) i with rfl|rfl|rfl
  · exact a.1
  · exact a.2.1
  · exact a.2.2

end Chair.Spatial
