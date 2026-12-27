import Chair.Tangent
import Chair.CellSpace

/-!
# One cube fills the cell at a corner (§16)

Once a closed cube reaches the origin and meets the positive octant
in an open box, it suffices that its interior miss the three open
face neighbors. The conclusion identifies both the closed cube and
its interior, including its orientation up to signed permutation.
-/

namespace Chair.Spatial
open Lean.Grind Std Chair.Orthant
universe u
variable {R : Type u} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

def AlignedAtOrigin (c : Cube R) : Prop :=
  ∃ σ : Fin 3 → Fin 3, Function.Injective σ ∧ Function.Surjective σ ∧
    ∀ i, (c.p i = 0 ∧ c.A i = axis (σ i)) ∨ (c.p i = 1 ∧ opposite (c.A i) = axis (σ i))

omit [LE R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
theorem neighbor_box (j : Fin 3) (x : Ray R) : Neighbor j x ↔
    Box (fun i => if i = j then -1 else 0) (fun i => if i = j then 0 else 1) x := by
  constructor
  · rintro ⟨l,h,p⟩ i
    by_cases e : i = j
    · subst i; simpa using And.intro l h
    · simpa [e] using p _ e
  · intro h
    have e := h j
    simp only [ite_true] at e
    exact ⟨e.1,e.2,fun i hi => by simpa [hi] using h i⟩

theorem avoid_open_neighbors {c : Cube R} (hc : c.contains origin)
    (sep : ∀ j x, Neighbor j x → ¬ c.inside x) : AvoidsNeighbors (Inward c) := by
  intro v hv j neg others
  have u : Along (fun t => ∀ i, -1 < (move origin v t) i ∧ (move origin v t) i < 1) :=
    along_three (P := fun i t => -1 < 0 + v i*t ∧ 0 + v i*t < 1)
      (fun i => along_interval OrderedRing.neg_one_lt_zero OrderedRing.zero_lt_one (v i))
  obtain ⟨t,ht,h,b⟩ := ((inward_segment hc hv).both u).witness
  have hn : Neighbor j (move origin v t) := by
    refine ⟨(b j).1,?_,fun i hi => ⟨?_,(b i).2⟩⟩
    · simpa [move,origin,field_laws.zero_add] using OrderedRing.mul_neg_of_neg_of_pos neg ht
    · simpa [move,origin,field_laws.zero_add] using OrderedRing.mul_pos (others i hi) ht
  obtain ⟨y,hy,hb⟩ := inside_in_box c h ((neighbor_box j _).mp hn)
  exact sep j y ((neighbor_box j y).mpr hb) hy

theorem corner_alignment {c : Cube R} (hc : c.contains origin)
    (box : InteriorPositive c.contains) (avoid : ∀ j x, Neighbor j x → ¬ c.inside x) :
    AlignedAtOrigin c := by
  obtain ⟨l,u,h,hu,b⟩ := box
  exact corner_axes field_laws c.orth (inward_rays hc) (inward_cone c)
    ⟨l,u,h,hu,fun y hy => contains_inward (b y hy)⟩ (avoid_open_neighbors hc avoid)

omit [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
theorem dot_axis (x : Ray R) (i : Fin 3) : dot (axis i) x = x i := by
  rcases (show ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 by decide) i with rfl|rfl|rfl <;>
    simp [axis,dot,Semiring.zero_mul,Semiring.one_mul,Semiring.add_zero,
      show ∀ t : R, 0 + t = t by intros; grind]

theorem aligned_cell {c : Cube R} (h : AlignedAtOrigin c) : AtCell c origin := by
  obtain ⟨σ,_,sur,axes⟩ := h
  have direct (x : Ray R) (i : Fin 3) :
      c.coord x i = x (σ i) ∨ c.coord x i = 1 - x (σ i) := by
    rcases axes i with ⟨p,a⟩ | ⟨p,a⟩
    · left
      rw [Cube.coord,p,a,dot_axis,field_laws.zero_add]
    · right
      have e : dot (opposite (c.A i)) x = -dot (c.A i) x := by
        simp only [opposite,dot,Ring.neg_mul]
        grind
      rw [a,dot_axis] at e
      rw [Cube.coord,p]
      grind
  constructor
  · intro x
    constructor
    · intro inside j
      obtain ⟨i,rfl⟩ := sur j
      have g := inside i
      unfold origin
      rcases direct x i with e|e <;> grind
    · intro hx i
      have g := hx (σ i)
      unfold origin at g
      rcases direct x i with e|e <;> grind
  · intro x
    constructor
    · intro inside j
      obtain ⟨i,rfl⟩ := sur j
      have g := inside i
      unfold origin
      rcases direct x i with e|e <;> grind
    · intro hx i
      have g := hx (σ i)
      unfold origin at g
      rcases direct x i with e|e <;> grind

end Chair.Spatial
