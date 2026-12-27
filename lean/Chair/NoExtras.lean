import Chair.CubeClosed
import Chair.LocalFinite
import Chair.ShortMoves
import Chair.CellSpace
import Chair.GridPoints

/-!
# Excluding additional cubes after grid completion (§17)

A point strictly inside a cube may be on several lattice planes.
A sufficiently short step in the positive diagonal direction stays
in that cube's interior while crossing into the interior of a grid
cell. If the grid cells all have owners, disjoint interiors identify
the cube with the owner of this cell.
-/

namespace Chair.Spatial
open Lean.Grind Std Chair.Orthant Chair.Census

universe u
variable {R : Type u} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

attribute [local instance] Lean.Grind.Ring.intCast

/-- The only extra assumption on the ordered field for selecting
integer cells. -/
def HasFloor (R : Type u) [Field R] [LE R] [LT R] : Prop :=
  ∀ a : R, ∃ n : Int, (n:R) ≤ a ∧ a < (n:R) + 1

/-- Even a cube not yet known to meet the grid has an interior point. -/
theorem Cube.inhabited_inside (c : Cube R) : ∃ x, c.inside x := by
  obtain ⟨m,hm,h1⟩ := (field_laws (R := R)).between 0 1 OrderedRing.zero_lt_one
  refine ⟨c.expand (fun i => m - c.p i),?_⟩
  intro i
  rw [Cube.coord,dot_expand]
  grind

/-- A short diagonal step enters the open cell selected by taking
the floor in each coordinate, including at integer coordinates. -/
private theorem perturb (c : Cube R) (x l : Ray R) (hx : c.inside x)
    (cell : ∀ i, l i ≤ x i ∧ x i < l i + 1) :
    ∃ y, c.inside y ∧ ∀ i, l i < y i ∧ y i < l i + 1 := by
  let d : Ray R := fun _ => 1
  have stay : Along (fun t => c.inside (move x d t)) := by
    apply along_three (P := fun i t => 0 < c.coord (move x d t) i ∧ c.coord (move x d t) i < 1)
    intro i
    simp only [coord_move]
    exact along_interval (hx i).1 (hx i).2 _
  have enter : Along (fun t => ∀ i, l i < move x d t i ∧ move x d t i < l i + 1) := by
    apply along_three (P := fun i t => l i < move x d t i ∧ move x d t i < l i + 1)
    intro i
    have h : Along (fun t => x i + d i * t < l i + 1) := small_linear _ _ _ (cell i).2
    apply h.weaken
    intro t ht high
    refine ⟨?_,high⟩
    have low := (cell i).1
    simp only [move,d,Semiring.one_mul]
    grind
  obtain ⟨_,_,e⟩ := (stay.both enter).witness
  exact ⟨_,e⟩

omit [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
theorem floor_cell (floor : HasFloor R) (x : Ray R) :
    ∃ s, Site s ∧ ∀ i, lower R s i ≤ x i ∧ x i < lower R s i + 1 := by
  let n := fun i => Classical.choose (floor (x i))
  let l : Ray R := fun i => (n i : R)
  obtain ⟨s,hs,e⟩ := lower_onto l (fun i => ⟨n i,rfl⟩)
  refine ⟨s,hs,?_⟩
  rw [e]
  exact fun i => Classical.choose_spec (floor (x i))

omit [IsLinearOrder R] [OrderedRing R] in
/-- Closed grid cells covering the discrete sites cover the whole
ambient space, including boundary points. -/
theorem grid_covers_space (floor : HasFloor R) (T : Cube R → Prop)
    (all : ∀ s, Site s → HasCell T (lower R s)) : CoversSpace T := by
  intro x
  obtain ⟨s,hs,cell⟩ := floor_cell floor x
  obtain ⟨c,hc,h⟩ := all s hs
  exact ⟨c,hc,(h.1 x).mpr fun i => ⟨(cell i).1,le_of_lt (cell i).2⟩⟩

/-- Every cube in the family is one of the lattice cells. This
uses disjoint interiors and the discrete coverage hypothesis alone. -/
theorem no_extras (floor : HasFloor R) (T : Cube R → Prop) (sep : DisjointCubes T)
    (all : ∀ s, Site s → ∃ c, T c ∧ AtCell c (lower R s)) :
    ∀ c, T c → ∃ s, Site s ∧ AtCell c (lower R s) := by
  intro c hc
  obtain ⟨x,hx⟩ := c.inhabited_inside
  obtain ⟨s,hs,cell⟩ := floor_cell floor x
  obtain ⟨y,hy,openCell⟩ := perturb c x (lower R s) hx cell
  obtain ⟨d,hd,h⟩ := all s hs
  have eq : c = d := Classical.byContradiction (fun e => sep c hc d hd e y hy ((h.2 y).mpr openCell))
  exact ⟨s,hs,eq.symm ▸ h⟩

end Chair.Spatial
