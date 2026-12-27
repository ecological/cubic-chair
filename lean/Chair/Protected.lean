import Chair.CensusCore

/-!
# Protected edges of the eight marked squares (§16)

An exposed square is indexed by its occupied cell v and outward normal n.
The unit direction e points in its plane across one of its edges. Moving
one cell in this direction adds 2e to the doubled center. At that neighbor
the tile either exposes a blank square with normal n or occupies both
cells across the plane. Index zero denotes the second case, a wall.

This is a certificate about one chair. Turning these obstructions into
boundary edges of the planar union of marks uses the geometry of a tiling.
-/

namespace Chair.Census
open Chair.Dissection Chair.Panels Chair.Rotations

/-- The neighbor on the e side of the square blocks a continuation of
the mark. A positive j is the actual one-based index of a blank panel. -/
def GuardsEdge (v n e : Vec) (j : Nat) : Prop :=
  let z := add v (twice e)
  e ∈ normals ∧ dot n e = 0 ∧ z ∈ V ∧
    ((j = 0 ∧ add z (twice n) ∈ V) ∨
     (j ≠ 0 ∧ add z (twice n) ∉ V ∧ ((z,n),j) ∈ panels.zipIdx 1 ∧ marked j = false))

instance (v n e : Vec) (j : Nat) : Decidable (GuardsEdge v n e j) := by
  unfold GuardsEdge
  exact inferInstance

/-- List all such obstructions in the order of the signed axes. -/
def edgeGuards (v n : Vec) : List (Vec × Nat) :=
  normals.flatMap fun e =>
    (0 :: indices).filterMap fun j => if GuardsEdge v n e j then some (e,j) else none

theorem mem_edgeGuards {v n e : Vec} {j : Nat} :
    (e,j) ∈ edgeGuards v n ↔ GuardsEdge v n e j := by
  simp only [edgeGuards,List.mem_flatMap,List.mem_filterMap]
  constructor
  · rintro ⟨d,_,k,_,h⟩
    split at h
    · cases h
      assumption
    · contradiction
  · intro h
    have hj : j ∈ 0 :: indices := by
      rcases h.2.2.2 with ⟨rfl,_⟩ | ⟨_,_,hp,_⟩
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,hp,rfl⟩)
    exact ⟨e,h.1,j,hj,if_pos h⟩

/-- Each row gives the marked panel number and its adjacent blanks.
The two zeros of the last row record the two walls. -/
def guardTable : List (Nat × List Nat) :=
  ((panels.zipIdx 1).filter fun p => marked p.2).map fun p =>
    (p.2, (edgeGuards p.1.1 p.1.2).map Prod.snd)

set_option maxRecDepth 20000
set_option maxHeartbeats 16000000

theorem protected_table :
    guardTable = [(3,[16,9]),(6,[20,13]),(8,[22,12]),(10,[4,7]),
      (14,[21,17]),(18,[5,15]),(23,[9,16]),(24,[0,0])] := by
  decide +kernel

/-- For every marked square, the two listed directions are perpendicular.
For each signed tangent axis at least one end is protected. -/
theorem protected_edges :
    ∀ p ∈ panels.zipIdx 1, marked p.2 = true →
    let v := p.1.1
    let n := p.1.2
    v ∈ V ∧ n ∈ normals ∧ add v (twice n) ∉ V ∧
    (∃ a ∈ edgeGuards v n, ∃ b ∈ edgeGuards v n,
      edgeGuards v n = [a,b] ∧ dot a.1 b.1 = 0) ∧
    (∀ u ∈ normals, dot n u = 0 →
      ∃ a ∈ edgeGuards v n, (a.1 = u ∨ a.1 = sub zero u) ∧ GuardsEdge v n a.1 a.2) := by
  decide +kernel

end Chair.Census
