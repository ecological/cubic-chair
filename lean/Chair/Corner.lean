import Chair.CornerCell
import Chair.LocalFinite
import Chair.CubeClosed
import Chair.BoxCover

/-!
# Three occupied neighbors force a fourth cube (§16)

No cube meeting the unknown cell is assumed to have grid axes. Neither
local finiteness nor a distinguished point lying off the cube boundaries
is assumed. Only the positive open unit cube needs to be covered.
-/

namespace Chair.Spatial
open Lean.Grind Std Chair.Orthant
universe u
variable {R : Type u} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

theorem incident_cube (T : Cube R → Prop) (sep : DisjointCubes T)
    (cover : ∀ x, PositiveUnit x → ∃ c, T c ∧ c.contains x) :
    ∃ c, T c ∧ c.contains origin ∧ InteriorPositive c.contains := by
  obtain ⟨L,mem,find⟩ := local_finite T sep
  have h (x : Ray R) (hx : PositiveUnit x) : ∃ c ∈ L, c.contains x := by
    obtain ⟨c,t,k⟩ := cover x hx
    exact ⟨c,find c t ⟨x,hx,k⟩,k⟩
  obtain ⟨c,hc,e⟩ := finite_box_cover Cube.contains L (fun c _ => cube_closed c) h
  exact ⟨c,mem _ hc,e⟩

private theorem positive_inside {c : Cube R} (box : InteriorPositive c.contains) :
    ∃ y, c.inside y ∧ ∀ i, 0 < y i := by
  obtain ⟨_,u,h,hu,inside⟩ := box
  obtain ⟨y,iy,hy⟩ := inside_in_box c (inside u (fun i => (hu i).2))
    (show Box origin h u from fun i => ⟨(hu i).1,(hu i).2.2⟩)
  exact ⟨y,iy,fun i => (hy i).1⟩

theorem corner_from_open (T : Cube R → Prop) (sep : DisjointCubes T)
    (cover : ∀ x, PositiveUnit x → ∃ c, T c ∧ c.contains x)
    (neighbors : ∀ j, ∃ c, T c ∧ ∀ x, c.inside x ↔ Neighbor j x) :
    ∃ c, T c ∧ AlignedAtOrigin c ∧ AtCell c origin := by
  obtain ⟨c,hc,zero,box⟩ := incident_cube T sep cover
  have avoid (j : Fin 3) (x : Ray R) (hx : Neighbor j x) : ¬ c.inside x := by
    obtain ⟨d,hd,eq⟩ := neighbors j
    have ne : d ≠ c := by
      rintro rfl
      obtain ⟨y,iy,pos⟩ := positive_inside box
      exact lt_irrefl (lt_trans (pos j) ((eq y).mp iy).2.1)
    exact sep d hd c hc ne x ((eq x).mpr hx)
  have align := corner_alignment zero box avoid
  exact ⟨c,hc,align,aligned_cell align⟩

theorem corner_at_origin (T : Cube R → Prop) (sep : DisjointCubes T)
    (cover : CoversSpace T)
    (neighbors : ∀ j, ∃ c, T c ∧ ∀ x, c.inside x ↔ Neighbor j x) :
    HasCell T origin := by
  obtain ⟨c,hc,_,eq⟩ := corner_from_open T sep (fun x _ => cover x) neighbors
  exact ⟨c,hc,eq⟩

end Chair.Spatial
