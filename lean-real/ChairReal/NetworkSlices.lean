import ChairReal.NetworkRegion
import ChairReal.NetworkClasses
import ChairReal.NetworkLogical
import ChairReal.NetworkLinks

/-! # Extracting parallel networks from an arbitrary lattice tiling

The indices are occupied congruence classes. Applying the socket argument
to a left translate of a tiling permits either hand. The logical tiling
in each class then fills its whole periodic region.
-/
noncomputable section
namespace Chair.Network
open Chair.Lattice Chair.Dissection Chair.Rotations Chair.Census Chair.Spatial
open Chair.Spatial.RealSpace Chair.Panels Chair.Contacts Set

variable {q : ℕ} [NeZero q] {S : Set Γ}

def viewFrom (g : Γ) (S : Set Γ) : Set Γ := {t | g*t ∈ S}

theorem view_tiles (cell : CellTiles ↑(chair q) S) (g : Γ) :
    CellTiles ↑(chair q) (viewFrom g S) := by
  have h := (partition_iff _ _).mpr cell
  apply (partition_iff _ _).mp
  intro x
  obtain ⟨t,⟨ht,f,hf,eq⟩,uniq⟩ := h (g*x)
  refine ⟨g⁻¹*t,⟨?_,f,hf,?_⟩,?_⟩
  · change g*(g⁻¹*t) ∈ S
    rwa [mul_inv_cancel_left]
  · rw [mul_assoc,eq,inv_mul_cancel_left]
  · rintro u ⟨hu,a,ha,e⟩
    have k : g*u = t := uniq _ ⟨hu,a,ha,by rw [mul_assoc,e]⟩
    rw [← k,inv_mul_cancel_left]

theorem cell_links (hq : 1 < q) (cop : q.Coprime 210) (cell : CellTiles ↑(chair q) S) :
    NodeSep q S ∧ Links q S := by
  have sep : DisjointCopies q S := by
    intro g hg x hx t ht y hy e
    exact (cell _).unique ⟨hg,x,hx,e⟩ ⟨ht,y,hy,rfl⟩
  have m := separated hq cop sep
  exact ⟨m,reciprocal m (forced hq cop sep (fun g _ a _ =>
    (cell (point g (atPort q (a.code false)))).exists))⟩

def Classes (q : ℕ) (S : Set Γ) :=
  {c : Bool × Vec // residueBox q c.2 ∧ ∃ g ∈ S, Represents q g c.1 c.2}

namespace Classes

def suit (i : Classes q S) := shiftBy i.val.1 i.val.2
def logicalSet (i : Classes q S) := AtGrid q (viewFrom i.suit S) (anchor q)
def part (i : Classes q S) : Set Γ := {g | g ∈ S ∧ Represents q g i.val.1 i.val.2}

omit [NeZero q] in
theorem cover (hq : 1 < q) (g : Γ) :
    g ∈ S ↔ ∃ i : Classes q S, g ∈ i.part := by
  constructor
  · intro hg
    obtain ⟨b,v,hv,h⟩ := represents_exists hq g
    exact ⟨⟨(b,v),hv,g,hg,h⟩,hg,h⟩
  · rintro ⟨_,h⟩
    exact h.1

omit [NeZero q] in
theorem unique (i j : Classes q S) (g : Γ) (hi : g ∈ i.part) (hj : g ∈ j.part) :
    i = j := by
  have u := represents_unique i.property.1 j.property.1 hi.2 hj.2
  exact Subtype.ext (Prod.ext u.1 u.2)

theorem logical_tiling (hq : 1 < q) (cop : q.Coprime 210) (cell : CellTiles ↑(chair q) S)
    (i : Classes q S) : GridTiling rotations binaryBetween i.logicalSet := by
  obtain ⟨sep,links⟩ := cell_links hq cop (view_tiles cell i.suit)
  obtain ⟨_,m,p,r,rfl⟩ := i.property.2
  exact logical_grid hq sep links ((at_placement p r).mpr m) r

theorem part_eq (i : Classes q S) :
    i.part = (fun t => i.suit*t) '' piecesOf q i.logicalSet := by
  ext g
  constructor
  · rintro ⟨m,p,r,rfl⟩
    exact ⟨_,⟨p,(at_placement p r).mpr m,r,rfl⟩,rfl⟩
  · rintro ⟨_,⟨p,hp,r,rfl⟩,rfl⟩
    exact ⟨(at_placement p r).mp hp,p,r,rfl⟩

theorem partition (hq : 1 < q) (cop : q.Coprime 210)
    (cell : CellTiles ↑(chair q) S) :
    Tiles (fun i : Classes q S => transform i.val.1 (vecPoint i.val.2) '' region q) := by
  have k := regions_tile part cell (cover hq) unique
  have eq (i : Classes q S) : solid (occupiedSet q i.part) =
      transform i.val.1 (vecPoint i.val.2) '' region q := by
    rw [part_eq,occupied_move,network_region hq cop (logical_tiling hq cop cell i),suit,shift_motion]
  simpa only [eq] using k

end Classes
end Chair.Network
