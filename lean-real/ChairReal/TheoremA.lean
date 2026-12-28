import ChairReal.NetworkRecognition
import ChairReal.NetworkEdge

/-!
# Theorem A

The solid is the union of the closed unit cubes whose lower corners
belong to the edited finite set. The input to the universal statement
is a family of arbitrary Euclidean isometries with covering and disjoint
interiors. Both the grid and the common hand are conclusions. Asymmetry
tests the entire unmarked partition by closed sets.
-/
noncomputable section
namespace Chair.Network
open Chair.Lattice Chair.Dissection Chair.Census Chair.Spatial.RealSpace
open Chair.Rotations Set

variable {q : ℕ} [NeZero q]

/-- Proposition 3. After a single change of coordinates the placements
are precisely the independent registered tilings on admissible offsets.
Conversely, every choice in the stated class gives a tiling. -/
theorem propositionThree (hq : 1 < q) (cop : q.Coprime 210) {F : Family} :
    Lattice.Tiles (solid ↑(chair q)) F ↔ NormalForm q F := by
  refine ⟨recognize hq cop,?_⟩
  rintro ⟨c,d,T,_,hd,t,eq⟩
  have tiles := (realize_networks hq cop hd t).2.1
  rw [← eq] at tiles
  have h := looking_tiles tiles c
  have e : looking c ((fun f : E3 ≃ᵢ E3 => f.trans c) '' F) = F := by
    ext f
    constructor
    · rintro ⟨g,hg,m⟩
      have same : g = f := IsometryEquiv.ext fun x =>
        c.injective (congrArg (fun k : E3 ≃ᵢ E3 => k x) m)
      rwa [← same]
    · exact fun h => ⟨f,h,rfl⟩
  rwa [e] at h

theorem theoremA (hq : 1 < q) (cop : q.Coprime 210) :
    (chair q).card = 1512 * q^5 ∧ FaceConnected (chair q) ∧
    (∃ F, Lattice.Tiles (solid ↑(chair q)) F) ∧
    ∀ F, Lattice.Tiles (solid ↑(chair q)) F →
      (∃ c : E3 ≃ᵢ E3, ∀ f ∈ F, Proper (f.trans c) ∧ ∃ g : Γ, motion g = f.trans c) ∧
      Asymmetric (solid ↑(chair q)) F := by
  obtain ⟨n,_,S,_,h,_⟩ := theoremA_construction hq cop
  exact ⟨n,chair_connected hq cop,⟨_,h⟩,
    fun _ tiles => asymmetric_of_normal_form hq cop (recognize hq cop tiles)⟩

/-- The first explicit example, including universal asymmetry. -/
theorem example_eleven :
    (chair 11).card = 243509112 ∧ FaceConnected (chair 11) ∧
    (∃ F, Lattice.Tiles (solid ↑(chair 11)) F) ∧
    ∀ F, Lattice.Tiles (solid ↑(chair 11)) F → Asymmetric (solid ↑(chair 11)) F := by
  obtain ⟨_,connected,ex,h⟩ := theoremA (q := 11) (by decide) (by decide)
  exact ⟨example_count,connected,ex,fun F t => (h F t).2⟩

end Chair.Network
