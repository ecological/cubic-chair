import ChairReal.NetworkRealization
import ChairReal.NetworkSymmetry

/-!
# An alternative sufficient condition for universal asymmetry

The main proof in TheoremA uses the weaker NormalForm condition.
This module records another approach. It suffices to recover the network regions, node lattices and logical
chair centers equivariantly. The offset tests, parity obstruction and
lattice group argument then apply without further assumptions on a
candidate symmetry. No absence of translation periods is assumed here.
-/
noncomputable section
namespace Chair.Network
open Chair.Dissection Chair.Census Chair.Rotations Chair.Lattice
open Chair.Spatial.RealSpace Set

variable {q : ℕ} [NeZero q]

/-- In a chart shared by the family, each copy is a proper registered
placement. A permutation of the copies must transport the recovered
region and node data and preserve the total set of logical centers. -/
def Recovered (q : ℕ) [NeZero q] (F : Family) : Prop :=
  ∃ (c : E3 ≃ᵢ E3) (d : Fin q → Vec) (T : Fin q → Pose → Prop),
    (∃ i, d i = zero) ∧ Offsets.Projects d ∧
    (∀ i, GridTiling rotations binaryBetween (T i)) ∧
    ((fun f : E3 ≃ᵢ E3 => f.trans c) '' F = motion '' placements d T) ∧
    ∀ e : E3 ≃ᵢ E3,
      Set.image e '' Pieces (solid ↑(chair q)) F = Pieces (solid ↑(chair q)) F →
      (∀ i, ∃ j, (∀ x ∈ nodes q (d i), conjugate c e x ∈ nodes q (d j)) ∧
        (∀ x ∈ translated q (d i), conjugate c e x ∈ translated q (d j))) ∧
      (conjugate c e) '' chairCenters d T = chairCenters d T

theorem asymmetric_of_recovered (hq : 1 < q) {F : Family} (h : Recovered q F) :
    (∃ c : E3 ≃ᵢ E3, ∀ f ∈ F, Proper (f.trans c) ∧ ∃ g : Γ, motion g = f.trans c) ∧
      Asymmetric (solid ↑(chair q)) F := by
  obtain ⟨c,d,T,base,hd,t,image,perm⟩ := h
  constructor
  · refine ⟨c,?_⟩
    intro f hf
    have m : f.trans c ∈ motion '' placements d T := by rw [← image]; exact ⟨_,hf,rfl⟩
    obtain ⟨g,hg,e⟩ := m
    exact ⟨e ▸ placements_proper hg,g,e⟩
  · intro e he x
    obtain ⟨maps,stable⟩ := perm e he
    have regions := (regions_iff_projections (NeZero.pos q) d).mpr hd
    have k := network_trivial hq base regions t (conjugate c e) maps stable (c x)
    rw [conjugate_apply] at k
    exact c.injective k

theorem group_of_recovery (hq : 1 < q) (cop : q.Coprime 210)
    (recover : ∀ F, Lattice.Tiles (solid ↑(chair q)) F → Recovered q F) :
    (tileSet ↑(chair q)).Finite ∧ (∃ S, LeftTiles (tileSet ↑(chair q)) S) ∧
    ∀ S, LeftTiles (tileSet ↑(chair q)) S → ∀ g : Γ, (fun t => g*t) '' S = S → g = 1 :=
  corollaryOne_of_asymmetry hq cop (fun _ t => (asymmetric_of_recovered hq (recover _ t)).2)

end Chair.Network
