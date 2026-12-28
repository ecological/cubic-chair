import ChairReal.BallPrune
import ChairReal.BallFinal

/-!
# Theorem B

The seven demands are forced by the geometry of any Euclidean tiling.
The kernel-checked certificates give the entire ring of logical neighbors.
Restoration then recovers a single registered binary tiling. The symmetry
bound is for the partition into unmarked closed solids.
-/
noncomputable section
namespace Chair.BallTopology
open Chair.BallSteps Chair.Spatial.RealSpace Chair.Spatial Chair.Census
open Chair.Dissection Chair.Rotations Chair.Contacts Set

/-- Recognition in every tiling, with no assumed grid, hand or search result. -/
theorem theoremB_bound {F : Family} (t : tiles paper F) :
    (∃ c : E3 ≃ᵢ E3, ∀ f ∈ F, Proper (f.trans c)) ∧
    ∃ es : List (E3 ≃ᵢ E3), es.Nodup ∧
      (∀ e, e ∈ es ↔ preserves paper F e) ∧ es.length ≤ 8 ∧ ∀ e ∈ es, Proper e :=
  bound_of_local_owners t (local_owners_of_neighborhood t (Search.final_rule Search.live30_valid))

/-- The 56-cube ball, the sharp example, and the universal symmetry bound. -/
theorem theoremB :
    paper.length = 56 ∧ paper.Nodup ∧ (∀ a ∈ paper, FacePath paper a lastCube) ∧
    Nonempty (↥(solid paper) ≃ₜ ↥(Metric.closedBall (0 : E3) 1)) ∧
    (∀ e : E3 ≃ᵢ E3, e '' solid paper = solid paper → e = IsometryEquiv.refl E3) ∧
    (∃ F, tiles paper F ∧ (∀ f ∈ F, Proper f) ∧
      ∃ es : List (E3 ≃ᵢ E3), es.Nodup ∧
        (∀ e, e ∈ es ↔ preserves paper F e) ∧ es.length = 8 ∧ ∀ e ∈ es, Proper e) ∧
    ∀ F, tiles paper F →
      (∃ c : E3 ≃ᵢ E3, ∀ f ∈ F, Proper (f.trans c)) ∧
      ∃ es : List (E3 ≃ᵢ E3), es.Nodup ∧
        (∀ e, e ∈ es ↔ preserves paper F e) ∧ es.length ≤ 8 ∧ ∀ e ∈ es, Proper e := by
  obtain ⟨count,nd,conn,ball,rigid,sharp⟩ := theoremB_construction
  exact ⟨count,nd,conn,ball,rigid,sharp,fun _ t => theoremB_bound t⟩

end Chair.BallTopology
