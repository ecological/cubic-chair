import Chair.ExposedRule

/-!
# From almost-everywhere agreement to the exposed panel rule (§16)

The argument uses two properties of negligible subsets of a plane.
A subset of a negligible set is negligible, and a nonempty open rectangle
is not negligible. Disagreement between two constant colors on a shared
patch would make the entire projected rectangle negligible.

This is an interface for planar null sets. Instantiating it with
Lebesgue measure on the real plane is a separate step.
-/

namespace Chair.Spatial
open Lean.Grind Std Chair.Orthant Chair.Dissection Chair.Panels
universe u

/-- The properties of a planar null-set predicate used in the forward implication. -/
structure PlaneNull {R : Type u} [LT R] (null : (R × R → Prop) → Prop) : Prop where
  downward : ∀ A B, null B → (∀ z, A z → B z) → null A
  rectangle : ∀ a b c d : R, a < b → c < d →
    ¬ null (fun z => (a < z.1 ∧ z.1 < b) ∧ (c < z.2 ∧ z.2 < d))

variable {R : Type u} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

/-- Coordinates in the plane of the chosen chart. -/
def planePoint (z : R × R) : Ray R :=
  fun i => if i = 0 then z.1 else if i = 1 then z.2 else 0

/-- For each pair of exposed panels from distinct chairs, in every
orthonormal chart, the planar set of disagreements is negligible.
Only points in both relative interiors enter the comparison. -/
def AreaRule (null : (R × R → Prop) → Prop) (H : Cube R → Prop) : Prop :=
  ∀ s : Cube R, ∀ a, H a → ∀ a', H a' → a ≠ a' →
    ∀ v k b i, ((v,down k b),i) ∈ panels.zipIdx 1 →
    ∀ w j d l, ((w,down j d),l) ∈ panels.zipIdx 1 →
    null (fun z => FaceInterior (toSeed s (part a v)) k b (planePoint z) ∧
      FaceInterior (toSeed s (part a' w)) j d (planePoint z) ∧ marked i ≠ marked l)

variable {null : (R × R → Prop) → Prop} {H : Cube R → Prop}

theorem AreaRule.exposed (h : AreaRule null H) (law : PlaneNull null) : ExposedRule H := by
  intro s a ha a' ha' ne v k b i hv w j d l hw patch
  obtain ⟨lo,x,hi,mid,faces⟩ := patch
  apply Classical.byContradiction
  intro diff
  apply law.rectangle (lo 0) (hi 0) (lo 1) (hi 1)
    (lt_trans (mid 0).1 (mid 0).2) (lt_trans (mid 1).1 (mid 1).2)
  apply law.downward _ _ (h s a ha a' ha' ne v k b i hv w j d l hw)
  intro z hz
  let y : Ray R := fun t => if t = 2 then x 2 else planePoint z t
  have hy : Box lo hi y := by
    intro t
    rcases (show ∀ t : Fin 3, t = 0 ∨ t = 1 ∨ t = 2 by decide) t with rfl|rfl|rfl
    · exact hz.1
    · exact hz.2
    · exact mid 2
  have e : ground y = planePoint z := by
    funext t
    rcases (show ∀ t : Fin 3, t = 0 ∨ t = 1 ∨ t = 2 by decide) t with rfl|rfl|rfl <;> rfl
  have hit := faces _ hy
  rw [e] at hit
  exact ⟨hit.1,hit.2,diff⟩

end Chair.Spatial
