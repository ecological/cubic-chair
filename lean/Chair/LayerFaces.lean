import Chair.MarkedSquare
import Chair.ShiftPart

/-!
# Faces immediately below the reference panel and its neighbors (§16)

The local chart places the protected corner at the origin and the panel
in the plane z = 0. A layer cell is either the positive unit cell or
one of its negative face neighbors. The cube below a horizontal layer
cell presents a single face over the cell's entire open footprint.
-/

namespace Chair.Spatial
open Lean.Grind Std Chair.Orthant
universe u

def layer (R : Type u) [Field R] (j : Option (Fin 3)) : Ray R :=
  fun i => if j = some i then -1 else 0

def under (R : Type u) [Field R] (j : Option (Fin 3)) : Ray R :=
  fun i => if i = 2 then -1 else layer R j i

variable {R : Type u} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

private theorem layer_region (j : Option (Fin 3)) (x : Ray R) :
    (∀ i, layer R j i < x i ∧ x i < layer R j i + 1) ↔
      (match j with | none => PositiveUnit x | some k => Neighbor k x) := by
  cases j with
  | none => simp [layer,PositiveUnit,field_laws.zero_add]
  | some k =>
    constructor
    · intro h
      have neg := h k
      simp only [layer,if_true] at neg
      refine ⟨neg.1,by grind,?_⟩
      intro i hi
      simpa [layer,Ne.symm hi,field_laws.zero_add] using h i
    · rintro ⟨lo,hi,rest⟩ i
      by_cases e : i = k
      · subst i
        simp only [layer,if_true]
        grind
      · simpa [layer,Ne.symm e,field_laws.zero_add] using rest i e

theorem layer_inside {c : Cube R} {j : Fin 3} (h : AtCell c (layer R (some j))) (x : Ray R) :
    c.inside x ↔ Neighbor j x :=
  (h.2 x).trans (layer_region (some j) x)

theorem under_face {c : Cube R} {j : Option (Fin 3)} (hj : j ≠ some 2)
    (h : AtCell c (under R j)) :
    (∀ x, c.inside x → x 2 < 0) ∧
    ∃ i b, ∀ y, (match j with | none => PositiveUnit y | some k => Neighbor k y) →
      FaceInterior c i b (ground y) := by
  have offset (k : Fin 3) : under R j k = layer R j k - (if k = 2 then 1 else 0) := by
    by_cases e : k = 2
    · subst k
      simp only [under,layer,if_neg hj,if_true]
      grind
    · simp only [under,if_neg e]
      grind
  constructor
  · intro x hx
    have hi := ((h.2 x).mp hx 2).2
    simp only [under,if_true] at hi
    grind
  obtain ⟨σ,inj,sur,f,coord⟩ := cell_alignment h
  obtain ⟨i,ei⟩ := sur 2
  refine ⟨i,!(f i),?_⟩
  intro y hy
  constructor
  · rw [coord,ei]
    simp only [ground,under,if_true]
    cases f i <;> simp <;> grind
  · intro k ne
    have ek : σ k ≠ 2 := fun e => ne (inj (e.trans ei.symm))
    have bounds := (layer_region j y).mpr hy (σ k)
    rw [coord,offset]
    simp only [ground,if_neg ek]
    split <;> grind

end Chair.Spatial
