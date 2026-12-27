import Chair.RectangleRule
import Chair.ComposeChart

/-! # Invariance of the rectangle rule under a change of frame (§16) -/

namespace Chair.Spatial
open Lean.Grind Std Chair.Orthant
universe u
variable {R : Type u} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

/-- Read the labels in the composite chart. The same ink then works
for every part in the new frame, including both sides of each seam. -/
theorem RectangleRule.change {H : Cube R → Prop} (h : RectangleRule H) (s : Cube R) :
    RectangleRule (seedFamily s H) := by
  intro z
  obtain ⟨u,comp⟩ := compose_chart s z
  obtain ⟨ink,rule,read⟩ := h u
  have sub : ∀ c, seedFamily z (Parts (seedFamily s H)) c → seedFamily u (Parts H) c := by
    rintro _ ⟨_,⟨_,⟨a,ha,rfl⟩,v,hv,rfl⟩,rfl⟩
    rw [← toSeed_part,comp]
    exact ⟨_,⟨a,ha,v,hv,rfl⟩,rfl⟩
  refine ⟨ink,fun a ha b hb => rule a (sub a ha) b (sub b hb),?_⟩
  rintro _ ⟨a,ha,rfl⟩ v k b i hi
  rw [← toSeed_part,comp]
  exact read a ha v k b i hi

end Chair.Spatial
