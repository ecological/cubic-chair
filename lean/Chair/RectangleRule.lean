import Chair.SeedChart
import Chair.PanelAxes
import Chair.MarkedSquare

/-!
# The two colors on shared open rectangles (§16)

In each orthonormal chart, read the prescribed colors on the exposed
panels of every chair. Faces along internal seams have no prescribed
color. Agreement is tested on every projected open rectangle common
to two faces in the coordinate plane. Quantifying over charts allows
any choice of the plane and its two tangent axes.
-/

namespace Chair.Spatial
open Lean.Grind Std Chair.Orthant Chair.Dissection Chair.Panels
universe u
variable {R : Type u} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

/-- Each exposed face keeps its original local index and end after
a common change of coordinates. -/
def ReadPanels (H : Cube R → Prop) (s : Cube R) (ink : Paint R) : Prop :=
  ∀ a, H a → ∀ v k b i, ((v,down k b),i) ∈ panels.zipIdx 1 →
    ink (toSeed s (part a v)) k b = marked i

def RectangleRule (H : Cube R → Prop) : Prop :=
  ∀ s : Cube R, ∃ ink, Matches (seedFamily s (Parts H)) ink ∧ ReadPanels H s ink

theorem chart_sep {T : Cube R → Prop} (sep : DisjointCubes T) (s : Cube R) :
    DisjointCubes (seedFamily s T) := by
  rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ ne x hx hy
  rw [Cube.inside,toSeed_coord] at hx hy
  exact sep a ha b hb (fun e => ne (congrArg (toSeed s) e)) (seedInv s x) hx hy

theorem chart_cover {T : Cube R → Prop} (cov : CoversSpace T) (s : Cube R) :
    CoversSpace (seedFamily s T) := by
  intro x
  obtain ⟨a,ha,hx⟩ := cov (seedInv s x)
  refine ⟨_,⟨a,ha,rfl⟩,?_⟩
  rw [Cube.contains,toSeed_coord]
  exact hx

end Chair.Spatial
