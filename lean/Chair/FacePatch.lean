import Chair.PlaneAxis
import Chair.OpenBox
import Chair.CornerCell

/-!
# Rectangles on a face of a spatial cube (§16)

Coordinates are chosen with the marked reference square in z = 0.
A full open box projects to a nondegenerate open rectangle. The face
test specifies the index and end of the local unit interval. In the
other two local coordinates the inequalities are strict.
-/

namespace Chair.Spatial
open Lean.Grind Std Chair.Orthant
universe u
variable {R : Type u} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

def FaceInterior (c : Cube R) (i : Fin 3) (b : Bool) (x : Ray R) : Prop :=
  c.coord x i = (if b then 1 else 0) ∧
    ∀ j, j ≠ i → 0 < c.coord x j ∧ c.coord x j < 1

def Bottom (c : Cube R) (i : Fin 3) (b : Bool) : Prop :=
  if b then c.p i = 1 ∧ opposite (c.A i) = axis 2
  else c.p i = 0 ∧ c.A i = axis 2

def Patch (c : Cube R) (i : Fin 3) (b : Bool) (U : Ray R → Prop) : Prop :=
  ∃ l x h, Box l h x ∧ ∀ y, Box l h y → U y ∧ FaceInterior c i b (ground y)

omit [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
private theorem horizontal {c : Cube R} {i j : Fin 3} {b : Bool}
    (f : Bottom c i b) (ne : j ≠ i) : c.A j 2 = 0 := by
  have k := c.orth j i
  rw [if_neg ne] at k
  have a : dot (c.A j) (axis 2) = c.A j 2 := by
    simp only [dot,axis]
    simp [Semiring.mul_one,Semiring.mul_zero]
    grind
  unfold Bottom at f
  split at f
  · have e : dot (c.A j) (opposite (c.A i)) = -dot (c.A j) (c.A i) := by
      simp only [dot,opposite,Ring.mul_neg]
      grind
    rw [f.2,k,a] at e
    grind
  · rw [f.2,a] at k
    exact k

omit [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
theorem bottom_coord {c : Cube R} {i : Fin 3} {b : Bool} (f : Bottom c i b) (x : Ray R) :
    c.coord x i = if b then 1 - x 2 else x 2 := by
  unfold Bottom at f
  split at f
  · next e =>
    have g : dot (opposite (c.A i)) x = - dot (c.A i) x := by
      simp only [dot,opposite,Ring.neg_mul]
      grind
    rw [f.2,dot_axis] at g
    rw [Cube.coord,f.1,if_pos e]
    grind
  · next e =>
    rw [Cube.coord,f.1,f.2,if_neg e,dot_axis]
    grind

omit [LE R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
theorem bottom_projection {c : Cube R} {i : Fin 3} {b : Bool} (f : Bottom c i b)
    {x : Ray R} (inside : c.inside x) : FaceInterior c i b (ground x) := by
  constructor
  · rw [bottom_coord f,show ground x 2 = 0 by rfl]
    split <;> grind
  · intro j ne
    have h : c.coord (ground x) j = c.coord x j := by
      simp only [Cube.coord,dot,horizontal f ne,Semiring.zero_mul,
        show ground x 0 = x 0 by rfl,show ground x 1 = x 1 by rfl]
    rw [h]
    exact inside j

theorem bottom_patch {c : Cube R} {i : Fin 3} {b : Bool} (f : Bottom c i b)
    {x : Ray R} (inside : c.inside x) {U : Ray R → Prop} (openU : Near U x) : Patch c i b U := by
  obtain ⟨l,h,mid,sub⟩ := openU.inter (inside_near inside)
  exact ⟨l,x,h,mid,fun y hy => ⟨(sub y hy).1,bottom_projection f (sub y hy).2⟩⟩

/-- The selected entire closed square, including the boundary. -/
def WholeBottom (c : Cube R) (i : Fin 3) (b : Bool) : Prop :=
  ∀ x, (c.contains x ∧ c.coord x i = if b then 1 else 0) ↔
    (x 2 = 0 ∧ ∀ j, 0 ≤ x j ∧ x j ≤ 1)

theorem bottom_whole {c : Cube R} {i : Fin 3} {b : Bool} (f : Bottom c i b)
    (cell : AtCell c origin) : WholeBottom c i b := by
  intro x
  rw [cell.1,bottom_coord f]
  unfold origin
  simp only [field_laws.zero_add]
  split <;> grind

end Chair.Spatial
