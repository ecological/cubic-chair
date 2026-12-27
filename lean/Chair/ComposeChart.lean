import Chair.SeedChart

/-!
# Composition of the seed and panel coordinate systems (§16)

An affine chart is determined by its values on the origin and three
unit vectors. Applying the inverse of the first change of coordinates
to the second chart yields a single chart for all the original cubes.
-/

namespace Chair.Spatial
open Lean.Grind Std Chair.Orthant Chair.Dissection

universe u
variable {R : Type u} [Field R]

theorem cube_of_coord {a b : Cube R} (h : ∀ x, a.coord x = b.coord x) : a = b := by
  have hp : a.p = b.p := by
    funext i
    have e := congrFun (h origin) i
    simp only [Cube.coord,origin,dot,Semiring.mul_zero] at e
    grind
  have hA : a.A = b.A := by
    funext i j
    have at_axis (x : Ray R) : dot x (axis j) = x j := by
      rw [← dot_axis x j]
      simp only [dot]
      grind
    have e := congrFun (h (axis j)) i
    simp only [Cube.coord,at_axis,hp] at e
    grind
  cases a
  cases b
  cases hp
  cases hA
  rfl

private def identityChart (R : Type u) [Field R] : Cube R where
  p := origin
  A := axis
  orth := by
    intro i j
    rw [dot_axis,axis]

private theorem identity_coord (x : Ray R) : (identityChart R).coord x = x := by
  funext i
  simp only [Cube.coord,identityChart,origin,dot_axis]
  grind

variable [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

theorem toSeed_part (s a : Cube R) (v : Vec) :
    toSeed s (part a v) = part (toSeed s a) v := by
  apply cube_of_coord
  intro x
  rw [toSeed_coord,toSeed_part_coord]

theorem compose_chart (s z : Cube R) :
    ∃ u : Cube R, ∀ c : Cube R, toSeed z (toSeed s c) = toSeed u c := by
  let t := toSeed s (identityChart R)
  let u := toSeed t z
  have inv (x : Ray R) : seedInv t x = s.coord x := by
    have e : t.coord (s.coord x) = x := by
      unfold t
      rw [toSeed_coord,identity_coord,seedInv_coord]
    exact (congrArg (seedInv t) e.symm).trans (seedInv_coord t _)
  have composite (x : Ray R) : seedInv u x = seedInv s (seedInv z x) := by
    have e : u.coord (seedInv s (seedInv z x)) = x := by
      unfold u
      rw [toSeed_coord,inv,coord_seedInv,coord_seedInv]
    exact (congrArg (seedInv u) e.symm).trans (seedInv_coord u _)
  refine ⟨u,fun c => cube_of_coord ?_⟩
  intro x
  rw [toSeed_coord,toSeed_coord,toSeed_coord,composite]

end Chair.Spatial
