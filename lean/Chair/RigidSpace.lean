import Chair.SolidSpace

/-!
# Distance-preserving maps of space

The images of the three unit vectors, measured from the image of the
origin, form an orthonormal frame. Polarization recovers the coordinates
of every image point in that frame. In particular, surjectivity need
not be assumed when defining a rigid motion by squared distances.
-/

namespace Chair.Spatial
open Lean.Grind Std Chair.Orthant

universe u
variable {R : Type u} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

omit [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
private theorem polarize (x y o : Ray R) :
    2 * dot (fun i => x i - o i) (fun i => y i - o i) =
      distanceSq x o + distanceSq y o - distanceSq x y := by
  simp only [distanceSq,dot]
  grind

private theorem isometry_dot (f : Ray R → Ray R)
    (iso : ∀ x y, distanceSq (f x) (f y) = distanceSq x y) (x y : Ray R) :
    dot (fun i => f x i - f origin i) (fun i => f y i - f origin i) = dot x y := by
  have h := polarize (f x) (f y) (f origin)
  rw [iso,iso,iso,← polarize] at h
  have zero (v : Ray R) : (fun i => v i - origin i) = v := by
    funext i
    unfold origin
    grind
  rw [zero x,zero y] at h
  grind

/-- The coordinates in the image frame recover the original point. -/
theorem isometry_chart (f : Ray R → Ray R)
    (iso : ∀ x y, distanceSq (f x) (f y) = distanceSq x y) :
    ∃ s : Cube R, ∀ x, s.coord (f x) = x := by
  let A := fun (i : Fin 3) (j : Fin 3) => f (axis i) j - f origin j
  have orth : Orthonormal A := by
    intro i j
    unfold A
    rw [isometry_dot f iso,dot_axis,axis]
  refine ⟨⟨fun i => -dot (A i) (f origin),A,orth⟩,?_⟩
  intro x
  funext i
  change -dot (A i) (f origin) + dot (A i) (f x) = x i
  have e : dot (A i) (fun j => f x j - f origin j) = x i :=
    (isometry_dot f iso (axis i) x).trans (dot_axis x i)
  simp only [dot] at e ⊢
  grind

theorem isometry_iff_seed (f : Ray R → Ray R) :
    (∀ x y, distanceSq (f x) (f y) = distanceSq x y) ↔ ∃ s : Cube R, f = seedInv s := by
  constructor
  · intro iso
    obtain ⟨s,h⟩ := isometry_chart f iso
    refine ⟨s,funext fun x => ?_⟩
    exact (seedInv_coord s (f x)).symm.trans (congrArg (seedInv s) (h x))
  · rintro ⟨s,rfl⟩ x y
    have e : distanceSq (s.coord (seedInv s x)) (s.coord (seedInv s y)) =
        distanceSq (seedInv s x) (seedInv s y) := coord_distance s _ _
    rw [coord_seedInv,coord_seedInv] at e
    exact e.symm

theorem isometry_bijective (f : Ray R → Ray R)
    (iso : ∀ x y, distanceSq (f x) (f y) = distanceSq x y) :
    Function.Injective f ∧ Function.Surjective f := by
  obtain ⟨s,rfl⟩ := (isometry_iff_seed f).mp iso
  constructor
  · intro x y e
    exact (coord_seedInv s x).symm.trans ((congrArg s.coord e).trans (coord_seedInv s y))
  · exact fun x => ⟨s.coord x,seedInv_coord s x⟩

end Chair.Spatial
