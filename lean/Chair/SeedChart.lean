import Chair.PlacedChair
import Chair.CornerCell
import Chair.CubeMotion

/-!
# Choosing coordinates from one chair (§16)

An arbitrary chair frame gives a common change of coordinates on space.
Orthonormality of the rows suffices. Indeed the three squared errors of
projecting the coordinate vectors onto the row span sum to zero. Hence
the transpose gives an inverse on both sides. Transporting every chair
through the same chart preserves separation and coverage, and puts one
of the chosen chair's cubes on the grid.
-/

namespace Chair.Spatial
open Lean.Grind Std Chair.Orthant Chair.Dissection Chair.Census

universe u
variable {R : Type u} [Field R]

private def rows (s : Cube R) (v : Ray R) : Ray R :=
  fun i => dot (s.A i) v

private theorem dot_comm (a b : Ray R) : dot a b = dot b a := by
  simp only [dot]
  grind

private theorem dot_adjoint (s : Cube R) (x y : Ray R) :
    dot x (s.expand y) = dot (rows s x) y := by
  simp only [dot,Cube.expand,rows]
  grind

private theorem dot_diff (a b c : Ray R) :
    dot a (fun i => b i - c i) = dot a b - dot a c := by
  simp only [dot]
  grind

private def residual (s : Cube R) (i : Fin 3) : Ray R :=
  fun j => axis i j - s.expand (rows s (axis i)) j

private theorem residual_size (s : Cube R) (i : Fin 3) :
    dot (residual s i) (residual s i) =
      1 - (s.A 0 i * s.A 0 i + s.A 1 i * s.A 1 i + s.A 2 i * s.A 2 i) := by
  have vanish : rows s (residual s i) = origin := by
    funext j
    change dot (s.A j) (fun k => axis i k - s.expand (rows s (axis i)) k) = 0
    rw [dot_diff,dot_expand,rows]
    grind
  have step : dot (residual s i) (residual s i) =
      dot (residual s i) (axis i) - dot (rows s (residual s i)) (rows s (axis i)) :=
    (dot_diff _ (axis i) (s.expand (rows s (axis i)))).trans (by rw [dot_adjoint])
  rw [step,vanish,dot_comm,dot_axis]
  have a (j) : rows s (axis i) j = s.A j i := by
    rw [rows,dot_comm,dot_axis]
  simp only [residual,Cube.expand,a,dot,origin,axis,Semiring.zero_mul]
  grind

variable [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

private theorem square_nonneg (x : R) : 0 ≤ x*x := by
  have : 0 ≤ x^2 := OrderedRing.sq_nonneg
  grind

private theorem norm_nonneg (x : Ray R) : 0 ≤ dot x x := by
  have a := square_nonneg (x 0)
  have b := square_nonneg (x 1)
  have c := square_nonneg (x 2)
  unfold dot
  grind

private theorem norm_zero {x : Ray R} (h : dot x x = 0) : x = origin := by
  have a := square_nonneg (x 0)
  have b := square_nonneg (x 1)
  have c := square_nonneg (x 2)
  unfold dot at h
  funext i
  apply Classical.byContradiction
  intro e
  have pos : 0 < (x i)^2 := OrderedRing.sq_pos e
  rcases (show ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 by decide) i with rfl|rfl|rfl <;> grind

private theorem residual_zero (s : Cube R) (i : Fin 3) : residual s i = origin := by
  have size (j) : dot (s.A j) (s.A j) = 1 := (s.orth j j).trans (if_pos rfl)
  have total : dot (residual s 0) (residual s 0) + dot (residual s 1) (residual s 1) +
      dot (residual s 2) (residual s 2) = 0 := by
    have a := size 0
    have b := size 1
    have c := size 2
    simp only [dot] at a b c
    simp only [residual_size]
    grind
  have a := norm_nonneg (residual s 0)
  have b := norm_nonneg (residual s 1)
  have c := norm_nonneg (residual s 2)
  apply norm_zero
  rcases (show ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 by decide) i with rfl|rfl|rfl <;> grind

private theorem rows_expand (s : Cube R) (x : Ray R) : s.expand (rows s x) = x := by
  have id_axis (i : Fin 3) : s.expand (rows s (axis i)) = axis i := by
    funext j
    have h := congrFun (residual_zero s i) j
    unfold residual origin at h
    grind
  funext i
  rw [← dot_axis (s.expand (rows s x)) i,dot_adjoint,dot_comm,← dot_adjoint,id_axis,
    dot_comm,dot_axis]

private theorem rows_isometry (s : Cube R) (x y : Ray R) :
    dot (rows s x) (rows s y) = dot x y := by
  rw [← dot_adjoint,rows_expand]

/-- Map a point from the selected chair frame back to the original space. -/
def seedInv (s : Cube R) (y : Ray R) : Ray R :=
  s.expand (fun i => y i - s.p i)

omit [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
theorem coord_seedInv (s : Cube R) (y : Ray R) : s.coord (seedInv s y) = y := by
  funext i
  rw [Cube.coord,seedInv,dot_expand]
  grind

theorem seedInv_coord (s : Cube R) (x : Ray R) : seedInv s (s.coord x) = x := by
  have e : (fun i => s.coord x i - s.p i) = rows s x := by
    funext i
    simp only [Cube.coord,rows]
    grind
  unfold seedInv
  rw [e,rows_expand]

/-- The same orthonormal change of coordinates applies to every chair. -/
def toSeed (s c : Cube R) : Cube R where
  p := c.coord (seedInv s origin)
  A := fun i => rows s (c.A i)
  orth := by
    intro i j
    rw [rows_isometry,c.orth]

theorem toSeed_coord (s c : Cube R) (x : Ray R) :
    (toSeed s c).coord x = c.coord (seedInv s x) := by
  funext i
  change c.coord (seedInv s origin) i + dot (rows s (c.A i)) x = _
  rw [Cube.coord,Cube.coord,seedInv,seedInv,dot_adjoint,dot_adjoint,dot_diff,dot_diff]
  simp only [dot,origin,Semiring.mul_zero]
  grind

theorem toSeed_part_coord (s c : Cube R) (v : Vec) (x : Ray R) :
    (part (toSeed s c) v).coord x = (part c v).coord (seedInv s x) := by
  funext i
  have e := congrFun (toSeed_coord s c x) i
  simp only [Cube.coord,part] at e ⊢
  grind

def seedFamily (s : Cube R) (H : Cube R → Prop) (d : Cube R) : Prop :=
  ∃ c, H c ∧ toSeed s c = d

theorem toSeed_separated (s : Cube R) {H : Cube R → Prop} (sep : Separated H) :
    Separated (seedFamily s H) := by
  rintro _ ⟨c,hc,rfl⟩ _ ⟨d,hd,rfl⟩ v hv w hw x a b
  rw [Cube.inside,toSeed_part_coord] at a b
  obtain ⟨rfl,rfl⟩ := sep c hc d hd v hv w hw (seedInv s x) a b
  exact ⟨rfl,rfl⟩

theorem toSeed_cover (s : Cube R) {H : Cube R → Prop} (cover : CoversSpace (Parts H)) :
    CoversSpace (Parts (seedFamily s H)) := by
  intro x
  obtain ⟨_,⟨c,hc,v,hv,rfl⟩,h⟩ := cover (seedInv s x)
  refine ⟨_,⟨_,⟨c,hc,rfl⟩,v,hv,rfl⟩,?_⟩
  rw [Cube.contains,toSeed_part_coord]
  exact h

/-- The coordinate change preserves squared distances between points. -/
theorem coord_distance (s : Cube R) (x y : Ray R) :
    dot (fun i => s.coord x i - s.coord y i) (fun i => s.coord x i - s.coord y i) =
      dot (fun i => x i - y i) (fun i => x i - y i) := by
  have e : (fun i => s.coord x i - s.coord y i) = rows s (fun i => x i - y i) := by
    funext i
    simp only [Cube.coord,rows,dot_diff]
    grind
  rw [e,rows_isometry]

private theorem seed_part (s : Cube R) :
    AtCell (part (toSeed s s) ⟨-1,-1,-1⟩) (lower R ⟨-1,-1,-1⟩) := by
  have sign (i : Fin 3) : component ⟨-1,-1,-1⟩ i = -1 := by simp [component]
  have lo (i : Fin 3) : lower R ⟨-1,-1,-1⟩ i = -1 := by
    rw [lower,sign,show (-1 : Int) / 2 = -1 by decide,Ring.intCast_neg_one]
  have formula (x : Ray R) (i : Fin 3) :
      (part (toSeed s s) ⟨-1,-1,-1⟩).coord x i = x i + 1 := by
    rw [toSeed_part_coord]
    have e := congrFun (coord_seedInv s x) i
    simp only [Cube.coord,part,sign,if_true] at e ⊢
    grind
  constructor
  · intro x
    unfold Cube.contains
    apply forall_congr'
    intro i
    rw [formula,lo]
    grind
  · intro x
    unfold Cube.inside
    apply forall_congr'
    intro i
    rw [formula,lo]
    grind

/-- Coverage alone supplies a reference chair. In its coordinates the
all-negative part occupies the grid cell with lower corner (-1,-1,-1). -/
theorem seed_chart (H : Cube R → Prop) (sep : Separated H) (cover : CoversSpace (Parts H)) :
    ∃ s, H s ∧ Separated (seedFamily s H) ∧ CoversSpace (Parts (seedFamily s H)) ∧
      ∃ x, Site x ∧ HasCell (Parts (seedFamily s H)) (lower R x) := by
  obtain ⟨_,⟨s,hs,_⟩,_⟩ := cover origin
  refine ⟨s,hs,toSeed_separated s sep,toSeed_cover s cover,
    ⟨-1,-1,-1⟩,by unfold Site; decide,_,?_,seed_part s⟩
  exact ⟨_,⟨s,hs,rfl⟩,⟨-1,-1,-1⟩,by decide,rfl⟩

end Chair.Spatial
