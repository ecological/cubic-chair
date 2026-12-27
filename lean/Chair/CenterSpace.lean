import Chair.SeedChart

/-!
# Periods of the spatial center set

The center of a placed chair is the origin in its local coordinates.
Every closed part contains this point. In each of the three grid
directions there is a part on each side, so the point is exactly the
integral center of any representing pose. Thus even a period with
arbitrary field coordinates comes from a period of the grid centers.
-/

namespace Chair.Spatial
open Lean.Grind Std Chair.Orthant Chair.Dissection Chair.Census Chair.Panels Chair.Contacts Chair.Rotations

universe u
variable {R : Type u} [Field R]
attribute [local instance] Lean.Grind.Ring.intCast

/-- Centers of the bounding cubes of the chairs in H. -/
def Center (H : Cube R → Prop) (x : Ray R) : Prop :=
  ∃ a, H a ∧ a.coord x = origin

/-- Pose translations are given in ordinary unit coordinates. -/
def gridPoint (R : Type u) [Field R] (z : Vec) : Ray R :=
  fun i => (component z i : R)

private theorem grid_add (z w : Vec) :
    gridPoint R (add z w) = fun i => gridPoint R z i + gridPoint R w i := by
  funext i
  simp only [gridPoint,component,add]
  split <;> first | rw [Ring.intCast_add] | split <;> rw [Ring.intCast_add]

private theorem grid_sub (z w : Vec) :
    gridPoint R (sub z w) = fun i => gridPoint R z i - gridPoint R w i := by
  funext i
  simp only [gridPoint,component,sub]
  split <;> first | rw [Ring.intCast_sub] | split <;> rw [Ring.intCast_sub]

private theorem lower_part (p : Pose) (v : Vec) (i : Fin 3) :
    lower R (cell p v) i = (((2 * component p.d i + component (act p.h v) i) / 2 : Int) : R) := by
  have e : component (cell p v) i = 2 * component p.d i + component (act p.h v) i := by
    simp only [component,cell,twice,add]
    split <;> first | omega | split <;> omega
  rw [lower,e]

private theorem both_sides : ∀ r ∈ allFrames, ∀ i : Fin 3,
    (∃ v ∈ V, component (act r v) i = 1) ∧ (∃ w ∈ V, component (act r w) i = -1) := by
  decide +kernel

variable [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

private theorem grid_injective {z w : Vec} (h : gridPoint R z = gridPoint R w) : z = w := by
  have eq (i : Fin 3) : component z i = component w i :=
    le_antisymm (OrderedRing.le_of_intCast_le_intCast (R := R) _ _ (le_of_eq (congrFun h i)))
      (OrderedRing.le_of_intCast_le_intCast (R := R) _ _ (le_of_eq (congrFun h.symm i)))
  have a : z.x = w.x := eq 0
  have b : z.y = w.y := eq 1
  have c : z.z = w.z := eq 2
  cases z
  cases w
  exact Vec.mk.injEq .. |>.mpr ⟨a,b,c⟩

theorem RepresentsPose.center {a : Cube R} {p : Pose} (hp : RepresentsPose a p)
    {x : Ray R} (h : a.coord x = origin) : x = gridPoint R p.d := by
  have one : (0:R) < 1 := OrderedRing.zero_lt_one
  have partHit (v : Vec) : (part a v).contains x := by
    intro i
    have e := congrFun h i
    simp only [Cube.coord,part,origin] at e ⊢
    split <;> grind
  funext i
  obtain ⟨⟨v,hv,ev⟩,⟨w,hw,ew⟩⟩ := both_sides p.h hp.1 i
  have lo := (((hp.2 v hv).1 x).mp (partHit v) i).1
  have hi := (((hp.2 w hw).1 x).mp (partHit w) i).2
  have a (n : Int) : (2 * n + 1) / 2 = n := by omega
  have b (n : Int) : (2 * n + -1) / 2 = n - 1 := by omega
  rw [lower_part,ev,a] at lo
  rw [lower_part,ew,b,Ring.intCast_sub,Ring.intCast_one] at hi
  unfold gridPoint
  grind

variable {H : Cube R → Prop} {v : Ray R}

theorem center_iff_grid (reg : ∀ a, H a → ∃ p, RepresentsPose a p) (x : Ray R) :
    Center H x ↔ ∃ z, HasCenter (Registered H) z ∧ x = gridPoint R z := by
  constructor
  · rintro ⟨a,ha,e⟩
    obtain ⟨p,hp⟩ := reg a ha
    exact ⟨p.d,⟨_,⟨a,ha,p,hp,rfl⟩,proper_center p⟩,hp.center e⟩
  · rintro ⟨_,⟨_,⟨a,ha,p,hp,rfl⟩,rfl⟩,rfl⟩
    rw [proper_center,← hp.center (coord_seedInv a origin)]
    exact ⟨a,ha,coord_seedInv _ _⟩

theorem registered_no_center_period (reg : ∀ a, H a → ∃ p, RepresentsPose a p)
    (grid : GridTiling rotations binaryBetween (Registered H))
    (per : ∀ x, Center H x ↔ Center H (fun i => x i + v i)) : v = origin := by
  have atGrid (z : Vec) : Center H (gridPoint R z) ↔ HasCenter (Registered H) z := by
    rw [center_iff_grid reg]
    constructor
    · rintro ⟨w,hw,e⟩
      exact (grid_injective e).symm ▸ hw
    · intro h
      exact ⟨z,h,rfl⟩
  obtain ⟨p,hp,_⟩ := grid.cover ones (by unfold Site; decide)
  have start := (atGrid p.d).mpr ⟨p,hp,rfl⟩
  obtain ⟨z,_,e⟩ := (center_iff_grid reg _).mp ((per _).mp start)
  have shift : v = gridPoint R (sub z p.d) := by
    rw [grid_sub]
    funext i
    have eq := congrFun e i
    grind
  have vanish : sub z p.d = zero := by
    apply grid.no_center_period
    intro w
    rw [← atGrid,← atGrid,grid_add,← shift]
    exact per _
  rw [shift,vanish]
  funext i
  simp [gridPoint,component,zero,origin,Ring.intCast_zero]

theorem chart_center (s : Cube R) (x : Ray R) :
    Center (seedFamily s H) (s.coord x) ↔ Center H x := by
  constructor
  · rintro ⟨_,⟨a,ha,rfl⟩,e⟩
    rw [toSeed_coord,seedInv_coord] at e
    exact ⟨a,ha,e⟩
  · rintro ⟨a,ha,e⟩
    refine ⟨_,⟨a,ha,rfl⟩,?_⟩
    rw [toSeed_coord,seedInv_coord,e]

/-- The linear part of the chart transports a candidate period.
The origin need not have been chosen at a center. -/
theorem chart_no_center_period (s : Cube R)
    (reg : ∀ a, seedFamily s H a → ∃ p, RepresentsPose a p)
    (grid : GridTiling rotations binaryBetween (Registered (seedFamily s H)))
    (per : ∀ x, Center H x ↔ Center H (fun i => x i + v i)) : v = origin := by
  let w : Ray R := fun i => Chair.Orthant.dot (s.A i) v
  have shift (x : Ray R) : s.coord (fun i => x i + v i) = fun i => s.coord x i + w i := by
    funext i
    simp only [Cube.coord,w,Chair.Orthant.dot]
    grind
  have vanish : w = origin := by
    apply registered_no_center_period reg grid
    intro y
    obtain ⟨x,rfl⟩ : ∃ x, s.coord x = y := ⟨_,coord_seedInv s y⟩
    rw [← shift,chart_center,chart_center]
    exact per _
  have e : s.coord v = s.coord origin := by
    have a := shift origin
    rw [vanish] at a
    simpa only [origin,field_laws.zero_add,field_laws.add_zero] using a
  exact (seedInv_coord s v).symm.trans ((congrArg (seedInv s) e).trans (seedInv_coord s origin))

end Chair.Spatial
