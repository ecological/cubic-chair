import Chair.SpatialBinary
import ChairReal.Symmetry

/-!
# Closed spatial supertiles for the binary chair

A registered pose represents the union of seven **closed** grid cubes.
The level chart translates and doubles before returning through the
previous chart. Its zeroth map is the inverse of the seed coordinates.
Consequently all the unions below are statements about subsets of the
original space, including points on seams.
-/

namespace Chair.Spatial
open Lean.Grind Std Chair.Orthant Chair.Dissection Chair.Census Chair.Panels
open Chair.Contacts Chair.Rotations
universe u
variable {R : Type u} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]
attribute [local instance] Lean.Grind.Ring.intCast

def closedSite (x : Vec) (y : Ray R) : Prop :=
  ∀ i, lower R x i ≤ y i ∧ y i ≤ lower R x i + 1

def gridSolid (p : Pose) (y : Ray R) : Prop := ∃ x ∈ cells p, closedSite x y

omit [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
theorem RepresentsPose.gridSolid_eq {b : Cube R} {p : Pose} (hb : RepresentsPose b p) :
    gridSolid p = Solid b := by
  funext y
  apply propext
  constructor
  · rintro ⟨x,hx,h⟩
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
    exact ⟨v,hv,((hb.2 v hv).1 _).mpr h⟩
  · rintro ⟨v,hv,h⟩
    exact ⟨_,List.mem_map.mpr ⟨v,hv,rfl⟩,((hb.2 v hv).1 _).mp h⟩

omit [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
theorem RepresentsPose.proper_gridSolid {b : Cube R} {p : Pose} (hb : RepresentsPose b p) :
    gridSolid (properPose p) = Solid b := by
  rw [← hb.gridSolid_eq]
  funext y
  simp only [gridSolid,(proper_cells p).mem_iff]

/-- The offset a belongs to the finer grid. -/
def magnify (a : Vec) (y : Ray R) : Ray R := fun i => gridPoint R a i + 2 * y i

omit [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
private theorem lower_subsite {x s : Vec} (a : Vec) (hx : Site x) (hs : s ∈ corners) (i : Fin 3) :
    lower R (add (twice a) (add (twice x) s)) i =
      gridPoint R a i + 2 * lower R x i + (if component s i = -1 then 0 else 1) := by
  have odd : component x i % 2 = 1 := by
    simp only [Site,component] at hx ⊢
    split <;> first | omega | split <;> omega
  have step : component s i = -1 ∨ component s i = 1 :=
    (show ∀ w ∈ corners, ∀ j, component w j = -1 ∨ component w j = 1 by decide) _ hs _
  have e : component (add (twice a) (add (twice x) s)) i =
      2 * component a i + 2 * component x i + component s i := by
    simp only [component,twice,add]
    split <;> first | omega | split <;> omega
  rw [lower,e,lower,gridPoint]
  split
  · rw [show (2 * component a i + 2 * component x i + component s i) / 2 =
        component a i + (component x i / 2 + component x i / 2) by omega,
      Ring.intCast_add,Ring.intCast_add]
    grind
  · rw [show (2 * component a i + 2 * component x i + component s i) / 2 =
        component a i + (component x i / 2 + component x i / 2) + 1 by omega,
      Ring.intCast_add,Ring.intCast_add,Ring.intCast_add,Ring.intCast_one]
    grind

/-- The enlarged cube is exactly the union of its eight subcubes. -/
theorem closedSite_magnify (a : Vec) {x : Vec} (hx : Site x) (y : Ray R) :
    closedSite x y ↔
      ∃ s ∈ corners, closedSite (add (twice a) (add (twice x) s)) (magnify a y) := by
  classical
  constructor
  · intro h
    let f := fun i => if 2 * y i ≤ 2 * lower R x i + 1 then (-1 : Int) else 1
    let s : Vec := ⟨f 0,f 1,f 2⟩
    have hs : s ∈ corners := by
      have e : ∀ i, f i = -1 ∨ f i = 1 := by intro i; unfold f; split <;> simp
      have signs : ∀ j ∈ [(-1 : Int),1], ∀ k ∈ [(-1 : Int),1], ∀ l ∈ [(-1 : Int),1],
          (⟨j,k,l⟩ : Vec) ∈ corners := by decide
      exact signs (f 0) (by simpa using e 0) (f 1) (by simpa using e 1) (f 2) (by simpa using e 2)
    refine ⟨s,hs,fun i => ?_⟩
    have eq : component s i = f i := by
      rcases (show ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 by decide) i with rfl|rfl|rfl <;> rfl
    have hi := h i
    simp only [lower_subsite a hx hs,eq,f,magnify]
    split <;> simp <;> grind
  · rintro ⟨s,hs,h⟩ i
    have hi := h i
    simp only [lower_subsite a hx hs,magnify] at hi
    split at hi <;> grind

theorem gridSolid_magnify (a : Vec) {p : Pose} (hp : p.h ∈ rotations) (y : Ray R) :
    gridSolid p y ↔ ∃ q, Child (expand a p) q ∧ gridSolid q (magnify a y) := by
  constructor
  · rintro ⟨x,hx,h⟩
    obtain ⟨s,hs,hit⟩ := (closedSite_magnify a (site_of_mem hp hx) y).mp h
    obtain ⟨q,hq,mem⟩ := (expanded_group_footprint a hp _).mpr ⟨x,hx,s,hs,rfl⟩
    exact ⟨q,hq,_,mem,hit⟩
  · rintro ⟨q,hq,z,hz,hit⟩
    obtain ⟨x,hx,s,hs,rfl⟩ := (expanded_group_footprint a hp z).mp ⟨q,hq,hz⟩
    exact ⟨x,hx,(closedSite_magnify a (site_of_mem hp hx) y).mpr ⟨s,hs,hit⟩⟩

theorem magnify_bijective (a : Vec) :
    Function.Injective (magnify (R := R) a) ∧ Function.Surjective (magnify (R := R) a) := by
  constructor
  · intro x y e
    funext i
    have h := congrFun e i
    unfold magnify at h
    grind
  · intro y
    refine ⟨fun i => (2 : R)⁻¹ * (y i - gridPoint R a i),?_⟩
    funext i
    have one : (0 : R) < 1 := OrderedRing.zero_lt_one
    have two : (2 : R) ≠ 0 := by grind
    rw [magnify,← Semiring.mul_assoc,Field.mul_inv_cancel two,Semiring.one_mul]
    grind

/-- Map normalized coordinates at level n to the original space. -/
def levelMap (s : Cube R) (a : Nat → Vec) : Nat → Ray R → Ray R
  | 0 => seedInv s
  | n + 1 => fun y => levelMap s a n (magnify (a n) y)

theorem levelMap_bijective (s : Cube R) (a : Nat → Vec) (n : Nat) :
    Function.Injective (levelMap s a n) ∧ Function.Surjective (levelMap s a n) := by
  induction n with
  | zero =>
    constructor
    · intro x y e
      exact (coord_seedInv s x).symm.trans ((congrArg s.coord e).trans (coord_seedInv s y))
    · exact fun x => ⟨s.coord x,seedInv_coord s x⟩
  | succ n ih =>
    obtain ⟨inj,sur⟩ := magnify_bijective (R := R) (a n)
    refine ⟨fun _ _ e => inj (ih.1 e),?_⟩
    intro x
    obtain ⟨y,rfl⟩ := ih.2 x
    obtain ⟨z,rfl⟩ := sur y
    exact ⟨z,rfl⟩

theorem levelMap_distance (s : Cube R) (a : Nat → Vec) (n : Nat) (x y : Ray R) :
    distanceSq (levelMap s a n x) (levelMap s a n y) = 4 ^ n * distanceSq x y := by
  induction n generalizing x y with
  | zero =>
    have e : distanceSq (s.coord (seedInv s x)) (s.coord (seedInv s y)) =
        distanceSq (seedInv s x) (seedInv s y) := coord_distance s _ _
    rw [coord_seedInv,coord_seedInv] at e
    rw [Semiring.pow_zero,Semiring.one_mul]
    exact e.symm
  | succ n ih =>
    have mag : distanceSq (magnify (a n) x) (magnify (a n) y) = 4 * distanceSq x y := by
      simp only [distanceSq,magnify,Chair.Orthant.dot]
      grind
    rw [levelMap,ih,mag,Semiring.pow_succ,Semiring.mul_assoc]

/-- Each level solid is the image of the closed chair in its normalized pose. -/
def levelSolid (s : Cube R) (a : Nat → Vec) (n : Nat) (p : Pose) (x : Ray R) : Prop :=
  ∃ y, gridSolid p y ∧ levelMap s a n y = x

theorem levelSolid_iff (s : Cube R) (a : Nat → Vec) (n : Nat) (p : Pose) (y : Ray R) :
    levelSolid s a n p (levelMap s a n y) ↔ gridSolid p y := by
  constructor
  · rintro ⟨z,hz,e⟩
    exact (levelMap_bijective s a n).1 e ▸ hz
  · exact fun h => ⟨y,h,rfl⟩

theorem levelSolid_zero (s b : Cube R) (a : Nat → Vec) {p : Pose}
    (hp : RepresentsPose (toSeed s b) p) : levelSolid s a 0 (properPose p) = Solid b := by
  funext x
  obtain ⟨y,rfl⟩ := (levelMap_bijective s a 0).2 x
  apply propext
  rw [levelSolid_iff,hp.proper_gridSolid,levelMap]
  simp only [Solid,Cube.contains,toSeed_part_coord]

/-- Set equality at all points, including boundaries shared by children. -/
theorem levelSolid_union (s : Cube R) (a : Nat → Vec) (n : Nat) {p : Pose}
    (hp : p.h ∈ rotations) (x : Ray R) :
    levelSolid s a (n+1) p x ↔
      ∃ q, Child (expand (a n) p) q ∧ levelSolid s a n q x := by
  obtain ⟨y,rfl⟩ := (levelMap_bijective s a (n+1)).2 x
  rw [levelSolid_iff,gridSolid_magnify (a n) hp]
  simp only [levelMap,levelSolid_iff]

variable {H : Cube R → Prop} {s : Cube R}

/-- The zeroth level recovers precisely the given family of closed solids,
including solids whose original placements reversed orientation. -/
theorem CompleteChart.level_zero (reg : CompleteChart (seedFamily s H))
    (a : Nat → Vec) (S : Ray R → Prop) :
    (∃ b, H b ∧ Solid b = S) ↔
    ∃ p, Registered (seedFamily s H) p ∧ levelSolid s a 0 p = S := by
  constructor
  · rintro ⟨b,hb,rfl⟩
    obtain ⟨p,hp⟩ := reg.1 _ ⟨b,hb,rfl⟩
    exact ⟨_,⟨_,⟨b,hb,rfl⟩,p,hp,rfl⟩,levelSolid_zero s b a hp⟩
  · rintro ⟨_,⟨_,⟨b,hb,rfl⟩,p,hp,rfl⟩,rfl⟩
    exact ⟨b,hb,(levelSolid_zero s b a hp).symm⟩

theorem parent_unique {T : Pose → Prop} {b : Vec} (t : GridTiling rotations binaryBetween T)
    (co : ∀ c, GroupAt T c → SameParity b c.d) {q : Pose} (hq : T q) :
    ∃ p, Parent T b p ∧ Child (expand b p) q ∧
      ∀ r, Parent T b r → Child (expand b r) q → r = p := by
  obtain ⟨c,hc,h,unique⟩ := t.unique_group hq
  obtain ⟨p,rfl⟩ := expand_of_parity (co c hc)
  exact ⟨p,hc,h,fun r hr h' => expand_inj (unique _ hr h')⟩

/-- The grid normalization may vary by an offset at each level.
The physical images, unions, and level-zero family use the initial space. -/
def GeometricHierarchy (s : Cube R) (H : Cube R → Prop) : Prop :=
  ∃ (F : Nat → Pose → Prop) (a : Nat → Vec), F 0 = Registered (seedFamily s H) ∧
    (∀ S, (∃ b, H b ∧ Solid b = S) ↔ ∃ p, F 0 p ∧ levelSolid s a 0 p = S) ∧
    ∀ n, GridTiling rotations binaryBetween (F n) ∧
      (Function.Injective (levelMap s a n) ∧ Function.Surjective (levelMap s a n)) ∧
      (∀ x y, distanceSq (levelMap s a n x) (levelMap s a n y) = 4 ^ n * distanceSq x y) ∧
      (∀ p, F n p → ∃ b : Cube R, RepresentsPose b p ∧
        ∀ y, levelSolid s a n p (levelMap s a n y) ↔ Solid b y) ∧
      F (n+1) = Parent (F n) (a n) ∧
      (∀ p, F (n+1) p → ∀ x, levelSolid s a (n+1) p x ↔
        ∃ q, F n q ∧ Child (expand (a n) p) q ∧ levelSolid s a n q x) ∧
      (∀ q, F n q → ∃ p, F (n+1) p ∧ Child (expand (a n) p) q ∧
        ∀ r, F (n+1) r → Child (expand (a n) r) q → r = p)

theorem CompleteChart.geometricHierarchy (reg : CompleteChart (seedFamily s H)) :
    GeometricHierarchy s H := by
  obtain ⟨F,a,base,levels⟩ := reg.2.2.1
  refine ⟨F,a,base,?_,fun n => ?_⟩
  · rw [base]
    exact reg.level_zero a
  obtain ⟨t,_,_,co,up⟩ := levels n
  refine ⟨t,levelMap_bijective s a n,levelMap_distance s a n,?_,up,?_,?_⟩
  · intro p hp
    obtain ⟨b,hb⟩ := pose_exists R (t.frame p hp)
    exact ⟨b,hb,fun y => (levelSolid_iff s a n p y).trans (by rw [hb.gridSolid_eq])⟩
  · intro p hp x
    have g : GroupAt (F n) (expand (a n) p) := by rw [up] at hp; exact hp
    rw [levelSolid_union s a n ((levels (n+1)).1.frame p hp)]
    exact ⟨fun ⟨q,h,z⟩ => ⟨q,g.mem h,h,z⟩,fun ⟨q,_,h,z⟩ => ⟨q,h,z⟩⟩
  · rw [up]
    exact fun _ hq => parent_unique t co hq


/-! ## Recognition from unmarked geometry

At unit scale, the presence of another center at distance two detects an
outer tile. Its center is diagonally displaced from the core center. The
core center is the unique such neighboring center **outside** the tile.
A core keeps its own center. Neither test needs a distinguished frame.
-/

namespace Recognition

def normSq (v : Vec) : Int := v.x * v.x + v.y * v.y + v.z * v.z

private theorem bounds {k : Int} (h : k * k ≤ 4) : k ∈ [(-2 : Int),-1,0,1,2] := by
  by_cases l : k < -2
  · have b := Int.mul_le_mul_of_nonneg_left (show 3 ≤ -k by omega) (show 0 ≤ -k by omega)
    rw [Int.neg_mul_neg] at b
    omega
  by_cases r : 2 < k
  · have b := Int.mul_le_mul_of_nonneg_left (show 3 ≤ k by omega) (show 0 ≤ k by omega)
    omega
  simp
  omega

private theorem short_vectors (d : Vec) (h : normSq d ≤ 4) :
    (normSq d = 3 ↔ d ∈ corners) ∧ (normSq d = 4 ↔ d ∈ axialSteps) := by
  have box : ∀ i ∈ [(-2 : Int),-1,0,1,2], ∀ j ∈ [(-2 : Int),-1,0,1,2],
      ∀ k ∈ [(-2 : Int),-1,0,1,2], (normSq ⟨i,j,k⟩ = 3 ↔ (⟨i,j,k⟩ : Vec) ∈ corners) ∧
        (normSq ⟨i,j,k⟩ = 4 ↔ (⟨i,j,k⟩ : Vec) ∈ axialSteps) := by decide +kernel
  have pos (n : Int) : 0 ≤ n*n := by
    rcases Int.le_total 0 n with l|r
    · exact Int.mul_nonneg l l
    · have e := Int.mul_nonneg (show 0 ≤ -n by omega) (show 0 ≤ -n by omega)
      rwa [Int.neg_mul_neg] at e
  have x := pos d.x
  have y := pos d.y
  have z := pos d.z
  unfold normSq at h
  exact box d.x (bounds (by omega)) d.y (bounds (by omega)) d.z (bounds (by omega))

theorem corners_iff (d : Vec) : normSq d = 3 ↔ d ∈ corners := by
  exact ⟨fun h => (short_vectors d (by omega)).1.mp h,
    (show ∀ z ∈ corners, normSq z = 3 by decide) d⟩

theorem axial_iff (d : Vec) : normSq d = 4 ↔ d ∈ axialSteps := by
  exact ⟨fun h => (short_vectors d (by omega)).2.mp h,
    (show ∀ z ∈ axialSteps, normSq z = 4 by decide) d⟩

omit [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
theorem distance_grid (x y : Vec) :
    distanceSq (gridPoint R x) (gridPoint R y) = (normSq (sub x y) : R) := by
  change ((x.x:R) - (y.x:R)) * ((x.x:R) - (y.x:R)) +
    ((x.y:R) - (y.y:R)) * ((x.y:R) - (y.y:R)) +
    ((x.z:R) - (y.z:R)) * ((x.z:R) - (y.z:R)) = _
  simp only [normSq,sub,Ring.intCast_add,Ring.intCast_mul,Ring.intCast_sub]

theorem cast_inj {k l : Int} (h : (k:R) = (l:R)) : k = l :=
  le_antisymm (OrderedRing.le_of_intCast_le_intCast (R := R) _ _ (le_of_eq h))
    (OrderedRing.le_of_intCast_le_intCast (R := R) _ _ (le_of_eq h.symm))

theorem distance_three (x y : Vec) :
    distanceSq (gridPoint R x) (gridPoint R y) = 3 ↔ sub x y ∈ corners := by
  rw [distance_grid,← corners_iff]
  exact ⟨fun h => cast_inj (R := R) (l := 3) (h.trans (Ring.intCast_ofNat 3).symm),
    fun h => by rw [h,Ring.intCast_ofNat]⟩

theorem distance_four (x y : Vec) :
    distanceSq (gridPoint R x) (gridPoint R y) = 4 ↔ sub x y ∈ axialSteps := by
  rw [distance_grid,← axial_iff]
  exact ⟨fun h => cast_inj (R := R) (l := 4) (h.trans (Ring.intCast_ofNat 4).symm),
    fun h => by rw [h,Ring.intCast_ofNat]⟩

private theorem corner_coordinate {z : Vec} (hz : z ∈ corners) (i : Fin 3) :
    component z i = -1 ∨ component z i = 1 :=
  (show ∀ w ∈ corners, ∀ j, component w j = -1 ∨ component w j = 1 by decide) z hz i

omit [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
private theorem lower_corner (a : Vec) {v : Vec} (hv : v ∈ corners) (i : Fin 3) :
    lower R (add (twice a) v) i =
      if component v i = -1 then gridPoint R a i - 1 else gridPoint R a i := by
  have h := corner_coordinate hv i
  have e : component (add (twice a) v) i = 2 * component a i + component v i := by
    simp only [component,twice,add]
    split <;> first | omega | split <;> omega
  rw [lower,e,gridPoint]
  split
  · rw [show (2 * component a i + component v i) / 2 = component a i - 1 by omega,
      Ring.intCast_sub,Ring.intCast_one]
  · rw [show (2 * component a i + component v i) / 2 = component a i by omega]

private theorem hit_corner {a z v : Vec} (hz : sub z a ∈ corners) (hv : v ∈ corners) :
    closedSite (add (twice a) v) (gridPoint R z) ↔ sub z a = v := by
  have test (i : Fin 3) :
      (lower R (add (twice a) v) i ≤ gridPoint R z i ∧
        gridPoint R z i ≤ lower R (add (twice a) v) i + 1) ↔ component (sub z a) i = component v i := by
    have eq : component (sub z a) i = component z i - component a i := by
      simp only [component,sub]
      split <;> first | rfl | split <;> rfl
    have e : (component (sub z a) i : R) = gridPoint R z i - gridPoint R a i := by
      rw [eq,Ring.intCast_sub]; rfl
    have one : (0:R) < 1 := OrderedRing.zero_lt_one
    rw [lower_corner a hv]
    rcases corner_coordinate hz i with k|k <;> rcases corner_coordinate hv i with l|l <;>
      simp only [k,l,Ring.intCast_neg_one,Ring.intCast_one] at e ⊢ <;> grind
  constructor
  · intro h
    have x : (sub z a).x = v.x := (test 0).mp (h 0)
    have y : (sub z a).y = v.y := (test 1).mp (h 1)
    have w : (sub z a).z = v.z := (test 2).mp (h 2)
    exact (Vec.mk.injEq ..).mpr ⟨x,y,w⟩
  · exact fun h i => (test i).mpr (by rw [h])

set_option maxHeartbeats 3000000 in
private theorem hole_table : ∀ h ∈ rotations,
    (∀ v ∈ V, act h v ∈ corners ∧ act h v ≠ act h ones) ∧
    act h ones ∈ corners ∧ ∀ d ∈ corners, d ≠ act h ones → ∃ v ∈ V, d = act h v := by
  rw [catalogue_correct.1]
  decide +kernel

theorem outside_corner {p : Pose} (hp : p.h ∈ rotations) {z : Vec} (hz : sub z p.d ∈ corners) :
    ¬ gridSolid p (gridPoint R z) ↔ sub z p.d = act p.h ones := by
  obtain ⟨step,_,rest⟩ := hole_table p.h hp
  constructor
  · intro h
    apply Classical.byContradiction
    intro ne
    obtain ⟨v,hv,e⟩ := rest _ hz ne
    exact h ⟨_,List.mem_map.mpr ⟨v,hv,rfl⟩,(hit_corner hz (step v hv).1).mpr e⟩
  · rintro e ⟨x,hx,h⟩
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
    exact (step v hv).2 (((hit_corner hz (step v hv).1).mp h).symm.trans e)


/-- The center of the tight circumscribed ball of a scale-2^n chair. -/
def IsCenter (n : Nat) (S : Ray R → Prop) (x : Ray R) : Prop :=
  ∀ y, S y → distanceSq x y ≤ 4 ^ n * 3

def Family (s : Cube R) (a : Nat → Vec) (n : Nat) (T : Pose → Prop)
    (S : Ray R → Prop) : Prop := ∃ p, T p ∧ levelSolid s a n p = S

def HasPeer (n : Nat) (U : (Ray R → Prop) → Prop) (x : Ray R) : Prop :=
  ∃ S, U S ∧ ∃ z, IsCenter n S z ∧ distanceSq z x = 4 ^ n * 4

/-- A candidate parent center read from the unmarked physical family. -/
def Selects (n : Nat) (U : (Ray R → Prop) → Prop) (S : Ray R → Prop) (y : Ray R) : Prop :=
  ∃ x, IsCenter n S x ∧
    ((¬ HasPeer n U x ∧ y = x) ∨
      (HasPeer n U x ∧ (∃ B, U B ∧ IsCenter n B y) ∧ distanceSq y x = 4 ^ n * 3 ∧ ¬ S y))

def Image (f : Ray R → Ray R) (S : Ray R → Prop) (x : Ray R) : Prop :=
  ∃ y, S y ∧ f y = x

structure Similarity (n : Nat) (f : Ray R → Ray R) : Prop where
  inj : Function.Injective f
  sur : Function.Surjective f
  dist : ∀ x y, distanceSq (f x) (f y) = 4 ^ n * distanceSq x y

private theorem scale_le {u v : R} (n : Nat) :
    4 ^ n * u ≤ 4 ^ n * v ↔ u ≤ v := by
  have pos : (0:R) < 4 ^ n := by
    have one : (0:R) < 1 := OrderedRing.zero_lt_one
    induction n with
    | zero => rw [Semiring.pow_zero]; exact one
    | succ n ih => rw [Semiring.pow_succ]; exact OrderedRing.mul_pos ih (by grind)
  exact ⟨fun h => not_lt.mp fun ht => not_lt_of_ge h (OrderedRing.mul_lt_mul_of_pos_left ht pos),
    fun h => OrderedRing.mul_le_mul_of_nonneg_left h (le_of_lt pos)⟩

private theorem scale_eq {u v : R} (n : Nat) :
    4 ^ n * u = 4 ^ n * v ↔ u = v :=
  ⟨fun h => le_antisymm ((scale_le n).mp (le_of_eq h)) ((scale_le n).mp (le_of_eq h.symm)),
    fun e => by rw [e]⟩

variable {n : Nat} {a : Nat → Vec} {T : Pose → Prop} {p q c : Pose} {f : Ray R → Ray R}

theorem Similarity.center_iff (hf : Similarity n f) (hp : p.h ∈ rotations) (x : Ray R) :
    IsCenter n (Image f (gridSolid p)) x ↔ x = f (gridPoint R p.d) := by
  obtain ⟨b,hb⟩ := pose_exists R hp
  obtain ⟨z,rfl⟩ := hf.sur x
  rw [hb.gridSolid_eq]
  constructor
  · intro h
    apply congrArg f
    apply hb.center
    apply (solid_center b z).mpr
    intro y hy
    have d := h _ ⟨y,hy,rfl⟩
    rwa [hf.dist,scale_le] at d
  · rintro e _ ⟨y,hy,rfl⟩
    rw [hf.dist,scale_le]
    apply (solid_center b z).mp _ _ hy
    rw [hf.inj e,← hb.center (coord_seedInv b origin),coord_seedInv]

theorem level_similarity (s : Cube R) (a : Nat → Vec) (n : Nat) :
    Similarity n (levelMap s a n) :=
  ⟨(levelMap_bijective s a n).1,(levelMap_bijective s a n).2,levelMap_distance s a n⟩

def location (s : Cube R) (a : Nat → Vec) (n : Nat) (p : Pose) :=
  levelMap s a n (gridPoint R p.d)

theorem level_center (hp : p.h ∈ rotations) (x : Ray R) :
    IsCenter n (levelSolid s a n p) x ↔ x = location s a n p :=
  (level_similarity s a n).center_iff hp x

private theorem shift (x y : Vec) : y = add x (sub y x) := by
  cases y
  simp only [add,sub,Vec.mk.injEq]
  omega

private theorem shift_sub (x d : Vec) : sub (add x d) x = d := by
  cases d
  simp only [add,sub,Vec.mk.injEq]
  omega

theorem peer_iff (t : GridTiling rotations binaryBetween T) (hp : T p) :
    HasPeer n (Family s a n T) (location s a n p) ↔ OuterAt T p.d := by
  constructor
  · rintro ⟨_,⟨q,hq,rfl⟩,x,hx,dist⟩
    rw [(level_center (t.frame q hq) _).mp hx,location,location,levelMap_distance,scale_eq,
      distance_four] at dist
    exact ⟨⟨p,hp,rfl⟩,_,dist,q,hq,shift _ _⟩
  · rintro ⟨_,d,hd,q,hq,e⟩
    refine ⟨_,⟨q,hq,rfl⟩,_,(level_center (t.frame q hq) _).mpr rfl,?_⟩
    rw [location,location,levelMap_distance,scale_eq,distance_four,e]
    rwa [shift_sub]


/-- A physical test determines the parent of every actual child. -/
theorem selects_iff (t : GridTiling rotations binaryBetween T) (hp : T p)
    (hc : GroupAt T c) (child : Child c p) (y : Ray R) :
    Selects n (Family s a n T) (levelSolid s a n p) y ↔ y = location s a n c := by
  obtain ⟨r,_,_,u⟩ := t.unique_group hp
  have unique : ∀ b, GroupAt T b → Child b p → b = c :=
    fun b g h => (u _ g h).trans (u _ hc child).symm
  have cent := level_center (s := s) (a := a) (n := n) (t.frame p hp)
  unfold Selects
  simp only [cent,exists_eq_left,peer_iff t hp]
  by_cases outer : OuterAt T p.d
  · obtain ⟨b,hb,core,hole,loc⟩ := t.outer_hole hp outer
    have eq := unique b ((t.group_iff hb).mpr core) (t.child_of_filled hb core hp hole)
    subst b
    have delta : sub c.d p.d = act p.h ones := by rw [loc,shift_sub]
    have corner : sub c.d p.d ∈ corners := by
      rw [delta]
      exact (hole_table _ (t.frame p hp)).2.1
    simp only [outer,not_true_eq_false,false_and,false_or,true_and]
    constructor
    · rintro ⟨⟨_,⟨q,hq,rfl⟩,center⟩,d,out⟩
      rw [(level_center (t.frame q hq) _).mp center] at d out ⊢
      rw [location,location,levelMap_distance,scale_eq,distance_three] at d
      rw [location,levelSolid_iff,outside_corner (t.frame p hp) d] at out
      have e : q.d = c.d := by
        calc
          _ = add p.d (sub q.d p.d) := shift _ _
          _ = _ := by rw [out,← loc]
      rw [location,location,e]
    · rintro rfl
      refine ⟨⟨_,⟨c,hc.1,rfl⟩,(level_center (t.frame c hc.1) _).mpr rfl⟩,?_,?_⟩
      · rw [location,location,levelMap_distance,scale_eq,distance_three]
        exact corner
      · rw [location,levelSolid_iff,outside_corner (t.frame p hp) corner]
        exact delta
  · have eq := unique p ((t.group_iff hp).mpr outer) (child_self (t.frame p hp))
    simp only [outer,not_false_eq_true,true_and,false_and,or_false,← eq]

/-- The test is single valued and total, without any pose in its conclusion. -/
theorem unique_selection (t : GridTiling rotations binaryBetween T) {S : Ray R → Prop}
    (mem : Family s a n T S) :
    ∃ y, Selects n (Family s a n T) S y ∧
      ∀ z, Selects n (Family s a n T) S z → z = y := by
  obtain ⟨p,hp,rfl⟩ := mem
  obtain ⟨c,hc,child,_⟩ := t.unique_group hp
  exact ⟨_,(selects_iff t hp hc child _).mpr rfl,fun z => (selects_iff t hp hc child z).mp⟩


/-- An arbitrary placement of the prescribed substitution in a physical
family. No reference to the registered grid enters this definition. -/
def Copy (n : Nat) (U : (Ray R → Prop) → Prop) (f : Ray R → Ray R) : Prop :=
  Similarity n f ∧ ∀ k ∈ K, U (Image f (gridSolid k))

private theorem children_geometry : ∀ k ∈ K, k.h ∈ rotations ∧
    (k ≠ root → (∃ j ∈ K, sub j.d k.d ∈ axialSteps) ∧
      sub root.d k.d ∈ corners ∧ sub root.d k.d = act k.h ones) := by
  rw [catalogue_correct.1]
  decide +kernel

variable {U : (Ray R → Prop) → Prop}

private theorem Copy.outer_selects (copy : Copy n U f) {k : Pose} (hk : k ∈ K) (ne : k ≠ root) :
    Selects n U (Image f (gridSolid k)) (f (gridPoint R root.d)) := by
  obtain ⟨rk,rest⟩ := children_geometry k hk
  obtain ⟨⟨j,hj,hd⟩,diag,hole⟩ := rest ne
  have hr : root ∈ K := by decide +kernel
  have cen (i) (hi : i ∈ K) : IsCenter n (Image f (gridSolid i)) (f (gridPoint R i.d)) :=
    (copy.1.center_iff (children_geometry _ hi).1 _).mpr rfl
  refine ⟨_,cen k hk,.inr ⟨⟨_,copy.2 j hj,_,cen j hj,?_⟩,⟨_,copy.2 root hr,cen root hr⟩,?_,?_⟩⟩
  · rw [copy.1.dist,scale_eq,distance_four]
    exact hd
  · rw [copy.1.dist,scale_eq,distance_three]
    exact diag
  · rintro ⟨x,hx,e⟩
    exact (outside_corner (R := R) rk diag).mpr hole (copy.1.inj e ▸ hx)

/-- All eight members of a spatial copy select the same physical point,
even if the copy reverses orientation. -/
theorem copy_selects (t : GridTiling rotations binaryBetween T)
    (copy : Copy n (Family s a n T) f) {k : Pose} (hk : k ∈ K) :
    Selects n (Family s a n T) (Image f (gridSolid k)) (f (gridPoint R root.d)) := by
  by_cases ne : k ≠ root
  · exact copy.outer_selects hk ne
  have eq : k = root := Classical.byContradiction (fun h => ne h)
  subst k
  obtain ⟨j,hj,diff⟩ : ∃ j ∈ K, j ≠ root := by decide +kernel
  have sel := copy.outer_selects hj diff
  obtain ⟨p,hp,e⟩ := copy.2 _ hj
  rw [← e] at sel
  obtain ⟨c,hc,child,_⟩ := t.unique_group hp
  have iden := (selects_iff t hp hc child _).mp sel
  refine ⟨_,(copy.1.center_iff (children_geometry root hk).1 _).mpr rfl,.inl ⟨?_,rfl⟩⟩
  rw [iden,peer_iff t hc.1]
  exact (t.group_iff hc.1).mp hc

/-- This is the uniqueness conclusion for a child shared by two proposed
physical decompositions. Neither candidate is assumed grid aligned. -/
theorem copy_center_unique (t : GridTiling rotations binaryBetween T)
    {g : Ray R → Ray R} (cf : Copy n (Family s a n T) f) (cg : Copy n (Family s a n T) g)
    {i j : Pose} (hi : i ∈ K) (hj : j ∈ K)
    (same : Image f (gridSolid i) = Image g (gridSolid j)) :
    f (gridPoint R root.d) = g (gridPoint R root.d) := by
  obtain ⟨_,_,unique⟩ := unique_selection t (cf.2 i hi)
  exact (unique _ (copy_selects t cf hi)).trans (unique _ (same.symm ▸ copy_selects t cg hj)).symm


private theorem common_offset (x y : Vec) : ∃ d ∈ corners, d ≠ x ∧ d ≠ y := by
  have ha : (⟨-1,-1,-1⟩ : Vec) ∈ corners := by decide
  have hb : (⟨-1,-1,1⟩ : Vec) ∈ corners := by decide
  have hc : (⟨-1,1,-1⟩ : Vec) ∈ corners := by decide
  apply Classical.byContradiction
  intro no
  have e (d) (hd : d ∈ corners) : d = x ∨ d = y := by
    by_cases ne : d = x
    · exact .inl ne
    exact .inr (Classical.byContradiction fun ny => no ⟨d,hd,ne,ny⟩)
  have a := e _ ha
  have b := e _ hb
  have c := e _ hc
  grind

theorem location_unique (t : GridTiling rotations binaryBetween T)
    (hp : T p) (hq : T q) (e : location s a n p = location s a n q) : p = q := by
  have eq := (levelMap_bijective s a n).1 e
  have d : p.d = q.d := (Vec.mk.injEq ..).mpr ⟨cast_inj (congrFun eq 0),
    cast_inj (congrFun eq 1),cast_inj (congrFun eq 2)⟩
  obtain ⟨v,hv,x,y⟩ := common_offset (act p.h ones) (act q.h ones)
  obtain ⟨i,hi,ei⟩ := (hole_table _ (t.frame p hp)).2.2 v hv x
  obtain ⟨j,hj,ej⟩ := (hole_table _ (t.frame q hq)).2.2 v hv y
  apply Classical.byContradiction
  intro ne
  apply t.separate p hp q hq ne _ (List.mem_map.mpr ⟨i,hi,rfl⟩)
  exact List.mem_map.mpr ⟨j,hj,by rw [cell,cell,d,← ei,← ej]⟩

private theorem perm_of_inclusion {A : Type u} {xs ys : List A} (nd : xs.Nodup)
    (incl : xs ⊆ ys) (len : xs.length = ys.length) : xs.Perm ys := by
  classical
  induction xs generalizing ys with
  | nil =>
    have empty : ys = [] := List.eq_nil_of_length_eq_zero len.symm
    rw [empty]
  | cons x xs ih =>
    obtain ⟨nu,rest⟩ := List.nodup_cons.mp nd
    have mem : x ∈ ys := incl List.mem_cons_self
    apply List.cons_perm_iff_perm_erase.mpr
    refine ⟨mem,ih rest ?_ ?_⟩
    · intro a ha
      have ne : a ≠ x := by rintro rfl; exact nu ha
      exact (List.mem_erase_of_ne ne).mpr (incl (List.mem_cons_of_mem _ ha))
    · rw [List.length_erase_of_mem mem,← len,List.length_cons]
      omega


private theorem images_nodup (hf : Similarity n f) :
    (K.map (fun k => Image f (gridSolid k))).Nodup := by
  have nd : (K.map Pose.d).Nodup := by decide +kernel
  have aux : ∀ l : List Pose, l ⊆ K → (l.map Pose.d).Nodup →
      (l.map (fun k => Image f (gridSolid k))).Nodup := by
    intro l
    induction l with
    | nil => simp
    | cons k l ih =>
      intro sub hl
      rw [List.map_cons,List.nodup_cons] at hl ⊢
      refine ⟨?_,ih (fun _ h => sub (List.mem_cons_of_mem _ h)) hl.2⟩
      intro mem
      obtain ⟨j,hj,e⟩ := List.mem_map.mp mem
      have hk := (children_geometry k (sub List.mem_cons_self)).1
      have hr := (children_geometry j (sub (List.mem_cons_of_mem _ hj))).1
      have h := (hf.center_iff hr _).mpr rfl
      rw [e] at h
      have eq := hf.inj ((hf.center_iff hk _).mp h)
      have d : j.d = k.d := (Vec.mk.injEq ..).mpr ⟨cast_inj (congrFun eq 0),
        cast_inj (congrFun eq 1),cast_inj (congrFun eq 2)⟩
      exact hl.1 (List.mem_map.mpr ⟨j,hj,d⟩)
  exact aux K (fun _ h => h) nd

def cluster (f : Ray R → Ray R) := K.map (fun k => Image f (gridSolid k))
def children (s : Cube R) (a : Nat → Vec) (n : Nat) (c : Pose) :=
  K.map (fun k => levelSolid s a n (composePose c k))

/-- Every geometric copy consists of exactly the eight solids of a registered
group. The permutation statement retains multiplicities as well. -/
theorem copy_exact (t : GridTiling rotations binaryBetween T)
    (copy : Copy n (Family s a n T) f) :
    ∃ c, GroupAt T c ∧ f (gridPoint R root.d) = location s a n c ∧
      (cluster f).Perm (children s a n c) := by
  have step (k) (hk : k ∈ K) :
      ∃ c, GroupAt T c ∧ f (gridPoint R root.d) = location s a n c ∧
        Image f (gridSolid k) ∈ children s a n c := by
    obtain ⟨p,hp,e⟩ := copy.2 k hk
    obtain ⟨c,hc,h,_⟩ := t.unique_group hp
    have sig := copy_selects t copy hk
    rw [← e] at sig
    refine ⟨c,hc,(selects_iff t hp hc h _).mp sig,?_⟩
    obtain ⟨j,hj,rfl⟩ := h
    exact List.mem_map.mpr ⟨j,hj,e⟩
  obtain ⟨c,hc,idc,_⟩ := step root (by decide +kernel)
  refine ⟨c,hc,idc,perm_of_inclusion (images_nodup copy.1) ?_ (by simp [cluster, children])⟩
  intro S hS
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hS
  obtain ⟨d,hd,idd,hd'⟩ := step k hk
  exact location_unique t hd.1 hc.1 (idd.symm.trans idc) ▸ hd'

theorem copy_unique (t : GridTiling rotations binaryBetween T)
    {g : Ray R → Ray R} (cf : Copy n (Family s a n T) f) (cg : Copy n (Family s a n T) g)
    {S : Ray R → Prop} (hf : S ∈ cluster f) (hg : S ∈ cluster g) :
    (cluster f).Perm (cluster g) := by
  obtain ⟨i,hi,ei⟩ := List.mem_map.mp hf
  obtain ⟨j,hj,ej⟩ := List.mem_map.mp hg
  obtain ⟨c,hc,fc,pc⟩ := copy_exact t cf
  obtain ⟨d,hd,gd,pd⟩ := copy_exact t cg
  have e := copy_center_unique t cf cg hi hj (ei.trans ej.symm)
  have eq := location_unique t hc.1 hd.1 (fc.symm.trans (e.trans gd))
  subst d
  exact pc.trans pd.symm

private theorem signed_frame {v : Vec} (h : v ∈ rotations) : v ∈ allFrames :=
  (show ∀ r ∈ rotations, r ∈ allFrames by decide +kernel) v h

def placeCluster (s : Cube R) (a : Nat → Vec) (n : Nat) (c : Pose) :=
  fun y => levelMap s a n (gridMotion c y)

theorem cluster_image (s : Cube R) (a : Nat → Vec) (n : Nat) (hc : c.h ∈ rotations)
    {k : Pose} (hk : k ∈ K) :
    Image (placeCluster s a n c) (gridSolid k) = levelSolid s a n (composePose c k) := by
  have hg := signed_frame hc
  have h := signed_frame (children_geometry k hk).1
  funext x
  apply propext
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨_,(outlineMotion hg h z).mpr hz,rfl⟩
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨y,rfl⟩ := (isometry_bijective (gridMotion c) (gridMotion_isometry hg)).2 z
    exact ⟨_,(outlineMotion hg h y).mp hz,rfl⟩

theorem canonical_copy (s : Cube R) (a : Nat → Vec) (n : Nat)
    (t : GridTiling rotations binaryBetween T) (g : GroupAt T c) :
    Copy n (Family s a n T) (placeCluster s a n c) ∧
      cluster (placeCluster s a n c) = children s a n c := by
  have hc := t.frame c g.1
  have iso := gridMotion_isometry (R := R) (signed_frame hc)
  obtain ⟨inj,sur⟩ := isometry_bijective _ iso
  obtain ⟨li,ls⟩ := levelMap_bijective s a n
  refine ⟨⟨⟨fun _ _ e => inj (li e),?_,?_⟩,?_⟩,?_⟩
  · intro x
    obtain ⟨y,rfl⟩ := ls x
    obtain ⟨z,rfl⟩ := sur y
    exact ⟨z,rfl⟩
  · intro x y
    rw [placeCluster,placeCluster,levelMap_distance,iso]
  · intro k hk
    exact ⟨_,g.2 k hk,(cluster_image s a n hc hk).symm⟩
  · exact List.map_congr_left fun _ h => cluster_image s a n hc h


def merge (xs : List (Ray R → Prop)) (x : Ray R) : Prop := ∃ S ∈ xs, S x

theorem merge_children (s : Cube R) (a : Nat → Vec) (n : Nat) (hp : p.h ∈ rotations) :
    merge (children s a n (expand (a n) p)) = levelSolid s a (n+1) p := by
  funext x
  apply propext
  rw [levelSolid_union s a n hp]
  constructor
  · rintro ⟨S,hS,hx⟩
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hS
    exact ⟨_,⟨k,hk,rfl⟩,hx⟩
  · rintro ⟨_,⟨k,hk,rfl⟩,hx⟩
    exact ⟨_,List.mem_map.mpr ⟨k,hk,rfl⟩,hx⟩

/-- A level transition defined solely by physical sets and similarities.
Every solid lies in a copy, all copies containing it have the same eight
members, and exactly their unions form the next family. -/
def Step (n : Nat) (U W : (Ray R → Prop) → Prop) : Prop :=
  (∀ S, U S → ∃ f, Copy n U f ∧ S ∈ cluster f ∧ (cluster f).Nodup ∧
    (cluster f).length = 8 ∧ ∀ g, Copy n U g → S ∈ cluster g → (cluster f).Perm (cluster g)) ∧
  (∀ B, W B ↔ ∃ f, Copy n U f ∧ merge (cluster f) = B)

theorem physical_step (s : Cube R) (a : Nat → Vec) (n : Nat)
    (t : GridTiling rotations binaryBetween T)
    (co : ∀ c, GroupAt T c → SameParity (a n) c.d) :
    Step n (Family s a n T) (Family s a (n+1) (Parent T (a n))) := by
  constructor
  · rintro _ ⟨p,hp,rfl⟩
    obtain ⟨c,hc,h,_⟩ := t.unique_group hp
    obtain ⟨copy,eq⟩ := canonical_copy s a n t hc
    have mem : levelSolid s a n p ∈ cluster (placeCluster s a n c) := by
      obtain ⟨k,hk,rfl⟩ := h
      rw [eq]
      exact List.mem_map.mpr ⟨k,hk,rfl⟩
    exact ⟨_,copy,mem,images_nodup copy.1,by rw [cluster,List.length_map,children_partition.1],
      fun _ g mg => copy_unique t copy g mem mg⟩
  · intro B
    constructor
    · rintro ⟨p,hp,rfl⟩
      obtain ⟨copy,eq⟩ := canonical_copy s a n t hp
      refine ⟨_,copy,?_⟩
      rw [eq,merge_children s a n ((t.parent_grid co).frame p hp)]
    · rintro ⟨f,copy,rfl⟩
      obtain ⟨c,hc,_,perm⟩ := copy_exact t copy
      obtain ⟨p,rfl⟩ := expand_of_parity (co c hc)
      refine ⟨p,hc,?_⟩
      rw [← merge_children s a n ((t.parent_grid co).frame p hc)]
      funext x
      simp only [merge,perm.mem_iff]

omit [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
/-- Uniqueness includes every level family, independently of the initial
choice of seed frame or the origins used to describe the coarser grids. -/
theorem levels_unique {U W : Nat → (Ray R → Prop) → Prop} (base : U 0 = W 0)
    (u : ∀ n, Step n (U n) (U (n+1))) (w : ∀ n, Step n (W n) (W (n+1))) : U = W := by
  funext n
  induction n with
  | zero => exact base
  | succ n ih =>
    funext B
    apply propext
    rw [(u n).2,(w n).2,ih]

end Recognition

/-- No registered poses occur in the conclusion. Placements of the
substitution are arbitrary similarities of the prescribed solid cluster. -/
def PhysicalHierarchy (H : Cube R → Prop) : Prop :=
  ∃ U : Nat → (Ray R → Prop) → Prop, U 0 = (fun S => ∃ b, H b ∧ Solid b = S) ∧
    (∀ n, Recognition.Step n (U n) (U (n+1))) ∧
    ∀ W, W 0 = U 0 → (∀ n, Recognition.Step n (W n) (W (n+1))) → W = U

theorem CompleteChart.physicalHierarchy (reg : CompleteChart (seedFamily s H)) :
    PhysicalHierarchy H := by
  obtain ⟨F,a,base,levels⟩ := reg.2.2.1
  let U := fun n => Recognition.Family s a n (F n)
  have steps : ∀ n, Recognition.Step n (U n) (U (n+1)) := by
    intro n
    obtain ⟨t,_,_,co,up⟩ := levels n
    unfold U
    rw [up]
    exact Recognition.physical_step s a n t co
  refine ⟨U,?_,steps,fun _ h w => Recognition.levels_unique h w steps⟩
  funext S
  unfold U
  rw [base]
  exact propext (reg.level_zero a S).symm

end Chair.Spatial
