import Chair.SpatialBinary
import Chair.RigidSpace

/-!
# Spatial symmetries after forgetting the markings

The rigid motion of a partition permutes the *individual closed sets*.
It therefore preserves their centers, characterized by squared distances.
In a single group of eight children there are center pairs differing by
two units on each coordinate axis. A lattice vector of squared length
four is twice a signed unit vector. Thus every spatial symmetry in the
registered chart is a signed grid motion. Interior witnesses distinguish
even the closed unions of the seven cells.
-/

namespace Chair.Spatial
open Lean.Grind Std Chair.Orthant Chair.Dissection Chair.Census Chair.Panels
open Chair.Rotations (rotations zero)
open Chair.Contacts
universe u
variable {R : Type u} [Field R]
attribute [local instance] Lean.Grind.Ring.intCast

/-- Action on ordinary points. Unlike `cell`, this uses undoubled translations. -/
def gridMotion (g : Pose) (x : Ray R) : Ray R := fun j =>
  gridPoint R g.d j + (gridPoint R (act g.h (axial 0)) j * x 0 +
    gridPoint R (act g.h (axial 1)) j * x 1 + gridPoint R (act g.h (axial 2)) j * x 2)

private theorem intDot (v w : Vec) :
    dot (gridPoint R v) (gridPoint R w) = (Chair.Rotations.dot v w : R) := by
  simp only [dot,Chair.Rotations.dot,Ring.intCast_add,Ring.intCast_mul]
  rfl

theorem gridDiff (v w : Vec) :
    gridPoint R (sub v w) = fun i => gridPoint R v i - gridPoint R w i := by
  funext i
  simp only [gridPoint,component,sub]
  split <;> first | rw [Ring.intCast_sub] | split <;> rw [Ring.intCast_sub]

private theorem linearCoord (k : Int) (v : Vec) :
    coord k v = coord k (axial 0) * v.x + coord k (axial 1) * v.y + coord k (axial 2) * v.z := by
  simp [coord,axial]
  repeat' first | split | simp

private theorem linearComponent (r v : Vec) (j : Fin 3) :
    component (act r v) j =
      component (act r (axial 0)) j * v.x + component (act r (axial 1)) j * v.y +
        component (act r (axial 2)) j * v.z := by
  simp only [component,act]
  split <;> first | apply linearCoord | split <;> apply linearCoord

theorem gridOnPoints (g : Pose) (v : Vec) :
    gridMotion g (gridPoint R v) = gridPoint R (add g.d (act g.h v)) := by
  funext j
  have e (a b : Vec) : component (add a b) j = component a j + component b j := by
    simp only [component,add]
    split <;> first | rfl | split <;> rfl
  unfold gridMotion gridPoint
  rw [e,linearComponent g.h v j]
  simp only [Ring.intCast_add,Ring.intCast_mul]
  rfl

private theorem orthTable : ∀ r ∈ allFrames, ∀ i j : Fin 3,
    Chair.Rotations.dot (act r (axial i)) (act r (axial j)) = if i = j then 1 else 0 := by
  decide +kernel

private def columnFrame (r : Vec) (hr : r ∈ allFrames) : Cube R where
  p := origin
  A := fun i => gridPoint R (act r (axial i))
  orth := by
    intro i j
    rw [intDot,orthTable _ hr]
    split <;> simp [Ring.intCast_zero,Ring.intCast_one]

variable [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

theorem intInj {a b : Int} (h : (a:R) = (b:R)) : a = b :=
  le_antisymm (OrderedRing.le_of_intCast_le_intCast (R := R) _ _ (le_of_eq h))
    (OrderedRing.le_of_intCast_le_intCast (R := R) _ _ (le_of_eq h.symm))

theorem pointInj {v w : Vec} (h : gridPoint R v = gridPoint R w) : v = w := by
  cases v
  cases w
  apply (Vec.mk.injEq ..).mpr
  exact ⟨intInj (congrFun h 0),intInj (congrFun h 1),intInj (congrFun h 2)⟩

private theorem columnsInj : ∀ r ∈ allFrames, ∀ s ∈ allFrames,
    (∀ i : Fin 3, act r (axial i) = act s (axial i)) → r = s := by
  decide +kernel

theorem gridMotion_inj {g h : Pose} (hg : g.h ∈ allFrames) (hh : h.h ∈ allFrames)
    (e : (gridMotion g : Ray R → Ray R) = gridMotion h) : g = h := by
  have a (v) : add g.d (act g.h v) = add h.d (act h.h v) := by
    apply pointInj (R := R)
    rw [← gridOnPoints,← gridOnPoints,e]
  have d : g.d = h.d := by
    have q := a zero
    rw [act_zero,act_zero] at q
    have az (u : Vec) : add u zero = u := by simp [add,zero]
    rwa [az,az] at q
  have r := columnsInj _ hg _ hh (by
    intro i
    have b := a (axial i)
    rw [d] at b
    simp only [add,Vec.mk.injEq,Int.add_right_inj] at b
    exact (Vec.mk.injEq ..).mpr b)
  cases g
  cases h
  exact (Pose.mk.injEq ..).mpr ⟨r,d⟩

theorem gridMotion_isometry {g : Pose} (hg : g.h ∈ allFrames) (x y : Ray R) :
    distanceSq (gridMotion g x) (gridMotion g y) = distanceSq x y := by
  let s := columnFrame (R := R) g.h hg
  have iso := (isometry_iff_seed (seedInv s)).mpr ⟨s,rfl⟩ x y
  have e : (fun i => gridMotion g x i - gridMotion g y i) =
      fun i => seedInv s x i - seedInv s y i := by
    funext i
    simp only [gridMotion,seedInv,Cube.expand,s,columnFrame,origin]
    grind
  rw [distanceSq,e]
  exact iso

private theorem smallSquare (a : Int) (h : a*a ≤ 4) : a ∈ ([-2,-1,0,1,2] : List Int) := by
  by_cases lo : a ≤ -3
  · have p := Int.mul_self_le_mul_self (show 0 ≤ (3:Int) by decide) (show 3 ≤ -a by omega)
    rw [Int.neg_mul_neg] at p
    omega
  by_cases hi : 3 ≤ a
  · have p := Int.mul_self_le_mul_self (show 0 ≤ (3:Int) by decide) hi
    omega
  simp
  omega

private theorem intAxis (v : Vec) (h : Chair.Rotations.dot v v = 4) :
    ∃ w ∈ normals, v = twice w := by
  have nn (x : Int) : 0 ≤ x*x := by
    by_cases h : 0 ≤ x
    · exact Int.mul_nonneg h h
    · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  have ht : ∀ x ∈ ([-2,-1,0,1,2] : List Int), ∀ y ∈ ([-2,-1,0,1,2] : List Int),
      ∀ z ∈ ([-2,-1,0,1,2] : List Int), x*x+y*y+z*z=4 →
      ∃ w ∈ normals, (⟨x,y,z⟩ : Vec) = twice w := by decide +kernel
  unfold Chair.Rotations.dot at h
  have a := nn v.x
  have b := nn v.y
  have c := nn v.z
  exact ht v.x (smallSquare _ (by omega)) v.y (smallSquare _ (by omega))
    v.z (smallSquare _ (by omega)) h

omit [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
private theorem twoSteps (s : Cube R) (i : Fin 3) {a b : Vec}
    (e : sub b a = twice (axial i)) (j : Fin 3) :
    seedInv s (gridPoint R b) j - seedInv s (gridPoint R a) j = 2 * s.A i j := by
  have step (k : Fin 3) : gridPoint R b k - gridPoint R a k = if k = i then 2 else 0 := by
    have eq : component (twice (axial i)) k = if k = i then 2 else 0 :=
      (show ∀ m n : Fin 3, component (twice (axial m)) n = if n = m then 2 else 0
        by decide +kernel) i k
    have q := congrFun (gridDiff (R := R) b a) k
    rw [e] at q
    rw [← q,gridPoint,eq]
    split
    · exact Ring.intCast_ofNat 2
    · exact Ring.intCast_zero
  have expand : seedInv s (gridPoint R b) j - seedInv s (gridPoint R a) j =
      s.A 0 j * (gridPoint R b 0 - gridPoint R a 0) +
      s.A 1 j * (gridPoint R b 1 - gridPoint R a 1) +
      s.A 2 j * (gridPoint R b 2 - gridPoint R a 2) := by
    simp only [seedInv,Cube.expand]
    grind
  rw [expand,step,step,step]
  rcases (show ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 by decide) i with rfl|rfl|rfl <;>
    simp <;> grind

private theorem signedColumn (s : Cube R) (i : Fin 3) {a b u v : Vec}
    (e : sub b a = twice (axial i)) (ha : seedInv s (gridPoint R a) = gridPoint R u)
    (hb : seedInv s (gridPoint R b) = gridPoint R v) :
    ∃ w ∈ normals, s.A i = gridPoint R w := by
  have col : gridPoint R (sub v u) = fun j => 2 * s.A i j := by
    rw [gridDiff,← ha,← hb]
    exact funext (twoSteps s i e)
  have size : Chair.Rotations.dot (sub v u) (sub v u) = 4 := by
    apply intInj (R := R)
    rw [← intDot,col,Ring.intCast_ofNat]
    have h := (s.orth i i).trans (if_pos rfl)
    simp only [dot] at h ⊢
    grind
  obtain ⟨w,hw,ew⟩ := intAxis _ size
  refine ⟨w,hw,?_⟩
  funext j
  have t := congrFun col j
  have d : component (twice w) j = component w j + component w j := by
    simp only [component,twice,add]
    split <;> first | rfl | split <;> rfl
  rw [ew,gridPoint,d,Ring.intCast_add] at t
  unfold gridPoint
  grind

set_option maxHeartbeats 3000000 in
private theorem frameDecode : ∀ a ∈ normals, ∀ b ∈ normals, ∀ c ∈ normals,
    Chair.Rotations.dot a b = 0 → Chair.Rotations.dot b c = 0 →
    Chair.Rotations.dot c a = 0 → ∃ r ∈ allFrames,
      act r (axial 0) = a ∧ act r (axial 1) = b ∧ act r (axial 2) = c := by
  decide +kernel

private theorem recoverMotion (s : Cube R)
    (axes : ∀ i, ∃ w ∈ normals, s.A i = gridPoint R w) {x y : Vec}
    (hit : seedInv s (gridPoint R x) = gridPoint R y) :
    ∃ g : Pose, g.h ∈ allFrames ∧ seedInv s = gridMotion g := by
  obtain ⟨a,ha,ea⟩ := axes 0
  obtain ⟨b,hb,eb⟩ := axes 1
  obtain ⟨c,hc,ec⟩ := axes 2
  have orth {i j : Fin 3} {v w : Vec} (p : s.A i = gridPoint R v)
      (q : s.A j = gridPoint R w) (ne : i ≠ j) : Chair.Rotations.dot v w = 0 := by
    apply intInj (R := R)
    rw [← intDot,← p,← q,s.orth,if_neg ne,Ring.intCast_zero]
  obtain ⟨r,hr,ra,rb,rc⟩ := frameDecode _ ha _ hb _ hc
    (orth ea eb (by decide)) (orth eb ec (by decide)) (orth ec ea (by decide))
  let g : Pose := ⟨r,sub y (act r x)⟩
  have matchX : seedInv s (gridPoint R x) = gridMotion g (gridPoint R x) := by
    rw [hit,gridOnPoints]
    have e : add g.d (act g.h x) = y := by simp [g,add,sub]
    rw [e]
  refine ⟨g,hr,?_⟩
  funext z j
  have t := congrFun matchX j
  simp only [seedInv,Cube.expand,ea,eb,ec,gridMotion,g,ra,rb,rc] at t ⊢
  grind

/-- Every axis occurs as a difference inside one substituted patch,
regardless of the orientation of its central chair. -/
private theorem turnTable : ∀ r ∈ rotations, ∀ i : Fin 3,
    ∃ k ∈ K, ∃ l ∈ K, sub (act r l.d) (act r k.d) = twice (axial i) := by
  decide +kernel

variable {H : Cube R → Prop} {f : Ray R → Ray R}

/-- Even a one-way isometric embedding of the center set is a grid motion. -/
theorem centers_force_grid (reg : ∀ a, H a → ∃ p, RepresentsPose a p)
    (grid : GridTiling rotations binaryBetween (Registered H))
    (iso : ∀ x y, distanceSq (f x) (f y) = distanceSq x y)
    (forward : ∀ x, Center H x → Center H (f x)) :
    ∃ g : Pose, g.h ∈ allFrames ∧ f = gridMotion g := by
  obtain ⟨s,rfl⟩ := (isometry_iff_seed f).mp iso
  have maps {p : Pose} (hp : Registered H p) :
      ∃ y, seedInv s (gridPoint R p.d) = gridPoint R y := by
    have h : Center H (gridPoint R p.d) :=
      (center_iff_grid reg _).mpr ⟨_,⟨p,hp,rfl⟩,rfl⟩
    obtain ⟨y,_,e⟩ := (center_iff_grid reg _).mp (forward _ h)
    exact ⟨y,e⟩
  obtain ⟨p,hp,_⟩ := grid.cover ones (by unfold Site; decide)
  obtain ⟨c,hc,_⟩ := grid.unique_group hp
  obtain ⟨y,ey⟩ := maps hc.1
  refine recoverMotion s ?_ ey
  intro i
  obtain ⟨k,hk,l,hl,eq⟩ := turnTable _ (grid.frame _ hc.1) i
  obtain ⟨u,eu⟩ := maps (hc.2 k hk)
  obtain ⟨v,ev⟩ := maps (hc.2 l hl)
  refine signedColumn s i ?_ eu ev
  rw [← eq]
  simp only [composePose,add,sub,Vec.mk.injEq]
  omega

/-- An unmarked spatial symmetry sends the closed solids onto each other,
in both directions. No choice of grid or component cubes appears here. -/
def SolidSymmetry (H : Cube R → Prop) (f : Ray R → Ray R) : Prop :=
  (∀ x y, distanceSq (f x) (f y) = distanceSq x y) ∧
  ∀ S : Ray R → Prop, (∃ a, H a ∧ Solid a = S) ↔
    ∃ a, H a ∧ ∀ x, Solid a (f x) ↔ S x

theorem SolidSymmetry.centers (h : SolidSymmetry H f) :
    ∀ x, Center H x → Center H (f x) := by
  rintro x ⟨a,ha,eq⟩
  obtain ⟨b,hb,m⟩ := (h.2 (Solid a)).mp ⟨a,ha,rfl⟩
  refine ⟨b,hb,(solid_center b _).mpr ?_⟩
  intro y hy
  obtain ⟨z,rfl⟩ := (isometry_bijective f h.1).2 y
  rw [h.1]
  exact (solid_center a _).mp eq z ((m z).mp hy)

theorem SolidSymmetry.grid (reg : ∀ a, H a → ∃ p, RepresentsPose a p)
    (t : GridTiling rotations binaryBetween (Registered H)) (h : SolidSymmetry H f) :
    ∃ g : Pose, g.h ∈ allFrames ∧ f = gridMotion g :=
  centers_force_grid reg t h.1 h.centers

theorem signedRows : ∀ r ∈ allFrames,
    (∀ j, ∃ i, poseAxis r i = j) ∧
    ∀ i k, component (act r (axial k)) (poseAxis r i) =
      if poseFlip r i then -component (axial k) i else component (axial k) i := by
  decide +kernel

theorem signedCoord {r : Vec} (hr : r ∈ allFrames) (v : Vec) (i : Fin 3) :
    component (act r v) (poseAxis r i) =
      if poseFlip r i then -component v i else component v i := by
  rw [linearComponent,(signedRows _ hr).2,(signedRows _ hr).2,(signedRows _ hr).2]
  rcases (show ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 by decide) i with rfl|rfl|rfl <;>
    split <;> simp [component,axial]

omit [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
theorem motionCoord {g : Pose} (hg : g.h ∈ allFrames) (x : Ray R) (i : Fin 3) :
    gridMotion g x (poseAxis g.h i) = gridPoint R g.d (poseAxis g.h i) +
      (if poseFlip g.h i then -x i else x i) := by
  unfold gridMotion gridPoint
  rw [(signedRows _ hg).2,(signedRows _ hg).2,(signedRows _ hg).2]
  rcases (show ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 by decide) i with rfl|rfl|rfl <;>
    split <;> simp [component,axial,Ring.intCast_zero,Ring.intCast_one,Ring.intCast_neg] <;> grind

omit [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
theorem lowerMotion {g : Pose} (hg : g.h ∈ allFrames)
    {z : Vec} (hz : Site z) (i : Fin 3) :
    lower R (cell g z) (poseAxis g.h i) = gridPoint R g.d (poseAxis g.h i) +
      (if poseFlip g.h i then -lower R z i - 1 else lower R z i) := by
  have odd : component z i % 2 = 1 := by
    unfold Site at hz
    unfold component
    split <;> first | exact hz.1 | split <;> first | exact hz.2.1 | exact hz.2.2
  have c (j) : component (cell g z) j = 2 * component g.d j + component (act g.h z) j := by
    simp only [component,cell,twice,add]
    split <;> first | omega | split <;> omega
  unfold gridPoint lower
  rw [c,signedCoord hg z i]
  split
  · rw [show ∀ a : Int, (2*a + -component z i)/2 = a + (-(component z i / 2) - 1) by
        intro a; omega,Ring.intCast_add,Ring.intCast_sub,Ring.intCast_one,Ring.intCast_neg]
  · rw [show ∀ a : Int, (2*a + component z i)/2 = a + component z i / 2 by
        intro a; omega,Ring.intCast_add]

def inCell (z : Vec) (x : Ray R) : Prop :=
  ∀ i, lower R z i ≤ x i ∧ x i ≤ lower R z i + 1

theorem cellMotion {g : Pose} (hg : g.h ∈ allFrames)
    {z : Vec} (hz : Site z) (x : Ray R) :
    inCell (cell g z) (gridMotion g x) ↔ inCell z x := by
  have e (i) : let j := poseAxis g.h i
      (lower R (cell g z) j ≤ gridMotion g x j ∧ gridMotion g x j ≤ lower R (cell g z) j + 1) ↔
      (lower R z i ≤ x i ∧ x i ≤ lower R z i + 1) := by
    dsimp only
    rw [lowerMotion hg hz,motionCoord hg]
    split <;> grind
  constructor
  · exact fun h i => (e i).mp (h _)
  · intro h j
    obtain ⟨i,rfl⟩ := (signedRows _ hg).1 j
    exact (e i).mpr (h i)

def outline (p : Pose) (x : Ray R) : Prop := ∃ z ∈ cells p, inCell z x

omit [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
theorem outline_eq {a : Cube R} {p : Pose} (ap : RepresentsPose a p) :
    Solid a = outline (properPose p) := by
  funext x
  apply propext
  constructor
  · rintro ⟨v,hv,h⟩
    exact ⟨_,(proper_cells p).mem_iff.mpr (List.mem_map.mpr ⟨v,hv,rfl⟩),((ap.2 v hv).1 x).mp h⟩
  · rintro ⟨z,hz,h⟩
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ((proper_cells p).mem_iff.mp hz)
    exact ⟨v,hv,((ap.2 v hv).1 x).mpr h⟩

theorem signedSite {p : Pose} (hp : p.h ∈ allFrames) {z : Vec} (hz : z ∈ cells p) :
    Site z := site_of_mem (proper_frame hp) ((proper_cells p).mem_iff.mpr hz)

theorem mappedCells (g p : Pose) :
    cells (composePose g p) = (cells p).map (cell g) := by
  simp only [cells,List.map_map,Function.comp_def,funext (compose_cell g p)]

theorem outlineMotion {g p : Pose} (hg : g.h ∈ allFrames)
    (hp : p.h ∈ allFrames) (x : Ray R) :
    outline (composePose g p) (gridMotion g x) ↔ outline p x := by
  unfold outline
  rw [mappedCells]
  constructor
  · rintro ⟨_,hz,h⟩
    obtain ⟨z,m,rfl⟩ := List.mem_map.mp hz
    exact ⟨z,m,(cellMotion hg (signedSite hp m) x).mp h⟩
  · rintro ⟨z,m,h⟩
    exact ⟨_,List.mem_map.mpr ⟨z,m,rfl⟩,(cellMotion hg (signedSite hp m) x).mpr h⟩

private theorem outline_recovers {p : Pose} (hp : p.h ∈ allFrames)
    {z : Vec} (hz : Site z) {t : R} (lo : 0 < t) (hi : t < 1) :
    outline p (fun i => lower R z i + t) ↔ z ∈ cells p := by
  constructor
  · rintro ⟨w,m,h⟩
    have eq : z = w := by
      apply lower_injective (R := R) hz (signedSite hp m)
      funext i
      have b := h i
      have a : component z i / 2 < component w i / 2 + 1 := by
        apply OrderedRing.lt_of_intCast_lt_intCast (R := R)
        rw [Ring.intCast_add,Ring.intCast_one]
        unfold lower at b
        grind
      have c : component w i / 2 < component z i / 2 + 1 := by
        apply OrderedRing.lt_of_intCast_lt_intCast (R := R)
        rw [Ring.intCast_add,Ring.intCast_one]
        unfold lower at b
        grind
      unfold lower
      rw [show component z i / 2 = component w i / 2 by omega]
    exact eq.symm ▸ m
  · exact fun m => ⟨z,m,fun _ => by grind⟩

private theorem noDupCells {p : Pose} (hp : p.h ∈ allFrames) : (cells p).Nodup := by
  apply List.pairwise_map.mpr
  have nd : V.Nodup := by decide
  refine nd.imp fun ne e => ne ?_
  have h := congrArg (cell (inversePose p)) e
  rwa [signed_undo hp,signed_undo hp] at h

theorem sameOutline {p q : Pose} (hp : p.h ∈ allFrames) (hq : q.h ∈ allFrames) :
    (outline p : Ray R → Prop) = outline q ↔ (cells p).Perm (cells q) := by
  constructor
  · intro e
    obtain ⟨t,lo,hi⟩ := (field_laws (R := R)).between 0 1 OrderedRing.zero_lt_one
    apply List.perm_iff_count.mpr
    intro z
    have mem : z ∈ cells p ↔ z ∈ cells q := by
      by_cases hz : Site z
      · rw [← outline_recovers hp hz lo hi,← outline_recovers hq hz lo hi,e]
      · exact ⟨fun h => False.elim (hz (signedSite hp h)),fun h => False.elim (hz (signedSite hq h))⟩
    simp only [(noDupCells hp).count,(noDupCells hq).count,mem]
  · intro per
    funext x
    simp only [outline,per.mem_iff]

theorem RepresentsPose.seedInv_eq {a : Cube R} {p : Pose} (h : RepresentsPose a p) :
    seedInv a = gridMotion p := by
  funext x j
  obtain ⟨i,rfl⟩ := (signedRows _ h.1).1 j
  have hv : (⟨-1,-1,-1⟩ : Vec) ∈ V := by decide
  have t := pose_part_coord h hv i (seedInv a x)
  rw [lower_oriented (p := p) hv i _ _ (signedCoord h.1 _ i)] at t
  have r := congrFun (coord_seedInv a x) i
  rw [motionCoord h.1]
  simp only [part,Cube.coord,gridPoint] at t r ⊢
  cases f : poseFlip p.h i <;> simp only [f,Bool.false_eq_true,↓reduceIte] at t ⊢ <;> grind

omit [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
theorem regSigned {p : Pose} (hp : Registered H p) : p.h ∈ allFrames :=
  (mem_allFrames_iff _).mpr (.inl ((mem_rotations_iff _).mp (registered_rotation hp)))

private theorem pairEq {p q g : Pose} (hg : g.h ∈ allFrames)
    (hp : Registered H p) (hq : Registered H q) :
    (∀ x : Ray R, outline q (gridMotion g x) ↔ outline p x) ↔
      (cells q).Perm ((cells p).map (cell g)) := by
  have fr : (composePose g p).h ∈ allFrames := signed_product _ hg _ (regSigned hp)
  rw [← mappedCells,← sameOutline (R := R) (regSigned hq) fr]
  constructor
  · intro h
    funext y
    obtain ⟨x,rfl⟩ := (isometry_bijective (gridMotion g) (gridMotion_isometry hg)).2 y
    exact propext ((h x).trans (outlineMotion hg (regSigned hp) x).symm)
  · intro h x
    rw [h,outlineMotion hg (regSigned hp)]

omit [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
private theorem fromRegistered {p : Pose} (hp : Registered H p) :
    ∃ a, H a ∧ Solid a = outline p := by
  obtain ⟨a,ha,r,ar,rfl⟩ := hp
  exact ⟨a,ha,outline_eq ar⟩

omit [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
private theorem toRegistered (reg : ∀ a, H a → ∃ p, RepresentsPose a p)
    {a : Cube R} (ha : H a) : ∃ p, Registered H p ∧ Solid a = outline p := by
  obtain ⟨r,ar⟩ := reg a ha
  exact ⟨_,⟨a,ha,r,ar,rfl⟩,outline_eq ar⟩

private theorem undoMap {g : Pose} (hg : g.h ∈ allFrames) (xs : List Vec) :
    (xs.map (cell g)).map (cell (inversePose g)) = xs := by
  simp [List.map_map,Function.comp_def,signed_undo hg]

private theorem redoMap {g : Pose} (hg : g.h ∈ allFrames) (xs : List Vec) :
    (xs.map (cell (inversePose g))).map (cell g) = xs := by
  simp [List.map_map,Function.comp_def,signed_redo hg]

/-- The discrete permutation test is exact for all signed grid motions.
This direction does not require coverage or a matching hypothesis. -/
theorem gridMotion_iff_bare (reg : ∀ a, H a → ∃ p, RepresentsPose a p)
    {g : Pose} (hg : g.h ∈ allFrames) :
    SolidSymmetry H (gridMotion g) ↔ BareSym (Registered H) g := by
  constructor
  · intro h
    refine ⟨hg,fun xs => ⟨?_,?_⟩⟩
    · rintro ⟨p,hp,e⟩
      obtain ⟨a,ha,ea⟩ := fromRegistered hp
      obtain ⟨b,hb,m⟩ := (h.2 _).mp ⟨a,ha,ea⟩
      obtain ⟨q,hq,eb⟩ := toRegistered reg hb
      rw [eb] at m
      exact ⟨q,hq,((pairEq hg hp hq).mp m).trans (e.map _)⟩
    · rintro ⟨q,hq,e⟩
      obtain ⟨b,hb,eb⟩ := fromRegistered hq
      obtain ⟨a,ha,ea⟩ := (h.2 (fun x => Solid b (gridMotion g x))).mpr
        ⟨b,hb,fun _ => Iff.rfl⟩
      obtain ⟨p,hp,ep⟩ := toRegistered reg ha
      have m (x : Ray R) : outline q (gridMotion g x) ↔ outline p x := by
        rw [← eb,← ep,ea]
      have t := (((pairEq hg hp hq).mp m).symm.trans e).map (cell (inversePose g))
      rw [undoMap hg,undoMap hg] at t
      exact ⟨p,hp,t⟩
  · intro h
    refine ⟨gridMotion_isometry hg,fun S => ⟨?_,?_⟩⟩
    · rintro ⟨a,ha,rfl⟩
      obtain ⟨p,hp,ea⟩ := toRegistered reg ha
      obtain ⟨q,hq,e⟩ := (h.2 (cells p)).mp ⟨p,hp,.refl _⟩
      obtain ⟨b,hb,eb⟩ := fromRegistered hq
      refine ⟨b,hb,?_⟩
      rw [ea,eb]
      exact (pairEq hg hp hq).mpr e
    · rintro ⟨b,hb,m⟩
      obtain ⟨q,hq,eb⟩ := toRegistered reg hb
      obtain ⟨p,hp,e⟩ := (h.2 ((cells q).map (cell (inversePose g)))).mpr
        ⟨q,hq,by rw [redoMap hg]⟩
      obtain ⟨a,ha,ea⟩ := fromRegistered hp
      have t := (e.map (cell g)).symm
      rw [redoMap hg] at t
      refine ⟨a,ha,?_⟩
      funext x
      rw [ea,← (pairEq hg hp hq).mpr t,← eb]
      exact propext (m x)

theorem solid_symmetry_iff (reg : ∀ a, H a → ∃ p, RepresentsPose a p)
    (grid : GridTiling rotations binaryBetween (Registered H)) :
    SolidSymmetry H f ↔ ∃ g, BareSym (Registered H) g ∧ f = gridMotion g := by
  constructor
  · intro h
    obtain ⟨g,hg,rfl⟩ := h.grid reg grid
    exact ⟨g,(gridMotion_iff_bare reg hg).mp h,rfl⟩
  · rintro ⟨g,hg,rfl⟩
    exact (gridMotion_iff_bare reg hg.1).mpr hg

/-- Transport an exhaustive grid list into a list of point maps. -/
theorem motion_list {P : Pose → Prop} {Q : (Ray R → Ray R) → Prop} {gs : List Pose}
    (fr : ∀ g, P g → g.h ∈ allFrames) (list : Enumerates P gs)
    (corr : ∀ f, Q f ↔ ∃ g, P g ∧ f = gridMotion g) :
    ∃ fs : List (Ray R → Ray R), fs.Nodup ∧ (∀ f, f ∈ fs ↔ Q f) ∧ fs.length = gs.length := by
  refine ⟨gs.map gridMotion,?_,?_,List.length_map _⟩
  · exact List.pairwise_map.mpr (list.1.imp_of_mem fun a b ne eq =>
      ne (gridMotion_inj (fr _ ((list.2 _).mp a)) (fr _ ((list.2 _).mp b)) eq))
  · intro f
    rw [List.mem_map,corr]
    exact ⟨fun ⟨g,m,e⟩ => ⟨g,(list.2 _).mp m,e.symm⟩,
      fun ⟨g,m,e⟩ => ⟨g,(list.2 _).mpr m,e.symm⟩⟩

theorem solid_symmetry_bound (h : CompleteChart H) :
    ∃ fs : List (Ray R → Ray R), fs.Nodup ∧
      (∀ f, f ∈ fs ↔ SolidSymmetry H f) ∧ fs.length ≤ 48 := by
  obtain ⟨_,_,bs,ls,_,_,bound⟩ := h.2.2.2.2
  obtain ⟨fs,nd,e,size⟩ := motion_list (Q := SolidSymmetry H) (fun _ b => b.1) ls.2.2
    (fun _ => solid_symmetry_iff h.1 h.2.1)
  exact ⟨fs,nd,e,size ▸ bound⟩

theorem registered_realized (R : Type u) [Field R] [LE R] [LT R]
    [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]
    {T : Pose → Prop} (grid : GridTiling rotations binaryBetween T) :
    Registered (Realized R T) = T := by
  have pr {p : Pose} (h : T p) : properPose p = p := by
    rw [properPose,if_pos ((mem_rotations_iff _).mp (grid.frame _ h))]
  funext p
  apply propext
  constructor
  · rintro ⟨a,⟨q,hq,aq⟩,r,ar,rfl⟩
    rwa [represents_unique ar aq,pr hq]
  · intro hp
    obtain ⟨a,ap⟩ := pose_exists R (grid.frame _ hp)
    exact ⟨a,⟨p,hp,ap⟩,p,ap,pr hp⟩

theorem seed_solid_symmetries (R : Type u) [Field R] [LE R] [LT R]
    [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] :
    ∃ fs : List (Ray R → Ray R), fs.Nodup ∧
      (∀ f, f ∈ fs ↔ SolidSymmetry (Realized R limitTiling) f) ∧ fs.length = 48 := by
  have reg : ∀ a, Realized R limitTiling a → ∃ p, RepresentsPose a p :=
    fun _ ⟨p,_,ap⟩ => ⟨p,ap⟩
  have eq := registered_realized R seed_tiling.1
  have grid : GridTiling rotations binaryBetween (Registered (Realized R limitTiling)) := by
    rw [eq]
    exact seed_tiling.1
  have corr (f : Ray R → Ray R) : SolidSymmetry (Realized R limitTiling) f ↔
      ∃ g, BareSym limitTiling g ∧ f = gridMotion g := by
    rw [solid_symmetry_iff reg grid,eq]
  obtain ⟨fs,nd,e,size⟩ := motion_list (Q := SolidSymmetry (Realized R limitTiling))
    (fun _ b => b.1) seed_enumerations.1.2.2 corr
  exact ⟨fs,nd,e,size.trans seed_enumerations.2.2.2⟩

omit [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
private theorem linearComponentR (r v : Vec) (j : Fin 3) :
    gridPoint R (act r v) j =
      gridPoint R (act r (axial 0)) j * gridPoint R v 0 +
      gridPoint R (act r (axial 1)) j * gridPoint R v 1 +
      gridPoint R (act r (axial 2)) j * gridPoint R v 2 := by
  unfold gridPoint
  rw [linearComponent]
  simp only [Ring.intCast_add,Ring.intCast_mul]
  rfl

omit [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
theorem gridMotion_compose (g p : Pose) (x : Ray R) :
    gridMotion (composePose g p) x = gridMotion g (gridMotion p x) := by
  funext j
  rw [gridMotion,composePose,← gridOnPoints,act_compose,act_compose,act_compose,
    linearComponentR g.h (act p.h (axial 0)),linearComponentR g.h (act p.h (axial 1)),
    linearComponentR g.h (act p.h (axial 2))]
  simp only [gridMotion]
  grind

end Chair.Spatial
