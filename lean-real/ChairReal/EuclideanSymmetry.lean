import ChairReal.Euclidean
import ChairReal.Symmetry
import ChairReal.Registration

/-!
# Transporting exhaustive lists of symmetries

We count isometric equivalences of Euclidean three-space stabilizing the
family of closed chairs after erasure. The action is on the set of tiles,
not the union. Changing to a seed chart conjugates this action.
-/

noncomputable section
namespace Chair.Spatial.RealSpace
open Chair.Orthant

def inCoords (e : E3 ≃ᵢ E3) (x : Ray ℝ) : Ray ℝ := euclid.symm (e (euclid x))

theorem inCoords_injective : Function.Injective inCoords := by
  intro a b h
  apply IsometryEquiv.ext
  intro x
  obtain ⟨y, rfl⟩ := euclid.surjective x
  exact euclid.symm.injective (congrFun h y)

theorem inCoords_rigid (e : E3 ≃ᵢ E3) :
    ∀ x y, distanceSq (inCoords e x) (inCoords e y) = distanceSq x y :=
  (isometry_iff_sq _).mp e.isometry

theorem exists_inCoords {f : Ray ℝ → Ray ℝ}
    (h : ∀ x y, distanceSq (f x) (f y) = distanceSq x y) :
    ∃ e, inCoords e = f := by
  obtain ⟨a, rfl⟩ := (isometry_iff_seed _).mp h
  exact ⟨placement a, rfl⟩

/-- Any exhaustive list of rigid maps transfers without loss or duplication. -/
theorem isometry_lists {P : (Ray ℝ → Ray ℝ) → Prop} {Q : (E3 ≃ᵢ E3) → Prop}
    (rigid : ∀ f, P f → ∀ x y, distanceSq (f x) (f y) = distanceSq x y)
    (correct : ∀ e, Q e ↔ P (inCoords e)) {fs : List (Ray ℝ → Ray ℝ)}
    (nd : fs.Nodup) (all : ∀ f, f ∈ fs ↔ P f) :
    ∃ es : List (E3 ≃ᵢ E3), es.Nodup ∧ (∀ e, e ∈ es ↔ Q e) ∧ es.length = fs.length := by
  let lift := Function.invFun inCoords
  have recover (f) (hf : f ∈ fs) : inCoords (lift f) = f :=
    Function.invFun_eq (exists_inCoords (rigid f ((all f).mp hf)))
  refine ⟨fs.map lift, nd.map_on ?_, ?_, List.length_map lift⟩
  · intro f hf g hg h
    exact (recover f hf).symm.trans ((congrArg inCoords h).trans (recover g hg))
  · intro e
    rw [List.mem_map, correct, ← all]
    constructor
    · rintro ⟨f, hf, rfl⟩
      rwa [recover f hf]
    · intro h
      exact ⟨_, h, Function.leftInverse_invFun inCoords_injective e⟩

theorem tile_symmetry_iff (H : Cube ℝ → Prop) (e : E3 ≃ᵢ E3) :
    Set.image e '' tiles H = tiles H ↔ SolidSymmetry H (inCoords e) := by
  rw [tiles_image_iff H e e.bijective (inCoords e) (fun _ => rfl)]
  exact ⟨fun h => ⟨inCoords_rigid e, h⟩, fun h => h.2⟩

theorem tile_symmetry_list (H : Cube ℝ → Prop) {fs : List (Ray ℝ → Ray ℝ)}
    (nd : fs.Nodup) (all : ∀ f, f ∈ fs ↔ SolidSymmetry H f) :
    ∃ es : List (E3 ≃ᵢ E3), es.Nodup ∧
      (∀ e, e ∈ es ↔ Set.image e '' tiles H = tiles H) ∧ es.length = fs.length :=
  isometry_lists (fun _ h => h.1) (tile_symmetry_iff H) nd all

/-- Pull a placement into the coordinates chosen by the registration theorem. -/
theorem placement_toSeed (s a : Cube ℝ) :
    placement (toSeed s a) = (placement a).trans (placement s).symm := by
  apply IsometryEquiv.symm_bijective.1
  apply IsometryEquiv.ext
  intro x
  obtain ⟨x, rfl⟩ := euclid.surjective x
  rw [placement_symm_apply, toSeed_coord, IsometryEquiv.symm_trans_apply,
    IsometryEquiv.symm_symm, placement_apply, placement_symm_apply]

theorem tile_toSeed (s a : Cube ℝ) :
    tile (toSeed s a) = (placement s).symm '' tile a := by
  rw [tile, placement_toSeed, tile, Set.image_image]
  rfl

theorem tiles_seedFamily (s : Cube ℝ) (H : Cube ℝ → Prop) :
    tiles (seedFamily s H) = Set.image (placement s).symm '' tiles H := by
  apply Set.ext
  intro S
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨_, ⟨a, ha, rfl⟩, (tile_toSeed _ _).symm⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨_, ⟨a, ha, rfl⟩, tile_toSeed _ _⟩

/-- The symmetry of the same configuration after a change of coordinates. -/
def conjugate (c : E3 ≃ᵢ E3) : (E3 ≃ᵢ E3) ≃ (E3 ≃ᵢ E3) where
  toFun e := (c.symm.trans e).trans c
  invFun e := (c.trans e).trans c.symm
  left_inv e := by
    apply IsometryEquiv.ext
    intro x
    simp only [IsometryEquiv.trans_apply, IsometryEquiv.symm_apply_apply]
  right_inv e := by
    apply IsometryEquiv.ext
    intro x
    simp only [IsometryEquiv.trans_apply, IsometryEquiv.apply_symm_apply]

theorem conjugate_apply (c e : E3 ≃ᵢ E3) (x : E3) :
    conjugate c e (c x) = c (e x) := by
  change c (e (c.symm (c x))) = _
  rw [IsometryEquiv.symm_apply_apply]

theorem stabilizer_iff {X : Type} {c e f : X → X} (hc : Function.Injective c)
    (commute : ∀ x, f (c x) = c (e x)) (S : Set X) :
    f '' (c '' S) = c '' S ↔ e '' S = S := by
  rw [Set.image_image, show (fun x => f (c x)) = (fun x => c (e x)) from funext commute,
    ← Set.image_image, hc.image_injective.eq_iff]

theorem seed_stabilizer_iff (s : Cube ℝ) (H : Cube ℝ → Prop) (e : E3 ≃ᵢ E3) :
    Set.image (conjugate (placement s).symm e) '' tiles (seedFamily s H) =
      tiles (seedFamily s H) ↔ Set.image e '' tiles H = tiles H := by
  rw [tiles_seedFamily]
  apply stabilizer_iff ((placement s).symm.injective.image_injective)
  intro S
  simp only [Set.image_image, conjugate_apply]

/-- Transport an exact list in chart coordinates back to the original space. -/
theorem transport_lists {P Q : (E3 ≃ᵢ E3) → Prop} (c : E3 ≃ᵢ E3)
    (correct : ∀ e, Q (conjugate c e) ↔ P e)
    {fs : List (E3 ≃ᵢ E3)} (nd : fs.Nodup) (all : ∀ f, f ∈ fs ↔ Q f) :
    ∃ es : List (E3 ≃ᵢ E3), es.Nodup ∧ (∀ e, e ∈ es ↔ P e) ∧ es.length = fs.length := by
  refine ⟨fs.map (conjugate c).symm, nd.map (conjugate c).symm.injective, ?_, List.length_map _⟩
  intro e
  rw [List.mem_map, ← correct, ← all]
  constructor
  · rintro ⟨f, hf, rfl⟩
    rwa [Equiv.apply_symm_apply]
  · intro h
    exact ⟨_, h, (conjugate c).symm_apply_apply _⟩

theorem tile_symmetry_chart (s : Cube ℝ) (H : Cube ℝ → Prop)
    {fs : List (Ray ℝ → Ray ℝ)} (nd : fs.Nodup)
    (all : ∀ f, f ∈ fs ↔ SolidSymmetry (seedFamily s H) f) :
    ∃ es : List (E3 ≃ᵢ E3), es.Nodup ∧
      (∀ e, e ∈ es ↔ Set.image e '' tiles H = tiles H) ∧ es.length = fs.length := by
  obtain ⟨gs, ng, ag, lg⟩ := tile_symmetry_list _ nd all
  obtain ⟨es, ne, ae, le⟩ := transport_lists (placement s).symm
    (Q := fun g => Set.image g '' tiles (seedFamily s H) = tiles (seedFamily s H))
    (P := fun e => Set.image e '' tiles H = tiles H) (seed_stabilizer_iff s H) ng ag
  exact ⟨es, ne, ae, le.trans lg⟩

open Chair.Census Chair.Dissection Chair.Panels

/-- Given the correspondence on signed frames, transport any grid
enumeration to a list of actual isometric equivalences. -/
theorem grid_lists {P : Pose → Prop} {Q : (E3 ≃ᵢ E3) → Prop} {gs : List Pose}
    (enum : Enumerates P gs) (signed : ∀ g, P g → g.h ∈ allFrames)
    (correct : ∀ e, Q e ↔ ∃ g, P g ∧ inCoords e = gridMotion g) :
    ∃ es : List (E3 ≃ᵢ E3), es.Nodup ∧ (∀ e, e ∈ es ↔ Q e) ∧ es.length = gs.length := by
  let L (f : Ray ℝ → Ray ℝ) := ∃ g, P g ∧ f = gridMotion g
  let fs : List (Ray ℝ → Ray ℝ) := gs.map gridMotion
  have rigid (f) (h : L f) : ∀ x y, distanceSq (f x) (f y) = distanceSq x y := by
    obtain ⟨g, hg, rfl⟩ := h
    exact gridMotion_isometry (signed g hg)
  have nd : fs.Nodup := enum.1.map_on fun g hg k hk => gridMotion_inj
    (signed _ ((enum.2 g).mp hg)) (signed _ ((enum.2 k).mp hk))
  have all (f) : f ∈ fs ↔ L f := by
    simp only [fs, List.mem_map, enum.2, L, eq_comm]
  obtain ⟨es, ne, ae, le⟩ := isometry_lists rigid correct nd all
  exact ⟨es, ne, ae, le.trans (List.length_map _)⟩

/-- The chart used for panel area has the Euclidean planar metric.
No maximum metric on a product is used for this assertion. -/
theorem plane_dist_sq (c : E3 ≃ᵢ E3) (u v : ℝ × ℝ) :
    dist (c (euclid (planePoint u))) (c (euclid (planePoint v))) ^ 2 =
      (u.1 - v.1) ^ 2 + (u.2 - v.2) ^ 2 := by
  rw [c.dist_eq, dist_sq]
  simp [distanceSq, dot, planePoint, pow_two]

/-- The real matrix of the linear part. Its j-th column is the image
of the j-th unit vector relative to the image of the origin. -/
def linearMatrix (e : E3 ≃ᵢ E3) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => inCoords e (axis j) i - inCoords e origin i

def Proper (e : E3 ≃ᵢ E3) : Prop := (linearMatrix e).det = 1

theorem linearMatrix_placement (s : Cube ℝ) (i j : Fin 3) :
    linearMatrix (placement s) i j = s.A j i := by
  change seedInv s (axis j) i - seedInv s origin i = _
  rcases (show ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 by decide) j with rfl | rfl | rfl <;>
    simp [seedInv, Cube.expand, axis, origin] <;> ring

theorem linearMatrix_sub (e : E3 ≃ᵢ E3) (x y : Ray ℝ) (i : Fin 3) :
    inCoords e x i - inCoords e y i =
    ∑ j, linearMatrix e i j * (x j - y j) := by
  obtain ⟨s, rfl⟩ := placement_bijective.2 e
  simp only [linearMatrix_placement, Fin.sum_univ_three]
  change seedInv s x i - seedInv s y i = _
  simp only [seedInv, Cube.expand]
  ring

theorem linearMatrix_trans (a b : E3 ≃ᵢ E3) :
    linearMatrix (a.trans b) = linearMatrix b * linearMatrix a := by
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_apply]
  exact linearMatrix_sub b (inCoords a (axis j)) (inCoords a origin) i

theorem linearMatrix_id : linearMatrix (IsometryEquiv.refl E3) = 1 := by
  apply Matrix.ext
  intro i j
  change (axis j i : ℝ) - origin i = _
  simp [origin, axis, Matrix.one_apply]

theorem proper_conjugate (c e : E3 ≃ᵢ E3) : Proper (conjugate c e) ↔ Proper e := by
  have inv : (linearMatrix c).det * (linearMatrix c.symm).det = 1 := by
    have id : c.symm.trans c = IsometryEquiv.refl E3 :=
      IsometryEquiv.ext fun x => c.apply_symm_apply x
    rw [← Matrix.det_mul, ← linearMatrix_trans, id, linearMatrix_id, Matrix.det_one]
  change (linearMatrix ((c.symm.trans e).trans c)).det = 1 ↔ _
  rw [linearMatrix_trans, linearMatrix_trans, Matrix.det_mul, Matrix.det_mul,
    mul_left_comm, inv, mul_one]
  rfl

theorem linearMatrix_grid {e : E3 ≃ᵢ E3} {g : Pose} (h : inCoords e = gridMotion g)
    (i j : Fin 3) :
    linearMatrix e i j = (component (act g.h (axial j)) i : ℝ) := by
  rw [linearMatrix, Matrix.of_apply, h]
  rcases (show ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 by decide) j with rfl | rfl | rfl <;>
    simp [gridMotion, gridPoint, axis, origin]

theorem det_grid {e : E3 ≃ᵢ E3} {g : Pose} (h : inCoords e = gridMotion g) :
    (linearMatrix e).det = (determinant g.h : ℝ) := by
  rw [Matrix.det_fin_three]
  simp only [linearMatrix_grid h, determinant, Int.cast_add, Int.cast_sub, Int.cast_mul]
  have x : axial 0 = ⟨1, 0, 0⟩ := rfl
  have y : axial 1 = ⟨0, 1, 0⟩ := rfl
  have z : axial 2 = ⟨0, 0, 1⟩ := rfl
  simp [component, x, y, z]
  ring

theorem proper_grid {e : E3 ≃ᵢ E3} {g : Pose} (h : inCoords e = gridMotion g) :
    Proper e ↔ determinant g.h = 1 := by
  rw [Proper, det_grid h]
  exact_mod_cast Iff.rfl

theorem proper_grid_iff {P : Pose → Prop} {Q : (E3 ≃ᵢ E3) → Prop}
    (correct : ∀ e, Q e ↔ ∃ g, P g ∧ inCoords e = gridMotion g) (e : E3 ≃ᵢ E3) :
    Q e ∧ Proper e ↔ ∃ g, (P g ∧ determinant g.h = 1) ∧ inCoords e = gridMotion g := by
  rw [correct]
  constructor
  · rintro ⟨⟨g, hg, he⟩, hp⟩
    exact ⟨g, ⟨hg, (proper_grid he).mp hp⟩, he⟩
  · rintro ⟨g, ⟨hg, hp⟩, he⟩
    exact ⟨⟨g, hg, he⟩, (proper_grid he).mpr hp⟩

/-- Exhaustive classification of unmarked Euclidean symmetries in the seed chart.
The coordinate change is used on the motion and the family together. -/
theorem solid_correspondence (F : Family) (s : Cube ℝ)
    (chart : CompleteChart (seedFamily s (frames F))) (e : E3 ≃ᵢ E3) :
    Set.image e '' solids F = solids F ↔
      ∃ g, BareSym (Registered (seedFamily s (frames F))) g ∧
        inCoords (conjugate (placement s).symm e) = gridMotion g := by
  rw [solids_eq, ← seed_stabilizer_iff s, tile_symmetry_iff,
    solid_symmetry_iff chart.1 chart.2.1]

/-- The upper bound counts distinct motions of the actual Euclidean family. -/
theorem solid_symmetries (F : Family) (h : EuclideanTiling F) :
    ∃ es : List (E3 ≃ᵢ E3), es.Nodup ∧
      (∀ e, e ∈ es ↔ Set.image e '' solids F = solids F) ∧ es.length ≤ 48 := by
  obtain ⟨s, _, chart, _⟩ := (registration F h).1
  obtain ⟨fs, nd, all, bound⟩ := solid_symmetry_bound chart
  obtain ⟨es, ne, ae, le⟩ := tile_symmetry_chart s (frames F) nd all
  rw [solids_eq]
  exact ⟨es, ne, ae, le.trans_le bound⟩

/-- The Euclidean example realizing the bound in the previous theorem. -/
theorem seed_symmetries :
    ∃ es : List (E3 ≃ᵢ E3), es.Nodup ∧
      (∀ e, e ∈ es ↔ Set.image e '' solids seed = solids seed) ∧ es.length = 48 := by
  obtain ⟨fs, nd, all, length⟩ := seed_solid_symmetries ℝ
  obtain ⟨es, ne, ae, le⟩ := tile_symmetry_list _ nd all
  rw [solids_eq, seed_frames]
  exact ⟨es, ne, ae, le.trans length⟩

/-- Preserve the two marked counts through a chart change. The hypothesis
relates the underlying marked objects to registered poses. Orientation is
then derived from the Euclidean matrix, not supplied by the hypothesis. -/
theorem marked_bounds_of_iff {T : Pose → Prop} {Q : (E3 ≃ᵢ E3) → Prop}
    (grid : GridTiling Chair.Rotations.rotations binaryBetween T) (c : E3 ≃ᵢ E3)
    (correct : ∀ e, Q e ↔ ∃ g, MarkedSym T g ∧ inCoords (conjugate c e) = gridMotion g) :
    (∃ es : List (E3 ≃ᵢ E3), es.Nodup ∧ (∀ e, e ∈ es ↔ Q e) ∧ es.length ≤ 16) ∧
    (∃ es : List (E3 ≃ᵢ E3), es.Nodup ∧
      (∀ e, e ∈ es ↔ Q e ∧ Proper e) ∧ es.length ≤ 8) := by
  let R := fun f => Q ((conjugate c).symm f)
  have lift (f) : R f ↔ ∃ g, MarkedSym T g ∧ inCoords f = gridMotion g := by
    rw [show R f = Q ((conjugate c).symm f) from rfl, correct, Equiv.apply_symm_apply]
  have change (e) : R (conjugate c e) ↔ Q e := by
    simp only [R, Equiv.symm_apply_apply]
  obtain ⟨ms, ps, _, lists, m, p, _⟩ := symmetry_bounds grid
  constructor
  · obtain ⟨fs, nd, all, len⟩ := grid_lists lists.1 (fun _ h => h.1) lift
    obtain ⟨es, ne, ae, le⟩ := transport_lists c (Q := R) (P := Q) change nd all
    exact ⟨es, ne, ae, (le.trans len).trans_le m⟩
  · obtain ⟨fs, nd, all, len⟩ := grid_lists lists.2.1 (fun _ h => h.1.1)
      (Q := fun f => R f ∧ Proper f) (proper_grid_iff lift)
    obtain ⟨es, ne, ae, le⟩ := transport_lists c
      (Q := fun f => R f ∧ Proper f) (P := fun e => Q e ∧ Proper e)
      (fun e => and_congr (change e) (proper_conjugate c e)) nd all
    exact ⟨es, ne, ae, (le.trans len).trans_le p⟩

/-- The two exact counts follow from the marked correspondence for the
seed family in its original coordinates. -/
theorem seed_marked_of_iff {Q : (E3 ≃ᵢ E3) → Prop}
    (correct : ∀ e, Q e ↔ ∃ g, MarkedSym limitTiling g ∧ inCoords e = gridMotion g) :
    (∃ es : List (E3 ≃ᵢ E3), es.Nodup ∧ (∀ e, e ∈ es ↔ Q e) ∧ es.length = 16) ∧
    (∃ es : List (E3 ≃ᵢ E3), es.Nodup ∧
      (∀ e, e ∈ es ↔ Q e ∧ Proper e) ∧ es.length = 8) := by
  obtain ⟨lists, m, p, _⟩ := seed_enumerations
  constructor
  · obtain ⟨es, nd, all, len⟩ := grid_lists lists.1 (fun _ h => h.1) correct
    exact ⟨es, nd, all, len.trans m⟩
  · obtain ⟨es, nd, all, len⟩ := grid_lists lists.2.1 (fun _ h => h.1.1)
      (Q := fun f => Q f ∧ Proper f) (proper_grid_iff correct)
    exact ⟨es, nd, all, len.trans p⟩

end Chair.Spatial.RealSpace
