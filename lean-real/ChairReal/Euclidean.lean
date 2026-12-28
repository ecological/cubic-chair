import Chair.RigidSpace
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Rigid placements of the closed chair in real Euclidean space

The ordinary function type on the three indices has the product topology but
its default metric is the maximum metric. We use the Euclidean metric on
`E3`. The coordinate change `euclid` is a linear homeomorphism. The
squared-distance identity below relates that metric to the one used by
`Chair.Spatial`.
-/

noncomputable section
namespace Chair.Spatial.RealSpace

open Chair.Orthant Chair.Dissection

abbrev E3 := EuclideanSpace ℝ (Fin 3)

abbrev euclid : Ray ℝ ≃L[ℝ] E3 := (EuclideanSpace.equiv (Fin 3) ℝ).symm

theorem dist_sq (x y : Ray ℝ) :
    dist (euclid x) (euclid y) ^ 2 = distanceSq x y := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_three]
  simp only [Real.dist_eq, sq_abs]
  simp only [pow_two]
  rfl

theorem isometry_iff_sq (f : E3 → E3) :
    Isometry f ↔ ∀ x y : Ray ℝ,
      distanceSq (euclid.symm (f (euclid x))) (euclid.symm (f (euclid y))) =
      distanceSq x y := by
  rw [isometry_iff_dist_eq]
  constructor
  · intro h x y
    rw [← dist_sq, ← dist_sq, euclid.apply_symm_apply, euclid.apply_symm_apply, h]
  · intro h x y
    obtain ⟨x, rfl⟩ := euclid.surjective x
    obtain ⟨y, rfl⟩ := euclid.surjective y
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    simpa only [← dist_sq, euclid.apply_symm_apply] using h x y

/-- Place the model at the frame specified by `a`, with no restriction
on orientation or translation. The inverse is the frame coordinate map. -/
def placement (a : Cube ℝ) : E3 ≃ᵢ E3 where
  toFun x := euclid (seedInv a (euclid.symm x))
  invFun x := euclid (a.coord (euclid.symm x))
  left_inv x := by simp only [euclid.symm_apply_apply, coord_seedInv, euclid.apply_symm_apply]
  right_inv x := by simp only [euclid.symm_apply_apply, seedInv_coord, euclid.apply_symm_apply]
  isometry_toFun := by
    apply (isometry_iff_sq _).mpr
    simp only [euclid.symm_apply_apply]
    exact (isometry_iff_seed _).mpr ⟨a, rfl⟩

theorem placement_apply (a : Cube ℝ) (x : Ray ℝ) :
    placement a (euclid x) = euclid (seedInv a x) := rfl

theorem placement_symm_apply (a : Cube ℝ) (x : Ray ℝ) :
    (placement a).symm (euclid x) = euclid (a.coord x) := rfl

/-- Even an isometric embedding of the full space is a placement. -/
theorem isometry_iff_placement (f : E3 → E3) :
    Isometry f ↔ ∃ a : Cube ℝ, f = placement a := by
  constructor
  · intro hf
    obtain ⟨a, h⟩ := (isometry_iff_seed _).mp ((isometry_iff_sq f).mp hf)
    refine ⟨a, funext fun x => ?_⟩
    obtain ⟨y, rfl⟩ := euclid.surjective x
    rw [placement_apply, ← congrFun h y, euclid.apply_symm_apply]
  · rintro ⟨a, rfl⟩
    exact (placement a).isometry

private theorem coord_injective {a b : Cube ℝ}
    (h : ∀ x, a.coord x = b.coord x) : a = b := by
  have hp : a.p = b.p := by
    funext i
    simpa [Cube.coord, dot, origin] using congrFun (h origin) i
  have hA : a.A = b.A := by
    funext i j
    have e := congrFun (h (axis j)) i
    rw [Cube.coord, Cube.coord, hp, add_right_inj] at e
    have swap (v w : Ray ℝ) : dot v w = dot w v := by simp only [dot, mul_comm]
    rwa [swap _ (axis j), swap (b.A i) (axis j), dot_axis, dot_axis] at e
  cases a
  cases b
  congr

theorem placement_bijective : Function.Bijective placement := by
  constructor
  · intro a b h
    apply coord_injective
    intro x
    apply euclid.injective
    rw [← placement_symm_apply, ← placement_symm_apply, h]
  · intro f
    obtain ⟨a, h⟩ := (isometry_iff_placement f).mp f.isometry
    exact ⟨a, IsometryEquiv.ext fun x => (congrFun h x).symm⟩

/-- Equivalence of *placements*. Distinct frames can give the same
unmarked closed set. -/
def placements : Cube ℝ ≃ (E3 ≃ᵢ E3) := Equiv.ofBijective placement placement_bijective

/-- Closed model. The only points removed from the closed box are those
with three positive coordinates. -/
def shape : Set E3 :=
  {x | (∀ i, -1 ≤ x i ∧ x i ≤ 1) ∧ ∃ i, x i ≤ 0}

def tile (a : Cube ℝ) : Set E3 := placement a '' shape

private theorem choose_corner (x : Ray ℝ) (h : ∃ i, x i ≤ 0) :
    ∃ v ∈ V, ∀ i, component v i = -1 ↔ x i ≤ 0 := by
  have finite : ∀ a b c : Bool, (a ∨ b ∨ c) →
      ∃ v ∈ V, (component v 0 = -1 ↔ a) ∧ (component v 1 = -1 ↔ b) ∧
        (component v 2 = -1 ↔ c) := by decide +kernel
  have cases3 : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  have some : x 0 ≤ 0 ∨ x 1 ≤ 0 ∨ x 2 ≤ 0 := by
    obtain ⟨i, hi⟩ := h
    rcases cases3 i with rfl | rfl | rfl
    · exact Or.inl hi
    · exact Or.inr (Or.inl hi)
    · exact Or.inr (Or.inr hi)
  obtain ⟨v, hv, a, b, c⟩ := finite (decide (x 0 ≤ 0)) (decide (x 1 ≤ 0))
    (decide (x 2 ≤ 0)) (by simpa only [decide_eq_true_eq] using some)
  simp only [decide_eq_true_eq] at a b c
  refine ⟨v, hv, fun i => ?_⟩
  rcases cases3 i with rfl | rfl | rfl
  · exact a
  · exact b
  · exact c

theorem coord_mem_shape (a : Cube ℝ) (x : Ray ℝ) :
    euclid (a.coord x) ∈ shape ↔ Solid a x := by
  change ((∀ i, -1 ≤ a.coord x i ∧ a.coord x i ≤ 1) ∧ ∃ i, a.coord x i ≤ 0) ↔ _
  have formula (v : Vec) (i : Fin 3) :
      (part a v).coord x i = a.coord x i + (if component v i = -1 then 1 else 0) := by
    simp only [part, Cube.coord, add_right_comm]
  constructor
  · rintro ⟨bounds, h⟩
    obtain ⟨v, hv, eq⟩ := choose_corner _ h
    refine ⟨v, hv, fun i => ?_⟩
    rw [formula, if_congr (eq i) rfl rfl]
    have := bounds i
    split <;> grind
  · rintro ⟨v, hv, hit⟩
    have neg : ∀ w ∈ V, ∃ i, component w i = -1 := by decide +kernel
    constructor
    · intro i
      have h := hit i
      rw [formula] at h
      split at h <;> grind
    · obtain ⟨i, hi⟩ := neg v hv
      have h := hit i
      rw [formula, if_pos hi] at h
      exact ⟨i, add_le_iff_nonpos_left.mp h.2⟩

theorem mem_tile (a : Cube ℝ) (x : Ray ℝ) :
    euclid x ∈ tile a ↔ Solid a x := by
  rw [← coord_mem_shape, ← placement_symm_apply]
  constructor
  · rintro ⟨y, hy, e⟩
    rwa [← e, IsometryEquiv.symm_apply_apply]
  · intro h
    exact ⟨_, h, (placement a).apply_symm_apply _⟩

/-- Centers and individual unmarked sets in Euclidean space. -/
def centers (H : Cube ℝ → Prop) : Set E3 :=
  (fun a => placement a 0) '' {a | H a}

def tiles (H : Cube ℝ → Prop) : Set (Set E3) := tile '' {a | H a}

theorem mem_centers (H : Cube ℝ → Prop) (x : Ray ℝ) :
    euclid x ∈ centers H ↔ Center H x := by
  have h (a : Cube ℝ) : placement a 0 = euclid x ↔ a.coord x = origin := by
    rw [← (placement a).symm.injective.eq_iff, IsometryEquiv.symm_apply_apply,
      placement_symm_apply]
    exact (show euclid origin = euclid (a.coord x) ↔ a.coord x = origin from
      euclid.injective.eq_iff.trans eq_comm)
  simp only [centers, Set.mem_image, Set.mem_setOf_eq, h, Center]

private theorem test_image {X Y : Type} {f : X → Y} (hf : Function.Bijective f)
    (A : Set X) (B : Set Y) : B = f '' A ↔ ∀ x, f x ∈ B ↔ x ∈ A := by
  constructor
  · rintro rfl x
    exact hf.1.mem_set_image
  · intro h
    apply Set.ext
    intro y
    obtain ⟨x, rfl⟩ := hf.2 y
    exact (h x).trans hf.1.mem_set_image.symm

private theorem add_bijective (w : E3) : Function.Bijective (fun x : E3 => x + w) :=
  ⟨fun _ _ h => add_right_cancel h, fun y => ⟨y - w, sub_add_cancel _ _⟩⟩

theorem centers_period_iff (H : Cube ℝ → Prop) (v : Ray ℝ) :
    (fun x => x + euclid v) '' centers H = centers H ↔
      ∀ x, Center H x ↔ Center H (fun i => x i + v i) := by
  rw [eq_comm, test_image (add_bijective _), euclid.surjective.forall]
  simp only [← map_add, mem_centers]
  exact forall_congr' fun _ => iff_comm

theorem mem_tiles (H : Cube ℝ → Prop) (S : Set (Ray ℝ)) :
    euclid '' S ∈ tiles H ↔ ∃ a, H a ∧ Solid a = S := by
  simp only [tiles, Set.mem_image, Set.mem_setOf_eq, test_image euclid.bijective,
    mem_tile, funext_iff, eq_iff_iff]
  rfl

/-- Family invariance under a bijective map, tested in coordinates. -/
theorem tiles_image_iff (H : Cube ℝ → Prop) (f : E3 → E3) (hf : Function.Bijective f)
    (g : Ray ℝ → Ray ℝ) (hg : ∀ x, f (euclid x) = euclid (g x)) :
    Set.image f '' tiles H = tiles H ↔
      ∀ S : Ray ℝ → Prop, (∃ a, H a ∧ Solid a = S) ↔
        ∃ a, H a ∧ ∀ x, Solid a (g x) ↔ S x := by
  have bij : Function.Bijective (Set.image f) := ⟨hf.1.image_injective, hf.2.image_surjective⟩
  rw [eq_comm, test_image bij, euclid.surjective.image_surjective.forall]
  apply forall_congr'
  intro S
  rw [mem_tiles]
  have comp : Function.Bijective (fun x => f (euclid x)) := hf.comp euclid.bijective
  simp only [Set.image_image, tiles, Set.mem_image, Set.mem_setOf_eq,
    test_image comp]
  simp only [hg, mem_tile]
  exact iff_comm

theorem tiles_period_iff (H : Cube ℝ → Prop) (v : Ray ℝ) :
    Set.image (fun x => x + euclid v) '' tiles H = tiles H ↔ SolidPeriod H v :=
  tiles_image_iff H _ (add_bijective _) (fun x i => x i + v i)
    (fun x => (map_add euclid x v).symm)

end Chair.Spatial.RealSpace
