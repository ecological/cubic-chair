import ChairReal.Lebesgue
import ChairReal.Edges
import ChairReal.Euclidean
import ChairReal.Hierarchy

/-!
# Registration for isometric copies in Euclidean three-space

A family is a set of arbitrary isometric equivalences. Each acts on one
closed model and its 24 exposed unit squares. Only the colors on overlaps
of positive two-dimensional Lebesgue measure are compared. The chart used
to measure a plane is independent of the placements.
-/

noncomputable section
namespace Chair.Spatial.RealSpace
open Chair.Orthant Chair.Dissection Chair.Panels Chair.Census MeasureTheory Set

abbrev Family := Set (E3 ≃ᵢ E3)

def frames (F : Family) (a : Cube ℝ) : Prop := placement a ∈ F

def cellCoord (v : Vec) (x : E3) (j : Fin 3) : ℝ :=
  x j + (if component v j = -1 then 1 else 0)

/-- The closed unit square in the model, on the low or high side of cell v. -/
def square (v : Vec) (k : Fin 3) (b : Bool) : Set E3 :=
  {x | cellCoord v x k = (if b then 1 else 0) ∧
    ∀ j, j ≠ k → cellCoord v x j ∈ Icc (0 : ℝ) 1}

/-- Lebesgue area in the plane through chart 0, spanned by its first two axes. -/
def areaIn (chart : E3 ≃ᵢ E3) (S : Set E3) : ENNReal :=
  volume {z : ℝ × ℝ | chart (euclid (planePoint z)) ∈ S}

def SharedArea (F : Family) : Prop :=
  ∀ chart : E3 ≃ᵢ E3, ∀ f ∈ F, ∀ g ∈ F, f ≠ g →
    ∀ v k b i, ((v, down k b), i) ∈ panels.zipIdx 1 →
    ∀ w j d l, ((w, down j d), l) ∈ panels.zipIdx 1 →
    0 < areaIn chart ((f '' square v k b) ∩ (g '' square w j d)) → marked i = marked l

/-- No restrictions on the relative positions or handedness of placements. -/
def EuclideanTiling (F : Family) : Prop :=
  (∀ x : E3, ∃ f ∈ F, x ∈ f '' shape) ∧
  (∀ f ∈ F, ∀ g ∈ F, f ≠ g → Disjoint (interior (f '' shape)) (interior (g '' shape))) ∧
  SharedArea F

theorem closed_shape : IsClosed shape := by
  have eq : shape = (⋂ i, {x : E3 | x i ∈ Icc (-1 : ℝ) 1}) ∩ ⋃ i, {x : E3 | x i ≤ 0} := by
    ext x
    simp [shape, Set.mem_Icc]
  rw [eq]
  exact (isClosed_iInter fun i =>
    isClosed_Icc.preimage (EuclideanSpace.proj i).continuous).inter
      (isClosed_iUnion_of_finite fun i =>
        isClosed_le (EuclideanSpace.proj i).continuous continuous_const)

theorem interior_tile (a : Cube ℝ) (x : Ray ℝ) :
    euclid x ∈ interior (tile a) ↔ Near (Solid a) x := by
  have eq : euclid.toHomeomorph ⁻¹' tile a = {y | Solid a y} := Set.ext (mem_tile a)
  change x ∈ euclid.toHomeomorph ⁻¹' interior (tile a) ↔ _
  rw [Homeomorph.preimage_interior, eq, near_iff]

theorem mem_square (a : Cube ℝ) (v : Vec) (k : Fin 3) (b : Bool) (x : Ray ℝ) :
    euclid x ∈ placement a '' square v k b ↔ x ∈ panel (part a v) k b := by
  have eq (i : Fin 3) : cellCoord v (euclid (a.coord x)) i = (part a v).coord x i := by
    change a.coord x i + _ = _
    simp only [Cube.coord, part, add_right_comm]
  have h : euclid x ∈ placement a '' square v k b ↔ (placement a).symm (euclid x) ∈ square v k b :=
    ⟨fun ⟨y, hy, e⟩ => by rw [← e, IsometryEquiv.symm_apply_apply]; exact hy,
      fun hy => ⟨_, hy, (placement a).apply_symm_apply _⟩⟩
  rw [h, placement_symm_apply]
  simp only [square, panel, supportPlane, mem_setOf_eq, eq]

theorem chart_square (s a : Cube ℝ) (v : Vec) (k : Fin 3) (b : Bool) (z : ℝ × ℝ) :
    placement s (euclid (planePoint z)) ∈ placement a '' square v k b ↔
      planePoint z ∈ panel (toSeed s (part a v)) k b := by
  rw [placement_apply, mem_square]
  simp only [panel, supportPlane, mem_setOf_eq, toSeed_coord]

private theorem overlap_iff (s a a' : Cube ℝ) (v w : Vec) (k j : Fin 3) (b d : Bool)
    (i l : ℕ) :
    (0 < areaIn (placement s)
      ((placement a '' square v k b) ∩ (placement a' '' square w j d)) → marked i = marked l) ↔
    planarNull (fun z => FaceInterior (toSeed s (part a v)) k b (planePoint z) ∧
      FaceInterior (toSeed s (part a' w)) j d (planePoint z) ∧ marked i ≠ marked l) := by
  unfold planarNull areaIn
  rw [← closed_disagreement_iff]
  simp only [mem_inter_iff, chart_square]
  by_cases h : marked i = marked l
  · simp [h]
  · simp [h, nonpos_iff_eq_zero]

theorem sharedArea_iff (F : Family) :
    SharedArea F ↔ AreaRule planarNull (frames F) := by
  constructor
  · intro rule s a ha a' ha' ne v k b i hv w j d l hw
    exact (overlap_iff s a a' v w k j b d i l).mp
      (rule _ _ ha _ ha' (fun e => ne (placement_bijective.1 e)) _ _ _ _ hv _ _ _ _ hw)
  · intro rule chart f hf g hg ne v k b i hv w j d l hw
    obtain ⟨s, rfl⟩ := placement_bijective.2 chart
    obtain ⟨a, rfl⟩ := placement_bijective.2 f
    obtain ⟨a', rfl⟩ := placement_bijective.2 g
    exact (overlap_iff s a a' v w k j b d i l).mpr
      (rule s a hf a' hg (mt (congrArg placement) ne) _ _ _ _ hv _ _ _ _ hw)

/-- Both directions, including the hypothesis needed for existence. -/
theorem euclidean_iff (F : Family) :
    EuclideanTiling F ↔ BinaryTiling planarNull (frames F) := by
  rw [EuclideanTiling, sharedArea_iff]
  constructor
  · rintro ⟨cover, sep, area⟩
    refine ⟨⟨?_, ?_⟩, area⟩
    · intro x
      obtain ⟨f, hf, hit⟩ := cover (euclid x)
      obtain ⟨a, rfl⟩ := placement_bijective.2 f
      exact ⟨a, hf, (mem_tile a x).mp hit⟩
    · intro a ha b hb ne x h k
      exact Set.disjoint_left.mp (sep _ ha _ hb (fun e => ne (placement_bijective.1 e)))
        ((interior_tile a x).mpr h) ((interior_tile b x).mpr k)
  · rintro ⟨t, area⟩
    refine ⟨?_, ?_, area⟩
    · intro y
      obtain ⟨x, rfl⟩ := euclid.surjective y
      obtain ⟨a, ha, hit⟩ := t.cover x
      exact ⟨placement a, ha, (mem_tile a x).mpr hit⟩
    · intro f hf g hg ne
      obtain ⟨a, rfl⟩ := placement_bijective.2 f
      obtain ⟨b, rfl⟩ := placement_bijective.2 g
      apply Set.disjoint_left.mpr
      intro y h k
      obtain ⟨x, rfl⟩ := euclid.surjective y
      exact t.disjoint _ hf _ hg (mt (congrArg placement) ne) x
        ((interior_tile a x).mp h) ((interior_tile b x).mp k)

def seed : Family := {f | Realized ℝ limitTiling (placements.symm f)}

theorem seed_frames : frames seed = Realized ℝ limitTiling := by
  funext a
  change Realized ℝ limitTiling (placements.symm (placements a)) = _
  rw [Equiv.symm_apply_apply]

theorem seed_exists : EuclideanTiling seed := by
  rw [euclidean_iff, seed_frames]
  exact real_binary.1

def solids (F : Family) : Set (Set E3) := (fun f : E3 ≃ᵢ E3 => f '' shape) '' F
def boxCenters (F : Family) : Set E3 := (fun f : E3 ≃ᵢ E3 => f 0) '' F

theorem solids_eq (F : Family) : solids F = tiles (frames F) := by
  unfold solids tiles
  ext S
  simp only [Set.mem_image, placement_bijective.2.exists, frames, tile, Set.mem_setOf_eq]

theorem boxCenters_eq (F : Family) : boxCenters F = centers (frames F) := by
  unfold boxCenters centers
  ext x
  simp only [Set.mem_image, placement_bijective.2.exists, frames, Set.mem_setOf_eq]

/-- The no-period statements are about the original Euclidean family. -/
theorem registration (F : Family) (h : EuclideanTiling F) :
    (∃ s, frames F s ∧ CompleteChart (seedFamily s (frames F)) ∧
      GeometricHierarchy s (frames F)) ∧
    (∀ v : E3, (fun x => x + v) '' boxCenters F = boxCenters F → v = 0) ∧
    (∀ v : E3, Set.image (fun x => x + v) '' solids F = solids F → v = 0) := by
  obtain ⟨⟨s, hs, chart⟩, hc, ht⟩ := real_binary.2 _ ((euclidean_iff F).mp h)
  refine ⟨⟨s, hs, chart, chart.geometricHierarchy⟩, ?_, ?_⟩
  · intro v hv
    obtain ⟨u, rfl⟩ := euclid.surjective v
    rw [boxCenters_eq, centers_period_iff] at hv
    rw [hc u hv]
    rfl
  · intro v hv
    obtain ⟨u, rfl⟩ := euclid.surjective v
    rw [solids_eq, tiles_period_iff] at hv
    rw [ht u hv]
    rfl

end Chair.Spatial.RealSpace
