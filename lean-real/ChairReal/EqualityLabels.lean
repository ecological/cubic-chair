import ChairReal.Registration
import Chair.Descent

/-!
# Equality labels and the one-color example (Proposition 5)

Compare arbitrary labels on the same positive-area overlaps as in Theorem C.
A local equality check on K leaves two possible label values. Distinct values
recover Theorem C. For equal values we construct a periodic tiling of real
space, using the seven residue classes and a half-open choice of lattice cells
to prove coverage and separation of the closed chairs.
-/

noncomputable section
namespace Chair.Spatial.RealSpace.Labels
open Chair.Panels Chair.Descent Chair.Descent.OneColor Set

variable {α : Type u} {f : ℕ → α}

def Tiling (f : ℕ → α) (F : Family) : Prop :=
  (∀ x : E3, ∃ a ∈ F, x ∈ a '' shape) ∧
  (∀ a ∈ F, ∀ b ∈ F, a ≠ b → Disjoint (interior (a '' shape)) (interior (b '' shape))) ∧
  ∀ chart : E3 ≃ᵢ E3, ∀ a ∈ F, ∀ b ∈ F, a ≠ b →
    ∀ v k d i, ((v, down k d), i) ∈ panels.zipIdx 1 →
    ∀ w j e l, ((w, down j e), l) ∈ panels.zipIdx 1 →
    0 < areaIn chart ((a '' square v k d) ∩ (b '' square w j e)) → f i = f l

theorem label_eq (hf : Compatible f) {i j : ℕ} (hi : i ∈ indices) (hj : j ∈ indices) :
    f i = f j ↔ f 3 = f 1 ∨ marked i = marked j := by
  have h := (classification f).mp hf
  rw [h i hi,h j hj]
  cases a : marked i <;> cases b : marked j <;> simp [eq_comm]

theorem binary_iff (hf : Compatible f) (ne : f 3 ≠ f 1) (F : Family) :
    Tiling f F ↔ EuclideanTiling F := by
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨?_,?_⟩
  · intro h chart a ha b hb ab v k d i hi w j e l hl pos
    exact ((label_eq hf (List.mem_map.mpr ⟨_,hi,rfl⟩) (List.mem_map.mpr ⟨_,hl,rfl⟩)).mp
      (h chart a ha b hb ab v k d i hi w j e l hl pos)).resolve_left ne
  · intro h chart a ha b hb ab v k d i hi w j e l hl pos
    exact (label_eq hf (List.mem_map.mpr ⟨_,hi,rfl⟩) (List.mem_map.mpr ⟨_,hl,rfl⟩)).mpr
      (.inr (h chart a ha b hb ab v k d i hi w j e l hl pos))

/-- Put the bounding box at t + [0,2]³. -/
def shift (t : Vec) := IsometryEquiv.addRight (euclid fun i => (t i : ℝ) + 1)

def periodic : Family := shift '' {t | anchor t}

private def floorCell (x : E3) : Vec := fun i => ⌊x i⌋

private theorem mem_shift (t : Vec) (x : E3) :
    x ∈ shift t '' shape ↔
      (∀ i, (t i : ℝ) ≤ x i ∧ x i ≤ (t i : ℝ) + 2) ∧
      ∃ i, x i ≤ (t i : ℝ) + 1 := by
  let y := euclid (fun i => (t i : ℝ) + 1)
  have mem : x ∈ shift t '' shape ↔ x - y ∈ shape := by
    constructor
    · rintro ⟨z,hz,rfl⟩
      change z + y - y ∈ shape
      rwa [add_sub_cancel_right]
    · exact fun h => ⟨_,h,sub_add_cancel x y⟩
  rw [mem]
  change ((∀ i, -1 ≤ x i - ((t i : ℝ) + 1) ∧ x i - ((t i : ℝ) + 1) ≤ 1) ∧
    ∃ i, x i - ((t i : ℝ) + 1) ≤ 0) ↔ _
  apply and_congr
  · apply forall_congr'
    intro i
    constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith
  · apply exists_congr
    intro i
    exact sub_nonpos

private theorem cover (x : E3) : ∃ a ∈ periodic, x ∈ a '' shape := by
  obtain ⟨t,⟨ht,h⟩,_⟩ := unique_owner (floorCell x)
  refine ⟨_,⟨t,ht,rfl⟩,(mem_shift t x).mpr ?_⟩
  dsimp only [OneColor.cell,floorCell] at h
  have fin : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  constructor
  · intro i
    have lo : t i ≤ ⌊x i⌋ := by rcases fin i with rfl|rfl|rfl <;> omega
    have hi : ⌊x i⌋ < t i + 2 := by rcases fin i with rfl|rfl|rfl <;> omega
    refine ⟨Int.le_floor.mp lo,?_⟩
    simpa only [Int.cast_add,Int.cast_ofNat] using (Int.floor_lt.mp hi).le
  · have neg : ∃ i, ⌊x i⌋ < t i + 1 := by
      by_contra! bad
      have := bad 0
      have := bad 1
      have := bad 2
      omega
    obtain ⟨i,hi⟩ := neg
    exact ⟨i,by simpa only [Int.cast_add,Int.cast_one] using (Int.floor_lt.mp hi).le⟩

private theorem interior_owner {x : E3} {t : Vec} (ht : anchor t)
    (hx : x ∈ interior (shift t '' shape)) : owns t (floorCell x) := by
  let g := fun r : ℝ => x + euclid (fun _ => r)
  have cont : Continuous g :=
    continuous_const.add (euclid.continuous.comp (continuous_pi fun _ => continuous_id))
  have mem : (0 : ℝ) ∈ g ⁻¹' interior (shift t '' shape) := by
    change x + euclid 0 ∈ interior (shift t '' shape)
    simpa only [map_zero,add_zero] using hx
  obtain ⟨ε,pos,hball⟩ := Metric.isOpen_iff.mp (isOpen_interior.preimage cont) 0 mem
  have step : ε/2 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos (half_pos pos)]
    exact half_lt_self pos
  obtain ⟨upper,⟨j,corner⟩⟩ := (mem_shift t (g (ε/2))).mp (interior_subset (hball step))
  have lo (i) : t i ≤ ⌊x i⌋ :=
    Int.le_floor.mpr (((mem_shift t x).mp (interior_subset hx)).1 i).1
  have hi (i) : ⌊x i⌋ < t i + 2 := by
    apply Int.floor_lt.mpr
    rw [Int.cast_add,Int.cast_ofNat]
    have h : x i + ε/2 ≤ (t i : ℝ) + 2 := (upper i).2
    linarith
  have small : ⌊x j⌋ < t j + 1 := by
    apply Int.floor_lt.mpr
    rw [Int.cast_add,Int.cast_one]
    change x j + ε/2 ≤ (t j : ℝ) + 1 at corner
    linarith
  refine ⟨ht,?_⟩
  dsimp only [OneColor.cell,floorCell]
  have h0 := lo 0
  have h1 := lo 1
  have h2 := lo 2
  have u0 := hi 0
  have u1 := hi 1
  have u2 := hi 2
  have cases3 : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  rcases cases3 j with rfl|rfl|rfl <;> omega

theorem periodic_tiling (hf : Compatible f) (eq : f 3 = f 1) : Tiling f periodic := by
  refine ⟨cover,?_,?_⟩
  · rintro _ ⟨t,ht,rfl⟩ _ ⟨u,hu,rfl⟩ ne
    apply Set.disjoint_left.mpr
    intro x ha hb
    obtain ⟨r,_,only⟩ := unique_owner (floorCell x)
    exact ne (congrArg shift ((only t (interior_owner ht ha)).trans
      (only u (interior_owner hu hb)).symm))
  · intro _ _ _ _ _ _ _ _ _ _ hi _ _ _ _ hj _
    exact (label_eq hf (List.mem_map.mpr ⟨_,hi,rfl⟩)
      (List.mem_map.mpr ⟨_,hj,rfl⟩)).mpr (.inl eq)

private theorem anchor_iff (t : Vec) : owns t t ↔ anchor t := by
  simp [owns,OneColor.cell]

private def castVec (v : Vec) : E3 := euclid fun i => (v i : ℝ)

private theorem translated (t v : Vec) :
    (fun x => x + castVec v) '' (shift t '' shape) =
      shift (fun i => t i + v i) '' shape := by
  rw [Set.image_image]
  apply Set.image_congr
  intro x _
  simp only [shift,IsometryEquiv.addRight_apply,castVec,add_assoc,← map_add]
  apply congrArg (fun u => x + euclid u)
  funext i
  simp only [Pi.add_apply,Int.cast_add,add_right_comm]

/-- The mod-seven construction is periodic as a family of distinct closed solids. -/
theorem periodic_period : ∃ u : E3, u ≠ 0 ∧
    Set.image (fun x => x + u) '' solids periodic = solids periodic := by
  obtain ⟨v,ne,per⟩ := nonzero_period
  have stable (t : Vec) : anchor (fun i => t i + v i) ↔ anchor t := by
    rw [← anchor_iff,← anchor_iff]
    exact per t t
  refine ⟨castVec v,?_,?_⟩
  · intro e
    apply ne
    funext i
    have h : (v i : ℝ) = 0 := congrArg (fun z : E3 => z i) e
    exact Int.cast_eq_zero.mp h
  · apply Set.Subset.antisymm
    · rintro _ ⟨_,⟨_,⟨t,ht,rfl⟩,rfl⟩,rfl⟩
      exact ⟨_,⟨_,(stable t).mpr ht,rfl⟩,(translated t v).symm⟩
    · rintro _ ⟨_,⟨t,ht,rfl⟩,rfl⟩
      let s : Vec := fun i => t i - v i
      have e : (fun i => s i + v i) = t := funext fun i => sub_add_cancel _ _
      have hs : anchor s := (stable s).mp (e.symm ▸ ht)
      exact ⟨_,⟨_,⟨s,hs,rfl⟩,rfl⟩,by rw [translated,e]⟩

def Aperiodic (f : ℕ → α) : Prop :=
  (∃ F, Tiling f F) ∧ ∀ F, Tiling f F →
    ∀ v : E3, Set.image (fun x => x + v) '' solids F = solids F → v = 0

/-- Equality labels compatible with the displayed substitution force
aperiodicity precisely when the two classes have different values.
The condition uses only actual panel indices. -/
theorem propositionFive (f : ℕ → α) (hf : Compatible f) :
    (∀ i ∈ indices, f i = if marked i then f 3 else f 1) ∧
    (∃ F, Tiling f F) ∧ (Aperiodic f ↔ f 3 ≠ f 1) := by
  refine ⟨(classification f).mp hf,?_,?_⟩
  · by_cases e : f 3 = f 1
    · exact ⟨periodic,periodic_tiling hf e⟩
    · exact ⟨seed,(binary_iff hf e _).mpr seed_exists⟩
  · constructor
    · intro h e
      obtain ⟨u,ne,per⟩ := periodic_period
      exact ne (h.2 _ (periodic_tiling hf e) _ per)
    · intro ne
      exact ⟨⟨seed,(binary_iff hf ne _).mpr seed_exists⟩,
        fun F h => (registration F ((binary_iff hf ne F).mp h)).2.2⟩

theorem two_labels_suffice : Compatible marked ∧ Aperiodic marked :=
  ⟨binary_matches,(propositionFive marked binary_matches).2.2.mpr (by decide)⟩

end Chair.Spatial.RealSpace.Labels
