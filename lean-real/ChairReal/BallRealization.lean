import ChairReal.BallReduction
import ChairReal.EuclideanSymmetry

/-!
# Realizing a partition of lattice cells by closed Euclidean solids

A cell with integral lower corner a has doubled center 2a + 1. We first work
with an arbitrary list of cells. To realize the 56-cube solid, place its
bounding-box origin at (2,2,2) before applying the proper chair frame and
the doubled translation. The resulting relative cell coordinates are 2a - 3.
-/

noncomputable section
namespace Chair.BallTopology
open Chair.BallSteps Chair.Spatial.RealSpace Chair.Spatial Chair.Census
open Chair.Dissection Chair.Rotations Set

def index (a : Cell) : Vec := ⟨2*a.x+1, 2*a.y+1, 2*a.z+1⟩

theorem index_site (a : Cell) : Site (index a) := by
  simp only [Site, index]
  omega

theorem cube_site (a : Cell) (x : E3) :
    x ∈ cube a ↔ inCell (index a) (euclid.symm x) := by
  have eq (i : Fin 3) : component (index a) i / 2 = Chair.BallTopology.coord a i := by
    rcases (show ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 by decide) i with rfl | rfl | rfl <;>
      simp [component, index, Chair.BallTopology.coord] <;> omega
  unfold inCell
  simp only [lower, eq]
  rfl

private theorem mapped_site {g : Pose} (hg : g.h ∈ allFrames)
    {z : Vec} (hz : Site z) : Site (cell g z) := by
  have odd (i : Fin 3) : component z i % 2 = 1 := by
    unfold Site at hz
    unfold component
    split <;> omega
  have eq (j : Fin 3) : component (cell g z) j =
      2 * component g.d j + component (act g.h z) j := by
    simp only [component, cell, twice, add]
    split <;> omega
  have hh (j : Fin 3) : component (cell g z) j % 2 = 1 := by
    obtain ⟨i,rfl⟩ := (signedRows _ hg).1 j
    rw [eq, signedCoord hg z i]
    have := odd i
    split <;> omega
  exact ⟨hh 0, hh 1, hh 2⟩

theorem placed_mem (L : List Cell) {g : Pose} (hg : g.h ∈ allFrames)
    {f : E3 ≃ᵢ E3} (hf : inCoords f = gridMotion g) (x : E3) :
    x ∈ f '' solid L ↔ ∃ a ∈ L, inCell (cell g (index a)) (euclid.symm x) := by
  obtain ⟨y, rfl⟩ := f.surjective x
  obtain ⟨z, rfl⟩ := euclid.surjective y
  have mem : f (euclid z) ∈ f '' solid L ↔ euclid z ∈ solid L := by
    constructor
    · rintro ⟨y,hy,e⟩
      exact (f.injective e) ▸ hy
    · exact fun h => ⟨_,h,rfl⟩
  rw [mem]
  refine exists_congr fun a => and_congr_right fun _ => ?_
  have e : euclid.symm (f (euclid z)) = gridMotion g z := congrFun hf z
  rw [cube_site, e, euclid.symm_apply_apply, cellMotion hg (index_site a)]

private def ownerSite (x : E3) : Vec :=
  index ⟨⌊x 0⌋,⌊x 1⌋,⌊x 2⌋⟩

private theorem owner_lower (x : E3) (i : Fin 3) :
    lower ℝ (ownerSite x) i = (⌊x i⌋ : ℝ) := by
  have eq : component (ownerSite x) i / 2 = ⌊x i⌋ := by
    rcases (show ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 by decide) i with rfl | rfl | rfl <;>
      simp [ownerSite, index, component] <;> omega
  rw [lower, eq]

private theorem owner_cell (x : E3) : inCell (ownerSite x) (euclid.symm x) := by
  intro i
  rw [owner_lower]
  exact ⟨Int.floor_le _, (Int.lt_floor_add_one _).le⟩

/-- Move in the positive octant by less than the distance to every next
integer plane. A closed unit cell containing the new point must coincide
with the half-open cell assigned to the original point. -/
private theorem interior_cell (L : List Cell) {g : Pose} (hg : g.h ∈ allFrames)
    {f : E3 ≃ᵢ E3} (hf : inCoords f = gridMotion g)
    {x : E3} (hx : x ∈ interior (f '' solid L)) :
    ∃ a ∈ L, cell g (index a) = ownerSite x := by
  let u (r : ℝ) := x + euclid (fun _ => r)
  have hc : Continuous u :=
    continuous_const.add (euclid.continuous.comp (continuous_pi fun _ => continuous_id))
  have mem : (0 : ℝ) ∈ u ⁻¹' interior (f '' solid L) := by
    change x + euclid 0 ∈ interior (f '' solid L)
    simpa only [map_zero, add_zero] using hx
  obtain ⟨ε,he,hb⟩ := Metric.isOpen_iff.mp (isOpen_interior.preimage hc) 0 mem
  let gap (i : Fin 3) := (⌊x i⌋ : ℝ) + 1 - x i
  have hg' (i) : 0 < gap i := sub_pos.mpr (Int.lt_floor_add_one _)
  let δ := min ε (min (gap 0) (min (gap 1) (gap 2)))
  have pos : 0 < δ := lt_min he (lt_min (hg' 0) (lt_min (hg' 1) (hg' 2)))
  have sm : δ/2 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos pos)]
    exact (half_lt_self pos).trans_le (min_le_left _ _)
  obtain ⟨a,ha,hit⟩ := (placed_mem L hg hf _).mp (interior_subset (hb sm))
  refine ⟨a,ha,lower_injective (R := ℝ) (mapped_site hg (index_site a))
    (index_site _) ?_⟩
  funext i
  have small : δ ≤ gap i := by
    refine le_trans (min_le_right _ _) ?_
    rcases (show ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 by decide) i with rfl | rfl | rfl
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  unfold gap at small
  let n := component (cell g (index a)) i / 2
  have h : (n : ℝ) ≤ x i + δ / 2 ∧ x i + δ / 2 ≤ (n : ℝ) + 1 := hit i
  have lo : ⌊x i⌋ < n+1 := by
    apply Int.floor_lt.mpr
    push_cast
    linarith
  have hi : n < ⌊x i⌋ + 1 := by
    apply (Int.cast_lt (R := ℝ)).mp
    push_cast
    linarith
  rw [owner_lower]
  exact congrArg (fun k : ℤ => (k : ℝ)) (show n = ⌊x i⌋ by omega)

def families (T : Pose → Prop) : Set (E3 ≃ᵢ E3) :=
  {f | ∃ g, T g ∧ inCoords f = gridMotion g}

def tiles (L : List Cell) (F : Set (E3 ≃ᵢ E3)) : Prop :=
  (∀ x, ∃ f ∈ F, x ∈ f '' solid L) ∧ ∀ f ∈ F, ∀ g ∈ F, f ≠ g →
    Disjoint (interior (f '' solid L)) (interior (g '' solid L))

/-- Supports arbitrary signed frames, including reflections. -/
theorem realize_cells (L : List Cell) (T : Pose → Prop)
    (fr : ∀ g, T g → g.h ∈ allFrames)
    (own : ∀ x, Site x → ∃ p, T p ∧ (∃ a ∈ L, cell p (index a) = x) ∧
      ∀ q, T q → (∃ a ∈ L, cell q (index a) = x) → q = p) :
    tiles L (families T) := by
  constructor
  · intro x
    obtain ⟨p,tp,⟨a,ha,e⟩,_⟩ := own (ownerSite x) (index_site _)
    obtain ⟨f,hf⟩ := exists_inCoords (gridMotion_isometry (fr p tp))
    refine ⟨f,⟨p,tp,hf⟩,(placed_mem L (fr p tp) hf x).mpr ⟨a,ha,?_⟩⟩
    rw [e]
    exact owner_cell _
  · rintro f ⟨p,tp,hp⟩ g ⟨q,tq,hq⟩ ne
    apply Set.disjoint_left.mpr
    intro x hx hy
    obtain ⟨r,_,_,uniq⟩ := own (ownerSite x) (index_site _)
    have a := uniq p tp (interior_cell L (fr p tp) hp hx)
    have b := uniq q tq (interior_cell L (fr q tq) hq hy)
    exact ne (inCoords_injective (by rw [hp,hq,a,b]))

/-- Adjust the model's origin and restore the physical length scale. -/
def editPose (p : Pose) : Pose :=
  composePose ⟨p.h,twice p.d⟩ ⟨identity,⟨-2,-2,-2⟩⟩

theorem edit_frame {p : Pose} (hp : p.h ∈ rotations) : (editPose p).h ∈ rotations :=
  rotation_product _ hp identity (by decide +kernel)

theorem edit_cell (p : Pose) (a : Cell) :
    cell (editPose p) (index a) = add (twice (twice p.d))
      (act p.h ⟨2*a.x-3,2*a.y-3,2*a.z-3⟩) := by
  rw [editPose, compose_cell]
  have e : cell ⟨identity,⟨-2,-2,-2⟩⟩ (index a) =
      ⟨2*a.x-3,2*a.y-3,2*a.z-3⟩ := by
    change add (twice ⟨-2,-2,-2⟩) (index a) = _
    simp only [add,twice,index,Vec.mk.injEq]
    omega
  rw [e]
  rfl

def edited (T : Pose → Prop) : Set (E3 ≃ᵢ E3) :=
  families (fun g => ∃ p, T p ∧ editPose p = g)

theorem edited_proper (T : Pose → Prop) (fr : ∀ p, T p → p.h ∈ rotations) :
    ∀ f ∈ edited T, Proper f := by
  rintro f ⟨_,⟨p,tp,rfl⟩,eq⟩
  exact (proper_grid eq).mpr ((mem_rotations_iff _).mp (edit_frame (fr p tp)))

theorem edited_tiling (small : Cell → Vec)
    (hs : ∀ a, small a = ⟨2*a.x-3,2*a.y-3,2*a.z-3⟩)
    (T : Pose → Prop) (fr : ∀ p, T p → p.h ∈ rotations)
    (own : ∀ x, Site x → ∃ p, T p ∧
      (∃ a ∈ paper, add (twice (twice p.d)) (act p.h (small a)) = x) ∧
      ∀ q, T q → (∃ a ∈ paper, add (twice (twice q.d)) (act q.h (small a)) = x) →
        q = p) :
    tiles paper (edited T) := by
  apply realize_cells
  · rintro _ ⟨p,tp,rfl⟩
    exact (mem_allFrames_iff _).mpr (.inl ((mem_rotations_iff _).mp (edit_frame (fr p tp))))
  · intro x hx
    obtain ⟨p,tp,⟨a,ha,e⟩,uniq⟩ := own x hx
    refine ⟨editPose p,⟨p,tp,rfl⟩,⟨a,ha,?_⟩,?_⟩
    · rw [edit_cell, ← hs, e]
    · rintro _ ⟨q,tq,rfl⟩ ⟨b,hb,eq⟩
      exact congrArg editPose (uniq q tq ⟨b,hb,by rw [hs, ← edit_cell, eq]⟩)

theorem realization (small : Cell → Vec)
    (hs : ∀ a, small a = ⟨2*a.x-3,2*a.y-3,2*a.z-3⟩)
    (T : Pose → Prop) (fr : ∀ p, T p → p.h ∈ rotations)
    (own : ∀ x, Site x → ∃ p, T p ∧
      (∃ a ∈ paper, add (twice (twice p.d)) (act p.h (small a)) = x) ∧
      ∀ q, T q → (∃ a ∈ paper, add (twice (twice q.d)) (act q.h (small a)) = x) →
        q = p) :
    ∃ F : Set (E3 ≃ᵢ E3), (∀ x, ∃ f ∈ F, x ∈ f '' solid paper) ∧
      ∀ f ∈ F, ∀ g ∈ F, f ≠ g →
        Disjoint (interior (f '' solid paper)) (interior (g '' solid paper)) :=
  ⟨edited T, edited_tiling small hs T fr own⟩

end Chair.BallTopology
