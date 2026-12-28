import ChairReal.GroupBridge

/-!
# Recognizing the lattice group using only cube centers

One pair of face neighbors in each of the three directions suffices.
Their images under a registered isometry give three integral, mutually
orthogonal unit vectors. A single cube center then fixes the translation.
-/

noncomputable section
namespace Chair.Lattice
open Chair.Dissection Chair.Census Chair.Spatial Chair.Spatial.RealSpace
open Chair.Panels Chair.Orthant Set

def Spans (L : Set Vec) : Prop :=
  ∀ i : Fin 3, ∃ a ∈ L, ∃ b ∈ L, sub b a = axial i

def RegisteredCenters (L : Set Vec) (e : E3 ≃ᵢ E3) : Prop :=
  ∀ v ∈ L, ∃ w, e (center v) = center w

private theorem int_dot (u v : Vec) :
    dot (gridPoint ℝ u) (gridPoint ℝ v) = (Chair.Rotations.dot u v : ℝ) := by
  simp only [dot,Chair.Rotations.dot,Int.cast_add,Int.cast_mul]
  rfl

private theorem normal (v : Vec) (h : Chair.Rotations.dot v v = 1) : v ∈ normals := by
  have small (x : ℤ) (hx : x*x ≤ 1) : x ∈ ([-1,0,1] : List ℤ) := by
    have a : x ≤ 1 := by nlinarith
    have b : -1 ≤ x := by nlinarith
    simp
    omega
  have table : ∀ x ∈ ([-1,0,1] : List ℤ), ∀ y ∈ ([-1,0,1] : List ℤ),
      ∀ z ∈ ([-1,0,1] : List ℤ), x*x+y*y+z*z=1 →
        (⟨x,y,z⟩ : Vec) ∈ normals := by decide +kernel
  unfold Chair.Rotations.dot at h
  have a := mul_self_nonneg v.x
  have b := mul_self_nonneg v.y
  have c := mul_self_nonneg v.z
  exact table v.x (small _ (by omega)) v.y (small _ (by omega))
    v.z (small _ (by omega)) h

private theorem column (s : Cube ℝ) {i : Fin 3} {a b u v : Vec} (h : sub b a = axial i)
    (ha : inCoords (placement s) (gridPoint ℝ a) = gridPoint ℝ u)
    (hb : inCoords (placement s) (gridPoint ℝ b) = gridPoint ℝ v) :
    s.A i = gridPoint ℝ (sub v u) := by
  have step (j) : gridPoint ℝ b j - gridPoint ℝ a j = if i = j then 1 else 0 := by
    have d := congrFun (gridDiff (R := ℝ) b a) j
    rw [h] at d
    rw [← d,gridPoint]
    rw [(show ∀ k l : Fin 3, component (axial k) l = if k = l then 1 else 0
      by decide +kernel) i j]
    split <;> simp
  rw [gridDiff,← ha,← hb]
  funext j
  simp [linearMatrix_sub,step,mul_ite,linearMatrix_placement]

set_option maxHeartbeats 3000000 in
private theorem decode : ∀ a ∈ normals, ∀ b ∈ normals, ∀ c ∈ normals,
    Chair.Rotations.dot a b = 0 → Chair.Rotations.dot b c = 0 →
    Chair.Rotations.dot c a = 0 → ∃ r ∈ allFrames,
      act r (axial 0) = a ∧ act r (axial 1) = b ∧ act r (axial 2) = c := by
  decide +kernel

private theorem recover (s : Cube ℝ) (axisImages : ∀ i, ∃ w, s.A i = gridPoint ℝ w)
    {u v : Vec} (anchor : inCoords (placement s) (gridPoint ℝ u) = gridPoint ℝ v) :
    placement s ∈ range rigid := by
  choose w hw using axisImages
  have orth (i j) : Chair.Rotations.dot (w i) (w j) = if i = j then 1 else 0 := by
    apply Int.cast_inj (α := ℝ) |>.mp
    rw [← int_dot,← hw,← hw,s.orth]
    split <;> simp
  have norm (i) := normal (w i) (by simp [orth])
  obtain ⟨r,hr,ha,hb,hc⟩ := decode _ (norm 0) _ (norm 1) _ (norm 2)
    (by simp [orth]) (by simp [orth]) (by simp [orth])
  let g : Γ := (sub v (act r u),⟨r,hr⟩)
  have matchA (i : Fin 3) : act (pose g).h (axial i) = w i := by
    fin_cases i
    · exact ha
    · exact hb
    · exact hc
  have linear : linearMatrix (rigid g) = linearMatrix (placement s) := by
    ext i j
    rw [linearMatrix_grid (rigid_coords g),linearMatrix_placement,matchA,hw]
    rfl
  have hit : inCoords (rigid g) (gridPoint ℝ u) = gridPoint ℝ v := by
    rw [rigid_coords,gridOnPoints]
    simp [pose,g,add,sub]
  refine ⟨g,inCoords_injective ?_⟩
  funext x i
  have eq := linearMatrix_sub (rigid g) x (gridPoint ℝ u) i
  rw [linear,← linearMatrix_sub,hit,anchor] at eq
  exact sub_left_inj.mp eq

theorem registered_iff {L : Set Vec} (spans : Spans L) (e : E3 ≃ᵢ E3) :
    RegisteredCenters L e ↔ e ∈ range motion := by
  constructor
  · obtain ⟨f,rfl⟩ := (conjugate halfShift).surjective e
    obtain ⟨s,rfl⟩ := placement_bijective.2 f
    intro reg
    have map (a) (ha : a ∈ L) : ∃ u, inCoords (placement s) (gridPoint ℝ a) = gridPoint ℝ u := by
      obtain ⟨u,h⟩ := reg a ha
      rw [center,conjugate_apply,center] at h
      exact ⟨u,euclid.symm_apply_eq.mpr (halfShift.injective h)⟩
    obtain ⟨p,hp,_⟩ := spans 0
    obtain ⟨q,hq⟩ := map p hp
    have axes (i) : ∃ w, s.A i = gridPoint ℝ w := by
      obtain ⟨a,ha,b,hb,h⟩ := spans i
      obtain ⟨u,hu⟩ := map a ha
      obtain ⟨v,hv⟩ := map b hb
      exact ⟨_,column s h hu hv⟩
    obtain ⟨g,hg⟩ := recover s axes hq
    exact ⟨g,congrArg (conjugate halfShift) hg⟩
  · rintro ⟨g,rfl⟩ v _
    exact ⟨point g v,motion_center g v⟩

/-- The group conclusion requires only a tiling with registered centers
and the geometric absence of symmetries, given a finite spanning polycube. -/
theorem corollaryOne {L : Set Vec} (finite : L.Finite) (spans : Spans L)
    (existence : ∃ F, Tiles (solid L) F ∧ ∀ e ∈ F, RegisteredCenters L e)
    (asym : ∀ F, Tiles (solid L) F → Asymmetric (solid L) F) :
    (tileSet L).Finite ∧ (∃ T, LeftTiles (tileSet L) T) ∧
    ∀ T, LeftTiles (tileSet L) T → ∀ g : Γ, (fun t => g*t) '' T = T → g = 1 := by
  obtain ⟨F,hF,reg⟩ := existence
  exact group_corollary finite ⟨F,hF,fun e he => (registered_iff spans e).mp (reg e he)⟩ asym

end Chair.Lattice
