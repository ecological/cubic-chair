import ChairReal.NetworkAxis
import ChairReal.NetworkProjection

/-!
# Alignment of the axes of two network regions

If w has a nonzero component transverse to a coordinate direction, a
single scalar projection detects when two lines in these directions
meet. Surjectivity on the first region supplies such lines through
interior points. A frame containing both directions then forces them
to be perpendicular or parallel. The resulting signed coordinate
frame factors into a proper frame and an optional inversion.
-/

noncomputable section
namespace Chair.Network
open Chair.Dissection Chair.Rotations Chair.Census Chair.Panels
open Chair.Spatial Chair.Spatial.RealSpace Set

namespace AxisCross

private theorem axis_apply (i j : Fin 3) :
    axis i j = if j = i then 1 else 0 := rfl

private theorem first_axis (i : Fin 3) : HasAxis (IsometryEquiv.refl E3) (axis i) :=
  ⟨i,Or.inl fun _ _ => rfl⟩

private theorem column_step (s : Cube ℝ) (i : Fin 3) (x : E3) (t : ℝ) :
    placement s (x + t • axis i) = placement s x + t • euclid (s.A i) := by
  obtain ⟨u,rfl⟩ := euclid.surjective x
  apply PiLp.ext
  intro j
  change seedInv s (fun k => u k + t * (if k = i then 1 else 0)) j =
    seedInv s u j + t * s.A i j
  fin_cases i <;> simp [seedInv,Cube.expand] <;> ring

private theorem column_axis (s : Cube ℝ) (i : Fin 3) :
    HasAxis (placement s) (euclid (s.A i)) :=
  ⟨i,Or.inl (column_step s i)⟩

private theorem axis_column {s : Cube ℝ} {v : E3} (hv : HasAxis (placement s) v) :
    ∃ i, s.A i = euclid.symm v ∨ s.A i = -euclid.symm v := by
  obtain ⟨i,h|h⟩ := hv
  · have e := (column_step s i 0 1).symm.trans (h _ _)
    rw [one_smul,one_smul,add_right_inj] at e
    exact ⟨i,Or.inl (euclid.injective (e.trans (euclid.apply_symm_apply v).symm))⟩
  · have e := (column_step s i 0 1).symm.trans (h _ _)
    rw [one_smul,one_smul,sub_eq_add_neg,add_right_inj] at e
    exact ⟨i,Or.inr (euclid.injective (by rw [e,map_neg,euclid.apply_symm_apply]))⟩

private theorem common_frame {k : E3 ≃ᵢ E3} {i j : Fin 3} {w : E3}
    (h₁ : HasAxis k (axis i)) (h₂ : HasAxis k w)
    (ne : j ≠ i) (nw : w j ≠ 0) : w i = 0 := by
  obtain ⟨s,rfl⟩ := placement_bijective.2 k
  obtain ⟨a,ha⟩ := axis_column h₁
  obtain ⟨b,hb⟩ := axis_column h₂
  have diff : a ≠ b := by
    rintro rfl
    have z : euclid.symm (axis i) j = 0 := if_neg ne
    have n : euclid.symm w j ≠ 0 := nw
    rcases ha with ha | ha <;> rcases hb with hb | hb <;>
      have h := congrFun (ha.symm.trans hb) j <;>
      simp only [Pi.neg_apply,z] at h <;> exact n (by linarith)
  have e : Chair.Orthant.dot (s.A a) (s.A b) = 0 := (s.orth a b).trans (if_neg diff)
  have left (x y : Fin 3 → ℝ) :
      Chair.Orthant.dot (-x) y = -Chair.Orthant.dot x y := by
    simp [Chair.Orthant.dot]; ring
  have right (x y : Fin 3 → ℝ) :
      Chair.Orthant.dot x (-y) = -Chair.Orthant.dot x y := by
    simp [Chair.Orthant.dot]; ring
  have ax : euclid.symm (axis i) = Chair.Orthant.axis i := rfl
  change euclid.symm w i = 0
  rcases ha with ha | ha <;> rcases hb with hb | hb <;>
    simpa only [ha,hb,ax,left,right,dot_axis,neg_eq_zero] using e

def Projects (U : Set E3) : Prop :=
  ∀ f : E3 → ℝ, Continuous f → (∀ x y, f (x+y) = f x + f y - f 0) →
    (∃ x, f x ≠ f 0) → ∀ r : ℝ, ∃ x ∈ interior U, f x = r

/-- Use the two coordinates complementary to i. Their determinant with
the corresponding components of w vanishes precisely for a displacement
in the plane spanned by the two directions. -/
private theorem crossing {U : Set E3} (sur : Projects U) (e : E3 ≃ᵢ E3)
    {i j : Fin 3} (ne : j ≠ i) {w : E3} (nw : w j ≠ 0) :
    ∃ x ∈ interior U, ∃ y ∈ interior (e '' U), ∃ s t : ℝ, x + s • axis i = y + t • w := by
  obtain ⟨l,li,lj,all⟩ := (show ∀ i j : Fin 3, j ≠ i →
    ∃ l, l ≠ i ∧ l ≠ j ∧ ∀ k, k = i ∨ k = j ∨ k = l by decide) i j ne
  let f (x : E3) := x l * w j - x j * w l
  have co (k : Fin 3) : Continuous (fun x : E3 => x k) := PiLp.continuous_apply _ _ _
  have hc : Continuous f := ((co l).mul continuous_const).sub ((co j).mul continuous_const)
  have lin (x y : E3) : f (x+y) = f x + f y - f 0 := by
    simp [f]; ring
  have h : f (axis l) ≠ f 0 := by
    simpa [f,axis_apply,lj.symm] using nw
  have pick := sur f hc lin ⟨_,h⟩
  obtain ⟨u,hu,_⟩ := pick 0
  let y := e u
  have hy : y ∈ interior (e '' U) := by
    change y ∈ interior (e.toHomeomorph '' U)
    rw [← Homeomorph.image_interior]
    exact ⟨_,hu,rfl⟩
  obtain ⟨x,hx,eq⟩ := pick (f y)
  let t := (x j - y j) / w j
  have tj : t * w j = x j - y j := div_mul_cancel₀ _ nw
  have tl : x l = y l + t * w l := by
    apply mul_right_cancel₀ nw
    unfold f at eq
    linarith only [eq,congrArg (fun z => z * w l) tj]
  refine ⟨x,hx,y,hy,y i + t * w i - x i,t,?_⟩
  apply PiLp.ext
  intro k
  change x k + (y i + t * w i - x i) * axis i k = y k + t * w k
  rcases all k with rfl | rfl | rfl
  · rw [axis_apply,if_pos rfl]
    ring
  · rw [axis_apply,if_neg ne]
    linarith
  · rw [axis_apply,if_neg li,mul_zero,add_zero]
    exact tl

def Overlap (U : Set E3) (e : E3 ≃ᵢ E3) : Prop :=
  ∀ v w : E3, HasAxis (IsometryEquiv.refl E3) v → HasAxis e w →
    ∀ x ∈ interior U, ∀ y ∈ interior (e '' U), ∀ s t : ℝ,
      x + s • v = y + t • w → ∃ k : E3 ≃ᵢ E3, HasAxis k v ∧ HasAxis k w

private theorem one_column {U : Set E3} (sur : Projects U) {s : Cube ℝ}
    (overlap : Overlap U (placement s)) (j : Fin 3) :
    ∃ a ∈ normals, s.A j = gridPoint ℝ a := by
  have len : Chair.Orthant.dot (s.A j) (s.A j) = 1 := (s.orth j j).trans (if_pos rfl)
  have nz : ∃ i, s.A j i ≠ 0 := by
    by_contra! z
    simp [Chair.Orthant.dot,z] at len
  obtain ⟨i,hi⟩ := nz
  have single (k : Fin 3) (ne : k ≠ i) : s.A j k = 0 := by
    let w := euclid (s.A j)
    have hw : w i ≠ 0 := hi
    obtain ⟨x,hx,y,hy,r,t,e⟩ := crossing sur (placement s) ne.symm hw
    obtain ⟨d,hk,hd⟩ := overlap _ _ (first_axis k) (column_axis s j) _ hx _ hy r t e
    exact common_frame hk hd ne.symm hw
  have val (k : Fin 3) : s.A j k = if k = i then s.A j i else 0 := by
    split
    · congr
    · exact single _ (by assumption)
  have sq : s.A j i * s.A j i = 1 := by
    rw [Chair.Orthant.dot,val 0,val 1,val 2] at len
    fin_cases i <;> simpa using len
  have bit : s.A j i = 1 ∨ s.A j i = -1 := by
    have e : (s.A j i - 1) * (s.A j i - -1) = 0 := by linarith
    exact (mul_eq_zero.mp e).imp sub_eq_zero.mp sub_eq_zero.mp
  have ax (k : Fin 3) : component (axial i) k = if k = i then 1 else 0 := by
    fin_cases k <;> fin_cases i <;> rfl
  rcases bit with plus | minus
  · refine ⟨_,axial_normal i,?_⟩
    funext k
    rw [val,plus,gridPoint,ax]
    split <;> simp
  · have neg : ∀ i, sub zero (axial i) ∈ normals := by decide +kernel
    have h (k) : component (sub zero (axial i)) k = -component (axial i) k := by
      fin_cases k <;> simp [component,sub,zero]
    refine ⟨_,neg i,?_⟩
    funext k
    rw [val,minus,gridPoint,h,ax]
    split <;> simp

private def signed (b : Bool) (r v : Vec) : Vec :=
  if b then sub zero (act r v) else act r v

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem frame_table : ∀ u ∈ normals, ∀ v ∈ normals, ∀ w ∈ normals,
    dot u v = 0 → dot u w = 0 → dot v w = 0 → ∃ b : Bool, ∃ r ∈ rotations,
      signed b r (axial 0) = u ∧ signed b r (axial 1) = v ∧ signed b r (axial 2) = w := by
  decide +kernel

private theorem perpendicular {s : Cube ℝ} {i j : Fin 3} {u v : Vec}
    (hne : i ≠ j) (hu : s.A i = gridPoint ℝ u) (hv : s.A j = gridPoint ℝ v) :
    dot u v = 0 := by
  have h := s.orth i j
  rw [if_neg hne,hu,hv] at h
  apply Int.cast_injective (α := ℝ)
  simp only [dot,Int.cast_add,Int.cast_mul,Int.cast_zero]
  exact h

private theorem frame_action {s : Cube ℝ} {b : Bool} {r : Vec}
    (a : s.A 0 = gridPoint ℝ (signed b r (axial 0)))
    (c : s.A 1 = gridPoint ℝ (signed b r (axial 1)))
    (d : s.A 2 = gridPoint ℝ (signed b r (axial 2))) (x : E3) :
    placement s x = transform b (placement s 0)
      (euclid (gridMotion (⟨r,zero⟩ : Pose) (euclid.symm x))) := by
  obtain ⟨v,rfl⟩ := euclid.surjective x
  apply PiLp.ext
  intro i
  have z : gridPoint ℝ zero i = 0 := by simp [gridPoint,component,zero]
  have neg (u : Vec) : gridPoint ℝ (sub zero u) i = -gridPoint ℝ u i := by
    rw [show gridPoint ℝ (sub zero u) i = _ from congrFun (gridDiff (R := ℝ) zero u) i,z]
    ring
  cases b
  · change seedInv s v i = gridMotion (⟨r,zero⟩ : Pose) v i + seedInv s 0 i
    simp only [seedInv,Cube.expand,a,c,d,signed,Bool.false_eq_true,if_false,gridMotion,z,
      Pi.zero_apply]
    ring
  · change seedInv s v i = seedInv s 0 i - gridMotion (⟨r,zero⟩ : Pose) v i
    simp only [seedInv,Cube.expand,a,c,d,signed,if_true,gridMotion,z,neg,Pi.zero_apply]
    ring

theorem aligned {U : Set E3} (sur : Projects U) {e : E3 ≃ᵢ E3} (overlap : Overlap U e) :
    ∃ b : Bool, ∃ t : E3, ∃ r ∈ rotations, ∀ x, e x =
      transform b t (euclid (gridMotion (⟨r,zero⟩ : Pose) (euclid.symm x))) := by
  obtain ⟨s,rfl⟩ := placement_bijective.2 e
  obtain ⟨u,hu,a⟩ := one_column sur overlap 0
  obtain ⟨v,hv,c⟩ := one_column sur overlap 1
  obtain ⟨w,hw,d⟩ := one_column sur overlap 2
  obtain ⟨b,r,hr,eu,ev,ew⟩ := frame_table u hu v hv w hw
    (perpendicular (by decide) a c) (perpendicular (by decide) a d)
    (perpendicular (by decide) c d)
  rw [← eu] at a
  rw [← ev] at c
  rw [← ew] at d
  exact ⟨b,_,r,hr,frame_action a c d⟩

end AxisCross

/-- The line-overlap condition forces a common unsigned coordinate frame
with the given network. No restriction on the initial isometry is needed. -/
theorem cross_axes {q : ℕ} [NeZero q] (hq : 1 < q) (cop : q.Coprime 210)
    (e : E3 ≃ᵢ E3)
    (overlap : ∀ v w : E3, HasAxis (IsometryEquiv.refl E3) v → HasAxis e w →
      ∀ x ∈ interior (region q), ∀ y ∈ interior (e '' region q), ∀ s t : ℝ,
        x + s • v = y + t • w → ∃ k : E3 ≃ᵢ E3, HasAxis k v ∧ HasAxis k w) :
    ∃ b : Bool, ∃ t : E3, ∃ r ∈ rotations, ∀ x, e x =
      transform b t (euclid (gridMotion (⟨r,zero⟩ : Pose) (euclid.symm x))) :=
  AxisCross.aligned (U := region q) (projection_onto hq cop) overlap

end Chair.Network
