import ChairReal.NetworkCavity
import ChairReal.NetworkAxis
import ChairReal.NetworkCorollary

/-! # Constituent cubes of the physical tiling -/
noncomputable section
namespace Chair.Network
open Chair.Lattice Chair.Dissection Chair.Census Chair.Spatial Chair.Spatial.RealSpace
open Chair.Rotations Chair.Panels Set
open Chair.Spatial hiding chart

def unitMap (f : E3 ≃ᵢ E3) (v : Vec) :=
  (IsometryEquiv.addRight (vecPoint v)).trans f

def units (L : Set Vec) (F : Family) : Family :=
  {g | ∃ f ∈ F, ∃ v ∈ L, g = unitMap f v}

theorem unit_image (f : E3 ≃ᵢ E3) (v : Vec) :
    unitMap f v '' Lattice.voxel zero = f '' Lattice.voxel v := by
  change (fun x => f (x + vecPoint v)) '' _ = _
  rw [← image_image]
  apply congrArg (Set.image f)
  ext x
  have k (i : Fin 3) : gridPoint ℝ zero i = 0 := by simp [gridPoint,zero,component]
  constructor
  · rintro ⟨y,hy,rfl⟩ i
    have h := hy i
    rw [k] at h
    change gridPoint ℝ v i ≤ y i + gridPoint ℝ v i ∧
      y i + gridPoint ℝ v i ≤ gridPoint ℝ v i + 1
    constructor <;> linarith
  · intro hx
    refine ⟨x - vecPoint v,?_,sub_add_cancel ..⟩
    intro i
    rw [k]
    have h := hx i
    change 0 ≤ x i - gridPoint ℝ v i ∧ x i - gridPoint ℝ v i ≤ 0 + 1
    constructor <;> linarith

theorem unit_tiling {L : Set Vec} {F : Family} (h : Lattice.Tiles (solid L) F) :
    Lattice.Tiles (Lattice.voxel zero) (units L F) := by
  have subpiece (f : E3 ≃ᵢ E3) {v : Vec} (hv : v ∈ L) :
      f '' Lattice.voxel v ⊆ f '' solid L :=
    image_mono fun _ hx => ⟨_,hv,hx⟩
  constructor
  · intro x
    obtain ⟨f,hf,y,⟨v,hv,hy⟩,rfl⟩ := h.1 x
    exact ⟨_,⟨_,hf,_,hv,rfl⟩,by rw [unit_image]; exact ⟨_,hy,rfl⟩⟩
  · rintro _ ⟨f,hf,v,hv,rfl⟩ _ ⟨g,hg,w,hw,rfl⟩ ne
    rw [unit_image,unit_image]
    by_cases eq : f = g
    · subst g
      have sep := disjoint_solids (A := {v}) (B := {w}) (by
        rintro _ rfl rfl
        exact ne rfl)
      have single (a : Vec) : solid {a} = Lattice.voxel a := by
        ext y
        simp [solid]
      rw [single,single] at sep
      have move (A : Set E3) : interior (f '' A) = f '' interior A :=
        (f.toHomeomorph.image_interior A).symm
      rw [move,move]
      exact Set.disjoint_image_of_injective f.injective sep
    · exact Disjoint.mono (interior_mono (subpiece f hv)) (interior_mono (subpiece g hw))
        (h.2 _ hf _ hg eq)

private theorem axis_motion (g : Γ) (j : Fin 3) :
    ∃ i : Fin 3, ∀ x : E3, ∀ t : ℝ, motion g (x + t • axis i) =
      motion g x + (if poseFlip g.2.val i then -t else t) • axis j := by
  have hr := g.2.property
  obtain ⟨i,rfl⟩ := (signedRows _ hr).1 j
  have inj : Function.Injective (poseAxis g.2.val) :=
    Finite.injective_iff_surjective.mpr (signedRows _ hr).1
  refine ⟨i,?_⟩
  intro x t
  apply euclid.symm.injective
  funext k
  obtain ⟨l,rfl⟩ := (signedRows _ hr).1 k
  have eq (x : E3) : euclid.symm (motion g x) =
      gridMotion (Cavity.direct g) (euclid.symm x) := by
    rw [← Cavity.direct_coords,inCoords,euclid.apply_symm_apply]
  rw [eq,map_add _ (motion g x),eq,Pi.add_apply]
  erw [motionCoord (g := Cavity.direct g) hr,motionCoord (g := Cavity.direct g) hr]
  simp only [axis,map_add,map_smul,euclid.symm_apply_apply,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul,Cavity.direct,inj.eq_iff]
  by_cases u : l = i
  · subst l
    by_cases flip : poseFlip g.2.val i = true <;> simp [flip] <;> ring
  · simp [u]

theorem unit_axis (e : E3 ≃ᵢ E3) (g : Γ) (a : Vec) {v : E3} (h : HasAxis e v) :
    HasAxis (unitMap ((motion g).trans e) a) v := by
  obtain ⟨j,hj⟩ := h
  obtain ⟨i,h⟩ := axis_motion g j
  refine ⟨i,?_⟩
  have m (x : E3) (t : ℝ) :
      unitMap ((motion g).trans e) a (x + t • axis i) =
      e (motion g (x + vecPoint a) + (if poseFlip g.2.val i then -t else t) • axis j) := by
    change e (motion g (x + t • axis i + vecPoint a)) = _
    rw [add_right_comm,h]
  cases flip : poseFlip g.2.val i <;> rcases hj with hj|hj
  · exact Or.inl (fun x t => by rw [m,flip]; exact hj _ t)
  · exact Or.inr (fun x t => by rw [m,flip]; exact hj _ t)
  · right
    intro x t
    rw [m,flip,if_pos rfl,hj,neg_smul,← sub_eq_add_neg]
    rfl
  · left
    intro x t
    rw [m,flip,if_pos rfl,hj,neg_smul,sub_neg_eq_add]
    rfl

end Chair.Network
