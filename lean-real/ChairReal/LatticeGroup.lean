import ChairReal.EuclideanSymmetry
import Chair.GroupCells

/-!
# The signed cubic lattice group of Corollary 1

The first coordinate of a group element acts on integral cube centers,
after translating every unit cube by the common vector (−1/2,−1/2,−1/2).
Conjugating back realizes this action faithfully on the original closed
polycubes with integral lower corners.
-/

noncomputable section
namespace Chair.Lattice
open Chair.Dissection Chair.Census Chair.Rotations Chair.Spatial Chair.Spatial.RealSpace Set

abbrev B := {r : Vec // r ∈ allFrames}
def Γ := Vec × B

instance : Finite B := (List.finite_toSet allFrames).to_subtype

theorem frame_count : Nat.card B = 48 := by
  let e : B ≃ ↥allFrames.toFinset :=
    Equiv.subtypeEquivRight fun _ => List.mem_toFinset.symm
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe,
    List.toFinset_card_of_nodup (by decide +kernel)]
  decide +kernel

def rotate (r s : B) : B := ⟨act r.val s.val,signed_product _ r.property _ s.property⟩
def point (g : Vec × B) (v : Vec) : Vec := add g.1 (act g.2.val v)

def pose (g : Γ) : Pose := ⟨g.2.val,g.1⟩

theorem pose_signed (g : Γ) : (pose g).h ∈ allFrames := g.2.property

theorem pose_injective : Function.Injective pose := by
  rintro ⟨x,r⟩ ⟨y,s⟩ h
  obtain ⟨f,d⟩ := (Pose.mk.injEq ..).mp h
  exact Prod.ext d (Subtype.ext f)

private theorem transpose_ok : ∀ r ∈ allFrames, transposeFrame r ∈ allFrames ∧
    act (transposeFrame r) r = identity ∧ act r (transposeFrame r) = identity ∧
    act r identity = r := by decide +kernel

private def unitB : B := ⟨identity, by decide +kernel⟩

private def inv (g : Γ) : Γ :=
  ((inversePose (pose g)).d, ⟨transposeFrame g.2.val,(transpose_ok _ g.2.property).1⟩)

instance : Group Γ where
  one := (zero, unitB)
  mul := Chair.GroupCells.mul point rotate
  inv := inv
  mul_assoc a b c := pose_injective (pose_assoc (pose a) (pose b) (pose c))
  one_mul g := by
    apply pose_injective
    change composePose Chair.Contacts.root (pose g) = pose g
    simp [composePose,Chair.Contacts.root,add,act,coord]
  mul_one g := by
    apply pose_injective
    change composePose (pose g) Chair.Contacts.root = pose g
    have h := (transpose_ok _ (pose_signed g)).2.2.2
    change Pose.mk (act (pose g).h identity) (add (pose g).d (act (pose g).h zero)) = pose g
    rw [h,act_zero]
    simp [zero,add]
  inv_mul_cancel g := by
    apply pose_injective
    change composePose (inversePose (pose g)) (pose g) = Chair.Contacts.root
    simp only [composePose,inversePose,(transpose_ok _ (pose_signed g)).2.1]
    simp [Chair.Contacts.root,identity,add,sub,zero]

theorem mul_eq (g t : Γ) :
    g * t = ((add g.1 (act g.2.val t.1), rotate g.2 t.2) : Γ) := rfl

theorem pose_mul (g t : Γ) : pose (g * t) = composePose (pose g) (pose t) := rfl

theorem point_mul (g t : Γ) (a : Vec) : point (g*t) a = point g (point t a) := by
  rw [mul_eq]
  simp only [point,rotate,act_add,act_compose]
  simp only [add,Int.add_assoc]

/-- The finite subset Λ × B when Λ is finite. -/
def tileSet (L : Set Vec) : Set Γ := {g | g.1 ∈ L}

theorem finite_tile {L : Set Vec} (h : L.Finite) : (tileSet L).Finite := by
  have eq : tileSet L = L ×ˢ (Set.univ : Set B) := by
    ext g
    exact ⟨fun m => ⟨m,trivial⟩,fun m => m.1⟩
  rw [eq]
  exact h.prod (Set.finite_univ)

def LeftTiles (F T : Set Γ) : Prop :=
  ∀ y : Γ, ∃! t, t ∈ T ∧ ∃ f ∈ F, t * f = y

def CellTiles (L : Set Vec) (T : Set Γ) : Prop :=
  ∀ x : Vec, ∃! t, t ∈ T ∧ ∃ v ∈ L, point t v = x

private theorem onto (r b : B) : ∃ c, rotate r c = b := by
  let g : Γ := (zero,r)
  let t : Γ := (zero,b)
  exact ⟨(g⁻¹*t).2,congrArg (fun a : Γ => a.2) (mul_inv_cancel_left g t)⟩

theorem partition_iff (L : Set Vec) (T : Set Γ) :
    LeftTiles (tileSet L) T ↔ CellTiles L T := by
  have h := Chair.GroupCells.partition_iff point rotate L T unitB onto
  simp only [Chair.GroupCells.UniqueOwner] at h
  unfold LeftTiles CellTiles
  simp only [ExistsUnique, and_imp, and_assoc]
  exact h

def rigid (g : Γ) : E3 ≃ᵢ E3 :=
  Classical.choose (exists_inCoords (gridMotion_isometry (pose_signed g)))

theorem rigid_coords (g : Γ) : inCoords (rigid g) = gridMotion (pose g) :=
  Classical.choose_spec (exists_inCoords (gridMotion_isometry (pose_signed g)))

def halfShift : E3 ≃ᵢ E3 := IsometryEquiv.addRight (euclid fun _ => 1/2)

def motion (g : Γ) := conjugate halfShift (rigid g)

theorem motion_injective : Function.Injective motion := by
  intro g t h
  have e : rigid g = rigid t := (conjugate halfShift).injective h
  apply pose_injective
  apply gridMotion_inj (R := ℝ) (pose_signed g) (pose_signed t)
  rw [← rigid_coords,← rigid_coords,e]

theorem motion_mul (g t : Γ) (x : E3) : motion (g*t) x = motion g (motion t x) := by
  obtain ⟨z,rfl⟩ := halfShift.surjective x
  simp only [motion,conjugate_apply]
  apply congrArg halfShift
  obtain ⟨y,rfl⟩ := euclid.surjective z
  apply euclid.symm.injective
  change inCoords (rigid (g*t)) y = inCoords (rigid g) (inCoords (rigid t) y)
  rw [rigid_coords,rigid_coords,rigid_coords,pose_mul,gridMotion_compose]

theorem motion_one (x : E3) : motion 1 x = x :=
  (motion 1).injective (by rw [← motion_mul,one_mul])

def center (v : Vec) : E3 := halfShift (euclid (gridPoint ℝ v))

theorem motion_center (g : Γ) (v : Vec) : motion g (center v) = center (point g v) := by
  rw [motion,center,conjugate_apply,center]
  apply congrArg halfShift
  apply euclid.symm.injective
  change inCoords (rigid g) (gridPoint ℝ v) = gridPoint ℝ (point g v)
  rw [rigid_coords,gridOnPoints]
  rfl

/-- The closed unit cube based at the given integral lower corner. -/
def voxel (v : Vec) : Set E3 :=
  {x | ∀ i, gridPoint ℝ v i ≤ x i ∧ x i ≤ gridPoint ℝ v i + 1}

def solid (L : Set Vec) : Set E3 := {x | ∃ v ∈ L, x ∈ voxel v}

theorem voxel_move (g : Γ) (v : Vec) (x : E3) :
    motion g x ∈ voxel (point g v) ↔ x ∈ voxel v := by
  obtain ⟨z,rfl⟩ := halfShift.surjective x
  obtain ⟨r,rfl⟩ := euclid.surjective z
  rw [motion,conjugate_apply]
  have eq (i : Fin 3) :
      let j := poseAxis (pose g).h i
      (gridPoint ℝ (point g v) j ≤ halfShift (rigid g (euclid r)) j ∧
        halfShift (rigid g (euclid r)) j ≤ gridPoint ℝ (point g v) j + 1) ↔
       (gridPoint ℝ v i ≤ halfShift (euclid r) i ∧ halfShift (euclid r) i ≤ gridPoint ℝ v i + 1) := by
    have c (j) : halfShift (rigid g (euclid r)) j = inCoords (rigid g) r j + 1/2 := rfl
    have u (j) : halfShift (euclid r) j = r j + 1/2 := rfl
    have m : gridPoint ℝ (point g v) = gridMotion (pose g) (gridPoint ℝ v) :=
      (gridOnPoints (pose g) v).symm
    dsimp only
    rw [c,u,m,rigid_coords,motionCoord (pose_signed g),motionCoord (pose_signed g)]
    split <;> constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith
  constructor
  · exact fun h i => (eq i).mp (h _)
  · intro h j
    obtain ⟨i,rfl⟩ := (signedRows _ (pose_signed g)).1 j
    exact (eq i).mpr (h i)

theorem solid_move (g : Γ) (L : Set Vec) :
    motion g '' solid L = solid (point g '' L) := by
  ext x
  constructor
  · rintro ⟨y,⟨v,hv,h⟩,rfl⟩
    exact ⟨_,⟨v,hv,rfl⟩,(voxel_move g v y).mpr h⟩
  · rintro ⟨_,⟨v,hv,rfl⟩,h⟩
    obtain ⟨y,rfl⟩ := (motion g).surjective x
    exact ⟨y,⟨v,hv,(voxel_move g v y).mp h⟩,rfl⟩

end Chair.Lattice
