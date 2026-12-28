import ChairReal.NetworkSlices
import ChairReal.NetworkAsymmetry

/-! # Corollary 1 without a Euclidean recognition hypothesis

Every left tiling determines a partition by parallel networks in a
single hand. Their displacement vectors are multiples of D.
-/
noncomputable section
namespace Chair.Network
open Chair.Lattice Chair.Dissection Chair.Rotations Chair.Census Chair.Spatial
open Chair.Spatial.RealSpace Chair.Panels Chair.Contacts Set

variable {q : ℕ} [NeZero q] {S : Set Γ}

omit [NeZero q] in
theorem offset_placement {v d : Vec} (h : vecPoint v = offset q d)
    {p : Pose} (hp : p.h ∈ rotations) :
    shiftBy false v * latticePose q zero p hp = latticePose q d p hp := by
  have u := congrArg euclid.symm h
  have e (a b : ℤ) (k : (a : ℝ) = 6 * q * b) : a = 6 * (q : ℤ) * b := by
    exact_mod_cast k
  have eq : v = scale (6*q) d := (Vec.mk.injEq ..).mpr
    ⟨e _ _ (congrFun u 0),e _ _ (congrFun u 1),e _ _ (congrFun u 2)⟩
  subst v
  apply pose_injective
  simp [pose,mul_eq,rotate,shiftBy,polarity,latticePose,identity,act,Dissection.coord,
    zero,scale,add,mul_add,add_assoc]

def standardCopy (q : ℕ) : Γ := latticePose q zero root (by decide +kernel)

theorem registered_classes (hq : 1 < q) (cop : q.Coprime 210)
    (cell : CellTiles ↑(chair q) S) (ref : standardCopy q ∈ S) :
    ∃ (d : Fin q → Vec) (T : Fin q → Pose → Prop), (∃ i, d i = zero) ∧
      Offsets.Projects d ∧ (∀ i, GridTiling rotations binaryBetween (T i)) ∧
      S = placements d T := by
  have pos : 0 < 2*halfPitch q := by unfold halfPitch; positivity
  have box : residueBox q zero := by simp [zero,residueBox,pos]
  let i₀ : Classes q S := ⟨(false,zero),box,_,ref,root,by decide +kernel,
    by rw [show shiftBy false zero = 1 by rfl,one_mul]; rfl⟩
  have nz : vecPoint i₀.val.2 = 0 := by
    apply euclid.symm.injective
    funext j
    change gridPoint ℝ zero j = 0
    simp [gridPoint,component,zero]
  have odd := Offsets.admissible_odd (q := q) (by simpa using cop)
  obtain ⟨e,d,base,hd,h⟩ := (normalized_iff (NeZero.pos q) odd
    (fun i : Classes q S => i.val.1) (fun i => vecPoint i.val.2) i₀ rfl nz).mp
      (Classes.partition hq cop cell)
  refine ⟨d,fun j => (e.symm j).logicalSet,⟨_,base⟩,hd,
    fun j => Classes.logical_tiling hq cop cell _,?_⟩
  have shift (i : Classes q S) (p : Pose) (r : p.h ∈ rotations) :
      i.suit * latticePose q zero p r = latticePose q (d (e i)) p r := by
    rw [Classes.suit,(h i).1]
    exact offset_placement (h i).2 r
  ext g
  rw [Classes.cover hq g]
  constructor
  · rintro ⟨i,m⟩
    rw [Classes.part_eq] at m
    obtain ⟨_,⟨p,hp,r,rfl⟩,rfl⟩ := m
    exact ⟨e i,p,by simpa only [e.symm_apply_apply] using hp,r,shift i p r⟩
  · rintro ⟨j,p,hp,r,rfl⟩
    refine ⟨e.symm j,?_⟩
    rw [Classes.part_eq]
    exact ⟨_,⟨p,hp,r,rfl⟩,by simpa only [e.apply_symm_apply] using shift (e.symm j) p r⟩

theorem group_registration (hq : 1 < q) (cop : q.Coprime 210)
    (cell : CellTiles ↑(chair q) S) : NormalForm q (motion '' S) := by
  obtain ⟨t,⟨ht,_⟩,_⟩ := cell zero
  let a := t * (standardCopy q)⁻¹
  have ref : standardCopy q ∈ viewFrom a S := by
    change t * (standardCopy q)⁻¹ * standardCopy q ∈ S
    rwa [inv_mul_cancel_right]
  obtain ⟨d,T,base,hd,h,e⟩ := registered_classes hq cop (view_tiles cell a) ref
  refine ⟨motion a⁻¹,d,T,base,hd,h,?_⟩
  rw [← e,image_image]
  have conv : viewFrom a S = (fun t => a⁻¹*t) '' S := by
    ext g
    constructor
    · exact fun hg => ⟨a*g,hg,inv_mul_cancel_left _ _⟩
    · rintro ⟨s,hs,rfl⟩
      change a*(a⁻¹*s) ∈ S
      rwa [mul_inv_cancel_left]
  rw [conv,image_image]
  exact image_congr fun s _ => IsometryEquiv.ext (fun x => (motion_mul _ _ x).symm)

/-- All cotilers have trivial left stabilizer. -/
theorem corollaryOne (hq : 1 < q) (cop : q.Coprime 210) :
    (tileSet ↑(chair q)).Finite ∧ (∃ S, LeftTiles (tileSet ↑(chair q)) S) ∧
    ∀ S, LeftTiles (tileSet ↑(chair q)) S → ∀ g : Γ, (fun t => g*t) '' S = S → g = 1 := by
  obtain ⟨_,f,W,t,_⟩ := theoremA_construction hq cop
  refine ⟨f,⟨W,t⟩,?_⟩
  intro T tiles g preserves
  have asym := (asymmetric_of_normal_form hq cop
    (group_registration hq cop ((partition_iff _ _).mp tiles))).2
  have maps : Set.image (motion g) '' Pieces (solid ↑(chair q)) (motion '' T) =
      Pieces (solid ↑(chair q)) (motion '' T) := by
    have fact (t : Γ) : motion g '' (motion t '' solid ↑(chair q)) = motion (g*t) '' solid ↑(chair q) := by
      rw [image_image]
      exact image_congr fun x _ => (motion_mul g t x).symm
    have h := congrArg (fun S : Set Γ => Pieces (solid ↑(chair q)) (motion '' S)) preserves
    simp only [Pieces,image_image] at h
    simpa only [Pieces,image_image,fact] using h
  have eq := asym (motion g) maps
  exact motion_injective (IsometryEquiv.ext fun x => (eq x).trans (motion_one x).symm)

end Chair.Network
