import ChairReal.NetworkStabilizer
import ChairReal.NetworkRigid

/-!
# Unmarked asymmetry from the placement stabilizer

A symmetry permuting unmarked copies of an intrinsically rigid solid
permutes their placement maps as well. Two such maps determine the
symmetry, even when no frame has been specified for it.
-/

noncomputable section
namespace Chair.Lattice
open Chair.Spatial.RealSpace Set

private theorem unique_motion {Q : Set E3}
    (rig : ∀ e : E3 ≃ᵢ E3, e '' Q = Q → ∀ x, e x = x) :
    Function.Injective (fun f : E3 ≃ᵢ E3 => f '' Q) := by
  intro f g eq
  have h : (f.trans g.symm) '' Q = Q := by
    change (fun x => g.symm (f x)) '' Q = Q
    rw [← image_image,show f '' Q = g '' Q from eq,image_image]
    simp
  ext1 x
  exact g.symm.injective ((rig _ h x).trans (g.symm_apply_apply x).symm)

theorem asymmetric_of_stabilizer {Q : Set E3} {S : Set Γ}
    (rig : ∀ e : E3 ≃ᵢ E3, e '' Q = Q → ∀ x, e x = x)
    (ne : S.Nonempty) (free : ∀ g : Γ, (fun t => g*t) '' S = S → g = 1) :
    Asymmetric Q (motion '' S) := by
  intro e he x
  have perm : (fun f : E3 ≃ᵢ E3 => f.trans e) '' (motion '' S) = motion '' S := by
    apply (Set.image_injective.mpr (unique_motion rig))
    rw [image_image]
    unfold Pieces at he
    rw [image_image] at he
    simpa only [image_image,IsometryEquiv.trans_apply] using he
  obtain ⟨t,ht⟩ := ne
  obtain ⟨u,hu,h⟩ : (motion t).trans e ∈ motion '' S :=
    perm ▸ (show (motion t).trans e ∈ (fun f : E3 ≃ᵢ E3 => f.trans e) '' (motion '' S)
      from ⟨_,⟨_,ht,rfl⟩,rfl⟩)
  let g := u*t⁻¹
  have eq : motion g = e := by
    ext1 y
    obtain ⟨z,rfl⟩ := (motion t).surjective y
    rw [← motion_mul,show g*t = u by simp [g],h]
    rfl
  have k : g = 1 := by
    apply free
    apply Set.image_injective.mpr motion_injective
    rw [image_image]
    rw [image_image] at perm
    refine Eq.trans (image_congr ?_) perm
    intro s _
    ext1 y
    rw [motion_mul,eq]
    rfl
  rw [← eq,k,motion_one]

theorem asymmetric_from_chart {Q : Set E3} {F : Family} (c : E3 ≃ᵢ E3)
    (h : Asymmetric Q ((fun f : E3 ≃ᵢ E3 => f.trans c) '' F)) : Asymmetric Q F := by
  intro e he x
  have p : Pieces Q ((fun f : E3 ≃ᵢ E3 => f.trans c) '' F) = Set.image c '' Pieces Q F := by
    simp only [Pieces,image_image,IsometryEquiv.trans_apply]
  apply c.injective
  rw [← conjugate_apply]
  apply h
  rw [p,Set.image_image]
  have eq (A : Set E3) : conjugate c e '' (c '' A) = c '' (e '' A) := by
    simp only [image_image,conjugate_apply]
  simp only [eq]
  rw [← Set.image_image,he]

end Chair.Lattice

namespace Chair.Network
open Chair.Spatial.RealSpace Chair.Lattice Chair.Census Chair.Dissection Chair.Rotations Set

variable {q : ℕ} [NeZero q]

/-- Recognizing the placement family suffices. No invariance of the
nodes, network regions or chair centers needs to be assumed. -/
def NormalForm (q : ℕ) (F : Family) : Prop :=
  ∃ (c : E3 ≃ᵢ E3) (d : Fin q → Vec) (T : Fin q → Pose → Prop),
    (∃ i, d i = zero) ∧ Offsets.Projects d ∧
    (∀ i, GridTiling rotations binaryBetween (T i)) ∧
    (fun f : E3 ≃ᵢ E3 => f.trans c) '' F = motion '' placements d T

theorem asymmetric_of_normal_form (hq : 1 < q)
    (cop : q.Coprime 210)
    {F : Family} (h : NormalForm q F) :
    (∃ c : E3 ≃ᵢ E3, ∀ f ∈ F, Proper (f.trans c) ∧ ∃ g : Γ, motion g = f.trans c) ∧
      Asymmetric (solid ↑(chair q)) F := by
  obtain ⟨c,d,T,base,hd,t,image⟩ := h
  constructor
  · refine ⟨c,?_⟩
    intro f hf
    have m : f.trans c ∈ motion '' placements d T := by rw [← image]; exact ⟨_,hf,rfl⟩
    obtain ⟨g,hg,e⟩ := m
    exact ⟨e ▸ placements_proper hg,g,e⟩
  · apply asymmetric_from_chart c
    rw [image]
    obtain ⟨i,hi⟩ := base
    obtain ⟨p,hp,_⟩ := (t i).cover ones (by unfold Site; decide)
    apply asymmetric_of_stabilizer (chair_rigid hq cop)
    · exact ⟨_,i,p,hp,(t i).frame _ hp,rfl⟩
    · exact fun _ h => placements_stabilizer hq ⟨i,hi⟩ hd t h

/-- No assumptions on symmetries are needed. This applies to arbitrary
independent legal tilings of the networks in the construction. -/
theorem constructed_asymmetric (hq : 1 < q) (cop : q.Coprime 210)
    {d : Fin q → Vec} {T : Fin q → Pose → Prop} (base : ∃ i, d i = zero)
    (hd : Offsets.Projects d) (ht : ∀ i, GridTiling rotations binaryBetween (T i)) :
    Lattice.Tiles (solid ↑(chair q)) (motion '' placements d T) ∧
      Asymmetric (solid ↑(chair q)) (motion '' placements d T) := by
  have h : NormalForm q (motion '' placements d T) := by
    refine ⟨IsometryEquiv.refl E3,d,T,base,hd,ht,?_⟩
    exact Eq.trans (image_congr fun f _ => IsometryEquiv.ext (fun _ => rfl)) (Set.image_id _)
  exact ⟨(realize_networks hq cop hd ht).2.1,(asymmetric_of_normal_form hq cop h).2⟩

/-- An alternative deduction from Euclidean recognition. NetworkCorollary
also proves the group result directly on the lattice. -/
theorem group_of_normal_form (hq : 1 < q) (cop : q.Coprime 210)
    (recog : ∀ F, Lattice.Tiles (solid ↑(chair q)) F → NormalForm q F) :
    (tileSet ↑(chair q)).Finite ∧ (∃ S, LeftTiles (tileSet ↑(chair q)) S) ∧
    ∀ S, LeftTiles (tileSet ↑(chair q)) S → ∀ g : Γ, (fun t => g*t) '' S = S → g = 1 :=
  corollaryOne_of_asymmetry hq cop (fun _ t => (asymmetric_of_normal_form hq cop (recog _ t)).2)

end Chair.Network
