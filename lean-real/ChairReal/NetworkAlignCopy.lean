import ChairReal.NetworkPatch

/-! # Moving between two physical reference copies -/
noncomputable section
namespace Chair.Network
open Chair.Lattice Chair.Dissection Chair.Census Chair.Spatial.RealSpace
open Chair.Rotations Chair.Panels Chair.Contacts Set
open Chair.Spatial hiding chart

def AlignedFrame (e : E3 ≃ᵢ E3) : Prop :=
  ∃ b : Bool, ∃ t : E3, ∃ r ∈ rotations, ∀ x, e x =
    transform b t (euclid (gridMotion (⟨r,zero⟩ : Pose) (euclid.symm x)))

private theorem shifted_pose (g : Γ) {r : Vec} (hr : r ∈ rotations) (h : g.2.val = r)
    (q : ℕ) : ∃ v : Vec, g = shiftBy false v * latticePose q zero ⟨r,zero⟩ hr := by
  let u := latticePose q zero ⟨r,zero⟩ hr
  refine ⟨sub g.1 u.1,?_⟩
  change g = shiftBy false (sub g.1 u.1) * u
  apply pose_injective
  simp only [pose,mul_eq,rotate,shiftBy,polarity,if_false,Bool.false_eq_true,Pose.mk.injEq]
  constructor
  · change g.2.val = r
    exact h
  · change g.1 = add (sub g.1 u.1) u.1
    simp [add,sub]

theorem reanchor (q : ℕ) {f e : E3 ≃ᵢ E3}
    (orig : (motion (standardCopy q)).trans e = f) (h : AlignedFrame e) :
    ∃ b t r, ∃ hr : r ∈ rotations, ∃ d : E3 ≃ᵢ E3,
      (motion (latticePose q zero ⟨r,zero⟩ hr)).trans d = f ∧ ⇑d = transform b t := by
  obtain ⟨b,t,r,hr,action⟩ := h
  have all : r ∈ allFrames := (mem_allFrames_iff _).mpr (.inl ((mem_rotations_iff _).mp hr))
  obtain ⟨a,ha⟩ := Cavity.direct_onto (p := ⟨r,zero⟩) all
  have k (x : E3) : e x = transform b t (motion a x) := by
    have eq : motion a x = euclid (gridMotion (⟨r,zero⟩ : Pose) (euclid.symm x)) := by
      rw [← ha,← Cavity.direct_coords,inCoords,euclid.apply_symm_apply,euclid.apply_symm_apply]
    rw [eq,action]
  have fr : (a * standardCopy q).2.val = r := by
    have right : ∀ s ∈ allFrames, act s identity = s := by decide +kernel
    change act a.2.val identity = r
    rw [right _ a.2.property]
    exact congrArg Pose.h ha
  obtain ⟨v,move⟩ := shifted_pose _ hr fr q
  let m := motion (latticePose q zero ⟨r,zero⟩ hr)
  let t' := if b then t - vecPoint v else t + vecPoint v
  refine ⟨b,t',r,hr,m.symm.trans f,?_,?_⟩
  · ext1 x
    exact congrArg f (m.symm_apply_apply x)
  · funext x
    obtain ⟨y,rfl⟩ := m.surjective x
    change f (m.symm (m y)) = _
    rw [m.symm_apply_apply,← orig,IsometryEquiv.trans_apply,k,← motion_mul,move,motion_mul,shift_motion]
    change transform b t (transform false (vecPoint v) (m y)) = _
    cases b <;> simp [transform,t',sub_eq_add_neg,add_comm,add_assoc]

theorem translate_registered {d : E3 ≃ᵢ E3} {q : ℕ} {k : Vec}
    (h : ⇑d = transform false (offset q k)) : ∃ g, motion g = d := by
  have e : vecPoint (scale (6*q) k) = offset q k := by
    apply congrArg euclid
    funext j
    fin_cases j <;> simp [gridPoint,component,scale]
  refine ⟨shiftBy false (scale (6*q) k),?_⟩
  apply DFunLike.coe_injective
  rw [shift_motion,h,e]

end Chair.Network
