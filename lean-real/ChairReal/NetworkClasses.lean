import ChairReal.NetworkPorts
import ChairReal.NetworkAlignment

/-! # Positions modulo the network pitch

Write a grid placement as a translation or inverted translation of a
proper logical pose. The translation is reduced modulo the physical
pitch in each axis. No matching assumption is needed for uniqueness.
-/
noncomputable section
namespace Chair.Network
open Chair.Lattice Chair.Dissection Chair.Rotations Chair.Census Chair.Spatial
open Chair.Spatial.RealSpace Chair.Panels Set

def polarity (b : Bool) (x : Vec) : Vec := if b then sub zero x else x

def shiftBy (b : Bool) (v : Vec) : Γ :=
  ((if b then sub v ones else v),⟨polarity b identity, by cases b <;> decide +kernel⟩)

def vecPoint (v : Vec) := euclid (gridPoint ℝ v)

theorem shift_motion (b : Bool) (v : Vec) :
    ⇑(motion (shiftBy b v)) = transform b (vecPoint v) := by
  funext x
  obtain ⟨y,rfl⟩ := halfShift.surjective x
  obtain ⟨r,rfl⟩ := euclid.surjective y
  rw [motion,conjugate_apply]
  apply euclid.symm.injective
  funext i
  have k : halfShift (rigid (shiftBy b v) (euclid r)) i =
      inCoords (rigid (shiftBy b v)) r i + 1/2 := rfl
  change halfShift (rigid (shiftBy b v) (euclid r)) i = transform b (vecPoint v) (halfShift (euclid r)) i
  rw [k,rigid_coords]
  cases b <;> fin_cases i <;>
    simp [gridMotion,pose,shiftBy,polarity,gridPoint,component,vecPoint,
      transform,sub,ones,zero,identity,axial,act,Dissection.coord,halfShift] <;> ring

def anchor (q : ℕ) := scale (halfPitch q) ones

theorem at_placement {q : ℕ} {S : Set Γ} (p : Pose) (hp : p.h ∈ rotations) :
    AtGrid q S (anchor q) p ↔ latticePose q zero p hp ∈ S := by
  let t := latticePose q zero p hp
  have k : sub (dbl t.1) (act t.2.val ones) =
      add (twice (anchor q)) (scale (4*halfPitch q) p.d) := by
    have e := physical_eq q zero p hp zero
    rw [point,act_zero,show ∀ v, add v zero = v by intros; simp [add,zero]] at e
    change _ = dbl t.1 at e
    rw [← e,physical,show dbl zero = ones by decide]
    change sub _ (act p.h ones) = _
    simp only [nodeCenter,scale,anchor,halfPitch,add,twice,sub,zero,ones,Vec.mk.injEq]
    constructor
    · ring
    constructor <;> ring
  constructor
  · rintro ⟨g,hg,ef,h⟩
    change g.2.val = t.2.val at ef
    rw [ef,← k] at h
    have : g = t := by
      apply pose_injective
      simp only [pose,Pose.mk.injEq,ef,true_and]
      apply dbl_inj
      exact (show ∀ a b c : Vec, sub a c = sub b c → a = b by
        rintro ⟨_,_,_⟩ ⟨_,_,_⟩ _; simp [sub]) _ _ _ h
    rwa [this] at hg
  · exact fun h => ⟨t,h,rfl,k⟩

def residueBox (q : ℕ) (v : Vec) :=
  (0 ≤ v.x ∧ v.x < 2*halfPitch q) ∧ (0 ≤ v.y ∧ v.y < 2*halfPitch q) ∧
  (0 ≤ v.z ∧ v.z < 2*halfPitch q)

def Represents (q : ℕ) (g : Γ) (b : Bool) (v : Vec) : Prop :=
  ∃ p : Pose, ∃ hp : p.h ∈ rotations, g = shiftBy b v * latticePose q zero p hp

private theorem shift_mul (b : Bool) (v : Vec) (t : Γ) :
    (shiftBy b v * t).1 = add v
      (if b then sub (sub zero t.1) ones else t.1) ∧
    (shiftBy b v * t).2.val = polarity b t.2.val := by
  rw [mul_eq]
  cases b <;> simp [shiftBy,rotate,polarity,identity,act,Dissection.coord,
    sub,zero,add,ones]
  omega

private theorem spin (r : Vec) (hr : r ∈ allFrames) :
    ∃ b : Bool, ∃ s ∈ rotations, r = polarity b s := by
  have e : ∀ t ∈ allFrames, ∃ b : Bool, ∃ u ∈ rotations, t = polarity b u := by
    decide +kernel
  exact e r hr

private theorem orient_unique (b c : Bool) (r s : Vec) (hr : r ∈ rotations)
    (hs : s ∈ rotations) (e : polarity b r = polarity c s) : b = c ∧ r = s := by
  have k : ∀ i j : Bool, ∀ x ∈ rotations, ∀ y ∈ rotations,
      polarity i x = polarity j y → i = j ∧ x = y := by decide +kernel
  exact k _ _ _ hr _ hs e


private def originOf (q : ℕ) (b : Bool) (s : Vec) (hs : s ∈ rotations) :=
  (shiftBy b zero * latticePose q zero ⟨s,zero⟩ hs).1

private theorem position (q : ℕ) (b : Bool) (v s : Vec) (hs : s ∈ rotations) (x : Vec) :
    (shiftBy b v * latticePose q zero ⟨s,x⟩ hs).1 =
      add (originOf q b s hs) (add v (scale (2*halfPitch q) (polarity b x))) := by
  rw [originOf,(shift_mul ..).1,(shift_mul ..).1]
  cases b <;> simp [latticePose,polarity,scale,halfPitch,zero,sub,add,Vec.mk.injEq] <;>
    constructor <;> first | ring1 | constructor <;> ring

private theorem unique_digit {k a b x y : ℤ} (ha : 0 ≤ a ∧ a < k)
    (hb : 0 ≤ b ∧ b < k) (e : a + k*x = b + k*y) : a = b := by
  have h : a % k = b % k := by simpa using congrArg (· % k) e
  rwa [Int.emod_eq_of_lt ha.1 ha.2,Int.emod_eq_of_lt hb.1 hb.2] at h

theorem represents_unique {q : ℕ} {b c : Bool} {v w : Vec} {g : Γ}
    (hv : residueBox q v) (hw : residueBox q w) (a : Represents q g b v)
    (d : Represents q g c w) : b = c ∧ v = w := by
  obtain ⟨⟨r,x⟩,hr,hg⟩ := a
  obtain ⟨⟨s,y⟩,hs,eh⟩ := d
  have e := hg.symm.trans eh
  have u := congrArg (fun t : Γ => t.2.val) e
  rw [(shift_mul ..).2,(shift_mul ..).2] at u
  obtain ⟨rfl,rfl⟩ := orient_unique b c r s hr hs u
  have h := congrArg (fun t : Γ => t.1) e
  rw [position,position] at h
  simp only [add,scale,Vec.mk.injEq,add_right_inj] at h
  exact ⟨rfl,(Vec.mk.injEq ..).mpr ⟨unique_digit hv.1 hw.1 h.1,
    unique_digit hv.2.1 hw.2.1 h.2.1,unique_digit hv.2.2 hw.2.2 h.2.2⟩⟩

theorem represents_exists {q : ℕ} (hq : 1 < q) (g : Γ) :
    ∃ b v, residueBox q v ∧ Represents q g b v := by
  obtain ⟨b,s,hs,e⟩ := spin _ g.2.property
  let z := sub g.1 (originOf q b s hs)
  let k := 2*halfPitch q
  have pos : 0 < k := by unfold k halfPitch; positivity
  let v : Vec := ⟨z.x % k,z.y % k,z.z % k⟩
  let y : Vec := ⟨z.x / k,z.y / k,z.z / k⟩
  have bound (x : ℤ) : 0 ≤ x % k ∧ x % k < k :=
    ⟨Int.emod_nonneg _ pos.ne',Int.emod_lt_of_pos _ pos⟩
  refine ⟨b,v,⟨bound _,bound _,bound _⟩,⟨s,polarity b y⟩,hs,?_⟩
  apply pose_injective
  simp only [pose,Pose.mk.injEq,(shift_mul ..).2,position]
  refine ⟨e,?_⟩
  have pol : polarity b (polarity b y) = y := by cases b <;> simp [polarity,zero,sub]
  rw [pol]
  have div : add v (scale k y) = z := (Vec.mk.injEq ..).mpr
    ⟨Int.emod_add_mul_ediv z.x k,Int.emod_add_mul_ediv z.y k,Int.emod_add_mul_ediv z.z k⟩
  rw [div]
  simp [z,add,sub]

end Chair.Network
