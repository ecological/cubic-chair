import ChairReal.Registration
import ChairReal.Symmetry

/-!
# Recognizing the actual ink on a closed chair

The marked set is the union of the eight prescribed closed squares. On
signed frames two sample points already force the frame to be the identity
or the exchange of axes 0 and 1. Conversely the exchange preserves the
entire set, including the edges. No individual face numbers are retained.
-/

noncomputable section
namespace Chair.Spatial.RealSpace
open Chair.Orthant Chair.Dissection Chair.Panels Chair.Census Chair.Contacts Set
open Chair.Rotations (rotations identity zero)

/-- The union of the eight marked squares, using the same numbering as SharedArea. -/
def ink : Set E3 := {x | ∃ v k b i, ((v, down k b), i) ∈ panels.zipIdx 1 ∧
    marked i = true ∧ x ∈ square v k b}

private abbrev PatchId := Vec × Fin 3 × Bool

private def patches : List PatchId := [
  (⟨-1,-1,-1⟩, 2, false), (⟨-1,-1, 1⟩, 2, true),
  (⟨-1, 1,-1⟩, 1, true),  (⟨-1, 1, 1⟩, 0, false),
  (⟨ 1,-1,-1⟩, 0, true),  (⟨ 1,-1, 1⟩, 1, false),
  (⟨ 1, 1,-1⟩, 2, false), (⟨ 1, 1,-1⟩, 2, true)]

private theorem ink_iff (x : E3) : x ∈ ink ↔
    ∃ t ∈ patches, x ∈ square t.1 t.2.1 t.2.2 := by
  have fwd : ∀ e ∈ panels.zipIdx 1, ∀ k b,
      e.1.2 = down k b → marked e.2 = true → (e.1.1, k, b) ∈ patches := by decide +kernel
  have rev : ∀ t ∈ patches, ∃ e ∈ panels.zipIdx 1,
      e.1 = (t.1, down t.2.1 t.2.2) ∧ marked e.2 = true := by decide +kernel
  constructor
  · rintro ⟨v,k,b,i,h,m,hx⟩
    exact ⟨(v,k,b),fwd _ h k b rfl m,hx⟩
  · rintro ⟨t,h,hx⟩
    obtain ⟨⟨u,i⟩,hu,rfl',m⟩ := rev _ h
    change u = _ at rfl'
    subst u
    exact ⟨_,_,_,i,hu,m,hx⟩

def halfPoint (v : Vec) : E3 := euclid (fun i => gridPoint ℝ v i / 2)

private def doubled (v z : Vec) (i : Fin 3) : ℤ :=
  component z i + (if component v i = -1 then 2 else 0)

private def inkTest (z : Vec) : Bool :=
  patches.any fun t => decide (doubled t.1 z t.2.1 = (if t.2.2 then 2 else 0) ∧
    ∀ i, i ≠ t.2.1 → 0 ≤ doubled t.1 z i ∧ doubled t.1 z i ≤ 2)

private theorem sampled (z : Vec) : halfPoint z ∈ ink ↔ inkTest z = true := by
  have eq (v : Vec) (i : Fin 3) :
      cellCoord v (halfPoint z) i = (doubled v z i : ℝ) / 2 := by
    change (component z i : ℝ) / 2 + _ = _
    unfold doubled
    split <;> push_cast <;> ring
  rw [ink_iff, inkTest, List.any_eq_true]
  refine exists_congr fun t => and_congr_right fun _ => ?_
  simp only [decide_eq_true_eq, square, mem_setOf_eq, eq, Set.mem_Icc]
  have inter (n : ℤ) : (0 ≤ (n : ℝ) / 2 ∧ (n : ℝ) / 2 ≤ 1) ↔ 0 ≤ n ∧ n ≤ 2 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2), div_le_iff₀ (by norm_num : (0:ℝ) < 2),
      zero_mul, one_mul]
    exact_mod_cast Iff.rfl
  simp_rw [inter]
  apply and_congr_left'
  cases t.2.2 <;> norm_num [div_eq_iff]
  exact_mod_cast Iff.rfl

private theorem detect : ∀ r ∈ allFrames,
    inkTest (act r ⟨1,1,0⟩) = true → inkTest (act r ⟨2,-1,-1⟩) = true →
      r = identity ∨ r = J := by decide +kernel

private def flipAxis (i : Fin 3) : Fin 3 := if i = 0 then 1 else if i = 1 then 0 else 2

private def flipXY (x : E3) : E3 := euclid (fun i => x (flipAxis i))

private theorem flip_invol : Function.Involutive flipXY := by
  intro x
  ext i
  change x (flipAxis (flipAxis i)) = x i
  rw [(show ∀ j, flipAxis (flipAxis j) = j by decide) i]

private theorem flip_shape (x : E3) (h : x ∈ shape) : flipXY x ∈ shape := by
  obtain ⟨a,i,hi⟩ := h
  refine ⟨fun j => a (flipAxis j), flipAxis i, ?_⟩
  change x (flipAxis (flipAxis i)) ≤ 0
  rwa [(show ∀ j, flipAxis (flipAxis j) = j by decide) i]

private theorem flip_ink (x : E3) (h : x ∈ ink) : flipXY x ∈ ink := by
  have tab : ∀ t ∈ patches, (act J t.1,flipAxis t.2.1,t.2.2) ∈ patches ∧
      ∀ i, component (act J t.1) i = component t.1 (flipAxis i) := by decide +kernel
  have inv : ∀ j, flipAxis (flipAxis j) = j := by decide
  obtain ⟨t,ht,hx⟩ := (ink_iff _).mp h
  have eq (i) : cellCoord (act J t.1) (flipXY x) i = cellCoord t.1 x (flipAxis i) := by
    rw [cellCoord, cellCoord, (tab t ht).2 i]
    rfl
  apply (ink_iff _).mpr
  refine ⟨_, (tab t ht).1, ?_, ?_⟩
  · rw [eq, inv]
    exact hx.1
  · intro i hi
    rw [eq]
    exact hx.2 _ fun e => hi ((inv i).symm.trans (congrArg flipAxis e))


abbrev Picture := Set E3 × Set E3

def world (p : Pose) (x : E3) : E3 := euclid (gridMotion p (euclid.symm x))

def picture (p : Pose) : Picture := (world p '' shape, world p '' ink)

theorem world_eq {a : Cube ℝ} {p : Pose} (h : RepresentsPose a p) :
    world p = placement a := by
  funext x
  obtain ⟨y,rfl⟩ := euclid.surjective x
  rw [world, placement_apply, h.seedInv_eq, euclid.symm_apply_apply]

private theorem world_flip (p : Pose) :
    world ⟨act p.h J,p.d⟩ = world p ∘ flipXY := by
  funext x
  ext i
  change gridMotion ⟨act p.h J,p.d⟩ (euclid.symm x) i =
    gridMotion p (euclid.symm (flipXY x)) i
  simp only [gridMotion, act_compose]
  have a : act J (axial 0) = axial 1 := rfl
  have b : act J (axial 1) = axial 0 := rfl
  have d : act J (axial 2) = axial 2 := rfl
  rw [a,b,d]
  rw [add_comm (gridPoint ℝ (act p.h (axial 1)) i * _)
    (gridPoint ℝ (act p.h (axial 0)) i * _)]
  rfl

private theorem image_flip (S : Set E3) (h : ∀ x ∈ S, flipXY x ∈ S) :
    flipXY '' S = S := by
  ext x
  exact ⟨fun ⟨y,hy,e⟩ => e ▸ h _ hy, fun hx => ⟨_,h x hx, flip_invol x⟩⟩

theorem picture_proper (p : Pose) : picture (properPose p) = picture p := by
  unfold properPose
  split
  · rfl
  · rw [picture,world_flip, Set.image_comp,Set.image_comp,
      image_flip shape flip_shape,image_flip ink flip_ink]
    rfl

private theorem world_half (p : Pose) (v : Vec) (i : Fin 3) :
    world p (halfPoint v) i =
      (gridPoint ℝ p.d i + gridPoint ℝ (add p.d (act p.h v)) i) / 2 := by
  rw [← gridOnPoints]
  change gridMotion p (fun j => gridPoint ℝ v j / 2) i = _
  simp only [gridMotion]
  ring

private theorem common_center {p q : Pose} (hp : p.h ∈ rotations) (hq : q.h ∈ rotations)
    (same : picture p = picture q) : p.d = q.d := by
  obtain ⟨a,ha⟩ := pose_exists ℝ hp
  obtain ⟨b,hb⟩ := pose_exists ℝ hq
  have eq := congrArg Prod.fst same
  change world p '' shape = world q '' shape at eq
  rw [world_eq ha, world_eq hb] at eq
  have eq' (x) : Solid a x ↔ Solid b x := by
    rw [← mem_tile, ← mem_tile, tile, tile, eq]
  have center := coord_seedInv a origin
  have h : b.coord (seedInv a origin) = origin := by
    rw [solid_center]
    exact fun x hx => (solid_center a _).mp center x ((eq' x).mpr hx)
  exact pointInj ((ha.center center).symm.trans (hb.center h))

/-- Equality tests the pair of physical sets. A relative signed frame preserving
the two probes must be trivial because both representatives are proper. -/
theorem picture_inj {p q : Pose} (hp : p.h ∈ rotations) (hq : q.h ∈ rotations)
    (same : picture p = picture q) : p = q := by
  have hd := common_center hp hq same
  have eq := congrArg Prod.snd same
  change world p '' ink = world q '' ink at eq
  let r := act (transposeFrame q.h) p.h
  have hr : r ∈ rotations := rotation_product _ (transpose_spec _ hq).1 _ hp
  have left : act q.h r = p.h := by
    unfold r
    rw [← act_compose, (transpose_spec _ hq).2.2.1]
    rfl
  have he (z) : world p (halfPoint z) = world q (halfPoint (act r z)) := by
    ext i
    rw [world_half, world_half, ← act_compose, left, hd]
  obtain ⟨a,ha⟩ := pose_exists ℝ hq
  have image (z) (hz : inkTest z = true) : inkTest (act r z) = true := by
    have hm : world p (halfPoint z) ∈ world p '' ink :=
      ⟨_,(sampled _).mpr hz,rfl⟩
    rw [he,eq,world_eq ha,(placement a).injective.mem_set_image] at hm
    exact (sampled _).mp hm
  have hr' := (mem_allFrames_iff _).mpr (Or.inl ((mem_rotations_iff _).mp hr))
  rcases detect _ hr' (image _ (by decide +kernel)) (image _ (by decide +kernel)) with h | h
  · rw [h, (show ∀ v ∈ rotations, act v identity = v by decide +kernel) q.h hq] at left
    exact (Pose.mk.injEq ..).mpr ⟨left.symm,hd⟩
  · exact (show J ∉ rotations by decide +kernel) (h ▸ hr) |>.elim

end Chair.Spatial.RealSpace
