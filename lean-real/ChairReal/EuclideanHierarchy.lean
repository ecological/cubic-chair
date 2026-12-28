import ChairReal.Registration
import ChairReal.Hierarchy

/-!
# The geometric hierarchy in Euclidean three-space

The membership test for a proposed group asks only whether one similarity
carries the eight prescribed child solids into the current family of sets.
It makes no reference to the registered chart or the color of any panel.
-/

noncomputable section
namespace Chair.Spatial.RealSpace
open Chair.Orthant Chair.Dissection Chair.Census Set

namespace Supertiles

/-- Arbitrary similarities, including orientation-reversing ones. -/
def Scale (n : ℕ) (f : E3 → E3) : Prop :=
  Function.Bijective f ∧ ∀ x y, dist (f x) (f y) = 2 ^ n * dist x y

def view (S : Ray ℝ → Prop) : Set E3 := euclid '' {x | S x}

/-- The eight closed sets of the prescribed substitution in the placement f. -/
def members (f : E3 → E3) : List (Set E3) :=
  K.map (fun k => f '' view (gridSolid k))

def Group (n : ℕ) (U : Set (Set E3)) (f : E3 → E3) : Prop :=
  Scale n f ∧ ∀ S ∈ members f, S ∈ U

def unionOf (L : List (Set E3)) : Set E3 := {x | ∃ S ∈ L, x ∈ S}

def Step (n : ℕ) (U W : Set (Set E3)) : Prop :=
  (∀ S ∈ U, ∃ f, Group n U f ∧ S ∈ members f ∧ (members f).Nodup ∧
    (members f).length = 8 ∧
      ∀ g, Group n U g → S ∈ members g → (members f).Perm (members g)) ∧
  (∀ B, B ∈ W ↔ ∃ f, Group n U f ∧ unionOf (members f) = B)

private theorem view_bij : Function.Bijective view :=
  ⟨euclid.injective.image_injective,euclid.surjective.image_surjective⟩

private def liftMap (f : Ray ℝ → Ray ℝ) : E3 → E3 := fun x => euclid (f (euclid.symm x))

private theorem lift_sur : Function.Surjective liftMap := by
  intro g
  refine ⟨fun x => euclid.symm (g (euclid x)),?_⟩
  funext x
  simp only [liftMap,euclid.apply_symm_apply]

private theorem lift_apply (f : Ray ℝ → Ray ℝ) (x : Ray ℝ) :
    liftMap f (euclid x) = euclid (f x) := rfl

private theorem scale_iff (n : ℕ) (f : Ray ℝ → Ray ℝ) :
    Scale n (liftMap f) ↔ Recognition.Similarity n f := by
  have d (x y : Ray ℝ) : dist (liftMap f (euclid x)) (liftMap f (euclid y)) =
      2 ^ n * dist (euclid x) (euclid y) ↔
      distanceSq (f x) (f y) = 4 ^ n * distanceSq x y := by
    rw [lift_apply,lift_apply,← sq_eq_sq₀ dist_nonneg
      (mul_nonneg (pow_nonneg (by norm_num) _) dist_nonneg),mul_pow,dist_sq,dist_sq,
      pow_right_comm (2:ℝ) n 2,show (2:ℝ)^2 = 4 by norm_num]
  constructor
  · rintro ⟨h,e⟩
    refine ⟨?_,?_,fun x y => (d x y).mp (e _ _)⟩
    · intro x y eq
      exact euclid.injective (h.1 (show liftMap f (euclid x) = liftMap f (euclid y)
        by rw [lift_apply,lift_apply,eq]))
    · intro x
      obtain ⟨y,hy⟩ := h.2 (euclid x)
      exact ⟨euclid.symm y,euclid.injective hy⟩
  · intro h
    refine ⟨euclid.bijective.comp ((show Function.Bijective f from ⟨h.inj,h.sur⟩).comp
      euclid.symm.bijective),?_⟩
    rw [euclid.surjective.forall]
    exact fun x => euclid.surjective.forall.mpr fun y => (d x y).mpr (h.dist _ _)

private theorem view_image (f : Ray ℝ → Ray ℝ) (S : Ray ℝ → Prop) :
    liftMap f '' view S = view (Recognition.Image f S) := by
  change liftMap f '' (euclid '' {x | S x}) = euclid '' (f '' {x | S x})
  rw [Set.image_image,Set.image_image]
  rfl

private theorem members_lift (f : Ray ℝ → Ray ℝ) :
    members (liftMap f) = (Recognition.cluster f).map view := by
  simp only [members,Recognition.cluster,List.map_map,Function.comp_def,view_image]

private def showFamily (U : (Ray ℝ → Prop) → Prop) : Set (Set E3) := view '' {S | U S}

private theorem mem_view (U : (Ray ℝ → Prop) → Prop) (S : Ray ℝ → Prop) :
    view S ∈ showFamily U ↔ U S := view_bij.1.mem_set_image

private theorem group_iff (n : ℕ) (U : (Ray ℝ → Prop) → Prop) (f : Ray ℝ → Ray ℝ) :
    Group n (showFamily U) (liftMap f) ↔ Recognition.Copy n U f := by
  rw [Group,scale_iff,Recognition.Copy]
  apply and_congr_right
  intro _
  simp only [members,List.mem_map,forall_exists_index,and_imp,forall_apply_eq_imp_iff₂,
    view_image,mem_view]

private theorem union_view (L : List (Ray ℝ → Prop)) :
    unionOf (L.map view) = view (Recognition.merge L) := by
  ext x
  obtain ⟨y,rfl⟩ := euclid.surjective x
  simp only [unionOf,Set.mem_setOf_eq,List.mem_map,exists_exists_and_eq_and,view,
    euclid.injective.mem_set_image,Recognition.merge]

private theorem step_view (n : ℕ) {U W : (Ray ℝ → Prop) → Prop}
    (h : Recognition.Step n U W) : Step n (showFamily U) (showFamily W) := by
  constructor
  · rintro _ ⟨S,hS,rfl⟩
    obtain ⟨f,copy,mem,nd,len,uniq⟩ := h.1 S hS
    refine ⟨liftMap f,(group_iff n U f).mpr copy,?_,?_,?_,?_⟩
    · rw [members_lift]
      exact List.mem_map.mpr ⟨S,mem,rfl⟩
    · rw [members_lift]
      exact List.pairwise_map.mpr (nd.imp fun ne e => ne (view_bij.1 e))
    · rw [members_lift,List.length_map,len]
    · intro g hg sg
      obtain ⟨k,rfl⟩ := lift_sur g
      rw [members_lift] at sg
      obtain ⟨B,hB,e⟩ := List.mem_map.mp sg
      rw [members_lift,members_lift]
      exact (uniq k ((group_iff n U k).mp hg) (view_bij.1 e ▸ hB)).map view
  · intro B
    obtain ⟨S,rfl⟩ := view_bij.2 B
    rw [mem_view,h.2,lift_sur.exists]
    simp only [group_iff,members_lift,union_view,view_bij.1.eq_iff]

/-- The coverage and interior conditions on individual sets at a given scale. -/
def Tiling (U : Set (Set E3)) : Prop :=
  (∀ x, ∃ S ∈ U, x ∈ S) ∧
  (∀ S ∈ U, ∀ B ∈ U, S ≠ B → Disjoint (interior S) (interior B))

/-- Families of closed Euclidean chairs of side scale 2^n. -/
def Hierarchy (U : Nat → Set (Set E3)) : Prop :=
  ∀ n, Tiling (U n) ∧ (∀ S ∈ U n, ∃ f, Scale n f ∧ f '' shape = S) ∧ Step n (U n) (U (n+1))

theorem unique {U W : Nat → Set (Set E3)} (u : Hierarchy U) (w : Hierarchy W)
    (base : U 0 = W 0) : U = W := by
  funext n
  induction n with
  | zero => exact base
  | succ n ih =>
    ext S
    rw [(u n).2.2.2,(w n).2.2.2,ih]

private theorem view_solid (b : Cube ℝ) : view (Solid b) = tile b := by
  ext y
  obtain ⟨x,rfl⟩ := euclid.surjective y
  rw [mem_tile,view,euclid.injective.mem_set_image]
  rfl

theorem view_level (s : Cube ℝ) (a : Nat → Vec) (n : Nat) {p : Pose}
    (hp : p.h ∈ Chair.Rotations.rotations) :
    ∃ f, Scale n f ∧ f '' shape = view (levelSolid s a n p) := by
  obtain ⟨b,hb⟩ := pose_exists ℝ hp
  have sc := (scale_iff n _).mpr (Recognition.level_similarity s a n)
  refine ⟨liftMap (levelMap s a n) ∘ placement b,
    ⟨sc.1.comp (placement b).bijective,fun x y => ?_⟩,?_⟩
  · rw [Function.comp_apply,Function.comp_apply,sc.2,(placement b).dist_eq]
  · rw [Set.image_comp]
    change liftMap (levelMap s a n) '' tile b = _
    rw [← view_solid,← hb.gridSolid_eq,view_image]
    rfl

private theorem level_tiling (s : Cube ℝ) (a : Nat → Vec) (n : Nat) {T : Pose → Prop}
    (t : GridTiling Chair.Rotations.rotations binaryBetween T) :
    Tiling (showFamily (Recognition.Family s a n T)) := by
  let f := liftMap (levelMap s a n)
  have sc : Scale n f := (scale_iff n _).mpr (Recognition.level_similarity s a n)
  have cont : Continuous f := by
    apply Metric.continuous_iff.mpr
    intro x ε he
    have pos : 0 < (2 : ℝ)^n := by positivity
    refine ⟨ε / 2^n,div_pos he pos,fun y h => ?_⟩
    rw [sc.2]
    exact (lt_div_iff₀' pos).mp h
  have pull (b : Cube ℝ) : f ⁻¹' interior (f '' tile b) ⊆ interior (tile b) := by
    have k := preimage_interior_subset_interior_preimage (t := f '' tile b) cont
    rwa [Set.preimage_image_eq _ sc.1.1] at k
  have mem (S : Set E3) : S ∈ showFamily (Recognition.Family s a n T) ↔
      ∃ b, Realized ℝ T b ∧ f '' tile b = S := by
    have eq (b : Cube ℝ) (p : Pose) (hb : RepresentsPose b p) :
        f '' tile b = view (levelSolid s a n p) := by
      unfold f
      rw [← view_solid,← hb.gridSolid_eq,view_image]
      rfl
    constructor
    · rintro ⟨_,⟨p,hp,rfl⟩,rfl⟩
      obtain ⟨b,hb⟩ := pose_exists ℝ (t.frame p hp)
      exact ⟨b,⟨p,hp,hb⟩,eq b p hb⟩
    · rintro ⟨b,⟨p,hp,hb⟩,rfl⟩
      exact ⟨_,⟨p,hp,rfl⟩,(eq b p hb).symm⟩
  have til : SolidTiling (Realized ℝ T) :=
    solid_tiling_iff.mpr ⟨realized_separated t,realized_cover real_floor t⟩
  constructor
  · intro x
    obtain ⟨y,rfl⟩ := sc.1.2 x
    obtain ⟨z,rfl⟩ := euclid.surjective y
    obtain ⟨b,hb,hit⟩ := til.cover z
    exact ⟨_,(mem _).mpr ⟨b,hb,rfl⟩,_,(mem_tile _ _).mpr hit,rfl⟩
  · intro S hS B hB ne
    obtain ⟨b,hb,rfl⟩ := (mem _).mp hS
    obtain ⟨c,hc,rfl⟩ := (mem _).mp hB
    apply Set.disjoint_left.mpr
    intro x hx hy
    obtain ⟨y,rfl⟩ := sc.1.2 x
    obtain ⟨z,rfl⟩ := euclid.surjective y
    exact til.disjoint b hb c hc (fun e => ne (by rw [e])) z
      ((interior_tile b z).mp (pull b hx)) ((interior_tile c z).mp (pull c hy))

end Supertiles

/-- Every Euclidean binary tiling has a unique hierarchy of closed solids.
At every level, any two copies of the prescribed child cluster sharing a
single tile consist of the same eight physical sets, up to permutation. -/
theorem euclidean_hierarchy (F : Family) (h : EuclideanTiling F) :
    ∃! U : ℕ → Set (Set E3), U 0 = solids F ∧ Supertiles.Hierarchy U := by
  obtain ⟨s,_,reg,_⟩ := (registration F h).1
  obtain ⟨G,a,base,levels⟩ := reg.2.2.1
  let U := fun n => Supertiles.showFamily (Recognition.Family s a n (G n))
  have start : U 0 = solids F := by
    rw [solids_eq]
    ext S
    obtain ⟨A,rfl⟩ := Supertiles.view_bij.2 S
    change Supertiles.view A ∈ Supertiles.showFamily (Recognition.Family s a 0 (G 0)) ↔ _
    rw [Supertiles.mem_view,base,Supertiles.view,mem_tiles,reg.level_zero a]
    rfl
  have tower : Supertiles.Hierarchy U := by
    intro n
    obtain ⟨t,_,_,co,up⟩ := levels n
    refine ⟨Supertiles.level_tiling s a n t,?_,?_⟩
    · rintro _ ⟨_,⟨p,hp,rfl⟩,rfl⟩
      exact Supertiles.view_level s a n (t.frame p hp)
    · unfold U
      rw [up]
      exact Supertiles.step_view _ (Recognition.physical_step s a n t co)
  exact ⟨U,⟨start,tower⟩,fun _ w => Supertiles.unique w.2 tower (w.1.trans start.symm)⟩

end Chair.Spatial.RealSpace
