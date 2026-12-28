import Chair.BallRestoration
import ChairReal.BallConstruction

/-!
# Reduction of the universal assertion of Theorem B to local witnesses

The missing finite test must produce one admissible relative owner at
each of 22 sites around a given tile. It need not prove common axes,
consistent choices of owners, handedness or global coverage. Those
conclusions follow here for any Euclidean tiling with those witnesses.
-/
noncomputable section
namespace Chair.BallTopology
open Chair.BallSteps Chair.Spatial.RealSpace Chair.Spatial Chair.Census
open Chair.Dissection Chair.Rotations Chair.Contacts Chair.BallPacking Set

variable {F : Family} {p q : Pose} {f g c : E3 ≃ᵢ E3}

def LocalOwners (F : Family) : Prop :=
  ∀ c f : E3 ≃ᵢ E3, inCoords f = gridMotion (editPose root) →
    f.trans c ∈ F → ∀ x ∈ ring, ∃ r ∈ ordinary ++ exceptional, x ∈ cells r ∧
      ∃ g : E3 ≃ᵢ E3, inCoords g = gridMotion (editPose r) ∧ g.trans c ∈ F

def registeredPart (F : Family) (c : E3 ≃ᵢ E3) (p : Pose) : Prop :=
  p.h ∈ rotations ∧ ∃ f : E3 ≃ᵢ E3, inCoords f = gridMotion (editPose p) ∧ f.trans c ∈ F

private theorem signed {r : Vec} (hr : r ∈ rotations) : r ∈ allFrames :=
  (mem_allFrames_iff _).mpr (.inl ((mem_rotations_iff _).mp hr))

private theorem owners (localTest : LocalOwners F) (c : E3 ≃ᵢ E3) :
    RingOwners (registeredPart F c) := by
  rintro p ⟨hp,f,hf,m⟩ x hx
  obtain ⟨d,hd⟩ := exists_inCoords (gridMotion_isometry (g := scale p) (signed hp))
  obtain ⟨u,hu⟩ := edit_exists (p := root) (by decide +kernel)
  have eq : u.trans d = f := by
    apply inCoords_injective
    rw [physical d u p root hd hu,compose_root hp,hf]
  have mem : u.trans (d.trans c) ∈ F := by rw [← eq] at m; exact m
  obtain ⟨r,hr,v,g,hg,w⟩ := localTest _ _ hu mem x hx
  have rot : ∀ a ∈ ordinary ++ exceptional, a.h ∈ rotations := by decide +kernel
  exact ⟨r,hr,v,rotation_product _ hp _ (rot _ hr),g.trans d,physical d g p r hd hg,w⟩

private def openCell (y : Vec) : Set E3 :=
  {x | ∀ i, x i ∈ Ioo (lower ℝ y i) (lower ℝ y i + 1)}

private theorem open_cell (y : Vec) : IsOpen (openCell y) := by
  rw [openCell,setOf_forall]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_Ioo.preimage ((continuous_apply i).comp euclid.symm.continuous)

private theorem cell_inside (hp : p.h ∈ rotations) (hf : inCoords f = gridMotion (editPose p))
    {y : Vec} (m : after p y) : openCell y ⊆ interior (f '' solid paper) := by
  apply interior_maximal _ (open_cell y)
  obtain ⟨a,ha,rfl⟩ := m
  intro x hx
  apply (placed_mem _ (signed (edit_frame hp)) hf _).mpr
  exact ⟨a,ha,by rw [edit_cell]; exact fun i => Ioo_subset_Icc_self (hx i)⟩

private theorem carry (c : E3 ≃ᵢ E3) {x : E3} (hx : x ∈ interior (f '' solid paper)) :
    c x ∈ interior ((f.trans c) '' solid paper) := by
  have h : c x ∈ c.toHomeomorph '' interior (f '' solid paper) := ⟨_,hx,rfl⟩
  rw [Homeomorph.image_interior,image_image] at h
  exact h

private theorem separate (t : tiles paper F) (c : E3 ≃ᵢ E3) :
    ∀ p, registeredPart F c p → ∀ q, registeredPart F c q →
    ∀ y, after p y → after q y → p = q := by
  rintro p ⟨hp,f,hf,m⟩ q ⟨hq,g,hg,n⟩ y a b
  let x := euclid (fun i => lower ℝ y i + 1/2)
  have u : x ∈ openCell y := by
    intro i
    change lower ℝ y i + 1/2 ∈ Ioo _ _
    constructor <;> linarith
  have eq : f.trans c = g.trans c := by
    by_contra diff
    exact Set.disjoint_left.mp (t.2 _ m _ n diff)
      (carry c (cell_inside hp hf a u)) (carry c (cell_inside hq hg b u))
  have e : f = g := IsometryEquiv.ext fun v => c.injective (DFunLike.congr_fun eq v)
  exact edit_inj hp hq (gridMotion_inj (signed (edit_frame hp)) (signed (edit_frame hq))
    (hf.symm.trans (e.symm ▸ hg)))


private theorem sample {U : Set E3} (op : IsOpen U) (ne : U.Nonempty) :
    ∃ y, Site y ∧ ∃ z ∈ U, z ∈ openCell y := by
  obtain ⟨x,hx⟩ := ne
  let a : Cell := ⟨⌊x 0⌋,⌊x 1⌋,⌊x 2⌋⟩
  have bound (i : Fin 3) : lower ℝ (index a) i = (⌊x i⌋ : ℝ) := by
    have b : component (index a) i / 2 = ⌊x i⌋ := by
      rcases (show ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 by decide) i with rfl | rfl | rfl <;>
        simp [component,index,a] <;> omega
    rw [lower,b]
  let u (r : ℝ) := x + euclid (fun _ => r)
  have hc : Continuous u :=
    continuous_const.add (euclid.continuous.comp (continuous_pi fun _ => continuous_id))
  let W := {r : ℝ | ∀ i, x i + r < (⌊x i⌋ : ℝ) + 1}
  have ow : IsOpen W := by
    unfold W
    rw [setOf_forall]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_lt (continuous_const.add continuous_id) continuous_const
  have mem : (0 : ℝ) ∈ u ⁻¹' U ∩ W := by
    constructor
    · change x + euclid 0 ∈ U
      simpa only [map_zero,add_zero] using hx
    · intro i
      rw [add_zero]
      exact Int.lt_floor_add_one _
  obtain ⟨ε,he,b⟩ := Metric.isOpen_iff.mp ((op.preimage hc).inter ow) 0 mem
  have r := b (show ε/2 ∈ Metric.ball (0 : ℝ) ε by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos (half_pos he)]
    exact half_lt_self he)
  refine ⟨_,index_site a,u (ε/2),r.1,?_⟩
  intro i
  rw [bound]
  exact ⟨(Int.floor_le _).trans_lt (lt_add_of_pos_right _ (half_pos he)),r.2 i⟩

private theorem nonempty_piece (f : E3 ≃ᵢ E3) : (interior (f '' solid paper)).Nonempty := by
  let y := index ⟨0,0,0⟩
  let x := euclid (fun i => lower ℝ y i + 1/2)
  have u : x ∈ openCell y := by
    intro i
    change lower ℝ y i + 1/2 ∈ Ioo _ _
    constructor <;> linarith
  have sub : openCell y ⊆ solid paper := by
    intro z hz
    exact ⟨⟨0,0,0⟩,by decide +kernel,(cube_site _ _).mpr fun i =>
      Ioo_subset_Icc_self (hz i)⟩
  have h : f x ∈ f.toHomeomorph '' interior (solid paper) :=
    ⟨_,interior_maximal sub (open_cell y) u,rfl⟩
  rw [Homeomorph.image_interior] at h
  exact ⟨_,h⟩

/-- All other possible placements are excluded by the occupied open
unit cells. The test never assumes that boundaries are disjoint. -/
theorem no_other_component (t : tiles paper F) (c : E3 ≃ᵢ E3)
    (grid : GridTiling rotations binaryBetween (registeredPart F c)) :
    F = (fun f : E3 ≃ᵢ E3 => f.trans c) '' edited (registeredPart F c) := by
  apply Set.Subset.antisymm
  · intro f hf
    obtain ⟨w,hw⟩ := nonempty_piece f
    obtain ⟨y,hy,z,hz,u⟩ := sample (isOpen_interior.preimage c.continuous)
      ⟨c.symm w,by simpa only [mem_preimage,IsometryEquiv.apply_symm_apply] using hw⟩
    obtain ⟨p,⟨hp,g,hg,m⟩,a,_⟩ := BallPacking.partition grid y hy
    refine ⟨g,(edited_iff _ _).mpr ⟨p,⟨hp,g,hg,m⟩,hg⟩,?_⟩
    by_contra diff
    exact Set.disjoint_left.mp (t.2 _ m _ hf diff) (carry c (cell_inside hp hg a u)) hz
  · rintro _ ⟨g,hg,rfl⟩
    obtain ⟨_,⟨_,f,hf,m⟩,e⟩ := (edited_iff _ _).mp hg
    rwa [inCoords_injective (e.trans hf.symm)]


theorem recovery (t : tiles paper F) (localTest : LocalOwners F) :
    ∃ c : E3 ≃ᵢ E3, ∃ T, GridTiling rotations binaryBetween T ∧
      F = (fun f : E3 ≃ᵢ E3 => f.trans c) '' edited T := by
  obtain ⟨g,hg,_⟩ := t.1 0
  obtain ⟨u,hu⟩ := edit_exists (p := root) (by decide +kernel)
  let c := u.symm.trans g
  have e : u.trans c = g := IsometryEquiv.ext fun x => by
    simp only [c,IsometryEquiv.trans_apply,IsometryEquiv.symm_apply_apply]
  have r : registeredPart F c root := ⟨by decide +kernel,u,hu,e.symm ▸ hg⟩
  have grid := restore ⟨_,r⟩ (fun _ h => h.1) (separate t c) (owners localTest c)
  exact ⟨c,_,grid,no_other_component t c grid⟩

theorem bound_of_local_owners (t : tiles paper F) (localTest : LocalOwners F) :
    (∃ c : E3 ≃ᵢ E3, ∀ f ∈ F, Proper (f.trans c)) ∧
    ∃ es : List (E3 ≃ᵢ E3), es.Nodup ∧
      (∀ e, e ∈ es ↔ preserves paper F e) ∧ es.length ≤ 8 ∧ ∀ e ∈ es, Proper e := by
  obtain ⟨c,T,grid,rfl⟩ := recovery t localTest
  obtain ⟨_,hands,es,nd,all,len,pr⟩ := edited_bound grid
  constructor
  · refine ⟨c.symm,?_⟩
    rintro _ ⟨f,hf,rfl⟩
    rw [show (f.trans c).trans c.symm = f from IsometryEquiv.ext fun x => c.symm_apply_apply _]
    exact hands _ hf
  · have eq : shapes paper ((fun f : E3 ≃ᵢ E3 => f.trans c) '' edited T) =
        Set.image c '' shapes paper (edited T) := by
      unfold shapes
      simp only [image_image]
      rfl
    have h (e : E3 ≃ᵢ E3) :
        preserves paper ((fun f : E3 ≃ᵢ E3 => f.trans c) '' edited T) (conjugate c e) ↔
          preserves paper (edited T) e := by
      unfold preserves
      rw [eq]
      apply stabilizer_iff c.injective.image_injective
      intro S
      simp only [image_image, conjugate_apply]
    refine ⟨es.map (conjugate c),nd.map (conjugate c).injective,?_,
      (List.length_map _).trans_le len,?_⟩
    · intro e
      obtain ⟨a,rfl⟩ := (conjugate c).surjective e
      rw [List.mem_map_of_injective (conjugate c).injective,all,h]
    · rintro _ he
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
      exact (proper_conjugate _ _).mpr (pr _ ha)

end Chair.BallTopology
