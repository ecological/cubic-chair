import ChairReal.LatticeGroup

/-!
# Group factorizations and tilings of space by closed solids

The cell and geometric conditions are equivalent for arbitrary sets of
lattice cubes. A point on a grid plane belongs to several closed cubes.
To test membership in the interior of a union we perturb in all three
positive directions, staying below the next grid planes. This selects a
single common representative at every point.
-/

noncomputable section
namespace Chair.Lattice
open Chair.Dissection Chair.Census Chair.Spatial Chair.Spatial.RealSpace Set

def Tiles (Q : Set E3) (F : Family) : Prop :=
  (∀ x : E3, ∃ f ∈ F, x ∈ f '' Q) ∧
  (∀ f ∈ F, ∀ g ∈ F, f ≠ g → Disjoint (interior (f '' Q)) (interior (g '' Q)))

def Pieces (Q : Set E3) (F : Family) : Set (Set E3) :=
  (fun f : E3 ≃ᵢ E3 => f '' Q) '' F

def Asymmetric (Q : Set E3) (F : Family) : Prop :=
  ∀ e : E3 ≃ᵢ E3, Set.image e '' Pieces Q F = Pieces Q F → ∀ x, e x = x

private def idx (x : E3) : Vec := ⟨⌊x 0⌋,⌊x 1⌋,⌊x 2⌋⟩

private theorem idx_coord (x : E3) (i : Fin 3) : component (idx x) i = ⌊x i⌋ := by
  fin_cases i <;> rfl

private theorem idx_cube (x : E3) : x ∈ voxel (idx x) := by
  intro i
  simp only [gridPoint,idx_coord]
  exact ⟨Int.floor_le _,(Int.lt_floor_add_one _).le⟩

private theorem co (i : Fin 3) : Continuous (fun x : E3 => x i) :=
  (continuous_apply i).comp euclid.symm.continuous

private def openBox (v : Vec) : Set E3 :=
  {x | ∀ i, x i ∈ Ioo (gridPoint ℝ v i) (gridPoint ℝ v i + 1)}

private theorem openBox_unique {v w : Vec} {x : E3} (a : x ∈ openBox v) (b : x ∈ voxel w) :
    v = w := by
  have eq (i : Fin 3) : component v i = component w i := by
    obtain ⟨lo,hi⟩ := a i
    obtain ⟨l,h⟩ := b i
    have vw : component v i < component w i + 1 := by
      apply Int.cast_lt (R := ℝ) |>.mp
      rw [Int.cast_add,Int.cast_one]
      exact lo.trans_le h
    have wv : component w i < component v i + 1 := by
      apply Int.cast_lt (R := ℝ) |>.mp
      rw [Int.cast_add,Int.cast_one]
      exact l.trans_lt hi
    omega
  exact (Vec.mk.injEq ..).mpr ⟨eq 0,eq 1,eq 2⟩

private theorem center_in (v : Vec) : center v ∈ openBox v := by
  intro i
  change gridPoint ℝ v i + 1/2 ∈ Ioo _ _
  constructor <;> linarith

theorem center_mem {L : Set Vec} {v : Vec} : center v ∈ solid L ↔ v ∈ L := by
  constructor
  · rintro ⟨w,hw,h⟩
    rwa [openBox_unique (center_in _) h]
  · exact fun h => ⟨v,h,fun i => Ioo_subset_Icc_self (center_in v i)⟩

theorem center_interior {L : Set Vec} {v : Vec} :
    center v ∈ interior (solid L) ↔ v ∈ L := by
  constructor
  · exact fun h => center_mem.mp (interior_subset h)
  · intro hv
    have op : IsOpen (openBox v) := by
      rw [openBox,setOf_forall]
      exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (co i)
    apply interior_maximal _ op (center_in v)
    intro x hx
    exact ⟨v,hv,fun i => Ioo_subset_Icc_self (hx i)⟩

private theorem idx_of_interior {L : Set Vec} {x : E3}
    (hx : x ∈ interior (solid L)) : idx x ∈ L := by
  let upper := {y : E3 | ∀ i, y i < gridPoint ℝ (idx x) i + 1}
  have op : IsOpen upper := by
    dsimp only [upper]
    rw [setOf_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (co i) continuous_const
  have ux : x ∈ upper := by
    intro i
    rw [gridPoint,idx_coord]
    exact Int.lt_floor_add_one _
  let g := fun r : ℝ => x + euclid (fun _ => r)
  have cont : Continuous g :=
    continuous_const.add (euclid.continuous.comp (continuous_pi fun _ => continuous_id))
  have mem : (0 : ℝ) ∈ g ⁻¹' (interior (solid L) ∩ upper) := by
    change x + euclid 0 ∈ interior (solid L) ∩ upper
    rw [map_zero,add_zero]
    exact ⟨hx,ux⟩
  obtain ⟨ε,pos,hball⟩ := Metric.isOpen_iff.mp
    ((isOpen_interior.inter op).preimage cont) 0 mem
  have step : ε/2 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos (half_pos pos)]
    exact half_lt_self pos
  obtain ⟨h,u⟩ := hball step
  have small : g (ε/2) ∈ openBox (idx x) := by
    intro i
    refine ⟨?_,u i⟩
    change gridPoint ℝ (idx x) i < x i + ε/2
    exact ((idx_cube x i).1).trans_lt (lt_add_of_pos_right _ (half_pos pos))
  obtain ⟨v,hv,hit⟩ := interior_subset h
  rwa [openBox_unique small hit]

theorem geometric_iff (L : Set Vec) (T : Set Γ) :
    LeftTiles (tileSet L) T ↔ Tiles (solid L) (motion '' T) := by
  rw [partition_iff]
  constructor
  · intro h
    constructor
    · intro x
      obtain ⟨g,⟨hg,own⟩,_⟩ := h (idx x)
      refine ⟨_,⟨g,hg,rfl⟩,?_⟩
      rw [solid_move]
      exact ⟨idx x,own,idx_cube x⟩
    · rintro _ ⟨g,hg,rfl⟩ _ ⟨t,ht,rfl⟩ ne
      rw [solid_move,solid_move]
      apply Set.disjoint_left.mpr
      intro x hx hy
      obtain ⟨w,_,only⟩ := h (idx x)
      exact ne (congrArg motion ((only g ⟨hg,idx_of_interior hx⟩).trans
        (only t ⟨ht,idx_of_interior hy⟩).symm))
  · rintro ⟨cover,sep⟩ x
    obtain ⟨_,⟨g,hg,rfl⟩,hit⟩ := cover (center x)
    rw [solid_move,center_mem] at hit
    refine ⟨g,⟨hg,hit⟩,?_⟩
    rintro t ⟨ht,own⟩
    apply Classical.byContradiction
    intro ne
    have hd := sep _ ⟨g,hg,rfl⟩ _ ⟨t,ht,rfl⟩ (fun e => ne (motion_injective e.symm))
    rw [solid_move,solid_move] at hd
    exact Set.disjoint_left.mp hd (center_interior.mpr hit) (center_interior.mpr own)

theorem stabilizer_trivial {L : Set Vec} {T : Set Γ} (tiles : LeftTiles (tileSet L) T)
    (asym : ∀ F, Tiles (solid L) F → Asymmetric (solid L) F)
    {g : Γ} (preserves : (fun t => g*t) '' T = T) : g = 1 := by
  have maps : Set.image (motion g) '' Pieces (solid L) (motion '' T) =
      Pieces (solid L) (motion '' T) := by
    have fact (t : Γ) : motion g '' (motion t '' solid L) = motion (g*t) '' solid L := by
      rw [image_image]
      exact image_congr fun x _ => (motion_mul g t x).symm
    have h := congrArg (fun S : Set Γ => Pieces (solid L) (motion '' S)) preserves
    simp only [Pieces,image_image] at h
    simpa only [Pieces,image_image,fact] using h
  have eq := asym _ ((geometric_iff L T).mp tiles) (motion g) maps
  exact motion_injective (IsometryEquiv.ext fun x => (eq x).trans (motion_one x).symm)

/-- Corollary 1 for any finite solid, given one registered tiling and
asymmetry for all tilings. The hypotheses are geometric. -/
theorem group_corollary {L : Set Vec} (finite : L.Finite)
    (existence : ∃ F, Tiles (solid L) F ∧ F ⊆ range motion)
    (asym : ∀ F, Tiles (solid L) F → Asymmetric (solid L) F) :
    (tileSet L).Finite ∧ (∃ T, LeftTiles (tileSet L) T) ∧
    ∀ T, LeftTiles (tileSet L) T → ∀ g : Γ, (fun t => g*t) '' T = T → g = 1 := by
  obtain ⟨F,til,reg⟩ := existence
  refine ⟨finite_tile finite,⟨motion ⁻¹' F,?_⟩,fun _ h _ p => stabilizer_trivial h asym p⟩
  rw [geometric_iff,image_preimage_eq_of_subset reg]
  exact til

theorem disjoint_solids {A B : Set Vec} (h : ∀ x ∈ A, x ∉ B) :
    Disjoint (interior (solid A)) (interior (solid B)) := by
  rw [Set.disjoint_left]
  exact fun _ ha hb => h _ (idx_of_interior ha) (idx_of_interior hb)

end Chair.Lattice
