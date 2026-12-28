import ChairReal.NetworkRegion

/-!
# Every nonconstant affine projection of the open network fills the line

A translate of the bare seven-node chair in U joins one period center to
each of its three positive neighbors. Between consecutive voxel centers,
the straight segment lies in the interior of the union of those voxels.
The intermediate value theorem and periodicity give the desired range.
-/

noncomputable section
namespace Chair.Network
open Chair.Lattice Chair.Dissection Chair.Panels Chair.Rotations Chair.Spatial
open Chair.Spatial.RealSpace Set

variable {q : ℕ} {f : E3 → ℝ}

private def bridge (a b : Vec) : Set E3 :=
  {x | ∀ i, x i ∈ Ioo (min (gridPoint ℝ a i) (gridPoint ℝ b i))
    (max (gridPoint ℝ a i) (gridPoint ℝ b i) + 1)}

private theorem open_bridge (a b : Vec) : IsOpen (bridge a b) := by
  have co (i : Fin 3) : Continuous (fun x : E3 => x i) :=
    (continuous_apply i).comp euclid.symm.continuous
  rw [bridge,setOf_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (co i)

private theorem face_axis {a b : Vec} (h : sub b a ∈ normals) :
    ∃ j : Fin 3, (∀ i, i ≠ j → gridPoint ℝ a i = gridPoint ℝ b i) ∧
      gridPoint ℝ a j ≤ gridPoint ℝ b j + 1 ∧ gridPoint ℝ b j ≤ gridPoint ℝ a j + 1 := by
  have check : ∀ n ∈ normals, ∃ j : Fin 3, (∀ i, i ≠ j → component n i = 0) ∧
      -1 ≤ component n j ∧ component n j ≤ 1 := by decide +kernel
  have e (i : Fin 3) : component (sub b a) i = component b i - component a i := by
    fin_cases i <;> rfl
  obtain ⟨j,rest,lo,hi⟩ := check _ h
  rw [e] at lo hi
  refine ⟨j,?_,?_,?_⟩
  · intro i ne
    have z := rest i ne
    rw [e] at z
    simp only [gridPoint]
    exact_mod_cast (show component a i = component b i by omega)
  · simp only [gridPoint]
    exact_mod_cast (show component a j ≤ component b j + 1 by omega)
  · simp only [gridPoint]
    exact_mod_cast (show component b j ≤ component a j + 1 by omega)

private theorem bridge_sub {a b : Vec} (h : sub b a ∈ normals) :
    bridge a b ⊆ Lattice.voxel a ∪ Lattice.voxel b := by
  obtain ⟨j,rest,lo,hi⟩ := face_axis h
  intro x hx
  have hj := hx j
  have both : (gridPoint ℝ a j ≤ x j ∧ x j ≤ gridPoint ℝ a j + 1) ∨
      (gridPoint ℝ b j ≤ x j ∧ x j ≤ gridPoint ℝ b j + 1) := by
    simp only [mem_Ioo,min_lt_iff,lt_max_iff,← max_add_add_right] at hj
    rcases le_total (gridPoint ℝ a j) (gridPoint ℝ b j) with e|e
    · by_cases t : x j ≤ gridPoint ℝ a j + 1
      · left; exact ⟨by rcases hj.1 with h|h <;> linarith,t⟩
      · right; exact ⟨by linarith,by rcases hj.2 with h|h <;> linarith⟩
    · by_cases t : x j ≤ gridPoint ℝ b j + 1
      · right; exact ⟨by rcases hj.1 with h|h <;> linarith,t⟩
      · left; exact ⟨by linarith,by rcases hj.2 with h|h <;> linarith⟩
  rcases both with h|h
  · left
    intro i
    by_cases e : i = j
    · exact e.symm ▸ h
    · have t := hx i
      rw [← rest i e,min_self,max_self] at t
      exact ⟨t.1.le,t.2.le⟩
  · right
    intro i
    by_cases e : i = j
    · exact e.symm ▸ h
    · have t := hx i
      rw [rest i e,min_self,max_self] at t
      exact ⟨t.1.le,t.2.le⟩

private def line (a b : Vec) (t : ℝ) : E3 := (1-t) • center a + t • center b

private theorem line_bridge (a b : Vec) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    line a b t ∈ bridge a b := by
  intro i
  let x := gridPoint ℝ a i
  let y := gridPoint ℝ b i
  have pos : 0 ≤ 1-t := by linarith [ht.2]
  simp only [line,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  change (1-t)*(x+1/2)+t*(y+1/2) ∈ Ioo (min x y) (max x y + 1)
  constructor
  · linarith only [mul_le_mul_of_nonneg_left (min_le_left x y) pos,
      mul_le_mul_of_nonneg_left (min_le_right x y) ht.1]
  · linarith only [mul_le_mul_of_nonneg_left (le_max_left x y) pos,
      mul_le_mul_of_nonneg_left (le_max_right x y) ht.1]

private theorem face_values (hc : Continuous f) {a b : Vec} (h : sub b a ∈ normals)
    (ha : Lattice.voxel a ⊆ region q) (hb : Lattice.voxel b ⊆ region q) :
    uIcc (f (center a)) (f (center b)) ⊆ f '' interior (region q) := by
  have inside := interior_maximal ((bridge_sub h).trans (union_subset ha hb)) (open_bridge a b)
  have cont : Continuous (f ∘ line a b) :=
    hc.comp (((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const))
  have iv := intermediate_value_uIcc (a := (0:ℝ)) (b := 1) cont.continuousOn
  rw [uIcc_of_le zero_le_one,Function.comp_apply,Function.comp_apply,
    show line a b 0 = center a by simp [line],
    show line a b 1 = center b by simp [line]] at iv
  intro y hy
  obtain ⟨t,ht,eq⟩ := iv hy
  exact ⟨_,inside (line_bridge a b ht),eq⟩


private theorem cell_in_region {k b u : Vec} (hb : b ∈ blocks) (hu : Inside q u)
    (ho : Occupied q k b u) : Lattice.voxel (ambient q k b u) ⊆ region q := by
  intro x hx
  refine ⟨k,b,u,hb,hu,ho,?_⟩
  have same : Lattice.voxel (ambient q k b u) = voxel q k b u := by
    ext y
    simp only [Lattice.voxel,voxel,segment,start,Fin.forall_fin_succ,gridPoint,
      component,ambient,add,sub,scale]
    norm_num [show (2 : Fin 3) ≠ 0 by decide,show (2 : Fin 3) ≠ 1 by decide]
  rwa [← same]

private theorem periodic_cell {k b u : Vec} (ho : Occupied q k b u) (z : Vec) :
    Occupied q (add k (scale q z)) b u := by
  have e : dot (weight b) (add k (scale q z)) - target q b u =
      dot (weight b) k - target q b u + (q:ℤ)*dot (weight b) z := by
    simp only [dot,add,scale]
    ring
  rw [Occupied,e]
  exact dvd_add ho (dvd_mul_right ..)

private def moveBare (q : ℕ) (z x : Vec) :=
  add (add (scale (halfPitch q) ones) (scale (2*halfPitch q) z)) x

private theorem placed_node [NeZero q] {v : Vec} (hv : v ∈ V)
    {i : Index q} (hi : i ∈ packed q) (z : Vec) :
    Lattice.voxel (moveBare q z (unedited (v,i))) ⊆ region q := by
  have test : ∀ a ∈ V, ∃ w ∈ ([⟨0,0,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,1⟩,
      ⟨1,0,0⟩,⟨1,0,1⟩,⟨1,1,0⟩] : List Vec), add a ones = twice w := by decide +kernel
  obtain ⟨w,_,e⟩ := test _ hv
  have occ : Occupied q (cellIndex i.1) i.2.1 (unpack i.2.2) := (Finset.mem_filter.mp hi).2
  have place : moveBare q z (unedited (v,i)) =
      ambient q (add (cellIndex i.1) (scale q (add z w))) i.2.1 (unpack i.2.2) := by
    have t := congrArg (scale (halfPitch q)) e
    simp only [moveBare,unedited,lowerCorner,lower,add,twice,ambient,sub,
      scale,halfPitch,cellIndex,ones,Vec.mk.injEq] at t ⊢
    constructor
    · linarith only [t.1]
    constructor
    · linarith only [t.2.1]
    · linarith only [t.2.2]
  rw [place]
  exact cell_in_region (List.mem_toFinset.mp i.2.1.property) (inside_unpack _)
    (periodic_cell occ _)

private theorem placed [NeZero q] {x : Vec} (hx : x ∈ bare q) (z : Vec) :
    Lattice.voxel (moveBare q z x) ⊆ region q := by
  obtain ⟨⟨v,i⟩,h,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨hp,hi⟩ := Finset.mem_product.mp h
  exact placed_node (List.mem_toFinset.mp hp) hi z

private theorem path_values [NeZero q] (hc : Continuous f) (z : Vec)
    {x y : Vec} (p : FacePath (bare q) x y) :
    y ∈ bare q ∧ uIcc (f (center (moveBare q z x))) (f (center (moveBare q z y))) ⊆
      f '' interior (region q) := by
  induction p with
  | here ha =>
    refine ⟨ha,?_⟩
    rw [uIcc_self]
    apply singleton_subset_iff.mpr
    refine ⟨_,?_,rfl⟩
    have sub : solid {moveBare q z x} ⊆ region q := by
      rintro _ ⟨w,hw,hx⟩
      rw [mem_singleton_iff] at hw
      subst w
      exact placed ha z hx
    exact interior_mono sub (center_interior.mpr rfl)
  | @step b c _ hc' edge ih =>
    have adj : sub (moveBare q z c) (moveBare q z b) ∈ normals := by
      simpa [moveBare,sub,add] using edge
    exact ⟨hc',uIcc_subset_uIcc_union_uIcc.trans (union_subset ih.2
      (face_values hc adj (placed ih.1 z) (placed hc' z)))⟩

private theorem node_center [NeZero q] {v : Vec} (hv : v ∈ V) :
    scale (halfPitch q) v ∈ bare q := by
  have pos := NeZero.pos q
  let k := scale (radius q) ones
  have hk : Inside q k := by simp [Inside,k,radius,scale,ones]; omega
  have hu : Inside q zero := by simp [Inside,zero,pos]
  have active : Connectivity.Valid q k ⟨3,3,3⟩ zero := by
    rw [Connectivity.Valid,Occupied,target,show mode ⟨3,3,3⟩ = 0 by decide]
    simp [k,sub,dot]
  have mem := Connectivity.inside_bare hv hk (by decide) hu active
  simpa [lowerCorner,lower,k,scale,ones,zero] using mem


private def axisVector (j : Fin 3) : E3 := euclid (gridPoint ℝ (axial j))

private theorem basis_eq (x : E3) :
    x = x 0 • axisVector 0 + x 1 • axisVector 1 + x 2 • axisVector 2 := by
  apply euclid.symm.injective
  funext i
  rw [map_add,map_add,map_smul,map_smul,map_smul]
  simp only [axisVector,ContinuousLinearEquiv.symm_apply_apply,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul]
  fin_cases i <;> simp [gridPoint,component,axial]

private theorem nonconstant_axis (g : E3 →+ ℝ) (hc : Continuous g)
    (hn : ∃ x, g x ≠ 0) : ∃ j, g (axisVector j) ≠ 0 := by
  by_contra h
  have nul (j) : g (axisVector j) = 0 := by
    by_contra ne
    exact h ⟨j,ne⟩
  obtain ⟨x,hx⟩ := hn
  apply hx
  rw [basis_eq x]
  simp only [map_add,map_real_smul g hc,nul,smul_zero,add_zero]

private theorem bracket (a d r : ℝ) (ne : d ≠ 0) :
    ∃ m : ℤ, r ∈ uIcc (a + m*d) (a + ((m:ℝ)+1)*d) := by
  let t := (r-a)/d
  refine ⟨⌊t⌋,?_⟩
  have e : t*d = r-a := div_mul_cancel₀ _ ne
  have l := Int.floor_le t
  have u := (Int.lt_floor_add_one t).le
  rcases lt_or_gt_of_ne ne with neg | pos
  · exact mem_uIcc_of_ge (by linarith only [e,mul_le_mul_of_nonpos_right u neg.le])
      (by linarith only [e,mul_le_mul_of_nonpos_right l neg.le])
  · exact mem_uIcc_of_le (by linarith only [e,mul_le_mul_of_nonneg_right l pos.le])
      (by linarith only [e,mul_le_mul_of_nonneg_right u pos.le])

private def base : Vec := ⟨-1,-1,-1⟩

private theorem period_center (q : ℕ) (m : ℤ) (j : Fin 3) :
    center (scale (m*(2*halfPitch q)) (axial j)) =
      center zero + ((m:ℝ) * (2*(halfPitch q:ℝ))) • axisVector j := by
  apply euclid.symm.injective
  funext i
  change gridPoint ℝ (scale (m*(2*halfPitch q)) (axial j)) i + 1/2 =
    (gridPoint ℝ zero i + 1/2) + ((m:ℝ) * (2*(halfPitch q:ℝ))) * gridPoint ℝ (axial j) i
  fin_cases i <;> simp [gridPoint,component,scale,zero] <;> ring

private theorem period_values [NeZero q] (large : 11 ≤ q) (odd : (q:ℤ) = 2*radius q+1)
    (hc : Continuous f) (j : Fin 3) (m : ℤ) :
    uIcc (f (center zero + ((m:ℝ) * (2*(halfPitch q:ℝ))) • axisVector j))
      (f (center zero + (((m:ℝ)+1) * (2*(halfPitch q:ℝ))) • axisVector j)) ⊆
        f '' interior (region q) := by
  have second : add base (twice (axial j)) ∈ V := by fin_cases j <;> decide
  have p := bare_face_path large odd (node_center (v := base) (by decide)) (node_center second)
  have iv := (path_values hc (scale m (axial j)) p).2
  have a : moveBare q (scale m (axial j)) (scale (halfPitch q) base) =
      scale (m*(2*halfPitch q)) (axial j) := by
    simp only [moveBare,base,ones,scale,add,Vec.mk.injEq]
    constructor
    · ring
    constructor <;> ring
  have b : moveBare q (scale m (axial j)) (scale (halfPitch q) (add base (twice (axial j)))) =
      scale ((m+1)*(2*halfPitch q)) (axial j) := by
    simp only [moveBare,base,ones,scale,add,twice,Vec.mk.injEq]
    constructor
    · ring
    constructor <;> ring
  rw [a,b,period_center,period_center,Int.cast_add,Int.cast_one] at iv
  exact iv

/-- The full range of any nonconstant continuous affine functional is already
attained in the interior of the periodic network, including for oblique axes. -/
theorem projection_onto {q : ℕ} [NeZero q] (hq : 1 < q) (cop : q.Coprime 210)
    (f : E3 → ℝ) (hc : Continuous f) (ha : ∀ x y, f (x+y) = f x + f y - f 0)
    (hn : ∃ x, f x ≠ f 0) (r : ℝ) : ∃ x ∈ interior (region q), f x = r := by
  have large := Offsets.projection_lower_bound hq (Offsets.direction_projects cop)
  have odd : (q:ℤ) = 2*radius q+1 := by
    obtain ⟨a,ha⟩ := Offsets.admissible_odd (q := q) (by simpa using cop)
    unfold radius
    omega
  let g : E3 →+ ℝ :=
    { toFun := fun x => f x - f 0
      map_zero' := sub_self _
      map_add' := by
        intro x y
        rw [ha]
        ring }
  have hg : Continuous g := hc.sub continuous_const
  have ng : ∃ x, g x ≠ 0 := by
    obtain ⟨x,h⟩ := hn
    exact ⟨x,sub_ne_zero.mpr h⟩
  obtain ⟨j,hj⟩ := nonconstant_axis g hg ng
  have pos : (0:ℝ) < halfPitch q := by exact_mod_cast (show (0:ℤ) < halfPitch q by
    have := Connectivity.margin large
    omega)
  let d := (2*(halfPitch q:ℝ)) * g (axisVector j)
  have nd : d ≠ 0 := mul_ne_zero (by positivity) hj
  have val (t : ℝ) : f (center zero + (t*(2*(halfPitch q:ℝ))) • axisVector j) =
      f (center zero) + t*d := by
    have e := map_real_smul g hg (t*(2*(halfPitch q:ℝ))) (axisVector j)
    change f _ - f 0 = _ * g (axisVector j) at e
    rw [ha]
    unfold d
    linarith only [e]
  obtain ⟨m,h⟩ := bracket (f (center zero)) d r nd
  have iv := period_values large odd hc j m
  rw [val,val] at iv
  exact iv h

end Chair.Network
