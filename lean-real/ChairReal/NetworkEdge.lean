import ChairReal.NetworkVolume
import ChairReal.LatticeGroup

/-!
# The singular edge of the edited polycube

The four cubes in §9 share a vertical edge at distance 3q and q from
the two lower coordinate planes of the unedited box. Decode their
addresses inside the first cell of the all-negative node, then check
the mask and the positions of all edits. In the open box around the
edge the Euclidean frontier consists of two intersecting planes.
-/

noncomputable section
namespace Chair.Network
open Chair.Dissection Chair.Rotations

variable {q : ℕ}

/-- The lower corners in §9, in the same coordinates as `chair`. -/
def edgeCorner (q : ℕ) (i j : Fin 2) : Vec :=
  ⟨-2 * halfPitch q + 3 * (q : ℤ) - 1 + i.val,
   -2 * halfPitch q + q - 1 + j.val,
   -2 * halfPitch q + 2 * (q : ℤ) + radius q + 1⟩

private def corner (q : ℕ) (b u : Vec) : Vec :=
  add (scale (-2 * halfPitch q) ones) (add (scale q b) u)

/-- The first cell has unpacked index zero along all three coordinates.
No different node, block or unit index produces any of its voxels. -/
private theorem first_digit [NeZero q] (odd : (q : ℤ) = 2 * radius q + 1)
    {v b c w : ℤ} {k u : ZMod q} (hv : v = -1 ∨ v = 1)
    (hb : 0 ≤ b ∧ b < 6) (hc : 0 ≤ c ∧ c < 6) (hw : 0 ≤ w ∧ w < q)
    (e : lower q v k.val b u.val = -2 * halfPitch q * 1 + (q * c + w)) :
    (k.val : ℤ) = 0 ∧ b = c ∧ (u.val : ℤ) = w := by
  have pos : (0 : ℤ) < q := by exact_mod_cast NeZero.pos q
  have hu := ZMod.val_lt u
  have toDigits (m : ℤ) (eq : (u.val : ℤ) + q * m = q * c + w) :
      m = c ∧ (u.val : ℤ) = w := by
    have f := (Int.ediv_emod_unique (q := m) (r := u.val) pos).mpr ⟨eq,by omega⟩
    have g := (Int.ediv_emod_unique (q := c) (r := w) (a := q * c + w) pos).mpr
      ⟨add_comm ..,hw⟩
    exact ⟨f.1.symm.trans g.1,f.2.symm.trans g.2⟩
  rw [low_eq odd] at e
  rcases hv with rfl|rfl
  · have h := toDigits (6*k.val+b) (by linarith only [e])
    omega
  · unfold halfPitch at e
    have h := toDigits (6*(q:ℤ)+6*k.val+b) (by linarith only [e])
    omega

private theorem first_cell [NeZero q] (odd : (q : ℤ) = 2 * radius q + 1)
    {b u : Vec} (hb : b ∈ blocks) (hu : Inside q u) :
    corner q b u ∈ bare q ↔ Occupied q (scale (-radius q) ones) b u := by
  constructor
  · intro h
    obtain ⟨⟨v,k,c,w⟩,m,e⟩ := Finset.mem_image.mp h
    obtain ⟨hv,packed'⟩ := Finset.mem_product.mp m
    have signs : ∀ v ∈ V, (v.x = -1 ∨ v.x = 1) ∧
        (v.y = -1 ∨ v.y = 1) ∧ (v.z = -1 ∨ v.z = 1) := by decide +kernel
    obtain ⟨vx,vy,vz⟩ := signs v (List.mem_toFinset.mp hv)
    have inC := block_digits c.property
    have inB := block_digits (List.mem_toFinset.mpr hb)
    obtain ⟨kx,bx,ux⟩ := first_digit (k := k.1) (u := w.1)
      odd vx inC.1 inB.1 hu.1 (congrArg Vec.x e)
    obtain ⟨ky,by',uy⟩ := first_digit (k := k.2.1) (u := w.2.1)
      odd vy inC.2.1 inB.2.1 hu.2.1 (congrArg Vec.y e)
    obtain ⟨kz,bz,uz⟩ := first_digit (k := k.2.2) (u := w.2.2)
      odd vz inC.2.2 inB.2.2 hu.2.2 (congrArg Vec.z e)
    have kk : cellIndex k = scale (-radius q) ones := by
      simp [cellIndex,scale,sub,unpack,ones,kx,ky,kz]
    have bb : c.val = b := (Vec.mk.injEq ..).mpr ⟨bx,by',bz⟩
    have uu : unpack w = u := (Vec.mk.injEq ..).mpr ⟨ux,uy,uz⟩
    have o : Occupied q (cellIndex k) c.val (unpack w) := (Finset.mem_filter.mp packed').2
    rwa [kk,bb,uu] at o
  · intro o
    obtain ⟨w,rfl⟩ := unpack_surjective u hu
    let v : Vec := ⟨-1,-1,-1⟩
    let c : ↥blocks.toFinset := ⟨b,List.mem_toFinset.mpr hb⟩
    have kk : cellIndex (0 : Triple q) = scale (-radius q) ones := by
      simp [cellIndex,sub,scale,unpack,ones]
    have pk : ((0 : Triple q),c,w) ∈ packed q := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
      change Occupied q (cellIndex (0 : Triple q)) b (unpack w)
      rwa [kk]
    refine Finset.mem_image.mpr ⟨(v,0,c,w),Finset.mem_product.mpr
      ⟨List.mem_toFinset.mpr (show v ∈ V by decide),pk⟩,?_⟩
    simp [unedited,v,c,lowerCorner,low_eq odd,unpack,corner,scale,ones,add]
    constructor
    · ring
    constructor <;> ring

private def edgeBlock (i j : Fin 2) : Vec := ⟨2 + i.val,j.val,2⟩

private def edgeUnit (q : ℕ) (i j : Fin 2) : Vec :=
  ⟨((q : ℤ) - 1) * (1 - i.val), ((q : ℤ) - 1) * (1 - j.val),radius q + 1⟩

private theorem edge_address (q : ℕ) (i j : Fin 2) :
    edgeCorner q i j = corner q (edgeBlock i j) (edgeUnit q i j) := by
  simp only [edgeCorner,corner,add,scale,ones,edgeBlock,edgeUnit,Vec.mk.injEq]
  constructor
  · ring
  constructor <;> ring

private theorem edge_mask (hq : 1 < q) (odd : (q : ℤ) = 2 * radius q + 1) (i j : Fin 2) :
    Occupied q (scale (-radius q) ones) (edgeBlock i j) (edgeUnit q i j) ↔ i ≠ j := by
  have table : ∀ i j : Fin 2,
      weight (edgeBlock i j) = ⟨2 * (i.val : ℤ) - 1,-1,-1⟩ ∧
      mode (edgeBlock i j) = (if j = 0 then -1 else if i = 0 then 3 else 1) := by
    decide +kernel
  obtain ⟨w,m⟩ := table i j
  unfold Occupied target
  rw [w,m]
  have two : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
  rcases two i with rfl|rfl <;> rcases two j with rfl|rfl <;>
    simp [dot,scale,ones,edgeBlock,edgeUnit,coord]
  · intro d
    have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs d (by omega)
    omega
  · exact ⟨1,by omega⟩
  · exact ⟨0,by omega⟩
  · intro d
    have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs d (by omega)
    omega

/-- The x-coordinate lies strictly between the possible edit layers
at −p and −p/2, both for pegs and for sockets. -/
theorem edge_away_from_edits (hq : 1 < q) (i j : Fin 2) (out : Bool) :
    edgeCorner q i j ∉ edits q out := by
  intro he
  obtain ⟨code,hc,e⟩ := Finset.mem_image.mp he
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hc)
  have hx := ((transfer_data.2 out).2 a ha).1.1
  have eq : halfPitch q * (add a.v a.n).x + (a.deltaLow out).x =
      -2 * halfPitch q + 3 * (q : ℤ) - 1 + i.val := congrArg Vec.x e
  have large : 3 * (q : ℤ) + 2 < halfPitch q := by
    have q2 : (2 : ℤ) ≤ q := by omega
    unfold halfPitch
    nlinarith
  have pos : 0 ≤ halfPitch q := by omega
  rcases le_or_gt (add a.v a.n).x (-2) with lo|hi
  · have h := mul_le_mul_of_nonneg_left lo pos
    linarith
  · have h := mul_le_mul_of_nonneg_left (show -1 ≤ (add a.v a.n).x by omega) pos
    have : (i.val : ℤ) ≤ 1 := by omega
    linarith

/-- Local membership requires only odd q greater than one. -/
theorem edge_quadrant [NeZero q] (hq : 1 < q) (odd : (q : ℤ) = 2 * radius q + 1)
    (i j : Fin 2) : edgeCorner q i j ∈ chair q ↔ i ≠ j := by
  have blocks_mem : ∀ i j : Fin 2, edgeBlock i j ∈ blocks := by decide +kernel
  have inside (k : Fin 2) : 0 ≤ ((q : ℤ)-1) * (1 - k.val) ∧
      ((q : ℤ)-1) * (1 - k.val) < q := by
    rcases (show k = 0 ∨ k = 1 by omega) with rfl|rfl <;> simp <;> omega
  have hu : Inside q (edgeUnit q i j) := ⟨inside i,inside j,by dsimp [edgeUnit]; omega⟩
  simp only [chair,Finset.mem_union,Finset.mem_sdiff,edge_away_from_edits hq,not_false_eq_true,
    and_true,or_false]
  rw [edge_address,first_cell odd (blocks_mem i j) hu,edge_mask hq odd]

/-- The four incident voxels of the common edge, in the order 00, 10,
01, 11 in §9. Exactly the opposite quadrants 10 and 01 are occupied. -/
theorem singular_edge [NeZero q] (hq : 1 < q) (cop : q.Coprime 210) :
    edgeCorner q 0 0 ∉ chair q ∧ edgeCorner q 1 0 ∈ chair q ∧
    edgeCorner q 0 1 ∈ chair q ∧ edgeCorner q 1 1 ∉ chair q := by
  have odd : (q : ℤ) = 2 * radius q + 1 := by
    obtain ⟨a,ha⟩ := Offsets.admissible_odd (q := q) (by simpa using cop)
    unfold radius
    omega
  simp [edge_quadrant hq odd]

open Chair.Spatial.RealSpace Chair.Lattice Set

/-- Open rectangle around the vertical unit edge starting at e, with the
two horizontal end planes omitted. -/
def edgeBox (e : Vec) : Set E3 :=
  {x | x 0 ∈ Ioo ((e.x : ℝ)-1) (e.x+1) ∧ x 1 ∈ Ioo ((e.y : ℝ)-1) (e.y+1) ∧
    x 2 ∈ Ioo (e.z : ℝ) (e.z+1)}

private theorem bounds {a b : ℤ} {x : ℝ} (h : x ∈ Ioo ((a : ℝ)-1) (a+1))
    (m : (b : ℝ) ≤ x ∧ x ≤ (b : ℝ)+1) : b = a-1 ∨ b = a := by
  have upper : b < a+1 := by
    apply Int.cast_lt (R := ℝ) |>.mp
    rw [Int.cast_add,Int.cast_one]
    exact m.1.trans_lt h.2
  have lower : a-1 < b+1 := by
    apply Int.cast_lt (R := ℝ) |>.mp
    rw [Int.cast_sub,Int.cast_add,Int.cast_one]
    exact h.1.trans_le m.2
  omega

private theorem local_form {e : Vec} {S : Set Vec}
    (sw : (⟨e.x-1,e.y-1,e.z⟩ : Vec) ∉ S) (se : (⟨e.x,e.y-1,e.z⟩ : Vec) ∈ S)
    (nw : (⟨e.x-1,e.y,e.z⟩ : Vec) ∈ S) (ne : e ∉ S)
    {x : E3} (hx : x ∈ edgeBox e) :
    x ∈ solid S ↔ (x 0 - e.x) * (x 1 - e.y) ≤ 0 := by
  obtain ⟨h₀,h₁,h₂⟩ := hx
  have cube (v : Vec) : x ∈ voxel v ↔
      ((v.x : ℝ) ≤ x 0 ∧ x 0 ≤ v.x+1) ∧ ((v.y : ℝ) ≤ x 1 ∧ x 1 ≤ v.y+1) ∧
        (v.z : ℝ) ≤ x 2 ∧ x 2 ≤ v.z+1 := by
    refine ⟨fun h => ⟨h 0,h 1,h 2⟩,fun h i => ?_⟩
    fin_cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2
  rw [mul_nonpos_iff]
  constructor
  · rintro ⟨⟨a,b,c⟩,m,hit⟩
    obtain ⟨ha,hb,hc⟩ := (cube _).mp hit
    dsimp only at ha hb hc
    have ce : c = e.z := by
      have h : e.z < c+1 := by
        apply Int.cast_lt (R := ℝ) |>.mp
        rw [Int.cast_add,Int.cast_one]
        exact h₂.1.trans_le hc.2
      have d := bounds (a := e.z) ⟨by linarith [h₂.1],h₂.2⟩ hc
      omega
    subst c
    rcases bounds h₀ ha with rfl|rfl <;> rcases bounds h₁ hb with rfl|rfl
    · exact (sw m).elim
    · right
      rw [Int.cast_sub,Int.cast_one] at ha
      constructor <;> linarith
    · left
      rw [Int.cast_sub,Int.cast_one] at hb
      constructor <;> linarith
    · exact (ne m).elim
  · obtain ⟨l₀,u₀⟩ := h₀
    obtain ⟨l₁,u₁⟩ := h₁
    obtain ⟨l₂,u₂⟩ := h₂
    rintro (⟨h,k⟩|⟨h,k⟩)
    · exact ⟨_,se,(cube _).mpr (by simp only [Int.cast_sub,Int.cast_one]; exact
        ⟨⟨by linarith,u₀.le⟩,⟨l₁.le,by linarith⟩,l₂.le,u₂.le⟩)⟩
    · exact ⟨_,nw,(cube _).mpr (by simp only [Int.cast_sub,Int.cast_one]; exact
        ⟨⟨l₀.le,by linarith⟩,⟨by linarith,u₁.le⟩,l₂.le,u₂.le⟩)⟩

/-- In real space the solid consists locally of two opposite closed
quadrants, sharing the edge itself. -/
theorem edge_form [NeZero q] (hq : 1 < q) (cop : q.Coprime 210) {x : E3}
    (hx : x ∈ edgeBox (edgeCorner q 1 1)) :
    let e := edgeCorner q 1 1
    x ∈ solid ↑(chair q) ↔ (x 0 - e.x) * (x 1 - e.y) ≤ 0 := by
  obtain ⟨sw,se,nw,ne⟩ := singular_edge hq cop
  refine local_form ?_ ?_ ?_ ne hx
  · simpa [edgeCorner] using sw
  · simpa [edgeCorner] using se
  · simpa [edgeCorner] using nw

private theorem local_boundary (e : Vec) (S : Set E3)
    (form : ∀ y ∈ edgeBox e, y ∈ S ↔ (y 0 - e.x) * (y 1 - e.y) ≤ 0)
    {x : E3} (hx : x ∈ edgeBox e) :
    x ∈ frontier S ↔ x 0 = e.x ∨ x 1 = e.y := by
  let f (y : E3) := (y 0 - e.x) * (y 1 - e.y)
  have c (i : Fin 3) : Continuous fun y : E3 => y i :=
    (continuous_apply i).comp euclid.symm.continuous
  have op : IsOpen (edgeBox e) :=
    (isOpen_Ioo.preimage (c 0)).inter
      ((isOpen_Ioo.preimage (c 1)).inter (isOpen_Ioo.preimage (c 2)))
  have cf : Continuous f := ((c 0).sub continuous_const).mul ((c 1).sub continuous_const)
  have zeros : f x = 0 ↔ x 0 = e.x ∨ x 1 = e.y := by
    simp [f,mul_eq_zero,sub_eq_zero]
  rw [← zeros,frontier_eq_closure_inter_closure]
  constructor
  · rintro ⟨h,k⟩
    apply le_antisymm
    · by_contra! bad
      obtain ⟨y,⟨hy,pos⟩,mem⟩ := mem_closure_iff.mp h _
        (op.inter (isOpen_lt continuous_const cf)) ⟨hx,bad⟩
      exact not_lt_of_ge ((form y hy).mp mem) pos
    · by_contra! bad
      obtain ⟨y,⟨hy,neg⟩,out⟩ := mem_closure_iff.mp k _
        (op.inter (isOpen_lt cf continuous_const)) ⟨hx,bad⟩
      exact out ((form y hy).mpr (le_of_lt neg))
  · intro atZero
    rw [closure_compl]
    refine ⟨subset_closure ((form x hx).mpr atZero.le),?_⟩
    intro inside
    let g := fun t : ℝ => x + euclid (fun _ => t)
    have cg : Continuous g :=
      continuous_const.add (euclid.continuous.comp (continuous_pi fun _ => continuous_id))
    have mem : (0 : ℝ) ∈ g ⁻¹' (interior S ∩ edgeBox e) := by
      change x + euclid 0 ∈ interior S ∩ edgeBox e
      rw [map_zero,add_zero]
      exact ⟨inside,hx⟩
    obtain ⟨ε,pos,ball⟩ := Metric.isOpen_iff.mp
      ((isOpen_interior.inter op).preimage cg) 0 mem
    have pert (t : ℝ) (h : |t| < ε) :
        (x 0 + t - e.x) * (x 1 + t - e.y) ≤ 0 := by
      have b : t ∈ Metric.ball (0 : ℝ) ε := by
        rwa [Metric.mem_ball,Real.dist_eq,sub_zero]
      obtain ⟨ih,bh⟩ := ball b
      exact (form (g t) bh).mp (interior_subset ih)
    have small : |ε/2| < ε := by rw [abs_of_pos (half_pos pos)]; exact half_lt_self pos
    dsimp only [f] at atZero
    linarith only [atZero,pert _ small,pert (-(ε/2)) (by rw [abs_neg]; exact small),mul_pos pos pos]

/-- The actual Euclidean frontier through the edge is the union of
two crossing vertical planes inside the open box. -/
theorem edge_frontier [NeZero q] (hq : 1 < q) (cop : q.Coprime 210) {x : E3}
    (hx : x ∈ edgeBox (edgeCorner q 1 1)) :
    let e := edgeCorner q 1 1
    x ∈ frontier (solid ↑(chair q)) ↔ x 0 = e.x ∨ x 1 = e.y :=
  local_boundary _ _ (fun _ => edge_form hq cop) hx

end Chair.Network
