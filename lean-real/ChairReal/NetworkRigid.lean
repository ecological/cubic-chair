import ChairReal.NetworkNodes
import ChairReal.GroupBridge

/-!
# Intrinsic rigidity of the edited network chair

First recover the coordinate axes of a solid made of closed lattice
voxels. A coordinate maximum of an affine functional on a voxel pins
every coordinate with a nonzero coefficient to an integer. On a full
extreme face, moving by half a unit in either tangential direction then
leaves each pinned coordinate fixed. This recovers a signed permutation,
even when the initial isometry need not preserve the lattice or its hand.

For Q_q the six extreme faces are attained by depth-two pegs. The outer
peg positions distinguish all signed frames independently of q. Their
doubled centers consist of a multiple of the node pitch and a correction
of absolute value at most three in every coordinate.
-/

noncomputable section
namespace Chair.Network
open Chair.Dissection Chair.Rotations Chair.Census Chair.Spatial
open Chair.Spatial.RealSpace Chair.Orthant Chair.Lattice Set

namespace Rigidity

variable {L : Set Vec} {K : ℝ} {e : E3 ≃ᵢ E3}

/-- The tight bounding cube has center zero. A whole unit square of
the solid lies on each upper face. -/
structure BoxData (L : Set Vec) (K : ℝ) : Prop where
  pos : 0 < K
  bound : ∀ x ∈ solid L, ∀ i, -K ≤ x i ∧ x i ≤ K
  upper : ∀ i, ∃ v ∈ L, gridPoint ℝ v i + 1 = K
  lower : ∀ i, ∃ x ∈ solid L, x i = -K

private theorem upper_point (b : BoxData L K) (i : Fin 3) :
    ∃ x ∈ solid L, x i = K := by
  obtain ⟨v,hv,eq⟩ := b.upper i
  exact ⟨euclid (fun j => gridPoint ℝ v j + 1),⟨v,hv,
    fun _ => ⟨le_add_of_nonneg_right zero_le_one,le_rfl⟩⟩,eq⟩

private theorem diff (e : E3 ≃ᵢ E3) (x y : E3) (i : Fin 3) :
    e x i - e y i = ∑ j, linearMatrix e i j * (x j - y j) :=
  linearMatrix_sub e (euclid.symm x) (euclid.symm y) i

private theorem diff_one (e : E3 ≃ᵢ E3) {x y : E3} {j : Fin 3}
    (same : ∀ k, k ≠ j → x k = y k) (i : Fin 3) :
    e x i - e y i = linearMatrix e i j * (x j - y j) := by
  rw [diff, Finset.sum_eq_single j]
  · intro k _ ne
    rw [same k ne,sub_self,mul_zero]
  · simp

private theorem coeff_bound (e : E3 ≃ᵢ E3) (i j : Fin 3) :
    -1 ≤ linearMatrix e i j ∧ linearMatrix e i j ≤ 1 := by
  obtain ⟨s,rfl⟩ := placement_bijective.2 e
  rw [linearMatrix_placement]
  exact s.entry_bound j i

private def change (x : E3) (i : Fin 3) (t : ℝ) : E3 :=
  euclid (fun j => if j = i then t else x j)

private theorem change_self (x : E3) (i : Fin 3) (t : ℝ) : change x i t i = t :=
  if_pos rfl

private theorem change_other (x : E3) (i : Fin 3) (t : ℝ) (j : Fin 3) (ne : j ≠ i) :
    change x i t j = x j := if_neg ne

private theorem change_mem {x : E3} {v : Vec} (hx : x ∈ voxel v) {j : Fin 3} {t : ℝ}
    (ht : gridPoint ℝ v j ≤ t ∧ t ≤ gridPoint ℝ v j + 1) :
    change x j t ∈ voxel v := by
  intro k
  by_cases h : k = j
  · subst k
    rw [change_self]
    exact ht
  · rw [change_other _ _ _ _ h]
    exact hx k

private theorem at_max (b : BoxData L K) (h : e '' solid L = solid L)
    {x : E3} (hx : x ∈ solid L) {i j : Fin 3}
    (top : e x i = K) (active : linearMatrix e i j ≠ 0) :
    ∃ n : ℤ, x j = n := by
  obtain ⟨v,hv,hit⟩ := hx
  have step (t : ℝ) (ht : gridPoint ℝ v j ≤ t ∧ t ≤ gridPoint ℝ v j + 1) :
      linearMatrix e i j * (t - x j) ≤ 0 := by
    have mem : e (change x j t) ∈ solid L := h ▸
      (show e (change x j t) ∈ e '' solid L from ⟨_,⟨v,hv,change_mem hit ht⟩,rfl⟩)
    have g := diff_one e (change_other x j t) i
    rw [top,change_self] at g
    exact g ▸ sub_nonpos.mpr (b.bound _ mem i).2
  rcases lt_or_gt_of_ne active with neg | pos
  · refine ⟨component v j,le_antisymm ?_ (hit j).1⟩
    by_contra! lt
    exact (step _ ⟨le_rfl,le_add_of_nonneg_right zero_le_one⟩).not_gt
      (mul_pos_of_neg_of_neg neg (sub_neg.mpr lt))
  · refine ⟨component v j + 1,?_⟩
    rw [Int.cast_add,Int.cast_one]
    refine le_antisymm (hit j).2 ?_
    by_contra! lt
    exact (step _ ⟨le_add_of_nonneg_right zero_le_one,le_rfl⟩).not_gt
      (mul_pos pos (sub_pos.mpr lt))

private theorem tangent_zero (b : BoxData L K) (h : e '' solid L = solid L)
    {i j : Fin 3} (active : linearMatrix e i j ≠ 0) (k : Fin 3) (ne : k ≠ i) :
    linearMatrix e.symm j k = 0 := by
  obtain ⟨v,hv,eq⟩ := b.upper i
  let x := euclid (fun l => gridPoint ℝ v l + 1)
  let t := gridPoint ℝ v k + 1/2
  let y := change x k t
  have hit : x ∈ voxel v := fun _ => ⟨le_add_of_nonneg_right zero_le_one,le_rfl⟩
  have yhit : y ∈ voxel v := change_mem hit (by unfold t; constructor <;> linarith)
  have pin (z : E3) (hz : z ∈ voxel v) (top : z i = K) : ∃ n : ℤ, e.symm z j = n := by
    have m : z ∈ e '' solid L := by rw [h]; exact ⟨v,hv,hz⟩
    obtain ⟨w,hw,rfl⟩ := m
    rw [e.symm_apply_apply]
    exact at_max b h hw top active
  obtain ⟨a,ha⟩ := pin x hit eq
  obtain ⟨c,hc⟩ := pin y yhit ((change_other x k t i ne.symm).trans eq)
  have d := diff_one e.symm (change_other x k t) j
  rw [show change x k t = y from rfl,hc,ha,
    show y k - x k = -(1/2 : ℝ) by
      rw [show y = change x k t from rfl,change_self]
      change gridPoint ℝ v k + 1/2 - (gridPoint ℝ v k + 1) = _
      ring] at d
  obtain ⟨lo,hi⟩ := coeff_bound e.symm j k
  have lower : a < c + 1 := by
    apply (Int.cast_lt (R := ℝ)).mp
    push_cast
    linarith
  have upper : c < a + 1 := by
    apply (Int.cast_lt (R := ℝ)).mp
    push_cast
    linarith
  rw [show a = c by omega] at d
  linarith

private theorem nonzero (b : BoxData L K) (h : e '' solid L = solid L) (i : Fin 3) :
    ∃ j, linearMatrix e i j ≠ 0 := by
  obtain ⟨x,hx,top⟩ := upper_point b i
  obtain ⟨y,hy,bot⟩ := b.lower i
  rw [← h] at hx hy
  obtain ⟨u,_,rfl⟩ := hx
  obtain ⟨v,_,rfl⟩ := hy
  by_contra! zero
  have eq := diff e u v i
  simp only [top,bot,zero,zero_mul,Finset.sum_const_zero] at eq
  linarith [b.pos]

private theorem signed_scalar {a c : ℝ} (pos : 0 < K)
    (bounds : -K ≤ c + a*K ∧ c + a*K ≤ K)
    (bounds' : -K ≤ c + a*(-K) ∧ c + a*(-K) ≤ K)
    (hi : ∃ t, (-K ≤ t ∧ t ≤ K) ∧ c + a*t = K)
    (lo : ∃ t, (-K ≤ t ∧ t ≤ K) ∧ c + a*t = -K) :
    c = 0 ∧ (a = 1 ∨ a = -1) := by
  obtain ⟨x,⟨lx,hx⟩,ex⟩ := hi
  obtain ⟨y,⟨ly,hy⟩,ey⟩ := lo
  rcases le_total 0 a with ha | ha
  · have u := mul_le_mul_of_nonneg_left hx ha
    have v := mul_le_mul_of_nonneg_left ly ha
    refine ⟨by linarith,Or.inl (mul_right_cancel₀ pos.ne' ?_)⟩
    linarith
  · have u := mul_le_mul_of_nonpos_left lx ha
    have v := mul_le_mul_of_nonpos_left hy ha
    refine ⟨by linarith,Or.inr (mul_right_cancel₀ pos.ne' ?_)⟩
    linarith

private theorem one_axis (b : BoxData L K) (h : e '' solid L = solid L) (i : Fin 3) :
    ∃ j : Fin 3, ∃ s : Bool, ∀ x : E3, e.symm x j = if s then -x i else x i := by
  obtain ⟨j,active⟩ := nonzero b h i
  let c := e.symm 0 j
  let a := linearMatrix e.symm j i
  have lin (x : E3) : e.symm x j = c + a*x i := by
    have m := diff e.symm x 0 j
    rw [Finset.sum_eq_single i] at m
    · simp only [PiLp.zero_apply,sub_zero] at m
      exact (sub_eq_iff_eq_add'.mp m)
    · intro k _ ne
      rw [tangent_zero b h active k ne,zero_mul]
    · simp
  have bounded (x : E3) (hx : x ∈ solid L) : -K ≤ c + a*x i ∧ c + a*x i ≤ K := by
    rw [← lin]
    rw [← h] at hx
    obtain ⟨u,hu,rfl⟩ := hx
    rw [e.symm_apply_apply]
    exact b.bound u hu j
  have attained (x : E3) (hx : x ∈ solid L) :
      ∃ t, (-K ≤ t ∧ t ≤ K) ∧ c + a*t = x j := by
    have ex : e x ∈ solid L := by rw [← h]; exact ⟨x,hx,rfl⟩
    exact ⟨_,b.bound _ ex i,by rw [← lin,e.symm_apply_apply]⟩
  obtain ⟨x,hx,top⟩ := upper_point b i
  obtain ⟨y,hy,bot⟩ := b.lower i
  obtain ⟨u,hu,hi⟩ := upper_point b j
  obtain ⟨v,hv,lo⟩ := b.lower j
  obtain ⟨hc,ha⟩ := signed_scalar (a := a) (c := c) b.pos
    (top ▸ bounded x hx) (bot ▸ bounded y hy) (hi ▸ attained u hu) (lo ▸ attained v hv)
  rcases ha with ha | ha
  · exact ⟨j,false,fun x => by rw [lin,hc,ha]; simp⟩
  · exact ⟨j,true,fun x => by rw [lin,hc,ha]; simp⟩

private theorem axis_code : ∀ r ∈ allFrames, ∀ i j : Fin 3, ∀ f : Bool,
    component (act r (axial i)) j =
      (if f then -component (axial i) i else component (axial i) i) →
    poseAxis r i = j ∧ poseFlip r i = f := by
  decide +kernel

/-- The ambient motion, including its translation part, is determined
by a signed permutation fixing the origin. -/
theorem signed_frame (b : BoxData L K) (h : e '' solid L = solid L) :
    ∃ r ∈ allFrames, ∀ x : E3, ∀ i, e.symm x (poseAxis r i) =
      if poseFlip r i then -x i else x i := by
  choose j f map using one_axis b h
  have inj : Function.Injective j := by
    intro i k eq
    by_contra ne
    let x := euclid (fun a => if a = i then 1 else 0)
    have z : x k = 0 := if_neg (Ne.symm ne)
    have u : x i = 1 := if_pos rfl
    have d := (map i x).symm.trans ((congrArg (fun l => e.symm x l) eq).trans (map k x))
    rw [z,u] at d
    split_ifs at d <;> norm_num at d
  obtain ⟨r,hr,code⟩ := encode_frame j inj f
  refine ⟨r,hr,fun x i => ?_⟩
  obtain ⟨ax,fl⟩ := axis_code r hr i (j i) (f i)
    (code i _ (List.mem_append_right _ (axial_normal i)))
  rw [ax,fl]
  exact map i x

private theorem dbl_component (v : Vec) (i : Fin 3) :
    component (dbl v) i = 2 * component v i + 1 := by
  fin_cases i <;> simp [component,dbl,twice,add,ones] <;> omega

private theorem center_action {r : Vec} (hr : r ∈ allFrames)
    (h : e '' solid L = solid L)
    (frame : ∀ x : E3, ∀ i, e.symm x (poseAxis r i) =
      if poseFlip r i then -x i else x i)
    {v : Vec} (hv : v ∈ L) : ∃ w ∈ L, dbl w = act r (dbl v) := by
  have hit : center v ∈ e '' solid L := by rw [h,center_mem]; exact hv
  have inv : e.symm (center v) ∈ solid L := by
    obtain ⟨x,hx,eq⟩ := hit
    rwa [← eq,e.symm_apply_apply]
  obtain ⟨w,hw,inside⟩ := inv
  refine ⟨w,hw,?_⟩
  have each (j : Fin 3) : component (dbl w) j = component (act r (dbl v)) j := by
    obtain ⟨i,rfl⟩ := (signedRows r hr).1 j
    obtain ⟨lo,hi⟩ := inside (poseAxis r i)
    rw [frame] at lo hi
    have mid : center v i = (component v i : ℝ) + 1/2 := rfl
    rw [mid,gridPoint] at lo hi
    rw [signedCoord hr, dbl_component,dbl_component]
    cases f : poseFlip r i <;> simp [f] at lo hi ⊢
    · have lt : component w (poseAxis r i) < component v i + 1 := by
        apply (Int.cast_lt (R := ℝ)).mp
        push_cast
        linarith
      have gt : component v i < component w (poseAxis r i) + 1 := by
        apply (Int.cast_lt (R := ℝ)).mp
        push_cast
        linarith
      omega
    · have lt : component w (poseAxis r i) < -component v i := by
        apply (Int.cast_lt (R := ℝ)).mp
        push_cast
        linarith
      have gt : -component v i < component w (poseAxis r i) + 2 := by
        apply (Int.cast_lt (R := ℝ)).mp
        push_cast
        linarith
      omega
  exact (Vec.mk.injEq ..).mpr ⟨each 0,each 1,each 2⟩

variable {q : ℕ} [NeZero q]

omit [NeZero q] in
private theorem pitch_pos (hq : 1 < q) : 4 ≤ halfPitch q := by
  have : (2:ℤ) ≤ q := by omega
  unfold halfPitch
  nlinarith

private theorem bare_bound (odd : (q : ℤ) = 2*radius q + 1) {z : Vec} (hz : z ∈ bare q)
    (i : Fin 3) :
    -(2*halfPitch q) ≤ component z i ∧ component z i < 2*halfPitch q := by
  obtain ⟨⟨v,k,b,u⟩,hm,rfl⟩ := Finset.mem_image.mp hz
  have hv := List.mem_toFinset.mp (Finset.mem_product.mp hm).1
  have vp : ∀ w ∈ V, (-1 ≤ w.x ∧ w.x ≤ 1) ∧ (-1 ≤ w.y ∧ w.y ≤ 1) ∧
      (-1 ≤ w.z ∧ w.z ≤ 1) := by decide +kernel
  have hb := block_digits b.property
  have bound (w a c t : ℤ) (hw : -1 ≤ w ∧ w ≤ 1) (ha : 0 ≤ a ∧ a < q)
      (hc : 0 ≤ c ∧ c < 6) (ht : 0 ≤ t ∧ t < q) :
      -(2*halfPitch q) ≤ lower q w a c t ∧ lower q w a c t < 2*halfPitch q := by
    rw [low_eq odd]
    have nn : 0 ≤ halfPitch q := by unfold halfPitch; positivity
    have lo := mul_le_mul_of_nonneg_left hw.1 nn
    have hi := mul_le_mul_of_nonneg_left hw.2 nn
    have lo' : 0 ≤ (q : ℤ) * (6*a+c) := mul_nonneg (by omega) (by omega)
    have hi' := mul_le_mul_of_nonneg_left (show 6*a+c ≤ 6*(q : ℤ)-1 by omega)
      (show (0 : ℤ) ≤ q by omega)
    unfold halfPitch at *
    constructor <;> linarith
  have hk := inside_unpack k
  have hu := inside_unpack u
  fin_cases i
  · exact bound _ _ _ _ (vp _ hv).1 hk.1 hb.1 hu.1
  · exact bound _ _ _ _ (vp _ hv).2.1 hk.2.1 hb.2.1 hu.2.1
  · exact bound _ _ _ _ (vp _ hv).2.2 hk.2.2 hb.2.2 hu.2.2

private def peg (q : ℕ) (a : Transfer) : Vec := atPort q (a.code true)
private def panel (a : Transfer) : Vec := add a.v a.n

omit [NeZero q] in
private theorem peg_component (a : Transfer) (i : Fin 3) :
    component (peg q a) i = halfPitch q * component (panel a) i +
      component (a.deltaLow true) i := by
  fin_cases i <;> rfl

private theorem peg_mem (a : Transfer) (ha : a ∈ transfers) : peg q a ∈ chair q := by
  exact Finset.mem_union.mpr (.inr (Finset.mem_image.mpr ⟨_,List.mem_toFinset.mpr
    (List.mem_map.mpr ⟨a,ha,rfl⟩),rfl⟩))

private theorem bare_or_peg {z : Vec} (hz : z ∈ chair q) :
    z ∈ bare q ∨ ∃ a ∈ transfers, z = peg q a := by
  rcases Finset.mem_union.mp hz with m | m
  · exact .inl (Finset.mem_sdiff.mp m).1
  · obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp m
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hc)
    exact .inr ⟨a,ha,rfl⟩

private theorem peg_table :
    ∀ a ∈ transfers, ∀ i : Fin 3,
      (-2 ≤ component (panel a) i ∧ component (panel a) i ≤ 2) ∧
      (-2 ≤ component (a.deltaLow true) i ∧ component (a.deltaLow true) i ≤ 1) ∧
      (-3 ≤ component a.delta i ∧ component a.delta i ≤ 3) := by
  decide +kernel

private theorem extreme :
    ∀ i : Fin 3,
      (∃ a ∈ transfers, component (panel a) i = 2 ∧ component (a.deltaLow true) i = 1) ∧
      (∃ a ∈ transfers, component (panel a) i = -2 ∧ component (a.deltaLow true) i = -2) := by
  decide +kernel

private def extent (q : ℕ) : ℤ := 2*halfPitch q + 2

private theorem box (hq : 1 < q) (odd : (q : ℤ) = 2*radius q + 1) :
    BoxData ↑(chair q) (extent q) := by
  have nonneg := pitch_pos hq
  constructor
  · exact_mod_cast (show 0 < extent q by unfold extent; omega)
  · rintro x ⟨z,hz,hx⟩ i
    have bounds : -extent q ≤ component z i ∧ component z i + 1 ≤ extent q := by
      unfold extent
      rcases bare_or_peg hz with m | ⟨a,ha,rfl⟩
      · have := bare_bound odd m i
        omega
      · rw [peg_component]
        obtain ⟨⟨lo,hi⟩,⟨a,b⟩,_⟩ := peg_table _ ha i
        have nn : 0 ≤ halfPitch q := by omega
        constructor <;> linarith [mul_le_mul_of_nonneg_left lo nn,mul_le_mul_of_nonneg_left hi nn]
    exact ⟨le_trans (by exact_mod_cast bounds.1 : -(extent q : ℝ) ≤ (component z i : ℝ))
      (hx i).1,le_trans (hx i).2 (by
        rw [gridPoint,← Int.cast_one (R := ℝ),← Int.cast_add]
        exact Int.cast_le.mpr bounds.2)⟩
  · intro i
    obtain ⟨a,ha,u,v⟩ := (extreme i).1
    refine ⟨_,peg_mem a ha,?_⟩
    rw [gridPoint,peg_component,u,v]
    exact_mod_cast (show halfPitch q * 2 + 1 + 1 = extent q by unfold extent; ring)
  · intro i
    obtain ⟨a,ha,u,v⟩ := (extreme i).2
    refine ⟨euclid (gridPoint ℝ (peg q a)),⟨_,peg_mem a ha,fun _ =>
      ⟨le_rfl,le_add_of_nonneg_right zero_le_one⟩⟩,?_⟩
    change gridPoint ℝ (peg q a) i = _
    rw [gridPoint,peg_component,u,v]
    exact_mod_cast (show halfPitch q * (-2) + -2 = -extent q by unfold extent; ring)

private def beyond (c d : Vec) : Prop :=
  ∃ i : Fin 3, (component c i = 2 ∧ 0 < component d i) ∨
    (component c i = -2 ∧ component d i < 0)

private instance (c d : Vec) : Decidable (beyond c d) := by
  unfold beyond
  infer_instance

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
/-- For each wrong frame, one outer peg would have to land on an
unlisted outer peg. Each test concerns only integer codes of the
32 actual peg cubes. -/
private theorem probe_table :
    ∀ r ∈ allFrames, r ≠ identity → ∃ a ∈ transfers,
      beyond (act r (panel a)) (act r a.delta) ∧
      ∀ b ∈ transfers, (act r (panel a),act r a.delta) ≠ (panel b,b.delta) := by
  decide +kernel

private def code (q : ℕ) (c d : Vec) := add (scale (2*halfPitch q) c) d

omit [NeZero q] in
private theorem code_component (c d : Vec) (i : Fin 3) :
    component (code q c d) i = 2*halfPitch q*component c i + component d i := by
  fin_cases i <;> rfl

omit [NeZero q] in
private theorem peg_code {a : Transfer} (ha : a ∈ transfers) :
    dbl (peg q a) = code q (panel a) a.delta := by
  have e : dbl (a.deltaLow true) = a.delta := ((transfer_data.2 true).2 a ha).2
  have each (i : Fin 3) : component (dbl (peg q a)) i =
      component (code q (panel a) a.delta) i := by
    rw [dbl_component,peg_component,code_component,← e,dbl_component]
    ring
  exact (Vec.mk.injEq ..).mpr ⟨each 0,each 1,each 2⟩

omit [NeZero q] in
private theorem component_unique (hq : 1 < q) {c d x y : ℤ}
    (hx : -3 ≤ x ∧ x ≤ 3) (hy : -3 ≤ y ∧ y ≤ 3)
    (eq : 2*halfPitch q*c + x = 2*halfPitch q*d + y) :
    c = d ∧ x = y := by
  have large := pitch_pos hq
  have nn : 0 ≤ 2*halfPitch q := by omega
  rcases lt_trichotomy c d with lt | rfl | lt
  · linarith [mul_le_mul_of_nonneg_left (show c+1 ≤ d by omega) nn]
  · omega
  · linarith [mul_le_mul_of_nonneg_left (show d+1 ≤ c by omega) nn]

omit [NeZero q] in
private theorem code_unique (hq : 1 < q) {r : Vec} (hr : r ∈ allFrames)
    {a b : Transfer} (ha : a ∈ transfers) (hb : b ∈ transfers)
    (eq : code q (act r (panel a)) (act r a.delta) = code q (panel b) b.delta) :
    (act r (panel a),act r a.delta) = (panel b,b.delta) := by
  have each (j : Fin 3) :
      component (act r (panel a)) j = component (panel b) j ∧
      component (act r a.delta) j = component b.delta j := by
    have bound : -3 ≤ component (act r a.delta) j ∧ component (act r a.delta) j ≤ 3 := by
      obtain ⟨i,rfl⟩ := (signedRows _ hr).1 j
      rw [signedCoord hr]
      have := (peg_table a ha i).2.2
      split <;> omega
    apply component_unique hq bound (peg_table b hb j).2.2
    rw [← code_component,← code_component,eq]
  exact Prod.ext ((Vec.mk.injEq ..).mpr ⟨(each 0).1,(each 1).1,(each 2).1⟩)
    ((Vec.mk.injEq ..).mpr ⟨(each 0).2,(each 1).2,(each 2).2⟩)

private theorem outer_peg (odd : (q : ℤ) = 2*radius q + 1)
    {c d w : Vec} (outside : beyond c d) (hw : w ∈ chair q) (eq : dbl w = code q c d) :
    ∃ b ∈ transfers, w = peg q b := by
  rcases bare_or_peg hw with bare | onPeg
  · obtain ⟨i,hi⟩ := outside
    have e := congrArg (fun v => component v i) eq
    change component (dbl w) i = component (code q c d) i at e
    rw [dbl_component,code_component] at e
    have := bare_bound odd bare i
    rcases hi with ⟨a,b⟩ | ⟨a,b⟩ <;> rw [a] at e <;> linarith
  · exact onPeg

theorem rigidity (hq : 1 < q) (odd : (q : ℤ) = 2*radius q + 1)
    (e : E3 ≃ᵢ E3) (h : e '' solid ↑(chair q) = solid ↑(chair q)) : ∀ x, e x = x := by
  obtain ⟨r,hr,frame⟩ := signed_frame (box hq odd) h
  have id : r = identity := by
    by_contra ne
    obtain ⟨a,ha,outside,missing⟩ := probe_table r hr ne
    obtain ⟨w,hw,eq⟩ := center_action hr h frame (peg_mem a ha)
    rw [peg_code ha,code,act_add,act_scale] at eq
    obtain ⟨b,hb,rfl⟩ := outer_peg odd outside hw eq
    exact missing b hb (code_unique hq hr ha hb (eq.symm.trans (peg_code hb)))
  subst r
  intro x
  apply e.symm.injective
  rw [e.symm_apply_apply]
  apply PiLp.ext
  intro i
  have h := frame x i
  rw [(show ∀ j, poseAxis identity j = j by decide) i,
    (show ∀ j, poseFlip identity j = false by decide) i] at h
  exact h.symm

end Rigidity

/-- The unmarked network chair itself has no nonidentity Euclidean
symmetry. Reflections and arbitrary translations are included. -/
theorem chair_rigid {q : ℕ} [NeZero q] (hq : 1 < q) (cop : q.Coprime 210)
    (e : E3 ≃ᵢ E3) (h : e '' solid ↑(chair q) = solid ↑(chair q)) : ∀ x, e x = x := by
  apply Rigidity.rigidity hq _ e h
  obtain ⟨a,ha⟩ := Offsets.admissible_odd (q := q) (by simpa using cop)
  unfold radius
  omega

end Chair.Network
