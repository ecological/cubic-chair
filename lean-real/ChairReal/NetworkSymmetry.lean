import ChairReal.NetworkAlignment
import ChairReal.EuclideanSymmetry

/-!
# Rigidity of the recovered node lattices and logical chair centers

No relation is required between the logical tilings on different networks.
A symmetry is tested on two geometric objects. It must map each node lattice
to a node lattice and preserve the combined set of logical chair centers.
The proof derives the lattice action and rules out translation powers.
-/

noncomputable section
namespace Chair.Network
open Chair.Dissection Chair.Rotations Chair.Offsets Chair.Census
open Chair.Spatial Chair.Spatial.RealSpace Chair.Panels Set

def site (q : ℕ) (a x : Vec) : Vec := add a (scale q x)

def nodes (q : ℕ) (a : Vec) : Set E3 := {p | ∃ x, p = offset q (site q a x)}

/-- Physical location of the logical chair center x as in Proposition 3. -/
def location (q : ℕ) (a x : Vec) : E3 :=
  offset q (site q a x) + euclid (fun _ => 3 * (q : ℝ)^2)

def chairCenters {q : ℕ} (d : Fin q → Vec) (T : Fin q → Pose → Prop) : Set E3 :=
  {p | ∃ i x, HasCenter (T i) x ∧ p = location q (d i) x}

private theorem offset_inj {q : ℕ} (hq : 0 < q) : Function.Injective (offset q) := by
  intro x y eq
  have nz : (6 : ℝ) * q ≠ 0 := by positivity
  have same (a b : ℤ) (h : (6 : ℝ) * q * a = 6 * q * b) : a = b :=
    Int.cast_injective (α := ℝ) (mul_left_cancel₀ nz h)
  have h := congrArg euclid.symm eq
  exact (Vec.mk.injEq ..).mpr ⟨same _ _ (congrFun h 0),same _ _ (congrFun h 1),
    same _ _ (congrFun h 2)⟩

private theorem offset_add (q : ℕ) (x y : Vec) :
    offset q (add x y) = offset q x + offset q y := by
  unfold offset
  rw [← map_add]
  apply congrArg euclid
  funext i
  fin_cases i <;> simp [add,mul_add]

private theorem offset_zero (q : ℕ) : offset q zero = 0 := by
  have e := offset_add q zero zero
  rw [show add zero zero = zero by rfl] at e
  exact add_left_cancel (e.symm.trans (add_zero _).symm)

private theorem distinct {q : ℕ} {d : Fin q → Vec} (hp : Projects d)
    (i j : Fin q) (h : Multiple q (sub (d i) (d j))) : i = j := by
  apply hp ⟨1,0,0⟩ (by decide)
  apply Eq.symm
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
  simpa [Chair.Rotations.dot,sub] using h.1

private theorem site_inj {q : ℕ} (hq : 0 < q) {d : Fin q → Vec} (hp : Projects d)
    {i j : Fin q} {x y : Vec} (eq : site q (d i) x = site q (d j) y) :
    i = j ∧ x = y := by
  have e : (d i).x + (q : ℤ)*x.x = (d j).x + (q : ℤ)*y.x := congrArg Vec.x eq
  have ij : i = j := by
    apply hp ⟨1,0,0⟩ (by decide)
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
    refine ⟨x.x - y.x, ?_⟩
    simp [Chair.Rotations.dot,mul_sub]
    omega
  subst j
  have hn : (q : ℤ) ≠ 0 := by omega
  simp only [site,add,scale,Vec.mk.injEq,add_right_inj,mul_right_inj' hn] at eq
  exact ⟨rfl,(Vec.mk.injEq ..).mpr eq⟩

private theorem locate {q : ℕ} (hq : 0 < q) {d : Fin q → Vec} (hp : Projects d)
    (T : Fin q → Pose → Prop) (i : Fin q) (x : Vec) :
    location q (d i) x ∈ chairCenters d T ↔ HasCenter (T i) x := by
  constructor
  · rintro ⟨j,y,h,eq⟩
    have e := site_inj hq hp (offset_inj hq (add_right_cancel eq))
    rwa [e.1,e.2]
  · exact fun hx => ⟨i,x,hx,rfl⟩

private theorem iteration_period {q : ℕ} {C : Set E3} {t : Vec}
    (h : ∀ x, x ∈ C ↔ x + offset q t ∈ C) (n : ℕ) (x : E3) :
    x ∈ C ↔ x + offset q (scale n t) ∈ C := by
  induction n with
  | zero =>
    rw [show scale (↑(0 : ℕ)) t = zero by simp [scale,zero],offset_zero,add_zero]
  | succ n ih =>
    rw [show scale (↑(n+1 : ℕ)) t = add (scale n t) t by simp [scale,add,add_mul],
      offset_add,← add_assoc]
    exact ih.trans (h _)

/-- A translation in D-units need only preserve the combined center set.
Its q-th power fixes every network separately and descends to a period of
the registered logical tiling on any one of them. -/
theorem centers_no_translation {q : ℕ} (hq : 0 < q) {d : Fin q → Vec} (hp : Projects d)
    {T : Fin q → Pose → Prop} (ht : ∀ i, GridTiling rotations binaryBetween (T i))
    {t : Vec} (period : ∀ x, x ∈ chairCenters d T ↔ x + offset q t ∈ chairCenters d T) :
    t = zero := by
  let i : Fin q := ⟨0,hq⟩
  apply (ht i).no_center_period
  intro x
  rw [← locate hq hp T i, ← locate hq hp T i]
  have e : site q (d i) (add x t) = add (site q (d i) x) (scale q t) := by
    simp [site,scale,add,mul_add,add_assoc]
  have l : location q (d i) (add x t) = location q (d i) x + offset q (scale q t) := by
    rw [location,location,e,offset_add,add_right_comm]
  rw [l]
  exact iteration_period period q _

private theorem point_coord (q : ℕ) (v : Vec) (i : Fin 3) :
    offset q v i = (6 * (q : ℝ)) * component v i := by
  fin_cases i <;> rfl

private theorem affine (e : E3 ≃ᵢ E3) (x : E3) (i : Fin 3) :
    e x i - e 0 i = ∑ j, linearMatrix e i j * x j := by
  have h := linearMatrix_sub e (euclid.symm x) 0 i
  simp only [inCoords,ContinuousLinearEquiv.apply_symm_apply,map_zero,Pi.zero_apply,sub_zero] at h
  exact h

private theorem column (e : E3 ≃ᵢ E3) (q : ℕ) (i j : Fin 3) :
    e (offset q (scale q (axial j))) i - e 0 i = (6 * (q : ℝ) * q) * linearMatrix e i j := by
  rw [affine,Fin.sum_univ_three]
  fin_cases j <;> simp [point_coord,scale,component,axial] <;> ring

private theorem column_of_lattice {q : ℕ} (hq : 0 < q) {e : E3 ≃ᵢ E3} {a : Vec}
    (maps : ∀ x ∈ nodes q zero, e x ∈ nodes q a) (j : Fin 3) :
    ∃ v, ∀ i, linearMatrix e i j = (component v i : ℝ) := by
  have orig : (0 : E3) ∈ nodes q zero := by
    refine ⟨zero,?_⟩
    rw [show site q zero zero = zero by simp [site,zero,scale,add],offset_zero]
  have basis : offset q (scale q (axial j)) ∈ nodes q zero := by
    exact ⟨axial j, by simp [site,zero,add]⟩
  obtain ⟨u,hu⟩ := maps _ orig
  obtain ⟨v,hv⟩ := maps _ basis
  refine ⟨sub v u,?_⟩
  intro i
  have h := (column e q i j).symm
  rw [hv,hu,point_coord,point_coord] at h
  apply mul_left_cancel₀ (by positivity : (6 : ℝ)*q*q ≠ 0)
  rw [h]
  fin_cases i <;> simp [component,site,scale,add,sub] <;> ring

private theorem unit_int (v : Vec) (h : Chair.Rotations.dot v v = 1) : v ∈ normals := by
  have bound (t : ℤ) (h : t*t ≤ 1) : t ∈ ([-1,0,1] : List ℤ) := by
    have lo : -1 ≤ t := by by_contra bad; nlinarith
    have hi : t ≤ 1 := by by_contra bad; nlinarith
    simp; omega
  have check : ∀ x ∈ ([-1,0,1] : List ℤ), ∀ y ∈ ([-1,0,1] : List ℤ),
      ∀ z ∈ ([-1,0,1] : List ℤ), x*x+y*y+z*z = 1 → (⟨x,y,z⟩ : Vec) ∈ normals := by
    decide +kernel
  unfold Chair.Rotations.dot at h
  exact check v.x (bound _ (by nlinarith [sq_nonneg v.y,sq_nonneg v.z]))
    v.y (bound _ (by nlinarith [sq_nonneg v.x,sq_nonneg v.z]))
    v.z (bound _ (by nlinarith [sq_nonneg v.x,sq_nonneg v.y])) h

private theorem unit_column {e : E3 ≃ᵢ E3} {j : Fin 3} {v : Vec}
    (h : ∀ i, linearMatrix e i j = (component v i : ℝ)) : v ∈ normals := by
  obtain ⟨s,rfl⟩ := placement_bijective.2 e
  simp only [linearMatrix_placement] at h
  have hsq := (s.orth j j).trans (if_pos rfl)
  simp only [Chair.Orthant.dot,h] at hsq
  apply unit_int
  unfold Chair.Rotations.dot
  change (v.x : ℝ)*v.x + (v.y : ℝ)*v.y + (v.z : ℝ)*v.z = 1 at hsq
  exact_mod_cast hsq

private def detCols (a b c : Vec) :=
  a.x * (b.y * c.z - b.z * c.y) - b.x * (a.y * c.z - a.z * c.y)
    + c.x * (a.y * b.z - a.z * b.y)

set_option maxHeartbeats 3000000 in
private theorem frame_test : ∀ a ∈ normals, ∀ b ∈ normals, ∀ c ∈ normals,
    detCols a b c = 1 → ∃ r ∈ rotations,
      act r (axial 0) = a ∧ act r (axial 1) = b ∧ act r (axial 2) = c := by
  decide +kernel

private theorem lattice_frame {q : ℕ} (hq : 0 < q) {e : E3 ≃ᵢ E3} (he : Proper e) {a : Vec}
    (maps : ∀ x ∈ nodes q zero, e x ∈ nodes q a) :
    ∃ r ∈ rotations, ∀ i j, linearMatrix e i j = (component (act r (axial j)) i : ℝ) := by
  obtain ⟨x,hx⟩ := column_of_lattice hq maps 0
  obtain ⟨y,hy⟩ := column_of_lattice hq maps 1
  obtain ⟨z,hz⟩ := column_of_lattice hq maps 2
  have hdet : detCols x y z = 1 := by
    have h := he
    rw [Proper,Matrix.det_fin_three] at h
    simp only [hx,hy,hz] at h
    apply Int.cast_injective (α := ℝ)
    simp only [detCols, Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_one]
    simp [component] at h
    rw [← h]
    ring
  obtain ⟨r,hr,rx,ry,rz⟩ := frame_test _ (unit_column hx) _ (unit_column hy) _
    (unit_column hz) hdet
  refine ⟨r,hr,?_⟩
  intro i j
  fin_cases j
  · exact (hx i).trans (congrArg (fun v => (component v i : ℝ)) rx.symm)
  · exact (hy i).trans (congrArg (fun v => (component v i : ℝ)) ry.symm)
  · exact (hz i).trans (congrArg (fun v => (component v i : ℝ)) rz.symm)

private theorem action_on_grid {q : ℕ} {e : E3 ≃ᵢ E3} {r s : Vec}
    (h0 : e 0 = offset q s)
    (h : ∀ i j, linearMatrix e i j = (component (act r (axial j)) i : ℝ))
    (x : Vec) : e (offset q x) = offset q (move r s x) := by
  rw [Rotations.move,offset_add,← h0]
  apply euclid.symm.injective
  funext i
  change e (offset q x) i = offset q (act r x) i + e 0 i
  rw [← sub_eq_iff_eq_add,affine,Fin.sum_univ_three,h,h,h]
  simp only [point_coord]
  have eq := congrFun (gridOnPoints (R := ℝ) ⟨r,zero⟩ x) i
  have neg : component zero i = 0 := by simp [component,zero]
  have az : add zero (act r x) = act r x := by simp [add,zero]
  simp only [gridMotion,gridPoint,neg,Int.cast_zero,zero_add,az] at eq
  rw [← eq]
  ring

private theorem translation_on_grid {q : ℕ} (hq : 0 < q) {e : E3 ≃ᵢ E3} {t : Vec}
    (onGrid : ∀ x, e (offset q x) = offset q (add x t)) (p : E3) :
    e p = p + offset q t := by
  have h0 : e 0 = offset q t := by
    simpa [offset_zero,show add zero t = t by simp [add,zero]] using onGrid zero
  have lin (i j : Fin 3) : linearMatrix e i j = if i = j then (1 : ℝ) else 0 := by
    have h := (column e q i j).symm
    rw [onGrid,offset_add,h0] at h
    change _ = offset q (scale q (axial j)) i + offset q t i - offset q t i at h
    rw [add_sub_cancel_right,point_coord] at h
    apply mul_left_cancel₀ (by positivity : (6 : ℝ)*q*q ≠ 0)
    rw [h]
    fin_cases i <;> fin_cases j <;> simp [scale,axial,component]
  apply euclid.symm.injective
  funext i
  change e p i = p i + offset q t i
  rw [← h0,← sub_eq_iff_eq_add,affine]
  simp [lin]

private def power (e : E3 ≃ᵢ E3) : ℕ → E3 ≃ᵢ E3
  | 0 => IsometryEquiv.refl E3
  | n+1 => (power e n).trans e

private theorem no_translation_power {q : ℕ} (hq : 0 < q) {d : Fin q → Vec} (hp : Projects d)
    {T : Fin q → Pose → Prop} (ht : ∀ i, GridTiling rotations binaryBetween (T i))
    {r s : Vec} {e : E3 ≃ᵢ E3}
    (onGrid : ∀ x, e (offset q x) = offset q (move r s x))
    (stable : ∀ x, x ∈ chairCenters d T ↔ e x ∈ chairCenters d T) :
    NoTranslationPower r s := by
  intro n t pos pure
  have action (m : ℕ) (x : Vec) : power e m (offset q x) = offset q (steps r s m x) := by
    induction m with
    | zero => rfl
    | succ m ih => rw [power,IsometryEquiv.trans_apply,ih,onGrid,steps]
  have eq := translation_on_grid (e := power e n) (t := t) hq (fun x => by rw [action,pure])
  apply centers_no_translation hq hp ht
  intro p
  rw [← eq]
  clear pos pure eq
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [power,IsometryEquiv.trans_apply,← stable]
    exact ih

private def lifts {q : ℕ} (d : Fin q → Vec) (v : Vec) : Prop :=
  ∃ i x, v = site q (d i) x

private theorem enumeration {q : ℕ} {d : Fin q → Vec} (hp : Projects d) :
    Representatives (lifts d) d := by
  refine ⟨fun i => ⟨i,zero,by simp [site,scale,add,zero]⟩, distinct hp, ?_⟩
  rintro _ ⟨i,x,rfl⟩
  refine ⟨i,?_⟩
  simp [Multiple,sub,site,scale,add]

/-- Rigidity in the normalized coordinates of Proposition 3. Properness,
preservation of node lattices and preservation of logical chair centers are
the geometric inputs. No invariance of an individual network, lattice form
of the isometry, or aperiodicity is assumed. -/
theorem network_rigidity {q : ℕ} (hq : 1 < q) {d : Fin q → Vec}
    (base : ∃ i, d i = zero) (tile : Tiles (fun i => translated q (d i)))
    {T : Fin q → Pose → Prop} (ht : ∀ i, GridTiling rotations binaryBetween (T i))
    (e : E3 ≃ᵢ E3) (proper : Proper e)
    (maps : ∀ i, ∃ j, ∀ x ∈ nodes q (d i), e x ∈ nodes q (d j))
    (stable : e '' chairCenters d T = chairCenters d T) :
    ∀ x : E3, e x = x := by
  have pos : 0 < q := by omega
  have hp := (regions_iff_projections pos d).mp tile
  have rep := enumeration hp
  obtain ⟨i₀,h₀⟩ := base
  have orig : lifts d zero := h₀ ▸ rep.1 i₀
  have mapsLift (x) (hx : lifts d x) : ∃ y, lifts d y ∧ e (offset q x) = offset q y := by
    obtain ⟨i,v,hv⟩ := hx
    obtain ⟨j,hj⟩ := maps i
    obtain ⟨u,hu⟩ := hj (offset q x) ⟨v, by rw [hv]⟩
    exact ⟨_,⟨j,u,rfl⟩,hu⟩
  obtain ⟨s,_,es⟩ := mapsLift zero orig
  rw [offset_zero] at es
  obtain ⟨j,hj⟩ := maps i₀
  rw [h₀] at hj
  obtain ⟨r,hr,hmat⟩ := lattice_frame pos proper hj
  have onGrid := action_on_grid es hmat
  have preserves : ∀ x, lifts d x → lifts d (Rotations.move r s x) := by
    intro x hx
    obtain ⟨y,hy,ey⟩ := mapsLift _ hx
    have em := offset_inj pos (ey.symm.trans (onGrid x))
    rwa [← em]
  have centers : ∀ x, x ∈ chairCenters d T ↔ e x ∈ chairCenters d T := by
    intro x
    constructor
    · intro hx
      rw [← stable]
      exact ⟨x, hx, rfl⟩
    · intro hx
      rw [← stable] at hx
      obtain ⟨y,hy,he⟩ := hx
      rwa [← e.injective he]
  obtain ⟨rfl,rfl⟩ := offset_obstruction hq rep ((projects_iff_separates rep).mp hp) orig hr
    preserves (no_translation_power pos hp ht onGrid centers)
  have full := translation_on_grid pos (t := zero) (e := e) fun x => onGrid x
  intro x
  rw [full, offset_zero, add_zero]

private theorem orthogonal_columns {e : E3 ≃ᵢ E3} {j k : Fin 3} (jk : j ≠ k)
    {a b : Vec} (h : ∀ i, linearMatrix e i j = (component a i : ℝ))
    (g : ∀ i, linearMatrix e i k = (component b i : ℝ)) : Chair.Rotations.dot a b = 0 := by
  obtain ⟨s,rfl⟩ := placement_bijective.2 e
  simp only [linearMatrix_placement] at h g
  have hab := (s.orth j k).trans (if_neg jk)
  simp only [Chair.Orthant.dot,h,g] at hab
  unfold Chair.Rotations.dot
  change (a.x : ℝ)*b.x + (a.y : ℝ)*b.y + (a.z : ℝ)*b.z = 0 at hab
  exact_mod_cast hab

-- An interior point of sheet 012 at the origin node. Its image under any
-- improper signed permutation misses the occupied sheet in the target block.
private def probe (q : ℕ) : E3 := euclid ![-3*(q : ℝ)+1/2,-2*(q : ℝ)+1/2,-1/2]

-- If x,y,z are the three columns, d records the high/low corner choices
-- of the image unit cube and b is its block.
private def probeCorner (x y z : Vec) : Vec :=
  let v := sub (add x y) z
  ⟨(1-v.x)/2,(1-v.y)/2,(1-v.z)/2⟩

private def probeBlock (x y z : Vec) : Vec :=
  sub (sub (sub ⟨3,3,3⟩ (scale 3 x)) (scale 2 y)) (probeCorner x y z)

set_option maxHeartbeats 4000000 in
private theorem probe_test : ∀ x ∈ normals, ∀ y ∈ normals, ∀ z ∈ normals,
    Chair.Rotations.dot x y = 0 → Chair.Rotations.dot x z = 0 → Chair.Rotations.dot y z = 0 →
    detCols x y z ≠ 1 →
    let d := probeCorner x y z
    let b := probeBlock x y z
    (d.x = 0 ∨ d.x = 1) ∧ (d.y = 0 ∨ d.y = 1) ∧ (d.z = 0 ∨ d.z = 1) ∧
    sub (add x y) z = sub ones (scale 2 d) ∧ b ∈ blocks ∧
    0 < mode b ∧ (if 3 ≤ coord (mode b) b then coord (mode b) d = 1
                   else coord (mode b) d = 0) := by decide +kernel

private theorem probe_mem {q : ℕ} (hq : 1 < q) : probe q ∈ translated q zero := by
  let u : Vec := ⟨0,0,(q : ℤ)-1⟩
  have hu : Inside q u := by simp only [Inside,u]; omega
  apply (center_occupied (p := probe q) (k := zero) (b := ⟨0,1,2⟩) (by omega)
    (by decide) hu ?_ ?_ ?_).mpr
  · rw [Occupied,target,show mode ⟨0,1,2⟩ = 3 by decide]
    simp [Chair.Rotations.dot,sub,zero,coord,u]
  · change -3*(q : ℝ)+1/2 = _
    simp [start,zero,u]
    ring
  · change -2*(q : ℝ)+1/2 = _
    simp [start,zero,u]
    ring
  · change (-1:ℝ)/2 = _
    simp [start,zero,u]
    ring

private theorem probe_empty {q : ℕ} (hq : 1 < q) {b d : Vec} (hm : 0 < mode b)
    (hu : if 3 ≤ coord (mode b) b then coord (mode b) d = 1 else coord (mode b) d = 0) :
    ¬ Occupied q zero b (scale ((q : ℤ)-1) d) := by
  have mul : coord (mode b) (scale ((q : ℤ)-1) d) =
      ((q : ℤ)-1) * coord (mode b) d := by
    simp [coord,scale]
  have t : target q b (scale ((q : ℤ)-1) d) = (q : ℤ)-1 := by
    rw [target,if_neg (by omega),if_neg (by omega),mul]
    split at hu <;> simp_all
  rw [Occupied,t,show Chair.Rotations.dot (weight b) zero = 0 by simp [Chair.Rotations.dot,zero],
    zero_sub,Int.dvd_neg]
  intro h
  have := Int.le_of_dvd (by omega) h
  omega


private theorem probe_coord {q : ℕ} {x y z k : Vec} {e : E3 ≃ᵢ E3}
    (hx : ∀ i, linearMatrix e i 0 = (component x i : ℝ))
    (hy : ∀ i, linearMatrix e i 1 = (component y i : ℝ))
    (hz : ∀ i, linearMatrix e i 2 = (component z i : ℝ))
    (he : e 0 = offset q k)
    (h : sub (add x y) z = sub ones (scale 2 (probeCorner x y z))) (i : Fin 3) :
    e (probe q) i = start q (component k i) (component (probeBlock x y z) i) +
      (component (scale ((q : ℤ)-1) (probeCorner x y z)) i : ℝ) + 1/2 := by
  have a := affine e (probe q) i
  rw [he,point_coord,Fin.sum_univ_three,hx,hy,hz] at a
  have r : (component x i : ℝ) + component y i - component z i =
      1 - 2*(component (probeCorner x y z) i : ℝ) := by
    have t : component x i + component y i - component z i =
        1 - 2 * component (probeCorner x y z) i := by
      have hi := congrArg (fun v => component v i) h
      fin_cases i <;> exact hi
    exact_mod_cast t
  change e (probe q) i - 6 * q * (component k i : ℝ) =
    (component x i : ℝ)*(-3*q+1/2)+(component y i : ℝ)*(-2*q+1/2)+
      (component z i : ℝ)*(-1/2) at a
  have b : component (probeBlock x y z) i =
      3-3*component x i-2*component y i-component (probeCorner x y z) i := by
    fin_cases i <;> rfl
  have u : component (scale ((q : ℤ)-1) (probeCorner x y z)) i =
      ((q : ℤ)-1)*component (probeCorner x y z) i := by fin_cases i <;> rfl
  rw [start,b,u]
  push_cast
  linarith only [a,r]

/-- The handedness of a single recovered node lattice is visible in its region.
No assumption on the determinant or the action on other networks is needed. -/
theorem network_proper {q : ℕ} (hq : 1 < q) {a : Vec} {e : E3 ≃ᵢ E3}
    (maps : ∀ x ∈ nodes q zero, e x ∈ nodes q a)
    (region_maps : ∀ x ∈ translated q zero, e x ∈ translated q a) : Proper e := by
  have pos : 0 < q := by omega
  obtain ⟨x,hx⟩ := column_of_lattice pos maps 0
  obtain ⟨y,hy⟩ := column_of_lattice pos maps 1
  obtain ⟨z,hz⟩ := column_of_lattice pos maps 2
  suffices h : detCols x y z = 1 by
    rw [Proper, Matrix.det_fin_three]
    simp only [hx,hy,hz]
    have r := congrArg (Int.cast (R := ℝ)) h
    simp [detCols] at r
    simp [component]
    linarith only [r]
  by_contra bad
  obtain ⟨dx,dy,dz,hd,hb,hm,hu⟩ := probe_test _ (unit_column hx) _ (unit_column hy)
    _ (unit_column hz) (orthogonal_columns (by decide) hx hy)
    (orthogonal_columns (by decide) hx hz) (orthogonal_columns (by decide) hy hz) bad
  have inside : Inside q (scale ((q : ℤ)-1) (probeCorner x y z)) := by
    have bound (v : ℤ) (hv : v = 0 ∨ v = 1) :
        0 ≤ ((q : ℤ)-1)*v ∧ ((q : ℤ)-1)*v < q := by
      rcases hv with rfl | rfl <;> simp <;> omega
    exact ⟨bound _ dx,bound _ dy,bound _ dz⟩
  obtain ⟨v,hv⟩ := maps 0 ⟨zero,by
    rw [show site q zero zero = zero by simp [site,zero,scale,add],offset_zero]⟩
  have mem := region_maps _ (probe_mem hq)
  rw [← translated_period q a v] at mem
  have eq := probe_coord hx hy hz hv hd
  have occ := (center_occupied (p := e (probe q)) (k := site q a v) pos hb inside
    (eq 0) (eq 1) (eq 2)).mp mem
  have cancel : sub (site q a v) (add a (scale q v)) = zero := by simp [site,sub,zero]
  rw [cancel] at occ
  exact probe_empty hq hm hu occ

/-- Every Euclidean isometry preserving the recovered regions with their node
lattices and preserving the combined logical chair centers is the identity. -/
theorem network_trivial {q : ℕ} (hq : 1 < q) {d : Fin q → Vec}
    (base : ∃ i, d i = zero) (tile : Tiles (fun i => translated q (d i)))
    {T : Fin q → Pose → Prop} (ht : ∀ i, GridTiling rotations binaryBetween (T i))
    (e : E3 ≃ᵢ E3)
    (maps : ∀ i, ∃ j, (∀ x ∈ nodes q (d i), e x ∈ nodes q (d j)) ∧
      (∀ x ∈ translated q (d i), e x ∈ translated q (d j)))
    (stable : e '' chairCenters d T = chairCenters d T) :
    ∀ x : E3, e x = x := by
  obtain ⟨i,h⟩ := base
  obtain ⟨j,hn,hr⟩ := maps i
  rw [h] at hn hr
  apply network_rigidity hq ⟨i,h⟩ tile ht e (network_proper hq hn hr) _ stable
  exact fun k => (maps k).imp (fun _ h => h.1)

end Chair.Network
