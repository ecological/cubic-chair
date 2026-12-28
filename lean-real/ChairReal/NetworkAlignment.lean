import ChairReal.NetworkField
import ChairReal.Euclidean
import ChairReal.Panels
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Alignment by disjointness, §11

A positive-width overlap of two ambient blocks contains an open overlap
of two unit cells. Solving two congruences then forces the labels to agree.
The two-probe certificate in NetworkField rules out every inverted shift.
In each coordinate both the floor and the ceiling of the scaled shift must
be divisible by six. This removes fractional shifts without a measure argument.
-/

noncomputable section
namespace Chair.Network
open Chair.Dissection Chair.Rotations Chair.Spatial.RealSpace Set

/-- Left endpoint of a block in one coordinate of §7. -/
def start (q : ℕ) (k b : ℤ) : ℝ := (q : ℝ) * (6 * k + b - 3)

def segment (q : ℕ) (k b u : ℤ) : Set ℝ :=
  Icc (start q k b + u) (start q k b + u + 1)

private def inner (q : ℕ) (k b u : ℤ) : Set ℝ :=
  Ioo (start q k b + u) (start q k b + u + 1)

/-- Closed ambient unit cube at coordinates (k,b,u). -/
def voxel (q : ℕ) (k b u : Vec) : Set E3 :=
  {p | p 0 ∈ segment q k.x b.x u.x ∧ p 1 ∈ segment q k.y b.y u.y ∧
    p 2 ∈ segment q k.z b.z u.z}

/-- The periodic region U as the union of occupied closed unit cubes. -/
def region (q : ℕ) : Set E3 :=
  {p | ∃ k b u, b ∈ blocks ∧ Inside q u ∧ Occupied q k b u ∧ p ∈ voxel q k b u}

def transform (rev : Bool) (t p : E3) : E3 := if rev then t - p else p + t

private def inOpen (q : ℕ) (k b u : Vec) (p : E3) : Prop :=
  p 0 ∈ inner q k.x b.x u.x ∧ p 1 ∈ inner q k.y b.y u.y ∧ p 2 ∈ inner q k.z b.z u.z

private theorem interior_cell {q : ℕ} {k b u : Vec} {p : E3}
    (hb : b ∈ blocks) (hu : Inside q u) (ho : Occupied q k b u) (hp : inOpen q k b u p) :
    p ∈ interior (region q) := by
  have co (i : Fin 3) : Continuous (fun x : E3 => x i) :=
    (continuous_apply i).comp euclid.symm.continuous
  have op : IsOpen {x | inOpen q k b u x} :=
    (isOpen_Ioo.preimage (co 0)).inter
      ((isOpen_Ioo.preimage (co 1)).inter (isOpen_Ioo.preimage (co 2)))
  apply interior_maximal _ op hp
  intro x hx
  exact ⟨k,b,u,hb,hu,ho,Ioo_subset_Icc_self hx.1,Ioo_subset_Icc_self hx.2.1,
    Ioo_subset_Icc_self hx.2.2⟩

private theorem placed_interior {q : ℕ} {rev : Bool} {p t : E3}
    (h : (if rev then t - p else p - t) ∈ interior (region q)) :
    p ∈ interior (transform rev t '' region q) := by
  let f := fun x : E3 => if rev then t - x else x - t
  have co : Continuous f := by
    cases rev
    · exact continuous_id.sub continuous_const
    · exact continuous_const.sub continuous_id
  apply interior_maximal _ (isOpen_interior.preimage co) h
  intro x hx
  refine ⟨f x, interior_subset hx, ?_⟩
  cases rev <;> simp [f, transform]

private def Local (q : ℕ) (u : ℤ) := 0 ≤ u ∧ u < q

/-- A nonnegative shift smaller than one block. Pick an open subinterval
of the first unit cell that also lies strictly inside a shifted unit cell. -/
private theorem right_overlap {q : ℕ} {e : ℝ} (he : 0 ≤ e) (lt : e < q) :
    ∃ u : ℤ, Local q u ∧ ∃ v : ℝ, 0 < v ∧ v < 1 ∧ u < v + e ∧ v + e < u + 1 := by
  let u := ⌊e⌋
  have lo : (u : ℝ) ≤ e := Int.floor_le _
  have hi : e < (u : ℝ) + 1 := Int.lt_floor_add_one _
  have u0 : 0 ≤ u := Int.floor_nonneg.mpr he
  have uq : u < q := by exact_mod_cast (lo.trans_lt lt)
  refine ⟨u, ⟨u0,uq⟩, ((u : ℝ) + 1 - e) / 2, ?_⟩
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

private theorem block_overlap {q : ℕ} (hq : 0 < q) {e : ℝ}
    (he : -(q : ℝ) < e ∧ e < q) :
    ∃ u u' : ℤ, Local q u ∧ Local q u' ∧
      ∃ v : ℝ, (u < v ∧ v < u + 1) ∧ (u' < v + e ∧ v + e < u' + 1) := by
  have h0 : Local q 0 := ⟨le_rfl, by omega⟩
  rcases le_total 0 e with h | h
  · obtain ⟨u,hu,v,lo,hi,hv⟩ := right_overlap h he.2
    exact ⟨0,u,h0,hu,v,by simpa using And.intro lo hi,hv⟩
  · obtain ⟨u,hu,v,lo,hi,hv⟩ :=
      right_overlap (neg_nonneg.mpr h) (neg_lt.mp he.1)
    refine ⟨u,0,hu,h0,v + -e,hv,?_⟩
    simp only [Int.cast_zero]
    constructor <;> linarith

private def shift (rev : Bool) (t : ℝ) := if rev then t else -t

private def Close (q : ℕ) (rev : Bool) (t : ℝ) (s : ℤ) : Prop :=
  -(q : ℝ) < shift rev t - q * s ∧ shift rev t - q * s < q

private def dir (rev : Bool) (z : ℤ) : ℤ := if rev then -z else z
private def digit (rev : Bool) (s b : ℤ) : ℤ := (if rev then 5-b else b) + s

/-- The overlap witnesses depend on the two local block coordinates.
They work for every subsequent translation by large cells. -/
private theorem compatible {q : ℕ} (hq : 0 < q) (rev : Bool) {t : ℝ} {s : ℤ}
    (h : Close q rev t s) (b : ℤ) :
    ∃ u u' : ℤ, Local q u ∧ Local q u' ∧ ∀ z : ℤ, ∃ x : ℝ,
      x ∈ inner q z b u ∧ (if rev then t-x else x-t) ∈ inner q
        (digit rev s b / 6 + dir rev z) (digit rev s b % 6) u' := by
  obtain ⟨u,u',hu,hu',v,⟨lo,hi⟩,⟨lo',hi'⟩⟩ := block_overlap hq h
  have eq : (6 : ℝ) * ((digit rev s b / 6 : ℤ) : ℝ) + ((digit rev s b % 6 : ℤ) : ℝ)
      = ((digit rev s b : ℤ) : ℝ) := by exact_mod_cast Int.mul_ediv_add_emod (digit rev s b) 6
  have expand (z : ℤ) : start q (digit rev s b / 6 + dir rev z) (digit rev s b % 6) =
      (q : ℝ) * (digit rev s b + 6 * dir rev z - 3) := by
    unfold start
    rw [Int.cast_add, mul_add, add_right_comm, eq]
  cases rev
  · refine ⟨u,u',hu,hu',fun z => ⟨start q z b + v, ?_, ?_⟩⟩
    · simp only [inner, mem_Ioo]
      constructor <;> linarith
    · simp only [inner, mem_Ioo, expand]
      simp only [start, digit, dir, shift, Bool.false_eq_true,
        if_false, Int.cast_add] at lo' hi' ⊢
      constructor <;> linarith
  · refine ⟨(q : ℤ)-1-u,u',⟨by unfold Local at hu; omega, by unfold Local at hu; omega⟩,
        hu',fun z => ⟨start q z b + q - v, ?_, ?_⟩⟩
    · simp only [inner, mem_Ioo, Int.cast_sub, Int.cast_natCast, Int.cast_one]
      constructor <;> linarith
    · simp only [inner, mem_Ioo, expand]
      simp only [start, digit, dir, shift, if_true, Int.cast_add,
        Int.cast_sub, Int.cast_neg, Int.cast_ofNat] at lo' hi' ⊢
      constructor <;> linarith

private def residue (s : Vec) : Vec := ⟨s.x%6,s.y%6,s.z%6⟩

private theorem residue_mem (s : Vec) : residue s ∈ blocks := by
  have digit_mem (x : ℤ) : x%6 ∈ [0,1,2,3,4,5] := by simp; omega
  refine List.mem_flatMap.mpr ⟨_,digit_mem s.x, List.mem_flatMap.mpr ⟨_,digit_mem s.y,?_⟩⟩
  exact List.mem_map.mpr ⟨_,digit_mem s.z,rfl⟩

private def base (rev : Bool) (s b : Vec) : Vec :=
  ⟨digit rev s.x b.x / 6, digit rev s.y b.y / 6, digit rev s.z b.z / 6⟩

private def corresponding (rev : Bool) (s b : Vec) : Vec :=
  residue ⟨digit rev s.x b.x,digit rev s.y b.y,digit rev s.z b.z⟩

private theorem corresponding_eq (rev : Bool) (s b : Vec) :
    corresponding rev s b = moved rev (residue s) b := by
  cases rev <;> simp [corresponding,moved,residue,digit,sub,Int.add_emod_emod]

private def oriented (rev : Bool) (z : Vec) : Vec :=
  ⟨dir rev z.x,dir rev z.y,dir rev z.z⟩

private def NearShift (q : ℕ) (rev : Bool) (t : E3) (s : Vec) : Prop :=
  Close q rev (t 0) s.x ∧ Close q rev (t 1) s.y ∧ Close q rev (t 2) s.z

private theorem common_point {q : ℕ} (hq : 0 < q) {rev : Bool} {t : E3} {s : Vec}
    (h : NearShift q rev t s) (b : Vec) :
    ∃ u u', Inside q u ∧ Inside q u' ∧ ∀ z : Vec, ∃ p : E3,
      inOpen q z b u p ∧ inOpen q (add (base rev s b) (oriented rev z))
        (corresponding rev s b) u' (if rev then t-p else p-t) := by
  obtain ⟨x,x',hx,hx',px⟩ := compatible hq rev h.1 b.x
  obtain ⟨y,y',hy,hy',py⟩ := compatible hq rev h.2.1 b.y
  obtain ⟨z,z',hz,hz',pz⟩ := compatible hq rev h.2.2 b.z
  refine ⟨⟨x,y,z⟩,⟨x',y',z'⟩,⟨hx,hy,hz⟩,⟨hx',hy',hz'⟩,?_⟩
  intro a
  obtain ⟨i,hi,hi'⟩ := px a.x
  obtain ⟨j,hj,hj'⟩ := py a.y
  obtain ⟨k,hk,hk'⟩ := pz a.z
  refine ⟨euclid ![i,j,k],⟨hi,hj,hk⟩,?_⟩
  cases rev <;> exact ⟨hi',hj',hk'⟩

private theorem joint_occupancy {q : ℕ} (odd : ∃ a : ℤ, (q : ℤ) = 2*a+1)
    (rev : Bool) (k u u' : Vec) {b c : Vec} (hb : b ∈ blocks) (hc : c ∈ blocks)
    (ne : ¬ Aligned (weight b) (weight c)) :
    ∃ z, Occupied q z b u ∧ Occupied q (add k (oriented rev z)) c u' := by
  obtain ⟨z,hz,hz'⟩ := simultaneous odd (weight_range.1 b hb) (weight_range.1 c hc) ne
    (target q b u) (dir rev (target q c u' - dot (weight c) k))
  refine ⟨z,hz,?_⟩
  unfold Occupied
  cases rev
  · convert hz' using 1
    simp only [dot,add,oriented,dir,Bool.false_eq_true,if_false]
    ring
  · convert Int.dvd_neg.mpr hz' using 1
    simp only [dot,add,oriented,dir,if_true]
    ring

private theorem same_label {q : ℕ} (hq : 0 < q) (odd : ∃ a : ℤ, (q : ℤ) = 2*a+1)
    {rev : Bool} {t : E3} {s : Vec} (h : NearShift q rev t s)
    (sep : Disjoint (interior (region q)) (interior (transform rev t '' region q)))
    (b : Vec) (hb : b ∈ blocks) :
    Aligned (weight b) (weight (moved rev (residue s) b)) := by
  rw [← corresponding_eq]
  by_contra ne
  have hc : corresponding rev s b ∈ blocks := residue_mem _
  obtain ⟨u,u',hu,hu',hp⟩ := common_point hq h b
  obtain ⟨z,ho,ho'⟩ := joint_occupancy odd rev (base rev s b) u u' hb hc ne
  obtain ⟨p,hp,hp'⟩ := hp z
  exact Set.disjoint_left.mp sep (interior_cell hb hu ho hp)
    (placed_interior (interior_cell hc hu' ho' hp'))

private theorem rigid_shift {q : ℕ} (hq : 0 < q) (odd : ∃ a : ℤ, (q : ℤ) = 2*a+1)
    {rev : Bool} {t : E3} {s : Vec} (h : NearShift q rev t s)
    (sep : Disjoint (interior (region q)) (interior (transform rev t '' region q))) :
    rev = false ∧ residue s = zero :=
  two_probes rev _ (residue_mem s) (same_label hq odd h sep _ (by decide))
    (same_label hq odd h sep _ (by decide))

private theorem floor_near {q : ℕ} (hq : 0 < q) (rev : Bool) (t : ℝ) :
    ∃ s : ℤ, Close q rev t s ∧ 0 ≤ shift rev t - q * s := by
  have pos : 0 < (q : ℝ) := by exact_mod_cast hq
  let s := ⌊shift rev t / q⌋
  have lo : (s : ℝ) * q ≤ shift rev t := (le_div_iff₀ pos).mp (Int.floor_le _)
  have hi : shift rev t < ((s : ℝ) + 1) * q := (div_lt_iff₀ pos).mp (Int.lt_floor_add_one _)
  exact ⟨s,⟨by linarith,by linarith⟩,by linarith⟩

private theorem quantized {q : ℕ} (hq : 0 < q) (t : ℝ)
    (h : ∀ s, Close q false t s → s%6 = 0) :
    ∃ d : ℤ, t = 6 * (q : ℝ) * d := by
  obtain ⟨s,hs,hn⟩ := floor_near hq false t
  have div := h s hs
  have eq : shift false t - q * (s : ℝ) = 0 := by
    by_contra ne
    have pos := hn.lt_of_ne (Ne.symm ne)
    have next : Close q false t (s+1) := by
      unfold Close
      rw [Int.cast_add,Int.cast_one]
      constructor <;> linarith [hs.2]
    have bad := h _ next
    omega
  obtain ⟨k,hk⟩ := Int.dvd_of_emod_eq_zero div
  refine ⟨-k,?_⟩
  rw [hk] at eq
  simp only [shift,Bool.false_eq_true,if_false,Int.cast_mul,Int.cast_ofNat] at eq
  rw [Int.cast_neg]
  linarith

/-- The vector Dd in the paper, with D = 6q. -/
def offset (q : ℕ) (d : Vec) : E3 :=
  euclid ![6 * (q : ℝ) * d.x, 6 * (q : ℝ) * d.y, 6 * (q : ℝ) * d.z]

/-- Lemma 6. The two regions may start at arbitrary real displacement.
The proof needs only positivity and oddness of q. -/
theorem field_alignment {q : ℕ} (hq : 0 < q) (odd : ∃ a : ℤ, (q : ℤ) = 2*a+1)
    {rev : Bool} {t : E3}
    (sep : Disjoint (interior (region q)) (interior (transform rev t '' region q))) :
    rev = false ∧ ∃ d, t = offset q d := by
  obtain ⟨i,hi,_⟩ := floor_near hq rev (t 0)
  obtain ⟨j,hj,_⟩ := floor_near hq rev (t 1)
  obtain ⟨k,hk,_⟩ := floor_near hq rev (t 2)
  have test (a b c : ℤ) (ha : Close q rev (t 0) a) (hb : Close q rev (t 1) b)
      (hc : Close q rev (t 2) c) :=
    rigid_shift hq odd (s := ⟨a,b,c⟩) (t := t) (rev := rev) ⟨ha,hb,hc⟩ sep
  have e := (test _ _ _ hi hj hk).1
  subst rev
  obtain ⟨x,hx⟩ := quantized hq (t 0) fun a ha => congrArg Vec.x (test a j k ha hj hk).2
  obtain ⟨y,hy⟩ := quantized hq (t 1) fun b hb => congrArg Vec.y (test i b k hi hb hk).2
  obtain ⟨z,hz⟩ := quantized hq (t 2) fun c hc => congrArg Vec.z (test i j c hi hj hc).2
  refine ⟨rfl,⟨x,y,z⟩,?_⟩
  apply euclid.symm.injective
  funext i
  match i with
  | 0 => exact hx
  | 1 => exact hy
  | 2 => exact hz

/-! ## From mask coordinates to closed sets -/

/-- An indexed tiling by actual subsets of Euclidean space. -/
def Tiles {ι : Type*} (F : ι → Set E3) : Prop :=
  (∀ x : E3, ∃ i, x ∈ F i) ∧
  ∀ i j, i ≠ j → Disjoint (interior (F i)) (interior (F j))

def translated (q : ℕ) (d : Vec) : Set E3 := transform false (offset q d) '' region q

private theorem segment_shift (q : ℕ) (k b u d : ℤ) (x : ℝ) :
    x - 6 * q * d ∈ segment q (k-d) b u ↔ x ∈ segment q k b u := by
  simp only [segment,mem_Icc,start,Int.cast_sub]
  constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]

private theorem voxel_shift (q : ℕ) (k b u d : Vec) (x : E3) :
    x - offset q d ∈ voxel q (sub k d) b u ↔ x ∈ voxel q k b u :=
  and_congr (segment_shift ..) (and_congr (segment_shift ..) (segment_shift ..))

theorem translated_mem {q : ℕ} {d : Vec} {p : E3} :
    p ∈ translated q d ↔ ∃ k b u, b ∈ blocks ∧ Inside q u ∧
      Occupied q (sub k d) b u ∧ p ∈ voxel q k b u := by
  constructor
  · rintro ⟨x,⟨k,b,u,hb,hu,ho,hx⟩,rfl⟩
    have back : sub (add k d) d = k := by simp [sub,add]
    refine ⟨add k d,b,u,hb,hu,by rwa [back],?_⟩
    rw [← voxel_shift _ _ _ _ d,back]
    simpa [transform] using hx
  · rintro ⟨k,b,u,hb,hu,ho,hx⟩
    exact ⟨p-offset q d,⟨sub k d,b,u,hb,hu,ho,(voxel_shift ..).mpr hx⟩,by simp [transform]⟩

private theorem translated_interior {q : ℕ} {d k b u : Vec} {p : E3}
    (hb : b ∈ blocks) (hu : Inside q u) (ho : Occupied q (sub k d) b u)
    (hp : inOpen q k b u p) : p ∈ interior (translated q d) := by
  have co (i : Fin 3) : Continuous (fun x : E3 => x i) :=
    (continuous_apply i).comp euclid.symm.continuous
  have op : IsOpen {x | inOpen q k b u x} :=
    (isOpen_Ioo.preimage (co 0)).inter
      ((isOpen_Ioo.preimage (co 1)).inter (isOpen_Ioo.preimage (co 2)))
  apply interior_maximal _ op hp
  intro x hx
  exact translated_mem.mpr ⟨k,b,u,hb,hu,ho,Ioo_subset_Icc_self hx.1,Ioo_subset_Icc_self hx.2.1,
    Ioo_subset_Icc_self hx.2.2⟩

private theorem decompose {q : ℕ} (hq : 0 < q) (p : ℝ) :
    ∃ k b u : ℤ, 0 ≤ b ∧ b < 6 ∧ Local q u ∧ start q k b + u ≤ p ∧ p < start q k b + u + 1 := by
  let n := ⌊p⌋
  let m := n / (q : ℤ) + 3
  have pos : (0 : ℤ) < q := by omega
  refine ⟨m/6,m%6,n%q,by omega,by omega,⟨Int.emod_nonneg _ pos.ne',Int.emod_lt_of_pos _ pos⟩,?_⟩
  have eq : start q (m/6) (m%6) + (↑(n%(q : ℤ)) : ℝ) = n := by
    unfold start
    have h : 6*(m/6)+m%6-3 = n / (q : ℤ) := by omega
    have e := Int.mul_ediv_add_emod n (q : ℤ)
    exact_mod_cast (show (q : ℤ)*(6*(m/6)+m%6-3) + n%q = n by rw [h,e])
  rw [eq]
  exact ⟨Int.floor_le _, Int.lt_floor_add_one _⟩

private theorem digits {a b c : ℤ} (ha : 0 ≤ a) (ha' : a < 6)
    (hb : 0 ≤ b) (hb' : b < 6) (hc : 0 ≤ c) (hc' : c < 6) :
    (⟨a,b,c⟩ : Vec) ∈ blocks := by
  simpa only [residue,Int.emod_eq_of_lt ha ha',Int.emod_eq_of_lt hb hb',
    Int.emod_eq_of_lt hc hc'] using residue_mem ⟨a,b,c⟩

private theorem all_cells {q : ℕ} (hq : 0 < q) (p : E3) :
    ∃ k b u, b ∈ blocks ∧ Inside q u ∧ p ∈ voxel q k b u := by
  obtain ⟨x,a,i,ha,ha',hi,hx,hx'⟩ := decompose hq (p 0)
  obtain ⟨y,b,j,hb,hb',hj,hy,hy'⟩ := decompose hq (p 1)
  obtain ⟨z,c,k,hc,hc',hk,hz,hz'⟩ := decompose hq (p 2)
  exact ⟨⟨x,y,z⟩,⟨a,b,c⟩,⟨i,j,k⟩,digits ha ha' hb hb' hc hc',⟨hi,hj,hk⟩,
    ⟨hx,hx'.le⟩,⟨hy,hy'.le⟩,hz,hz'.le⟩

private theorem choose_inner {q : ℕ} (hq : 0 < q) {l r x : ℝ} (hx : l < x ∧ x < r) :
    ∃ k b u : ℤ, 0 ≤ b ∧ b < 6 ∧ Local q u ∧ ∃ t : ℝ,
      (l < t ∧ t < r) ∧ t ∈ inner q k b u := by
  obtain ⟨k,b,u,hb,hb',hu,lo,hi⟩ := decompose hq x
  obtain ⟨t,ht,ht'⟩ := exists_between (lt_min hx.2 hi)
  exact ⟨k,b,u,hb,hb',hu,t,⟨hx.1.trans ht,lt_of_lt_of_le ht' (min_le_left _ _)⟩,
    lo.trans_lt ht,lt_of_lt_of_le ht' (min_le_right _ _)⟩

private theorem dense_cells {q : ℕ} (hq : 0 < q) {S : Set E3} (op : IsOpen S)
    {p : E3} (h : p ∈ S) :
    ∃ k b u, b ∈ blocks ∧ Inside q u ∧ ∃ t ∈ S, inOpen q k b u t := by
  have hp : euclid.symm p ∈ interior (euclid ⁻¹' S) := by
    rw [(op.preimage euclid.continuous).interior_eq]
    simpa using h
  obtain ⟨l,r,hr,sub⟩ := (near_iff (fun x => euclid x ∈ S) _).mpr hp
  obtain ⟨x,a,i,ha,ha',hi,v,hv,hx⟩ := choose_inner hq (hr 0)
  obtain ⟨y,b,j,hb,hb',hj,w,hw,hy⟩ := choose_inner hq (hr 1)
  obtain ⟨z,c,k,hc,hc',hk,o,ho,hz⟩ := choose_inner hq (hr 2)
  refine ⟨⟨x,y,z⟩,⟨a,b,c⟩,⟨i,j,k⟩,digits ha ha' hb hb' hc hc',⟨hi,hj,hk⟩,
    euclid ![v,w,o],sub _ ?_,hx,hy,hz⟩
  intro i
  match i with
  | 0 => exact hv
  | 1 => exact hw
  | 2 => exact ho

private theorem bounds {b : Vec} (h : b ∈ blocks) :
    (0 ≤ b.x ∧ b.x < 6) ∧ (0 ≤ b.y ∧ b.y < 6) ∧ 0 ≤ b.z ∧ b.z < 6 := by
  obtain ⟨x,hx,h⟩ := List.mem_flatMap.mp h
  obtain ⟨y,hy,h⟩ := List.mem_flatMap.mp h
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
  have one (a : ℤ) (ha : a ∈ [0,1,2,3,4,5]) : 0 ≤ a ∧ a < 6 := by simp at ha; omega
  exact ⟨one x hx,one y hy,one z hz⟩

private theorem index_unique {q : ℕ} (hq : 0 < q) {k k' b b' u u' : ℤ} {x : ℝ}
    (hb : 0 ≤ b ∧ b < 6) (hb' : 0 ≤ b' ∧ b' < 6)
    (hu : Local q u) (hu' : Local q u') (h : x ∈ inner q k b u)
    (h' : x ∈ segment q k' b' u') :
    k = k' ∧ b = b' ∧ u = u' := by
  let lo := fun i j v : ℤ => v + (q : ℤ)*(6*i+j-3)
  have cast (i j v : ℤ) : (lo i j v : ℝ) = start q i j + v := by
    simp only [lo,start,Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_sub,Int.cast_ofNat]
    ring
  have left : lo k b u < lo k' b' u' + 1 := by
    have tmp := h.1.trans_le h'.2
    rw [← cast,← cast] at tmp
    exact_mod_cast tmp
  have right : lo k' b' u' < lo k b u + 1 := by
    have tmp := h'.1.trans_lt h.2
    rw [← cast,← cast] at tmp
    exact_mod_cast tmp
  have eq : lo k b u = lo k' b' u' := by omega
  have pos : (0 : ℤ) < q := by omega
  have hu₁ := (Int.ediv_emod_unique (a := lo k' b' u') pos).mpr ⟨eq,hu⟩
  have hu₂ := (Int.ediv_emod_unique (a := lo k' b' u') (q := 6*k'+b'-3) (r := u') pos).mpr
    ⟨rfl,hu'⟩
  have e₁ := hu₁.1.symm.trans hu₂.1
  have e₂ := hu₁.2.symm.trans hu₂.2
  omega

private theorem inner_owner {q : ℕ} (hq : 0 < q) {d k b u : Vec} {p : E3}
    (hb : b ∈ blocks) (hu : Inside q u) (hp : inOpen q k b u p)
    (mem : p ∈ translated q d) : Occupied q (sub k d) b u := by
  obtain ⟨k',b',u',hb',hu',ho,hp'⟩ := translated_mem.mp mem
  have l := bounds hb
  have r := bounds hb'
  obtain ⟨ex,fx,gx⟩ := index_unique hq l.1 r.1 hu.1 hu'.1 hp.1 hp'.1
  obtain ⟨ey,fy,gy⟩ := index_unique hq l.2.1 r.2.1 hu.2.1 hu'.2.1 hp.2.1 hp'.2.1
  obtain ⟨ez,fz,gz⟩ := index_unique hq l.2.2 r.2.2 hu.2.2 hu'.2.2 hp.2.2 hp'.2.2
  have ext (a b : Vec) (x : a.x = b.x) (y : a.y = b.y) (z : a.z = b.z) : a = b := by
    cases a; cases b; simp only at x y z; subst_vars; rfl
  rwa [ext k k' ex ey ez, ext b b' fx fy fz, ext u u' gx gy gz]

/-- Membership of a unit center detects exactly its own mask bit. -/
theorem center_occupied {q : ℕ} (hq : 0 < q) {d k b u : Vec} {p : E3}
    (hb : b ∈ blocks) (hu : Inside q u)
    (hx : p 0 = start q k.x b.x + u.x + 1/2)
    (hy : p 1 = start q k.y b.y + u.y + 1/2)
    (hz : p 2 = start q k.z b.z + u.z + 1/2) :
    p ∈ translated q d ↔ Occupied q (sub k d) b u := by
  have h : inOpen q k b u p := by
    simp only [inOpen,inner,mem_Ioo,hx,hy,hz]
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,by linarith,by linarith⟩
  exact ⟨inner_owner hq hb hu h,fun occ => translated_mem.mpr
    ⟨k,b,u,hb,hu,occ,Ioo_subset_Icc_self h.1,Ioo_subset_Icc_self h.2.1,
      Ioo_subset_Icc_self h.2.2⟩⟩

/-- Changing the representative of an offset does not change its region. -/
theorem translated_period (q : ℕ) (d t : Vec) :
    translated q (add d (scale q t)) = translated q d := by
  have iff_occ (k b u : Vec) :
      Occupied q (sub k (add d (scale q t))) b u ↔ Occupied q (sub k d) b u := by
    have e : dot (weight b) (sub k (add d (scale q t))) =
        dot (weight b) (sub k d) - (q : ℤ) * dot (weight b) t := by
      simp only [dot,sub,add,scale]
      ring
    rw [Occupied,Occupied,e,sub_right_comm]
    exact dvd_sub_left (dvd_mul_right _ _)
  ext p
  simp only [translated_mem,iff_occ]

private theorem center (q : ℕ) (k b u : Vec) : ∃ p, inOpen q k b u p := by
  have one (a c d : ℤ) : ∃ x, x ∈ inner q a c d := by
    obtain ⟨x,l,r⟩ := exists_between (lt_add_one (start q a c + d))
    exact ⟨x,l,r⟩
  obtain ⟨x,hx⟩ := one k.x b.x u.x
  obtain ⟨y,hy⟩ := one k.y b.y u.y
  obtain ⟨z,hz⟩ := one k.z b.z u.z
  exact ⟨euclid ![x,y,z], hx,hy,hz⟩

/-- Exact equivalence for closed real regions, including all boundary points.
The index type is arbitrary. Its cardinality is derived below. -/
theorem regions_iff_cells {ι : Type*} {q : ℕ} (hq : 0 < q) (d : ι → Vec) :
    Tiles (fun i => translated q (d i)) ↔
    ∀ k, ∀ b ∈ blocks, ∀ u, Inside q u → ∃! i, Occupied q (sub k (d i)) b u := by
  constructor
  · intro tiling k b hb u hu
    obtain ⟨p,hp⟩ := center q k b u
    obtain ⟨i,hi⟩ := tiling.1 p
    have ho := inner_owner hq hb hu hp hi
    refine ⟨i,ho,?_⟩
    intro j hj
    by_contra ne
    exact Set.disjoint_left.mp (tiling.2 _ _ ne)
      (translated_interior hb hu hj hp) (translated_interior hb hu ho hp)
  · intro cells
    constructor
    · intro p
      obtain ⟨k,b,u,hb,hu,hp⟩ := all_cells hq p
      obtain ⟨i,hi,_⟩ := cells k b hb u hu
      exact ⟨i,translated_mem.mpr ⟨k,b,u,hb,hu,hi,hp⟩⟩
    · intro i j ne
      apply Set.disjoint_left.mpr
      intro p hi hj
      obtain ⟨k,b,u,hb,hu,t,⟨ht,ht'⟩,hp⟩ :=
        dense_cells hq (isOpen_interior.inter isOpen_interior) (p := p) ⟨hi,hj⟩
      exact ne ((cells k b hb u hu).unique
        (inner_owner hq hb hu hp (interior_subset ht))
        (inner_owner hq hb hu hp (interior_subset ht')))

/-- The thirteen projections classify the partitions of space by q translations
of U on the large-cell grid. This assertion is independent of tile grouping. -/
theorem regions_iff_projections {q : ℕ} (hq : 0 < q) (d : Fin q → Vec) :
    Tiles (fun i => translated q (d i)) ↔ Offsets.Projects d :=
  (regions_iff_cells hq d).trans (mask_partition_iff hq d)

theorem region_existence {q : ℕ} (hq : 0 < q) (cop : q.Coprime 210) :
    Tiles (fun i => translated q (Offsets.progression q Offsets.direction i)) :=
  (regions_iff_cells hq _).mpr (direction_partition hq cop)

/-- A single axis projection already counts the regions. No finiteness or
cardinality assumption on the family has been made. -/
theorem region_count {ι : Type*} {q : ℕ} (hq : 0 < q) {d : ι → Vec}
    (h : Tiles (fun i => translated q (d i))) : Nonempty (ι ≃ Fin q) := by
  letI : NeZero q := ⟨hq.ne'⟩
  let f : ι → ZMod q := fun i => ((d i).x : ZMod q)
  have bij : Function.Bijective f := by
    rw [Function.bijective_iff_existsUnique]
    intro y
    let b : Vec := ⟨1,0,0⟩
    let k : Vec := ⟨(y.val : ℤ) + target q b zero,0,0⟩
    have forms : weight b = (⟨1,0,0⟩ : Vec) := by decide +kernel
    have eq (i : ι) : Occupied q (sub k (d i)) b zero ↔ f i = y := by
      have iden : dot (weight b) (sub k (d i)) - target q b zero = (y.val : ℤ) - (d i).x := by
        rw [forms]
        simp only [dot,sub,k]
        ring
      rw [Occupied,iden,← ZMod.intCast_eq_intCast_iff_dvd_sub]
      simp [f]
    simp_rw [← eq]
    exact (regions_iff_cells hq d).mp h k b (by decide +kernel) zero (by simp [Inside,zero,hq])
  exact ⟨(Equiv.ofBijective f bij).trans (Fintype.equivFinOfCardEq (ZMod.card q))⟩

private theorem reindex {ι κ : Type*} (F : ι → Set E3) (e : κ ≃ ι) (h : Tiles F) :
    Tiles (fun i => F (e i)) := by
  constructor
  · intro p
    obtain ⟨i,hi⟩ := h.1 p
    exact ⟨e.symm i, by simpa using hi⟩
  · exact fun _ _ ne => h.2 _ _ (e.injective.ne ne)

/-- Full region classification after normalization to common unsigned axes.
Every family containing the reference region is allowed, even with real
shifts, arbitrary choices of inversion, and unknown index cardinality. -/
theorem normalized_iff {ι : Type*} {q : ℕ} (hq : 0 < q) (odd : ∃ a : ℤ, (q : ℤ) = 2*a+1)
    (rev : ι → Bool) (t : ι → E3) (i₀ : ι) (hr : rev i₀ = false) (ht : t i₀ = 0) :
    Tiles (fun i => transform (rev i) (t i) '' region q) ↔
      ∃ (e : ι ≃ Fin q) (d : Fin q → Vec), d (e i₀) = zero ∧ Offsets.Projects d ∧
        ∀ i, rev i = false ∧ t i = offset q (d (e i)) := by
  have origin : transform (rev i₀) (t i₀) '' region q = region q := by
    simp [transform,hr,ht]
  constructor
  · intro h
    have pointwise (i : ι) : ∃ v, (i = i₀ → v = zero) ∧ rev i = false ∧ t i = offset q v := by
      by_cases hi : i = i₀
      · subst i
        refine ⟨zero, fun _ => rfl, hr, ?_⟩
        rw [ht]
        apply euclid.symm.injective
        funext j
        match j with
        | 0 => change (0 : ℝ) = 6 * (q : ℝ) * ((0 : ℤ) : ℝ); simp
        | 1 => change (0 : ℝ) = 6 * (q : ℝ) * ((0 : ℤ) : ℝ); simp
        | 2 => change (0 : ℝ) = 6 * (q : ℝ) * ((0 : ℤ) : ℝ); simp
      have sep := h.2 i₀ i (Ne.symm hi)
      dsimp only at sep
      rw [origin] at sep
      obtain ⟨hrev,v,hv⟩ := field_alignment hq odd sep
      exact ⟨v,fun he => (hi he).elim,hrev,hv⟩
    choose a ha using pointwise
    have eq : (fun i => transform (rev i) (t i) '' region q) =
        (fun i => translated q (a i)) := by
      funext i
      rw [(ha i).2.1,(ha i).2.2]
      rfl
    rw [eq] at h
    obtain ⟨e⟩ := region_count hq h
    refine ⟨e,fun j => a (e.symm j), by simpa using (ha i₀).1 rfl,
      (regions_iff_projections hq _).mp (reindex _ e.symm h),?_⟩
    intro i
    simpa using (ha i).2
  · rintro ⟨e,d,_,hd,h⟩
    have eq : (fun i => transform (rev i) (t i) '' region q) =
        (fun i => translated q (d (e i))) := by
      funext i
      rw [(h i).1,(h i).2]
      rfl
    rw [eq]
    exact reindex _ e ((regions_iff_projections hq d).mpr hd)

end Chair.Network
