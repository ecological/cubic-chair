import ChairReal.NetworkNodes
import Chair.Registered

/-! # Partition by unedited chairs

For each ambient unit cube, first identify its unique network by the mask,
then its unique logical site in that network, then its owning pose.
All physical positions use doubled unit centers.
-/

namespace Chair.Network
open Chair.Dissection Chair.Rotations Chair.Census

variable {q : ℕ}

def logical (z : Vec) := sub (twice z) ones

def nodeCenter (q : ℕ) (d z : Vec) := scale (12*q) (add d (scale q z))

def physical (q : ℕ) (d : Vec) (p : Pose) (v : Vec) :=
  add (nodeCenter q d p.d) (add (scale (6*(q:ℤ)^2) ones) (act p.h (dbl v)))

def Owns (q : ℕ) (d : Vec) (p : Pose) (A : Finset Vec) (x : Vec) : Prop :=
  ∃ v ∈ A, physical q d p v = dbl x

private theorem site_eq (z : Vec) : Site (logical z) := by
  simp only [logical,Site,sub,twice,add,ones]
  omega

private theorem as_logical {r : Vec} (hr : r ∈ rotations) {v : Vec} (hv : v ∈ V)
    (d : Vec) : ∃ z, cell ⟨r,d⟩ v = logical z := by
  have test : ∀ s ∈ rotations, ∀ a ∈ V, Site (act s a) := by
    rw [catalogue_correct.1]
    unfold Site
    decide +kernel
  have h := test r hr v hv
  let x := cell ⟨r,d⟩ v
  refine ⟨⟨(x.x+1)/2,(x.y+1)/2,(x.z+1)/2⟩,?_⟩
  simp only [x,cell,logical,twice,sub,ones,add,Vec.mk.injEq]
  unfold Site at h
  omega

private theorem raw_position {d v z : Vec} {p : Pose} (i : Index q)
    (h : cell p v = logical z) :
    physical q d p (unedited (v,i)) = add (nodeCenter q d z)
      (act p.h (raw q (unpack i.1) i.2.1 (unpack i.2.2))) := by
  have key : dbl (unedited (v,i)) =
      add (scale (6*(q:ℤ)^2) v) (raw q (unpack i.1) i.2.1 (unpack i.2.2)) := by
    simp only [dbl,unedited,lowerCorner,lower,halfPitch,add,twice,scale,raw,zero,Vec.mk.injEq]
    constructor
    · ring
    constructor <;> ring
  rw [physical,key,act_add,act_scale]
  simp only [cell,add,twice,logical,sub,ones,Vec.mk.injEq] at h
  simp only [nodeCenter,add,scale,Vec.mk.injEq,ones]
  obtain ⟨hx,hy,hz⟩ := h
  constructor
  · linarith only [congrArg (fun a => (q : ℤ)^2*a) hx]
  constructor
  · linarith only [congrArg (fun a => (q : ℤ)^2*a) hy]
  · linarith only [congrArg (fun a => (q : ℤ)^2*a) hz]

theorem owns_bare [NeZero q] (odd : (q : ℤ) = 2*radius q+1) {d x : Vec} {p : Pose}
    (hp : p.h ∈ rotations) :
    Owns q d p (bare q) x ↔
      ∃ z, logical z ∈ cells p ∧ Node q (sub (dbl x) (nodeCenter q d z)) := by
  constructor
  · rintro ⟨v,hv,e⟩
    obtain ⟨⟨a,i⟩,hi,rfl⟩ := Finset.mem_image.mp hv
    have ha := List.mem_toFinset.mp (Finset.mem_product.mp hi).1
    obtain ⟨z,hz⟩ := as_logical hp ha p.d
    refine ⟨z,List.mem_map.mpr ⟨a,ha,hz⟩,?_⟩
    rw [← e,raw_position i hz]
    have eq (a b : Vec) : sub (add a b) a = b := by simp [add,sub]
    rw [eq]
    exact node_rotate odd hp (node_iff.mpr ⟨i,(Finset.mem_product.mp hi).2,rfl⟩)
  · rintro ⟨z,hz,h⟩
    obtain ⟨a,ha,e⟩ := List.mem_map.mp hz
    have rot := node_rotate odd (transpose_spec _ hp).1 h
    obtain ⟨i,hi,hv⟩ := node_iff.mp rot
    refine ⟨_,Finset.mem_image.mpr ⟨(a,i),Finset.mem_product.mpr
      ⟨List.mem_toFinset.mpr ha,hi⟩,rfl⟩,?_⟩
    rw [raw_position i e,← hv,← act_compose,(transpose_spec _ hp).2.2.1]
    change add (nodeCenter q d z) (sub (dbl x) (nodeCenter q d z)) = dbl x
    simp [add,sub]

def ambient (q : ℕ) (k b u : Vec) : Vec :=
  add (scale q (sub (add (scale 6 k) b) ⟨3,3,3⟩)) u

private theorem divMod (pos : 0 < q) (x : ℤ) :
    ∃ k b u : ℤ, (0 ≤ b ∧ b < 6) ∧ (0 ≤ u ∧ u < q) ∧ x = q*(6*k+b-3)+u := by
  let n := x/(q:ℤ)+3
  have hq : (0:ℤ) < q := by omega
  refine ⟨n/6,n%6,x%q,⟨by omega,by omega⟩,
    ⟨Int.emod_nonneg x hq.ne',Int.emod_lt_of_pos x hq⟩,?_⟩
  rw [show 6*(n/6)+n%6-3 = x/(q:ℤ) by unfold n; omega]
  exact (Int.mul_ediv_add_emod x q).symm

theorem ambient_cover (pos : 0 < q) (x : Vec) :
    ∃ k b u, b ∈ blocks ∧ Inside q u ∧ x = ambient q k b u := by
  obtain ⟨k,b,u,hb,hu,e⟩ := divMod pos x.x
  obtain ⟨l,c,v,hc,hv,f⟩ := divMod pos x.y
  obtain ⟨m,d,w,hd,hw,g⟩ := divMod pos x.z
  exact ⟨⟨k,l,m⟩,⟨b,c,d⟩,⟨u,v,w⟩,inside_blocks ⟨hb,hc,hd⟩,
    ⟨hu,hv,hw⟩,(Vec.mk.injEq ..).mpr ⟨e,f,g⟩⟩

private theorem digit_unique (pos : 0 < q) {k l b c u v : ℤ}
    (hb : 0 ≤ b ∧ b < 6) (hc : 0 ≤ c ∧ c < 6)
    (hu : 0 ≤ u ∧ u < q) (hv : 0 ≤ v ∧ v < q)
    (he : (q:ℤ)*(6*k+b-3)+u = q*(6*l+c-3)+v) :
    k = l ∧ b = c ∧ u = v := by
  have hq : (0:ℤ) < q := by omega
  have eq := (Int.ediv_emod_unique (q := 6*k+b-3) (r := u) hq).mpr
    ⟨(add_comm ..).trans he,hu⟩
  have ef := (Int.ediv_emod_unique (q := 6*l+c-3) (r := v) hq).mpr ⟨add_comm ..,hv⟩
  omega

theorem ambient_unique (pos : 0 < q) {k l b c u v : Vec} (hb : b ∈ blocks) (hc : c ∈ blocks)
    (hu : Inside q u) (hv : Inside q v) (he : ambient q k b u = ambient q l c v) :
    k = l ∧ b = c ∧ u = v := by
  have h := block_digits (List.mem_toFinset.mpr hb)
  have g := block_digits (List.mem_toFinset.mpr hc)
  obtain ⟨a,b,c⟩ := digit_unique (k := k.x) (l := l.x) pos h.1 g.1 hu.1 hv.1 (congrArg Vec.x he)
  obtain ⟨d,e,f⟩ := digit_unique (k := k.y) (l := l.y) pos h.2.1 g.2.1 hu.2.1 hv.2.1 (congrArg Vec.y he)
  obtain ⟨j,m,n⟩ := digit_unique (k := k.z) (l := l.z) pos h.2.2 g.2.2 hu.2.2 hv.2.2 (congrArg Vec.z he)
  exact ⟨(Vec.mk.injEq ..).mpr ⟨a,d,j⟩,(Vec.mk.injEq ..).mpr ⟨b,e,m⟩,(Vec.mk.injEq ..).mpr ⟨c,f,n⟩⟩

private def loc (q : ℕ) (s : Vec) : Vec :=
  ⟨(s.x+radius q)/q,(s.y+radius q)/q,(s.z+radius q)/q⟩

private def residual (q : ℕ) (s : Vec) : Vec :=
  ⟨(s.x+radius q)%q,(s.y+radius q)%q,(s.z+radius q)%q⟩

private def lift (q : ℕ) (z a : Vec) : Vec :=
  add (scale q z) (sub a (scale (radius q) ones))

private theorem quotient (pos : 0 < q) (s : Vec) :
    Inside q (residual q s) ∧ s = lift q (loc q s) (residual q s) := by
  have p : (0:ℤ) < q := by omega
  constructor
  · exact ⟨⟨Int.emod_nonneg _ p.ne',Int.emod_lt_of_pos _ p⟩,
      ⟨Int.emod_nonneg _ p.ne',Int.emod_lt_of_pos _ p⟩,
      Int.emod_nonneg _ p.ne',Int.emod_lt_of_pos _ p⟩
  · have one (t : ℤ) : t = q*((t+radius q)/q)+((t+radius q)%q-radius q*1) := by
      have := Int.mul_ediv_add_emod (t+radius q) q
      omega
    exact (Vec.mk.injEq ..).mpr ⟨one _,one _,one _⟩

private theorem loc_lift (pos : 0 < q) {a : Vec} (ha : Inside q a) (z : Vec) :
    loc q (lift q z a) = z := by
  have one (v t : ℤ) (ht : 0 ≤ t ∧ t < q) :
      ((q : ℤ)*v+(t-radius q*1)+radius q)/q = v :=
    ((Int.ediv_emod_unique (q := v) (r := t) (show (0:ℤ) < q by omega)).mpr
      ⟨by omega,ht⟩).1
  exact (Vec.mk.injEq ..).mpr ⟨one _ _ ha.1,one _ _ ha.2.1,one _ _ ha.2.2⟩

private theorem occupancy (z a b u : Vec) :
    Occupied q (lift q z a) b u ↔ Occupied q (sub a (scale (radius q) ones)) b u := by
  have e : dot (weight b) (lift q z a) - target q b u =
      (q:ℤ)*dot (weight b) z + (dot (weight b) (sub a (scale (radius q) ones)) - target q b u) := by
    simp only [dot,lift,add,scale]
    ring
  rw [Occupied,Occupied,e]
  exact dvd_add_right (dvd_mul_right ..)

private theorem global_position (q : ℕ) (d z a b u : Vec) :
    add (nodeCenter q d z) (raw q a b u) = dbl (ambient q (add d (lift q z a)) b u) := by
  simp only [nodeCenter,raw,dbl,lowerCorner,lower,zero,add,scale,twice,ambient,lift,sub,
    ones,Vec.mk.injEq]
  constructor
  · ring
  constructor <;> ring

private theorem at_address (pos : 0 < q) {b u : Vec} (hb : b ∈ blocks) (hu : Inside q u)
    (k d z : Vec) :
    Node q (sub (dbl (ambient q k b u)) (nodeCenter q d z)) ↔
      Occupied q (sub k d) b u ∧ z = loc q (sub k d) := by
  constructor
  · rintro ⟨a,c,v,ha,hc,hv,ho,h⟩
    have e := congrArg (add (nodeCenter q d z)) h
    rw [global_position,show ∀ x y, add y (sub x y) = x by intros; simp [add,sub]] at e
    obtain ⟨rfl,rfl,rfl⟩ := ambient_unique pos hb hc hu hv (dbl_inj e)
    rw [show ∀ x y, sub (add x y) x = y by intros; simp [add,sub],occupancy,loc_lift pos ha]
    exact ⟨ho,rfl⟩
  · rintro ⟨ho,rfl⟩
    obtain ⟨hr,he⟩ := quotient pos (sub k d)
    have h := global_position q d (loc q (sub k d)) (residual q (sub k d)) b u
    rw [← he,show add d (sub k d) = k by simp [add,sub]] at h
    refine ⟨_,_,_,hr,hb,hu,(occupancy (loc q (sub k d)) _ _ _).mp (he ▸ ho),?_⟩
    rw [← h]
    simp [sub,add]

theorem bare_partition [NeZero q] (odd : (q : ℤ) = 2*radius q+1)
    {d : Fin q → Vec} (h : MaskPartition d)
    {T : Fin q → Pose → Prop} (t : ∀ i, GridTiling rotations binaryBetween (T i)) (x : Vec) :
    ∃! a : Fin q × Pose, T a.1 a.2 ∧ Owns q (d a.1) a.2 (bare q) x := by
  have pos := NeZero.pos q
  obtain ⟨k,b,u,hb,hu,rfl⟩ := ambient_cover pos x
  obtain ⟨i,hi,unique⟩ := h k b hb u hu
  obtain ⟨p,hp,hz⟩ := (t i).cover _ (site_eq (loc q (sub k (d i))))
  refine ⟨(i,p),⟨hp,(owns_bare odd ((t i).frame _ hp)).mpr
    ⟨_,hz,(at_address pos hb hu _ _ _).mpr ⟨hi,rfl⟩⟩⟩,?_⟩
  rintro ⟨j,s⟩ ⟨hs,hw⟩
  obtain ⟨z,hc,hn⟩ := (owns_bare odd ((t j).frame _ hs)).mp hw
  obtain ⟨occ,rfl⟩ := (at_address pos hb hu _ _ _).mp hn
  have e := unique j occ
  subst j
  have same : s = p := by
    by_contra ne
    exact (t i).separate _ hs _ hp ne _ hc hz
  rw [same]

/-- In a single legal network, the unedited grid occupies exactly the
sites selected by the mask at the network's offset. -/
theorem bare_occupancy [NeZero q] (odd : (q : ℤ) = 2*radius q+1)
    {T : Pose → Prop} (t : GridTiling rotations binaryBetween T)
    {b u : Vec} (hb : b ∈ blocks) (hu : Inside q u) (d k : Vec) :
    (∃ p, T p ∧ Owns q d p (bare q) (ambient q k b u)) ↔ Occupied q (sub k d) b u := by
  constructor
  · rintro ⟨p,hp,hw⟩
    obtain ⟨z,_,hn⟩ := (owns_bare odd (t.frame _ hp)).mp hw
    exact ((at_address (NeZero.pos q) hb hu _ _ _).mp hn).1
  · intro occ
    obtain ⟨p,hp,hz⟩ := t.cover _ (site_eq (loc q (sub k d)))
    exact ⟨_,hp,(owns_bare odd (t.frame _ hp)).mpr
      ⟨_,hz,(at_address (NeZero.pos q) hb hu _ _ _).mpr ⟨occ,rfl⟩⟩⟩

end Chair.Network
