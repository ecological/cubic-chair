import ChairReal.NetworkField
import Chair.Contacts

/-!
# A finite description of the edited chair and its exact size

All coordinates in this file are lower corners. Unedited nodes are counted
by an equivalence on the actual mask indices. The panel list specifies the
socket and peg exchanges. The proof checks inclusion of each removal, absence
of each addition and distinctness on both sides for the whole family.
-/

noncomputable section
namespace Chair.Network
open Chair.Dissection Chair.Rotations Chair.Panels Chair.Contacts

abbrev Triple (q : ℕ) := ZMod q × ZMod q × ZMod q
abbrev Index (q : ℕ) := Triple q × ↥blocks.toFinset × Triple q

variable {q : ℕ}

def unpack (a : Triple q) : Vec := ⟨a.1.val,a.2.1.val,a.2.2.val⟩
def radius (q : ℕ) : ℤ := ((q : ℤ) - 1)/2
def cellIndex (a : Triple q) : Vec := sub (unpack a) (scale (radius q) ones)

/-- Exactly the occupied indices of the node at zero. -/
def packed (q : ℕ) [NeZero q] : Finset (Index q) :=
  Finset.univ.filter fun i => (q : ℤ) ∣
    dot (weight i.2.1) (cellIndex i.1) - target q i.2.1 (unpack i.2.2)

private def residue (i : Index q) : ZMod q :=
  (dot (weight i.2.1) (cellIndex i.1) : ZMod q) - target q i.2.1 (unpack i.2.2)

private theorem mem_packed [NeZero q] (i : Index q) : i ∈ packed q ↔ residue i = 0 := by
  simp only [packed,Finset.mem_filter,Finset.mem_univ,true_and,residue,sub_eq_zero]
  rw [eq_comm (a := (_ : ZMod q)), ZMod.intCast_eq_intCast_iff_dvd_sub]

private theorem unit_choice (b : ↥blocks.toFinset) : ∃ v, dot (weight b) v = 1 := by
  have h : ∀ w ∈ weights, ∃ v ∈ normals, dot w v = 1 := by decide +kernel
  obtain ⟨v,_,hv⟩ := h _ (weight_range.1 _ (List.mem_toFinset.mp b.property))
  exact ⟨v,hv⟩

private def dual (b : ↥blocks.toFinset) := (unit_choice b).choose

private def shift (t : ZMod q) (i : Index q) : Index q :=
  let v := dual i.2.1
  ((i.1.1 + t * v.x,i.1.2.1 + t * v.y,i.1.2.2 + t * v.z), i.2)

private theorem shift_shift (i : Index q) (t : ZMod q) : shift (-t) (shift t i) = i := by
  simp [shift]

private theorem shift_residue [NeZero q] (i : Index q) (t : ZMod q) :
    residue (shift t i) = residue i + t := by
  have h : dot (weight i.2.1) (dual i.2.1) = 1 := (unit_choice _).choose_spec
  have hh := congrArg (Int.cast (R := ZMod q)) h
  simp [dot] at hh
  simp [residue,shift,cellIndex,unpack,sub,dot]
  conv => rhs; rhs; rw [← mul_one t,← hh]
  ring

/-- A group of q indices, one occupied, along a unit direction of the
corresponding block. Works also for composite q. -/
private def decomposition (q : ℕ) [NeZero q] : (↥(packed q) × ZMod q) ≃ Index q where
  toFun z := shift z.2 z.1
  invFun i := (⟨shift (-residue i) i, (mem_packed _).mpr (by simp [shift_residue])⟩,residue i)
  left_inv := by
    rintro ⟨⟨i,hi⟩,t⟩
    simp only [shift_residue,(mem_packed _).mp hi,zero_add,Prod.mk.injEq,Subtype.mk.injEq]
    exact ⟨shift_shift i t,trivial⟩
  right_inv i := by simpa using shift_shift i (-residue i)

theorem node_count (q : ℕ) [NeZero q] : (packed q).card = 216 * q^5 := by
  have h := Fintype.card_congr (decomposition q)
  simp only [Index,Triple,Fintype.card_prod,Fintype.card_coe,ZMod.card,
    List.toFinset_card_of_nodup block_counts.2.1,block_counts.1] at h
  apply Nat.eq_of_mul_eq_mul_right (NeZero.pos q)
  rw [h]
  ring

/-- Half of the node pitch p in the paper. -/
def halfPitch (q : ℕ) : ℤ := 3*(q : ℤ)^2

def lower (q : ℕ) (v k b u : ℤ) : ℤ :=
  halfPitch q*v + q*(6*(k-radius q)+b-3) + u

def lowerCorner (q : ℕ) (v k b u : Vec) : Vec :=
  ⟨lower q v.x k.x b.x u.x,lower q v.y k.y b.y u.y,lower q v.z k.z b.z u.z⟩

def unedited (i : Vec × Index q) : Vec :=
  lowerCorner q i.1 (unpack i.2.1) i.2.2.1 (unpack i.2.2.2)

/-- Seven unedited copies of the node at the seven chair positions. -/
def bare (q : ℕ) [NeZero q] : Finset Vec :=
  (V.toFinset ×ˢ packed q).image unedited

theorem block_digits {b : Vec} (h : b ∈ blocks.toFinset) : Inside 6 b := by
  have l : ∀ b ∈ blocks, (0 ≤ b.x ∧ b.x < 6) ∧
      (0 ≤ b.y ∧ b.y < 6) ∧ 0 ≤ b.z ∧ b.z < 6 := by decide +kernel
  exact l _ (List.mem_toFinset.mp h)

theorem low_eq (odd : (q : ℤ) = 2*radius q + 1) (v k b u : ℤ) :
    lower q v k b u = halfPitch q*v - halfPitch q + q*(6*k+b) + u := by
  have e : (q : ℤ)*(2*radius q+1) = (q : ℤ)^2 := by rw [← odd,sq]
  simp only [lower,halfPitch]
  linarith only [e]

private theorem lower_bound [NeZero q] (odd : (q : ℤ) = 2*radius q + 1) (v : ℤ)
    (k u : ZMod q) {b : ℤ} (hb : 0 ≤ b ∧ b < 6) :
    halfPitch q*v - halfPitch q ≤ lower q v k.val b u.val ∧
    lower q v k.val b u.val < halfPitch q*v + halfPitch q := by
  rw [low_eq odd]
  have hk := ZMod.val_lt k
  have hu := ZMod.val_lt u
  have hi : 6*(k.val : ℤ)+b ≤ 6*(q : ℤ)-1 := by omega
  have lo : 0 ≤ (q : ℤ)*(6*k.val+b) := mul_nonneg (by omega) (by omega)
  have hi' := mul_le_mul_of_nonneg_left hi (by omega : (0:ℤ) ≤ q)
  unfold halfPitch
  constructor <;> linarith

private theorem lower_inj [NeZero q] (odd : (q : ℤ) = 2*radius q + 1)
    {v w b c : ℤ} {k l u a : ZMod q}
    (sep : v = w ∨ v+2 ≤ w ∨ w+2 ≤ v)
    (hb : 0 ≤ b ∧ b < 6) (hc : 0 ≤ c ∧ c < 6)
    (e : lower q v k.val b u.val = lower q w l.val c a.val) :
    v = w ∧ k = l ∧ b = c ∧ u = a := by
  have ev : v = w := by
    have h := lower_bound odd v k u hb
    have g := lower_bound odd w l a hc
    have nonneg : 0 ≤ halfPitch q := by unfold halfPitch; positivity
    rcases sep with s | s | s
    · exact s
    · linarith [mul_le_mul_of_nonneg_left s nonneg]
    · linarith [mul_le_mul_of_nonneg_left s nonneg]
  subst w
  rw [low_eq odd,low_eq odd,add_assoc,add_assoc,add_right_inj] at e
  have pos : (0 : ℤ) < q := by exact_mod_cast NeZero.pos q
  have z := (Int.ediv_emod_unique (a := (q : ℤ)*(6*l.val+c)+a.val) pos (q := 6*k.val+b)
    (r := u.val)).mpr ⟨(add_comm ..).trans e,by have := ZMod.val_lt u; omega⟩
  have w := (Int.ediv_emod_unique (a := (q : ℤ)*(6*l.val+c)+a.val) pos (q := 6*l.val+c)
    (r := a.val)).mpr ⟨add_comm ..,by have := ZMod.val_lt a; omega⟩
  have f := z.1.symm.trans w.1
  have g := z.2.symm.trans w.2
  exact ⟨rfl,ZMod.val_injective q (by omega),by omega,ZMod.val_injective q (by omega)⟩

private def Sep (a b : ℤ) := a = b ∨ a+2 ≤ b ∨ b+2 ≤ a
private instance (a b : ℤ) : Decidable (Sep a b) := by unfold Sep; infer_instance

private theorem v_separated : ∀ v ∈ V, ∀ w ∈ V, Sep v.x w.x ∧ Sep v.y w.y ∧ Sep v.z w.z := by
  decide +kernel

theorem bare_count [NeZero q] (odd : (q : ℤ) = 2*radius q + 1) :
    (bare q).card = 1512 * q^5 := by
  have inj : Set.InjOn unedited (↑(V.toFinset ×ˢ packed q) : Set (Vec × Index q)) := by
    rintro ⟨v,k,b,u⟩ hv ⟨w,l,c,a⟩ hw e
    have s := v_separated v (List.mem_toFinset.mp (Finset.mem_product.mp hv).1)
      w (List.mem_toFinset.mp (Finset.mem_product.mp hw).1)
    have hb := block_digits b.property
    have hc := block_digits c.property
    obtain ⟨ev,ek,eb,eu⟩ := lower_inj (k := k.1) (l := l.1) (u := u.1) (a := a.1)
      odd s.1 hb.1 hc.1 (congrArg Vec.x e)
    obtain ⟨fv,fk,fb,fu⟩ := lower_inj (k := k.2.1) (l := l.2.1) (u := u.2.1) (a := a.2.1)
      odd s.2.1 hb.2.1 hc.2.1 (congrArg Vec.y e)
    obtain ⟨gv,gk,gb,gu⟩ := lower_inj (k := k.2.2) (l := l.2.2) (u := u.2.2) (a := a.2.2)
      odd s.2.2 hb.2.2 hc.2.2 (congrArg Vec.z e)
    exact Prod.ext ((Vec.mk.injEq ..).mpr ⟨ev,fv,gv⟩)
      (Prod.ext (Prod.ext ek (Prod.ext fk gk)) (Prod.ext
        (Subtype.ext ((Vec.mk.injEq ..).mpr ⟨eb,fb,gb⟩)) (Prod.ext eu (Prod.ext fu gu))))
  rw [bare,Finset.card_image_iff.mpr inj,Finset.card_product,node_count,
    show V.toFinset.card = 7 by decide]
  ring

/-- A transfer records the node v, outward normal n and doubled displacement
β + (2j−1)n from the port center. -/
structure Transfer where
  v : Vec
  n : Vec
  delta : Vec
  deriving DecidableEq

def transfers : List Transfer :=
  (panels.zipIdx 1).flatMap fun ((v,n),i) =>
    (List.range (depth i)).map fun j => ⟨v,n,add (beta i) (scale (2*j+1) n)⟩

def Transfer.deltaLow (a : Transfer) (outward : Bool) : Vec :=
  let u := if outward then a.delta else sub zero a.delta
  ⟨(u.x-1)/2,(u.y-1)/2,(u.z-1)/2⟩

def Transfer.code (outward : Bool) (a : Transfer) : Vec × Vec :=
  (add a.v a.n, a.deltaLow outward)

def atPort (q : ℕ) (code : Vec × Vec) : Vec := add (scale (halfPitch q) code.1) code.2

def edits (q : ℕ) (outward : Bool) : Finset Vec :=
  (transfers.map (Transfer.code outward)).toFinset.image (atPort q)

/-- The finite set Λ of lower corners defining the polycube in §8. -/
def chair (q : ℕ) [NeZero q] : Finset Vec := (bare q \ edits q false) ∪ edits q true

private def tight (s : Vec) := (-2 ≤ s.x ∧ s.x ≤ 1) ∧ (-2 ≤ s.y ∧ s.y ≤ 1) ∧ -2 ≤ s.z ∧ s.z ≤ 1
private instance (s : Vec) : Decidable (tight s) := by unfold tight; infer_instance

theorem transfer_data :
    transfers.length = 32 ∧ ∀ out : Bool, (transfers.map (Transfer.code out)).Nodup ∧
    ∀ a ∈ transfers, tight (a.deltaLow out) ∧
      add (twice (a.deltaLow out)) ones = (if out then a.delta else sub zero a.delta) := by
  decide +kernel

private theorem half_large (hq : 11 ≤ q) : 4 ≤ halfPitch q := by
  have t : (11:ℤ) ≤ q := by omega
  unfold halfPitch
  nlinarith

private theorem distinct_edits {a b x y : ℤ} (hq : 11 ≤ q)
    (hx : -2 ≤ x ∧ x ≤ 1) (hy : -2 ≤ y ∧ y ≤ 1)
    (e : halfPitch q * a + x = halfPitch q * b + y) : a = b ∧ x = y := by
  have h := half_large hq
  rcases lt_trichotomy a b with lt | rfl | lt
  · linarith [mul_le_mul_of_nonneg_left (show a+1 ≤ b by omega) (show 0 ≤ halfPitch q by omega)]
  · omega
  · linarith [mul_le_mul_of_nonneg_left (show b+1 ≤ a by omega) (show 0 ≤ halfPitch q by omega)]

theorem edits_count (hq : 11 ≤ q) (out : Bool) : (edits q out).card = 32 := by
  rw [edits,Finset.card_image_iff.mpr, List.toFinset_card_of_nodup (transfer_data.2 out).1,
    List.length_map,transfer_data.1]
  rintro ⟨a,x⟩ ha ⟨b,y⟩ hb e
  have t (a x : Vec) (h : (a,x) ∈ (transfers.map (Transfer.code out)).toFinset) : tight x := by
    obtain ⟨z,hz,hx⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
    have same : z.deltaLow out = x := congrArg Prod.snd hx
    rw [← same]
    exact ((transfer_data.2 out).2 z hz).1
  have hx := t a x ha
  have hy := t b y hb
  obtain ⟨ea,ex⟩ := distinct_edits (a := a.x) (b := b.x) hq hx.1 hy.1 (congrArg Vec.x e)
  obtain ⟨fa,fx⟩ := distinct_edits (a := a.y) (b := b.y) hq hx.2.1 hy.2.1 (congrArg Vec.y e)
  obtain ⟨ga,gx⟩ := distinct_edits (a := a.z) (b := b.z) hq hx.2.2 hy.2.2 (congrArg Vec.z e)
  exact Prod.ext ((Vec.mk.injEq ..).mpr ⟨ea,fa,ga⟩) ((Vec.mk.injEq ..).mpr ⟨ex,fx,gx⟩)

private def outside (c x w : ℤ) :=
  w+2 ≤ c ∨ c+2 ≤ w ∨ (w+1 = c ∧ 0 ≤ x) ∨ (w-1 = c ∧ x < 0)
private instance (c x w : ℤ) : Decidable (outside c x w) := by unfold outside; infer_instance

private theorem outside_check : ∀ a ∈ transfers, ∀ w ∈ V,
    let c := add a.v a.n
    let x := a.deltaLow true
    outside c.x x.x w.x ∨ outside c.y x.y w.y ∨ outside c.z x.z w.z := by
  decide +kernel

private theorem not_lower [NeZero q] (hq : 11 ≤ q) (odd : (q : ℤ) = 2*radius q + 1)
    {c x w b : ℤ} (k u : ZMod q) (hx : -2 ≤ x ∧ x ≤ 1)
    (hb : 0 ≤ b ∧ b < 6) (out : outside c x w) :
    lower q w k.val b u.val ≠ halfPitch q*c + x := by
  intro e
  have g := lower_bound odd w k u hb
  have h := half_large hq
  have pos : 0 ≤ halfPitch q := by omega
  rcases out with d | d | ⟨d,t⟩ | ⟨d,t⟩
  · linarith [mul_le_mul_of_nonneg_left d pos]
  · linarith [mul_le_mul_of_nonneg_left d pos]
  · rw [← d] at e
    linarith
  · rw [← d] at e
    linarith

theorem pegs_outside [NeZero q] (hq : 11 ≤ q) (odd : (q : ℤ) = 2*radius q + 1) :
    Disjoint (bare q) (edits q true) := by
  apply Finset.disjoint_left.mpr
  intro p hp he
  obtain ⟨⟨w,k,b,u⟩,hw,rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨code,hc,h⟩ := Finset.mem_image.mp he
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hc)
  have hx := ((transfer_data.2 true).2 a ha).1
  have hb := block_digits b.property
  rcases outside_check a ha w (List.mem_toFinset.mp (Finset.mem_product.mp hw).1) with ex | ey | ez
  · exact not_lower hq odd k.1 u.1 hx.1 hb.1 ex (congrArg Vec.x h.symm)
  · exact not_lower hq odd k.2.1 u.2.1 hx.2.1 hb.2.1 ey (congrArg Vec.y h.symm)
  · exact not_lower hq odd k.2.2 u.2.2 hx.2.2 hb.2.2 ez (congrArg Vec.z h.symm)

-- Recover the F block and the local unit index in that block.
private def signBit (x : ℤ) : ℤ := if x < 0 then 1 else 0

private def bits (x : Vec) : Vec := ⟨signBit x.x,signBit x.y,signBit x.z⟩
private def padBlock (a : Transfer) : Vec :=
  sub (add (scale 3 a.n) ⟨3,3,3⟩) (bits (a.deltaLow false))

private theorem pad_check : ∀ a ∈ transfers, a.v ∈ V ∧ a.n ∈ normals ∧
    padBlock a ∈ blocks ∧ mode (padBlock a) = -1 ∧ dot (weight (padBlock a)) a.n = 1 := by
  decide +kernel

theorem unpack_surjective [NeZero q] (v : Vec) (h : Inside q v) :
    ∃ a : Triple q, unpack a = v := by
  have one (x : ℤ) (hx : 0 ≤ x ∧ x < q) :
      (((x.toNat : ZMod q).val : ℤ)) = x := by
    rw [ZMod.val_natCast,Nat.mod_eq_of_lt (by omega)]
    omega
  exact ⟨(v.x.toNat,v.y.toNat,v.z.toNat),(Vec.mk.injEq ..).mpr
    ⟨one _ h.1,one _ h.2.1,one _ h.2.2⟩⟩

private theorem at_pad (odd : (q : ℤ) = 2*radius q + 1) (v n x : ℤ) :
    lower q v (radius q*n+radius q*1) (3*n+3-signBit x) (x+q*signBit x) =
      halfPitch q * (v+n) + x := by
  have e : (q : ℤ)*(2*radius q+1) = (q : ℤ)^2 := by rw [← odd,sq]
  have f := congrArg (fun t => t*n) e
  unfold lower halfPitch
  linarith only [f]

set_option maxHeartbeats 1200000 in
theorem sockets_inside [NeZero q] (hq : 11 ≤ q) (odd : (q : ℤ) = 2*radius q + 1) :
    edits q false ⊆ bare q := by
  intro p hp
  obtain ⟨code,hc,rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hc)
  obtain ⟨hv,hn,hb,hm,hd⟩ := pad_check a ha
  have memk : Inside q (add (scale (radius q) a.n) (scale (radius q) ones)) := by
    have all (n : Vec) (h : n ∈ normals) :
        Inside q (add (scale (radius q) n) (scale (radius q) ones)) := by
      simp only [normals,List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [Inside,add,scale,ones] <;> omega
    exact all _ hn
  have memu : Inside q (add (a.deltaLow false) (scale q (bits (a.deltaLow false)))) := by
    have localU (x : ℤ) (hx : -2 ≤ x ∧ x ≤ 1) : 0 ≤ x+q*signBit x ∧ x+q*signBit x < q := by
      unfold signBit
      split <;> simp <;> omega
    have t := ((transfer_data.2 false).2 a ha).1
    exact ⟨localU _ t.1,localU _ t.2.1,localU _ t.2.2⟩
  obtain ⟨k,hk⟩ := unpack_surjective _ memk
  obtain ⟨u,hu⟩ := unpack_surjective _ memu
  let b : ↥blocks.toFinset := ⟨padBlock a,List.mem_toFinset.mpr hb⟩
  have idx : (k,b,u) ∈ packed q := by
    rw [packed,Finset.mem_filter]
    refine ⟨Finset.mem_univ _,?_⟩
    change (q : ℤ) ∣ dot (weight (padBlock a)) (cellIndex k) - target q (padBlock a) (unpack u)
    have key : dot (weight (padBlock a)) (cellIndex k) = radius q := by
      rw [cellIndex,hk]
      calc
        _ = radius q * dot (weight (padBlock a)) a.n := by simp [sub,add,scale,dot]; ring
        _ = _ := by rw [hd,mul_one]
    simp [key,target,hm,radius]
  apply Finset.mem_image.mpr
  refine ⟨(a.v,k,b,u),Finset.mem_product.mpr ⟨List.mem_toFinset.mpr hv,idx⟩,?_⟩
  change lowerCorner q a.v (unpack k) (padBlock a) (unpack u) = _
  rw [hk,hu]
  exact (Vec.mk.injEq ..).mpr ⟨at_pad odd a.v.x a.n.x (a.deltaLow false).x,
    at_pad odd a.v.y a.n.y (a.deltaLow false).y,at_pad odd a.v.z a.n.z (a.deltaLow false).z⟩

/-- Cardinality of the actual edited set of unit cubes, including all 32
socket removals and 32 peg additions. -/
theorem chair_count [NeZero q] (hq : 1 < q) (cop : q.Coprime 210) :
    (chair q).card = 1512 * q^5 := by
  have large := Offsets.projection_lower_bound hq (Offsets.direction_projects cop)
  have odd : (q : ℤ) = 2*radius q + 1 := by
    obtain ⟨a,ha⟩ := Offsets.admissible_odd (q := q) (by simpa using cop)
    unfold radius
    omega
  have diff := Finset.card_sdiff_add_card_eq_card (sockets_inside large odd)
  rw [chair,Finset.card_union_of_disjoint
    (Disjoint.mono_left Finset.sdiff_subset (pegs_outside large odd)),edits_count large,
    ← edits_count large false,diff,bare_count odd]

theorem example_count : (chair 11).card = 243509112 := by
  rw [chair_count (by decide) (by decide)]
  rfl

end Chair.Network
