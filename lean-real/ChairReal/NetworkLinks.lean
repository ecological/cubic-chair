import ChairReal.NetworkTips

/-!
# Reciprocal links between the physical network nodes

The socket and peg equations use lower corners, while node positions and
transfer vectors use doubled centers. The two donor steps return to
within four doubled units of the original node. Separation then forces
a return to that very node and port. The two steps have the same error,
so both errors vanish.
-/

namespace Chair.Network
open Chair.Lattice Chair.Dissection Chair.Panels Chair.Census Chair.Rotations Chair.Spatial Set

variable {q : ℕ} {S : Set Γ} {g h k : Γ} {a b c : Transfer}

private theorem vecEq (x y : Vec) : x = y ↔ x.x = y.x ∧ x.y = y.y ∧ x.z = y.z := by
  cases x; cases y; simp only [Vec.mk.injEq]

private theorem frame_inj (g : Γ) : Function.Injective (act g.2.val) := by
  intro x y e
  have m : act (transposeFrame g.2.val) g.2.val = identity :=
    (show ∀ r ∈ allFrames, act (transposeFrame r) r = identity
      by decide +kernel) _ g.2.property
  have f := congrArg (act (transposeFrame g.2.val)) e
  rw [← act_compose,← act_compose,m] at f
  exact f

private theorem point_dbl (g : Γ) (x : Vec) :
    dbl (point g x) = add (sub (dbl g.1) (act g.2.val ones)) (act g.2.val (dbl x)) := by
  simp only [point,dbl,twice,act_add]
  simp only [vecEq,add,sub]
  omega

private theorem transfer_dbl (q : ℕ) (out : Bool) (ha : a ∈ tips) :
    dbl (atPort q (a.code out)) =
      add (scale (2*halfPitch q) (add a.v a.n)) (if out then a.delta else sub zero a.delta) := by
  have e := ((transfer_data.2 out).2 _ (List.mem_filter.mp ha).1).2
  rw [← e]
  simp only [dbl,atPort,Transfer.code,twice,vecEq,add,scale]
  constructor
  · ring
  constructor <;> ring

private theorem port_dbl (q : ℕ) (g : Γ) (out : Bool) (ha : a ∈ tips) :
    dbl (point g (atPort q (a.code out))) =
      add (add (nodeAt q g a.v) (scale (2*halfPitch q) (act g.2.val a.n)))
        (if out then act g.2.val a.delta else sub zero (act g.2.val a.delta)) := by
  rw [point_dbl,transfer_dbl q out ha,act_add,act_scale,act_add]
  cases out <;> simp [nodeAt,act_sub,act_zero,add,scale,mul_add,add_assoc]

private theorem donor_step (ha : a ∈ tips) (hb : b ∈ tips)
    (hit : point h (atPort q (b.code true)) = point g (atPort q (a.code false)))
    (normal : add (act g.2.val a.n) (act h.2.val b.n) = zero) :
    add (nodeAt q h b.v) (add (act g.2.val a.delta) (act h.2.val b.delta)) =
      add (nodeAt q g a.v) (scale (4*halfPitch q) (act g.2.val a.n)) := by
  have e := congrArg dbl hit
  rw [port_dbl q h true hb,port_dbl q g false ha] at e
  have n := congrArg (scale (2*halfPitch q)) normal
  simp only [Bool.false_eq_true,if_true,if_false,vecEq,add,sub,scale,zero] at e n ⊢
  constructor
  · linarith only [e.1,n.1]
  constructor
  · linarith only [e.2.1,n.2.1]
  · linarith only [e.2.2,n.2.2]

/-- The transfer vector of a tip at depth one or two differs from
twice its normal by a vector in the eight sign triples. -/
private theorem tip_data :
    ∀ a ∈ tips, a.v ∈ V ∧ sub a.delta (twice a.n) ∈ corners ∧
      ∀ b ∈ tips, a.v = b.v → a.n = b.n → a = b := by
  decide +kernel

private theorem tip_bound (g : Γ) (ha : a ∈ tips) :
    sub (act g.2.val a.delta) (twice (act g.2.val a.n)) ∈ corners := by
  have signs : ∀ r ∈ allFrames, ∀ v ∈ corners, act r v ∈ corners := by decide +kernel
  have m := signs _ g.2.property _ (tip_data a ha).2.1
  rwa [act_sub,twice,act_add] at m

private theorem error_bound (ha : a ∈ tips) (hb : b ∈ tips)
    (normal : add (act g.2.val a.n) (act h.2.val b.n) = zero) :
    let d := add (act g.2.val a.delta) (act h.2.val b.delta)
    d.x.natAbs ≤ 2 ∧ d.y.natAbs ≤ 2 ∧ d.z.natAbs ≤ 2 := by
  have size : ∀ v ∈ corners, v.x.natAbs = 1 ∧ v.y.natAbs = 1 ∧ v.z.natAbs = 1 := by
    decide +kernel
  have m := size _ (tip_bound g ha)
  have n := size _ (tip_bound h hb)
  simp only [twice,vecEq,add,sub,zero] at normal m n ⊢
  omega

private theorem return_step (ha : a ∈ tips) (hb : b ∈ tips) (hc : c ∈ tips)
    (first : point h (atPort q (b.code true)) = point g (atPort q (a.code false)))
    (n : add (act g.2.val a.n) (act h.2.val b.n) = zero)
    (second : point k (atPort q (c.code true)) = point h (atPort q (b.code false)))
    (m : add (act h.2.val b.n) (act k.2.val c.n) = zero) :
    sub (nodeAt q g a.v) (nodeAt q k c.v) =
      add (add (act g.2.val a.delta) (act h.2.val b.delta))
        (add (act h.2.val b.delta) (act k.2.val c.delta)) := by
  have x := donor_step ha hb first n
  have y := donor_step hb hc second m
  have z := congrArg (scale (4*halfPitch q)) n
  simp only [vecEq,scale,add,sub,zero,mul_add,mul_zero] at x y z ⊢
  omega

theorem reciprocal (sep : NodeSep q S) (force : Forced q S) : Links q S := by
  intro g hg a ha
  obtain ⟨h,hh,b,hb,first,n⟩ := force g hg a ha
  obtain ⟨k,hk,c,hc,second,m⟩ := force h hh b hb
  have ret := return_step ha hb hc first n second m
  have close := sep g hg a.v (tip_data _ ha).1 k hk c.v (tip_data _ hc).1
  have same : g = k ∧ a.v = c.v := by
    have x := error_bound ha hb n
    have y := error_bound hb hc m
    simp only [ret,add] at close x y
    apply close <;> omega
  obtain ⟨rfl,ev⟩ := same
  have en : a.n = c.n := by
    apply frame_inj g
    simp only [vecEq,add,zero] at n m ⊢
    omega
  have ec := (tip_data a ha).2.2 c hc ev en
  subst c
  have opposite : add (act g.2.val a.delta) (act h.2.val b.delta) = zero := by
    simp only [vecEq,sub,add,zero] at ret ⊢
    omega
  have step := donor_step ha hb first n
  rw [opposite,show ∀ v, add v zero = v by intro v; simp [add,zero]] at step
  exact ⟨h,hh,b,hb,step,n,opposite⟩

private theorem point_undo (g : Γ) (x : Vec) : point g (point (g⁻¹ : Γ) x) = x := by
  rw [← point_mul,mul_inv_cancel]
  change add zero (act identity x) = x
  simp [zero,identity,act,coord,add]

private theorem relative_dbl (q : ℕ) (g : Γ) (x v : Vec) :
    sub (dbl (point g x)) (nodeAt q g v) =
      act g.2.val (dbl (sub x (scale (halfPitch q) v))) := by
  have e : dbl (sub x (scale (halfPitch q) v)) =
      sub (dbl x) (scale (2*halfPitch q) v) := by
    simp only [dbl,twice,scale,sub,add,vecEq]
    constructor
    · ring
    constructor <;> ring
  rw [point_dbl,nodeAt,e,act_sub,act_scale]
  simp only [vecEq,add,sub]
  omega

private def near (x : Vec) := x.x.natAbs ≤ 5 ∧ x.y.natAbs ≤ 5 ∧ x.z.natAbs ≤ 5

private theorem local_bound (g : Γ) (u : Vec) (m : near (act g.2.val (dbl u))) :
    u.x.natAbs ≤ 4 ∧ u.y.natAbs ≤ 4 ∧ u.z.natAbs ≤ 4 := by
  have h (i : Fin 3) : (component (act g.2.val (dbl u)) i).natAbs ≤ 5 := by
    fin_cases i
    · exact m.1
    · exact m.2.1
    · exact m.2.2
  have b (i : Fin 3) : (component (dbl u) i).natAbs ≤ 5 := by
    have e := h (poseAxis g.2.val i)
    rw [signedCoord g.2.property] at e
    split at e <;> omega
  have x := b 0
  have y := b 1
  have z := b 2
  simp [component,dbl,twice,add,ones] at x y z
  omega

private theorem near_node [NeZero q] (hq : 1 < q) (cop : q.Coprime 210)
    {v : Vec} (hv : v ∈ V) {x : Vec} (m : near (sub (dbl x) (nodeAt q g v))) :
    ∃ y ∈ chair q, point g y = x := by
  let y := point (g⁻¹ : Γ) x
  let u := sub y (scale (halfPitch q) v)
  have e : point g y = x := point_undo g x
  have h : near (act g.2.val (dbl u)) := by
    unfold u
    rw [← relative_dbl,e]
    exact m
  have eq : add (scale (halfPitch q) v) u = y := by simp [u,add,sub]
  exact ⟨y,eq ▸ heart hq cop hv (local_bound g u h),e⟩

private theorem center_exact (hq : 1 < q) {v w : Vec}
    (m : near (sub (nodeAt q g v) (nodeAt q g w))) : v = w := by
  have large : 5 < 2*halfPitch q := by
    have : (2 : ℤ) ≤ q := by omega
    unfold halfPitch
    nlinarith
  have eq {a x y : ℤ} (h : (a + 2*halfPitch q*x - (a + 2*halfPitch q*y)).natAbs ≤ 5) :
      x = y := by
    have hi : 2*halfPitch q*x - 2*halfPitch q*y ≤ 5 := by omega
    have lo : 2*halfPitch q*y - 2*halfPitch q*x ≤ 5 := by omega
    have nn : 0 ≤ 2*halfPitch q := by omega
    rcases lt_trichotomy x y with lt | rfl | lt
    · linarith [mul_le_mul_of_nonneg_left (show x+1 ≤ y by omega) nn]
    · rfl
    · linarith [mul_le_mul_of_nonneg_left (show y+1 ≤ x by omega) nn]
  apply frame_inj g
  exact (vecEq ..).mpr ⟨eq m.1,eq m.2.1,eq m.2.2⟩

/-- One unit cube centered within five doubled units of both nodes
belongs to each tile's intact central box. Within a single tile the
distinct nodes are farther apart than this. -/
theorem separated [NeZero q] (hq : 1 < q) (cop : q.Coprime 210) (h : DisjointCopies q S) :
    NodeSep q S := by
  intro g hg v hv k hk w hw
  let a := nodeAt q g v
  let b := nodeAt q k w
  change (a.x-b.x).natAbs ≤ 4 → (a.y-b.y).natAbs ≤ 4 → (a.z-b.z).natAbs ≤ 4 → _
  intro hx hy hz
  let x : Vec := ⟨a.x/2,a.y/2,a.z/2⟩
  have left : near (sub (dbl x) a) := by
    simp only [near,sub,dbl,twice,x,add,ones]
    omega
  have right : near (sub (dbl x) b) := by
    simp only [near,sub,dbl,twice,x,add,ones]
    omega
  obtain ⟨u,hu,eu⟩ := near_node hq cop hv left
  obtain ⟨t,ht,et⟩ := near_node hq cop hw right
  have eq := h g hg u hu k hk t ht (eu.trans et.symm)
  refine ⟨eq,center_exact (g := g) hq ?_⟩
  have bound : near (sub a b) := ⟨hx.trans (by decide),hy.trans (by decide),hz.trans (by decide)⟩
  unfold a b at bound
  rwa [← eq] at bound

private theorem point_inj (g : Γ) : Function.Injective (point g) := by
  intro x y e
  apply frame_inj g
  simp only [point,vecEq,add,add_right_inj] at e
  exact (vecEq ..).mpr e

private theorem normal_in_frame (g h : Γ) {n : Vec} (hn : n ∈ normals) :
    ∃ m ∈ normals, act h.2.val m = act g.2.val n := by
  have table : ∀ r ∈ allFrames, ∀ v ∈ normals, act r v ∈ normals ∧
      ∃ m ∈ normals, act r m = v := by decide +kernel
  exact (table _ h.2.property _ (table _ g.2.property _ hn).1).2

private theorem point_step (g : Γ) (x n : Vec) :
    point g (add x n) = add (point g x) (act g.2.val n) := by
  simp only [point,act_add]
  simp only [add,add_assoc]

/-- The five walls constrain the donor's own face neighbors. The
degree test then identifies its cube as a tip with opposing normal. -/
theorem forced [NeZero q] (hq : 1 < q) (cop : q.Coprime 210) (sep : DisjointCopies q S)
    (fills : ∀ g ∈ S, ∀ a ∈ tips, ∃ h ∈ S, ∃ y ∈ chair q,
      point h y = point g (atPort q (a.code false))) : Forced q S := by
  intro g hg a ha
  obtain ⟨h,hh,y,hy,eq⟩ := fills _ hg _ ha
  obtain ⟨empty,walls⟩ := socket_faces hq cop ha
  have ne : h ≠ g := by
    rintro rfl
    exact empty (point_inj h eq ▸ hy)
  have tn : ∀ a ∈ tips, a.n ∈ normals := by decide +kernel
  obtain ⟨n,hn,face⟩ := normal_in_frame g h (tn _ ha)
  have only (m : Vec) (hm : m ∈ normals) (hit : add y m ∈ chair q) : m = n := by
    obtain ⟨l,hl,normal⟩ := normal_in_frame h g hm
    by_cases e : l = a.n
    · rw [e] at normal
      exact frame_inj h (normal.symm.trans face.symm)
    · apply False.elim
      apply ne (sep h hh _ hit g hg _ (walls l hl e) ?_)
      rw [point_step,point_step,normal,eq]
  obtain ⟨b,hb,rfl,opposite⟩ := tip_degree hq cop hy hn only
  refine ⟨h,hh,b,hb,eq,?_⟩
  have e := congrArg (act h.2.val) opposite
  rw [act_add,act_zero,face] at e
  simp only [vecEq,add,zero] at e ⊢
  omega

end Chair.Network
