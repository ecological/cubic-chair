import Chair.JunctionTable

/-! # A persistent exceptional corner forces an outward junction

Recentring at the corner makes every subsequent shift zero. Two parent
steps suffice to determine the occupied octants and their hole directions.
-/
namespace Chair.Census.Junction
open Chair.Dissection Chair.Contacts Chair.Rotations
abbrev Legal := GridTiling rotations binaryBetween
def far (p : Pose) : Vec := sub p.d (act p.h ones)
def Edge (T : Pose → Prop) (p q : Pose) : Prop :=
  T p ∧ T q ∧ p ≠ q ∧ adjacent p q = true ∧ relative p q ∈ exceptional
def At (T : Pose → Prop) (x : Vec) : Prop := ∃ p q, Edge T p q ∧ far p = x

variable {T : Pose → Prop} {a x : Vec} {p q : Pose}

def shift (a : Vec) (p : Pose) : Pose := composePose ⟨identity,a⟩ p

theorem shift_eq (a : Vec) (p : Pose) : shift a p = ⟨p.h,add a p.d⟩ := by rfl

theorem id_rot (a : Vec) : (⟨identity,a⟩ : Pose).h ∈ rotations := by
  change identity ∈ rotations
  decide +kernel

theorem child_frame {k : Pose} (hk : k ∈ K) : k.h ∈ rotations :=
  (mem_rotations_iff _).mpr (proper_frames k hk).2

theorem frame_inflate (hp : p.h ∈ rotations) {k : Pose} (hk : k ∈ K) :
    (inflate p k).h ∈ rotations := rotation_product _ hp _ (child_frame hk)

private theorem far_first (a : Vec) (p : Pose) (h : p.h ∈ rotations) :
    far (composePose ⟨identity,a⟩ (inflate p first)) = add a (twice (far p)) := by
  have z : act p.h identity = p.h := congrArg Pose.h (compose_root h)
  have g : add (act p.h first.d) (act p.h ones) = zero := by
    rw [← act_add, show add first.d ones = zero by decide, act_zero]
  change far (shift a (inflate p first)) = _
  simp only [shift_eq, far, inflate, composePose,expand, first, z,twice,add,sub,zero,Vec.mk.injEq] at g ⊢
  omega

private theorem child_shift (a : Vec) (p k : Pose) :
    composePose (expand a p) k = composePose ⟨identity,a⟩ (inflate p k) := by
  rw [inflate,← pose_assoc]
  have e : composePose ⟨identity,a⟩ (expand zero p) = expand a p := by
    simp [composePose,expand,act,coord,identity,zero,add]
  rw [e]

private theorem in_parent (t : GridTiling rotations binaryBetween T)
    {a : Vec} (co : ∀ c, GroupAt T c → SameParity a c.d)
    (hp : T p) : ∃ b, Parent T a b ∧ ∃ k ∈ K,
      composePose ⟨identity,a⟩ (inflate b k) = p := by
  obtain ⟨c,hc,⟨k,hk,e⟩,_⟩ := t.unique_group hp
  obtain ⟨b,rfl⟩ := expand_of_parity (co c hc)
  exact ⟨b,hc,k,hk,(child_shift a b k).symm.trans e⟩

theorem ascend (t : Legal T) (co : ∀ c, GroupAt T c → SameParity a c.d)
    (edge : At T x) : ∃ y, At (Parent T a) y ∧ x = add a (twice y) := by
  obtain ⟨p,q,⟨hp,hq,ne,h,he⟩,rfl⟩ := edge
  obtain ⟨b,hb,k,hk,rfl⟩ := in_parent t co hp
  obtain ⟨c,hc,l,hl,rfl⟩ := in_parent t co hq
  have u := t.parent_grid co
  have fb := u.frame b hb
  have fk := (mem_rotations_iff _).mpr (proper_frames k hk).2
  have fg : (⟨identity,a⟩ : Pose).h ∈ rotations := by
    change identity ∈ rotations
    decide +kernel
  have step := adjacent_unmove fg h
  have f : (inflate b k).h ∈ rotations := rotation_product _ fb _ fk
  rw [relative_move fg f] at he
  have hf : (expand zero b).h ∈ rotations := fb
  by_cases e : b = c
  · subst c
    have d : k ≠ l := by rintro rfl; exact ne rfl
    rw [inflate,inflate,relative_move hf fk] at he
    exact False.elim (no_both _ (sibling_closed k hk l hl d (adjacent_unmove hf step)) he)
  · have proj := (inflate_pair fb (u.frame c hc) (u.separate b hb c hc e) hk hl).2 step
    have hr := u.contact_in_extension hb hc e proj
    rw [← inflate_relative fb c l] at step he
    change relative (composePose (expand zero b) k) _ ∈ _ at he
    rw [relative_move hf fk] at he
    have hstep := adjacent_unmove hf step
    rcases List.mem_append.mp hr with ho|hex
    · exact False.elim (no_both _ (seam_closed _ ho k hk l hl hstep) he)
    obtain ⟨rfl,rfl,_⟩ := across_exception _ hex k hk l hl (near_of_adjacent hstep) he
    exact ⟨_,⟨b,c,⟨hb,hc,e,proj,hex⟩,rfl⟩,far_first a b fb⟩

private def coords (v : Vec) (i : Fin 3) :=
  if i = 0 then v.x else if i = 1 then v.y else v.z

theorem unique_corner (t : Legal T) {y : Vec} (hx : At T x) (hy : At T y) : x = y := by
  let P (U : Pose → Prop) (w : Chair.Descent.Vec) :=
    Legal U ∧ ∃ b c, At U b ∧ At U c ∧ coords (sub b c) = w
  have step : ∀ U z, P U z → ∃ V w, P V w ∧ ∀ i, z i = 2 * w i := by
    rintro U _ ⟨u,b,c,hb,hc,rfl⟩
    obtain ⟨a,co⟩ := u.common_parity
    obtain ⟨r,hr,rfl⟩ := ascend u co hb
    obtain ⟨s,hs,rfl⟩ := ascend u co hc
    refine ⟨_,_,⟨u.parent_grid co,r,s,hr,hs,rfl⟩,?_⟩
    intro i
    simp only [coords,sub,add,twice]
    split
    · omega
    · split <;> omega
  have h := Chair.Descent.vanishes_of_descent P step
    (show P T (coords (sub x y)) from ⟨t,x,y,hx,hy,rfl⟩)
  have a : x.x - y.x = 0 := congrFun h 0
  have b : x.y - y.y = 0 := congrFun h 1
  have c : x.z - y.z = 0 := congrFun h 2
  cases x; cases y
  simp only [Vec.mk.injEq] at *
  omega

def Centered (T : Pose → Prop) : Prop := Legal T ∧ At T zero

theorem parent (h : Centered T) : Centered (Parent T zero) := by
  obtain ⟨a,co⟩ := h.1.common_parity
  obtain ⟨w,_,e⟩ := ascend h.1 co h.2
  have even : ∀ c, GroupAt T c → SameParity zero c.d := by
    intro c hc
    have eq := co c hc
    simp only [SameParity,zero,twice,add,Vec.mk.injEq] at eq e ⊢
    omega
  obtain ⟨z,hz,ez⟩ := ascend h.1 even h.2
  have ze : z = zero := by
    cases z
    simp only [zero,twice,add,Vec.mk.injEq] at ez ⊢
    omega
  exact ⟨h.1.parent_grid even,ze ▸ hz⟩

theorem out_iff (p : Pose) : far p = zero ↔ p = outward p.h := by
  cases p
  simp only [far,sub,zero,outward,Vec.mk.injEq,Pose.mk.injEq]
  constructor
  · intro h
    exact ⟨trivial,by rename_i r d; change d = act r ones; cases d; generalize act r ones = y at *; cases y; simp only [Vec.mk.injEq] at *; omega⟩
  · rintro ⟨_,e⟩
    rw [e]
    omega

theorem edge_data (t : Legal T) (e : Edge T p q) (a : far p = zero) :
    far q = zero ∧ q.d ≠ p.d := by
  have hr := t.frame p e.1
  have h := (far_data p.h hr).2.1 _ e.2.2.2.2
  rw [← (out_iff _).mp a,show composePose p (relative p q) = q from undo_pose hr q] at h
  exact ⟨by simp [far,h.1,sub,zero], by rw [(out_iff p).mp a]; exact h.2⟩


theorem outside_origin (h : Centered T) (hp : T p) : p.d ≠ zero := by
  intro ep
  obtain ⟨r,s,e,a⟩ := h.2
  obtain ⟨b,ne⟩ := edge_data h.1 e a
  have claim (q : Pose) (hq : T q) (eq : far q = zero) : q.d = act p.h ones := by
    have data := (far_data q.h (h.1.frame q hq)).1
    rw [← (out_iff q).mp eq] at data
    have hc : q.d ∈ corners ∧ q.d ∈ cells q := by
      rw [show q.d = act q.h ones from congrArg Pose.d ((out_iff q).mp eq)]
      exact data
    apply Classical.byContradiction; intro hn
    have sep : p ≠ q := by
      rintro rfl
      rw [ep] at hc
      exact (show zero ∉ corners by decide) hc.1
    have hm := (far_data p.h (h.1.frame p hp)).2.2.1 _ hc.1 hn
    rw [← ep] at hm
    exact h.1.separate p hp q hq sep _ hm hc.2
  exact ne ((claim s e.2.1 b).trans (claim r e.1 a).symm)

private theorem outer_cell (h : Centered T) (hp : Parent T zero p)
    (hc : x ∈ corners) (hx : x ∈ cells p) :
    ∃ q, T q ∧ q.d = x ∧ x ∈ cells q ∧ add x (act q.h ones) = twice p.d := by
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
  have fp := (parent h).1.frame p hp
  obtain ⟨k,hk,dk,ek⟩ := (far_data p.h fp).2.2.2.1 v hv
  let q := inflate p k
  have dq : q.d = cell p v := by simp [q,inflate,composePose,expand,dk,zero,add,cell]
  have eq : add (cell p v) (act q.h ones) = twice p.d := by
    change add (add (twice p.d) (act p.h v)) (act (act p.h k.h) ones) = _
    generalize twice p.d = w; cases w; simp only [add,zero,Vec.mk.injEq] at ek ⊢
    omega
  refine ⟨q,hp.2 k hk,dq,?_,eq⟩
  have hn : sub zero (cell p v) ∈ corners :=
    (show ∀ d ∈ corners, sub zero d ∈ corners by decide) _ hc
  have hd : sub zero (cell p v) ≠ act q.h ones := by
    intro ee
    apply outside_origin (parent h) hp
    rw [← ee] at eq
    generalize cell p v = w at eq
    cases p
    simp only [sub,zero,add,twice,Vec.mk.injEq] at eq ⊢
    rename_i r d
    cases d
    simp only [Vec.mk.injEq] at *
    omega
  have m := (far_data q.h (frame_inflate fp hk)).2.2.1 _ hn hd
  obtain ⟨u,hu,eu⟩ := List.mem_map.mp m
  refine List.mem_map.mpr ⟨u,hu,?_⟩
  change add (twice q.d) (act q.h u) = _
  rw [dq]
  generalize cell p v = y at *
  cases y
  simp only [cell,add,zero,twice,sub,Vec.mk.injEq] at eu ⊢
  omega

theorem forced (h : Centered T) (hx : x ∈ corners) :
    ∃ p, T p ∧ p.d = x ∧ act p.h ones = x := by
  have hs : Site x := (show ∀ d ∈ corners, Site d by unfold Site; decide) _ hx
  obtain ⟨b,hb,m⟩ := (parent (parent h)).1.cover x hs
  obtain ⟨c,hc,ec,mc,_⟩ := outer_cell (parent h) hb hx m
  obtain ⟨p,hp,ep,_,eq⟩ := outer_cell h hc hx mc
  refine ⟨p,hp,ep,?_⟩
  rw [ec] at eq
  generalize act p.h ones = y at *
  cases y; cases x
  simp only [add,twice,Vec.mk.injEq] at eq ⊢
  omega


open Chair.Junctions (choices)

def Contains (T : Pose → Prop) (s : List Pose) : Prop := ∀ p ∈ s, T p

private theorem grow_exists (h : Centered T) (ds : List Vec) (hc : ds ⊆ corners)
    (hd : ds.Nodup) :
    ∃ s ∈ grow ds, Contains T s ∧ ∀ p ∈ s, p.d ∈ ds ∧ p ∈ choices p.d := by
  induction ds with
  | nil => exact ⟨[],by simp [grow],by simp [Contains],by simp⟩
  | cons d ds ih =>
    obtain ⟨hn,hds⟩ := List.nodup_cons.mp hd
    obtain ⟨s,hs,m,v⟩ := ih (fun _ e => hc (List.mem_cons_of_mem _ e)) hds
    have dc := hc (List.mem_cons_self (a := d))
    obtain ⟨p,hp,ep,fp⟩ := forced h dc
    have pc : p ∈ choices d := by
      have e := choice_spec _ (h.1.frame _ hp)
      unfold outward at e
      rw [fp,← ep] at e
      rw [← ep]; exact e
    have fit : s.all (fits p) = true := by
      apply List.all_eq_true.mpr
      intro q hq
      obtain ⟨qd,qc⟩ := v q hq
      have ne : d ≠ q.d := fun e => hn (e.symm ▸ qd)
      unfold fits
      cases near_eq : near p q with
      | false => rfl
      | true =>
        have aq := neighbor d dc _ (hc (List.mem_cons_of_mem _ qd)) ne p pc q qc near_eq
        have eq : p ≠ q := by rintro rfl; exact ne ep.symm
        exact List.contains_iff_mem.mpr (h.1.contact_in_extension hp (m q hq) eq aq)
    refine ⟨p::s,?_,?_,?_⟩
    · rw [grow]
      exact List.mem_flatMap.mpr ⟨p,pc,List.mem_map.mpr ⟨s,List.mem_filter.mpr ⟨hs,fit⟩,rfl⟩⟩
    · intro q hq
      rcases List.mem_cons.mp hq with rfl|hq
      · exact hp
      · exact m q hq
    · intro q hq
      rcases List.mem_cons.mp hq with rfl|hq
      · rw [ep]; exact ⟨List.mem_cons_self,pc⟩
      · exact ⟨List.mem_cons_of_mem _ (v q hq).1,(v q hq).2⟩

theorem contains_star (h : Centered T) : ∃ s ∈ stars, Contains T s := by
  obtain ⟨s,hg,m,_⟩ := grow_exists h corners (List.Subset.refl _) (by decide)
  exact ⟨s,table.mem_iff.mp hg,m⟩

variable {s u : List Pose}

theorem star_info (hs : s ∈ stars) (hp : p ∈ s) :
    p.h ∈ rotations ∧ far p = zero ∧ p.d ∈ cells p ∧ inflate p first = p := by
  obtain ⟨r,e,m⟩ := (star_data s hs).2.2.1 _ hp
  have f : far p = zero := by simp [far,e,zero,sub]
  have eq := (far_data p.h r).2.2.2.2
  rw [← (out_iff p).mp f] at eq
  exact ⟨r,f,m,eq⟩

theorem far_mem (t : Legal T) (hs : s ∈ stars) (m : Contains T s)
    (hp : T p) (e : far p = zero) : p ∈ s := by
  have d := (far_data p.h (t.frame p hp)).1
  rw [← (out_iff p).mp e] at d
  rw [← show p.d = act p.h ones from congrArg Pose.d ((out_iff p).mp e)] at d
  rw [← (star_data s hs).1] at d
  obtain ⟨q,hq,eq⟩ := List.mem_map.mp d.1
  have hit := (star_info hs hq).2.2.1
  rw [eq] at hit
  have same : p = q := Classical.byContradiction fun ne =>
    t.separate p hp q (m _ hq) ne _ d.2 hit
  exact same.symm ▸ hq

theorem star_unique (t : Legal T) (hs : s ∈ stars) (hu : u ∈ stars)
    (m : Contains T s) (n : Contains T u) : s = u :=
  star_separation s hs u hu fun _ hp =>
    far_mem t hu n (m _ hp) (star_info hs hp).2.1

theorem parent_contains (h : Centered T) (hs : s ∈ stars) (m : Contains T s) :
    Contains (Parent T zero) s := by
  obtain ⟨u,hu,n⟩ := contains_star (parent h)
  have c : Contains T u := by
    intro p hp
    have e : T (inflate p first) := (n p hp).2 _ first_mem
    rwa [(star_info hu hp).2.2.2] at e
  rwa [star_unique h.1 hs hu m c]

theorem exact_edges (h : Centered T) (hs : s ∈ stars) (m : Contains T s) (p q : Pose) :
    Edge T p q ↔ (p,q) ∈ directed s := by
  rw [directed_iff]
  constructor
  · intro e
    have a := unique_corner h.1 (show At T (far p) from ⟨p,q,e,rfl⟩) h.2
    exact ⟨far_mem h.1 hs m e.1 a,far_mem h.1 hs m e.2.1 (edge_data h.1 e a).1,e.2.2⟩
  · rintro ⟨hp,hq,b⟩
    exact ⟨m _ hp,m _ hq,b⟩

end Chair.Census.Junction
