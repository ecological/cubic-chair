import ChairReal.NetworkPorts
import Chair.HandLocal

/-!
# Recovering a logical chair tiling from the physical port links

A logical cell is represented by its doubled center. A port link moves
that center by two signed unit steps, so the linked copy is on the same
logical grid. Separation of nodes then gives unique cell ownership.
-/

namespace Chair.Network
open Chair.Lattice Chair.Dissection Chair.Panels Chair.Census Chair.Rotations Chair.Contacts Set

variable {q : ℕ} {S : Set Γ} {a : Vec} {p r : Pose}

private def nodePosition (q : ℕ) (a x : Vec) :=
  add (twice a) (scale (2 * halfPitch q) x)

private theorem node_position {g : Γ} (hf : g.2.val = p.h) (v : Vec) :
    nodeAt q g v = nodePosition q a (cell p v) ↔
    sub (dbl g.1) (act g.2.val ones) = add (twice a) (scale (4*halfPitch q) p.d) := by
  have eq : nodePosition q a (cell p v) =
      add (add (twice a) (scale (4*halfPitch q) p.d)) (scale (2*halfPitch q) (act g.2.val v)) := by
    simp only [nodePosition,cell,scale,add,twice,hf,Vec.mk.injEq]
    constructor
    · ring
    constructor <;> ring
  rw [eq,nodeAt]
  simp only [add,sub,Vec.mk.injEq,add_left_inj]

private theorem node_step (q : ℕ) (a x n : Vec) :
    add (nodePosition q a x) (scale (4*halfPitch q) n) =
      nodePosition q a (add x (twice n)) := by
  simp only [nodePosition,scale,add,twice,Vec.mk.injEq]
  constructor
  · ring
  constructor <;> ring

theorem AtGrid.signed (h : AtGrid q S a p) : p.h ∈ allFrames := by
  obtain ⟨g,_,hf,_⟩ := h
  rw [← hf]
  exact g.2.property

private theorem logical_site (hp : AtGrid q S a p) {v : Vec} (hv : v ∈ V) : Site (cell p v) :=
  site_of_mem (proper_frame hp.signed)
    ((proper_cells p).mem_iff.mpr (List.mem_map.mpr ⟨v,hv,rfl⟩))

private theorem recover_from_node {g : Γ} (hg : g ∈ S) {v x : Vec} (hv : v ∈ V)
    (hx : Site x) (he : nodeAt q g v = nodePosition q a x) :
    ∃ r, AtGrid q S a r ∧ g.2.val = r.h ∧ cell r v = x := by
  have odd : ∀ f ∈ allFrames, ∀ w ∈ V, Site (act f w) := by
    unfold Site
    decide +kernel
  let u := act g.2.val v
  have hu : Site u := odd _ g.2.property _ hv
  let d : Vec := ⟨(x.x-u.x)/2,(x.y-u.y)/2,(x.z-u.z)/2⟩
  let r : Pose := ⟨g.2.val,d⟩
  have hit : cell r v = x := by
    change add (twice d) u = x
    cases x
    simp only [Site,d,twice,add,Vec.mk.injEq] at hu hx ⊢
    omega
  refine ⟨r,⟨g,hg,rfl,(node_position (p := r) rfl v).mp ?_⟩,rfl,hit⟩
  rwa [hit]

private theorem pose_unique (hq : 1 < q) (f : p.h = r.h)
    (e : add (twice a) (scale (4*halfPitch q) p.d) = add (twice a) (scale (4*halfPitch q) r.d)) :
    p = r := by
  have pos : (4 * halfPitch q) ≠ 0 := by
    have hp : (0:ℤ) < q := by omega
    unfold halfPitch
    positivity
  simp only [add,scale,Vec.mk.injEq,add_right_inj] at e
  exact (Pose.mk.injEq ..).mpr ⟨f,(Vec.mk.injEq ..).mpr
    ⟨mul_left_cancel₀ pos e.1,mul_left_cancel₀ pos e.2.1,mul_left_cancel₀ pos e.2.2⟩⟩

theorem logical_unique (hq : 1 < q) (sep : NodeSep q S)
    (hp : AtGrid q S a p) (hr : AtGrid q S a r)
    {v w : Vec} (hv : v ∈ V) (hw : w ∈ V) (e : cell p v = cell r w) :
    p = r ∧ v = w := by
  obtain ⟨g,hg,fg,og⟩ := hp
  obtain ⟨h,hh,fh,oh⟩ := hr
  have eq : nodeAt q g v = nodeAt q h w := by
    rw [(node_position fg v).mpr og,(node_position fh w).mpr oh,e]
  have same := sep g hg v hv h hh w hw
  rw [eq] at same
  obtain ⟨rfl,m⟩ := same (by simp [sub]) (by simp [sub]) (by simp [sub])
  exact ⟨pose_unique hq (fg.symm.trans fh) (og.symm.trans oh),m⟩

private theorem tip_site : ∀ t ∈ tips, t.v ∈ V := by decide +kernel

/-- A mechanical link gives a matched logical neighbor in the same grid.
The output is the actual pose induced by the linked physical copy. -/
theorem logical_link (links : Links q S) (hp : AtGrid q S a p) {t : Transfer} (ht : t ∈ tips) :
    ∃ r, AtGrid q S a r ∧ ∃ u ∈ tips, Matched p t r u := by
  have site := logical_site hp (tip_site _ ht)
  obtain ⟨g,hg,fg,og⟩ := hp
  obtain ⟨h,hh,u,hu,move,normal,delta⟩ := links g hg t ht
  rw [(node_position fg t.v).mpr og,fg,node_step] at move
  have next : Site (add (cell p t.v) (twice (act p.h t.n))) := by
    simp only [Site,add,twice] at site ⊢
    omega
  obtain ⟨r,hr,fh,hit⟩ := recover_from_node hh (tip_site _ hu) next move
  rw [fg,fh] at normal delta
  exact ⟨r,hr,u,hu,hit,normal,delta⟩

private theorem normals_onto : ∀ f ∈ allFrames, ∀ n ∈ normals, ∃ m ∈ normals, act f m = n := by
  decide +kernel

private theorem exit_tip : ∀ v ∈ V, ∀ m ∈ normals, add v (twice m) ∉ V →
    ∃ t ∈ tips, t.v = v ∧ t.n = m := by decide +kernel

theorem logical_cover (links : Links q S) (hp : AtGrid q S a p) (x : Vec) (hx : Site x) :
    ∃ r, AtGrid q S a r ∧ x ∈ cells r := by
  let covered (y : Vec) := ∃ r, AtGrid q S a r ∧ y ∈ cells r
  have step (y : Vec) (hy : covered y) (d : Vec) (hd : d ∈ axialSteps) :
      covered (add y d) := by
    obtain ⟨s,hs,mem⟩ := hy
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp mem
    obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hd
    obtain ⟨m,hm,rfl⟩ := normals_onto _ hs.signed n hn
    by_cases inside : add v (twice m) ∈ V
    · refine ⟨s,hs,List.mem_map.mpr ⟨_,inside,?_⟩⟩
      simp only [cell,twice,act_add]
      simp only [add,add_assoc]
    · obtain ⟨t,ht,rfl,rfl⟩ := exit_tip v hv m hm inside
      obtain ⟨r,hr,u,hu,h⟩ := logical_link links hs ht
      exact ⟨r,hr,List.mem_map.mpr ⟨_,tip_site _ hu,h.site⟩⟩
  have start : (⟨-1,-1,-1⟩ : Vec) ∈ V := by decide
  have parity := logical_site hp start
  apply axial_closure (P := covered) step ⟨p,hp,List.mem_map.mpr ⟨_,start,rfl⟩⟩
  simp only [Site,SameParity] at parity hx ⊢
  omega

/-- At a tip the normal component of the doubled offset is 2h−1. -/
private def panelTip (v n : Vec) (i : ℕ) : Transfer :=
  ⟨v,n,add (beta i) (scale (2 * (depth i : ℤ) - 1) n)⟩

set_option maxHeartbeats 2000000 in
private theorem panel_tips : ∀ e ∈ panels.zipIdx 1,
    panelTip e.1.1 e.1.2 e.2 ∈ tips ∧
    ∀ u ∈ tips, u.v = e.1.1 → u.n = e.1.2 → u = panelTip e.1.1 e.1.2 e.2 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem normal_component : ∀ f ∈ allFrames, ∀ e ∈ panels.zipIdx 1,
    dot (act f (panelTip e.1.1 e.1.2 e.2).delta) (act f e.1.2) = 2 * (depth e.2 : ℤ) - 1 := by
  decide +kernel

private theorem opposite {x y : Vec} (h : add x y = zero) : y = sub zero x := by
  cases y
  simp only [zero,sub,add,Vec.mk.injEq] at h ⊢
  omega

private theorem cancel_offsets (v w n : Vec) (k : ℤ) :
    add (add v (scale k n)) (add w (scale k (sub zero n))) = add v w := by
  simp only [add,scale,sub,zero,zero_sub,mul_neg,Vec.mk.injEq]
  omega

private theorem tip_rule {v n w m : Vec} {i j : ℕ}
    (fp : p.h ∈ allFrames) (fr : r.h ∈ allFrames)
    (hi : ((v,n),i) ∈ panels.zipIdx 1) (hj : ((w,m),j) ∈ panels.zipIdx 1)
    (matchTip : Matched p (panelTip v n i) r (panelTip w m j)) :
    depth i = depth j ∧ add (act p.h (beta i)) (act r.h (beta j)) = zero := by
  have left : dot (act p.h (panelTip v n i).delta) (act p.h n) = 2 * (depth i : ℤ) - 1 :=
    normal_component p.h fp ((v,n),i) hi
  have right : dot (act r.h (panelTip w m j).delta) (act r.h m) = 2 * (depth j : ℤ) - 1 :=
    normal_component r.h fr ((w,m),j) hj
  have nEq : act r.h m = sub zero (act p.h n) := opposite matchTip.normal
  have neg (a b : Vec) : dot (sub zero a) (sub zero b) = dot a b := by
    simp [dot,sub,zero]
  rw [opposite matchTip.step,nEq,neg,left] at right
  have depthEq : depth i = depth j := by omega
  have d := matchTip.step
  simp only [panelTip,act_add,act_scale,nEq,depthEq,cancel_offsets] at d
  exact ⟨depthEq,d⟩

theorem logical_match (hq : 1 < q) (sep : NodeSep q S) (links : Links q S)
    (hp : AtGrid q S a p) (hr : AtGrid q S a r) : fullBetween p r = true := by
  apply List.all_eq_true.mpr
  rintro ⟨i,j⟩ pair
  obtain ⟨v,n,w,m,hi,hj,normal,site⟩ := (mem_across_iff p r i j).mp pair
  have ti : panelTip v n i ∈ tips := (panel_tips _ hi).1
  have tj : panelTip w m j ∈ tips := (panel_tips _ hj).1
  obtain ⟨s,hs,b,hb,h⟩ := logical_link links hp ti
  have same : cell s b.v = cell r w := h.site.trans site.symm
  obtain ⟨rfl,vEq⟩ := logical_unique hq sep hs hr (tip_site _ hb) (tip_site _ tj) same
  have nEq : act s.h b.n = act s.h m := (opposite h.normal).trans (opposite normal).symm
  have localEq : b.n = m := by
    have eq : cell s b.n = cell s m := by rw [cell,cell,nEq]
    simpa only [signed_undo hs.signed] using congrArg (cell (inversePose s)) eq
  have bEq : b = panelTip w m j := (panel_tips _ hj).2 b hb vEq localEq
  subst b
  have rule := tip_rule hp.signed hs.signed hi hj h
  simpa only [Bool.and_eq_true,beq_iff_eq,zero] using rule

/-- Every nonempty origin class tiles its logical lattice with the full
rule, with no handedness assumption on the physical copies. -/
theorem logical_full (hq : 1 < q) (sep : NodeSep q S) (links : Links q S)
    (hp : AtGrid q S a p) : GridTiling allFrames fullBetween (AtGrid q S a) := by
  refine ⟨fun _ h => h.signed,logical_cover links hp,?_,
    fun _ hs _ ht _ => logical_match hq sep links hs ht⟩
  intro s hs t ht ne x hx hy
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
  obtain ⟨w,hw,e⟩ := List.mem_map.mp hy
  exact ne (logical_unique hq sep hs ht hv hw e.symm).1

/-- One proper placement orients the entire class. -/
theorem logical_grid (hq : 1 < q) (sep : NodeSep q S) (links : Links q S)
    (hp : AtGrid q S a p) (hr : p.h ∈ rotations) :
    GridTiling rotations binaryBetween (AtGrid q S a) := by
  have t := logical_full hq sep links hp
  refine ⟨?_,t.cover,t.separate,t.forget_vectors.matchFaces⟩
  exact fun _ h => (mem_rotations_iff _).mpr
    ((t.common_hand h hp).trans ((mem_rotations_iff _).mp hr))

end Chair.Network
