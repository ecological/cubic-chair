import Chair.Lifts
import Chair.TwoHands
import Chair.Stabilizers

/-!
# Theorem E on the registered grid

Flicker's colors are tested on the actual facing panels. His arrows are
carried by the two signed frames and must agree in the ambient lattice.
All 48 frames are allowed at each tile, independently. Projection keeps
the indicator of blue and chooses its unique proper representative.
-/

namespace Chair.Census.Flicker
open Chair.Dissection Chair.Panels Chair.Contacts Chair.Rotations Chair.Lifts

variable {T S : Pose → Prop} {p q : Pose}

def colorBetween (p q : Pose) : Bool :=
  (across p q).all fun (i,j) => color i == swap (color j)

def arrowsBetween (p q : Pose) : Bool :=
  (across p q).all fun (i,j) => act p.h (arrow i) == act q.h (arrow j)

def X₂ (T : Pose → Prop) : Prop := GridTiling rotations binaryBetween T
def X₃ (S : Pose → Prop) : Prop := GridTiling allFrames colorBetween S
def Xₐ (S : Pose → Prop) : Prop :=
  GridTiling allFrames (fun p q => colorBetween p q && arrowsBetween p q) S

def π (S : Pose → Prop) : Pose → Prop := normalize S

def Ordinary (T : Pose → Prop) : Prop :=
  ∀ ⦃p q⦄, T p → T q → p ≠ q → adjacent p q = true → relative p q ∈ ordinary

def HasException (T : Pose → Prop) : Prop :=
  ∃ p q, T p ∧ T q ∧ p ≠ q ∧ adjacent p q = true ∧ relative p q ∈ exceptional

theorem Xₐ.forget (s : Xₐ S) : X₃ S :=
  ⟨s.frame, s.cover, s.separate, fun p hp q hq ne =>
    (Bool.and_eq_true_iff.mp (s.matchFaces p hp q hq ne)).1⟩

theorem color_projects (h : colorBetween p q = true) : binaryBetween p q = true := by
  simp only [binaryBetween, colorBetween, List.all_eq_true, beq_iff_eq] at h ⊢
  rintro ⟨i,j⟩ e
  obtain ⟨hi,hj⟩ := across_indices e
  have g := panel_data.2.2.2.2.1
  have ij : color i = swap (color j) := h _ e
  have blue : ∀ c, swap c = Color.G ↔ c = Color.G := by
    intro c
    cases c <;> decide
  apply Bool.eq_iff_iff.mpr
  exact (g i hi).1.symm.trans (by rw [ij,blue]; exact (g j hj).1)

theorem X₃.project (s : X₃ S) : X₂ (π S) :=
  GridTiling.normalize_binary (T := S)
    ⟨s.frame, s.cover, s.separate, fun p hp q hq ne =>
      color_projects (s.matchFaces p hp q hq ne)⟩

theorem ordinary_iff (t : X₂ T) : Ordinary T ↔ ¬ HasException T := by
  constructor
  · rintro h ⟨p,q,hp,hq,ne,ha,he⟩
    have dis : ∀ r ∈ ordinary, r ∉ exceptional := by decide +kernel
    exact dis _ (h hp hq ne ha) he
  · intro h p q hp hq ne ha
    rcases List.mem_append.mp (GridTiling.contact_in_extension t hp hq ne ha) with a | a
    · exact a
    · exact False.elim (h ⟨p,q,hp,hq,ne,ha,a⟩)

def chooseFrame (p : Pose) (b : Bool) : Pose := if b then exchange p else p

private theorem choose_twice (hp : p.h ∈ rotations) (b : Bool) :
    chooseFrame (chooseFrame p b) b = p := by
  cases b
  · rfl
  · exact exchange_twice ((mem_allFrames_iff _).mpr (.inl ((mem_rotations_iff _).mp hp)))

theorem choose_projects (hp : p.h ∈ rotations) (b : Bool) :
    properPose (chooseFrame p b) = p := by
  cases b
  · exact if_pos ((mem_rotations_iff _).mp hp)
  · exact (exchange_spec hp).2

private theorem choose_cells (hp : p.h ∈ rotations) (b : Bool) :
    (cells (chooseFrame p b)).Perm (cells p) := by
  cases b
  · exact .refl _
  · exact exchange_cells hp

private theorem choose_frame (hp : p.h ∈ rotations) (b : Bool) :
    (chooseFrame p b).h ∈ allFrames := by
  cases b
  · exact (mem_allFrames_iff _).mpr (.inl ((mem_rotations_iff _).mp hp))
  · exact (mem_allFrames_iff _).mpr (.inr (exchange_spec hp).1)

private theorem choose_panel (p : Pose) (b : Bool) {v n : Vec} {i : Nat}
    (h : ((v,n),i) ∈ panels.zipIdx 1) :
    ∃ u m j, ((u,m),j) ∈ panels.zipIdx 1 ∧
      color j = switched b i ∧ act (chooseFrame p b).h (arrow j) = act p.h (arrow i) ∧
      cell (chooseFrame p b) u = cell p v ∧ act (chooseFrame p b).h m = act p.h n := by
  cases b
  · exact ⟨v,n,i,h,rfl,rfl,rfl,rfl⟩
  · obtain ⟨⟨⟨u,m⟩,j⟩,hf,eq,hc,ha⟩ := panel_data.2.2.2.2.2 _ h
    change (u,m) = (act J v,act J n) at eq
    change arrow j = act J (arrow i) at ha
    cases eq
    have twiceJ (x : Vec) : act J (act J x) = x := by simp [J,act,coord]
    refine ⟨_,_,j,hf,hc,?_⟩
    simp only [chooseFrame,if_true,exchange,cell,act_compose,ha,twiceJ,and_self]

private theorem choose_contact (a b : Bool) {i j : Nat} (h : (i,j) ∈ across p q) :
    ∃ x y, (x,y) ∈ across (chooseFrame p a) (chooseFrame q b) ∧
      color x = switched a i ∧ color y = switched b j ∧
      act (chooseFrame p a).h (arrow x) = act p.h (arrow i) ∧
      act (chooseFrame q b).h (arrow y) = act q.h (arrow j) := by
  obtain ⟨v,n,w,m,hv,hw,hn,hd⟩ := (mem_across_iff _ _ _ _).mp h
  obtain ⟨v',n',x,hx,cx,ax,vx,nx⟩ := choose_panel p a hv
  obtain ⟨w',m',y,hy,cy,ay,wy,my⟩ := choose_panel q b hw
  exact ⟨x,y,(mem_across_iff _ _ _ _).mpr
    ⟨v',n',w',m',hx,hy,by rw [nx,my,hn],by rw [wy,vx,nx,hd]⟩,cx,cy,ax,ay⟩

private theorem undo_switch {b : Bool} {i j : Nat} (h : color j = switched b i) :
    switched b j = color i := by
  cases b <;> simp only [switched, Bool.false_eq_true, if_false, if_true] at h ⊢
  · exact h
  · rw [h]
    cases color i <;> rfl

private theorem relative_across (hp : p.h ∈ rotations) (q : Pose) :
    across root (relative p q) = across p q := by
  have hi : (inversePose p).h ∈ rotations := (transpose_spec _ hp).1
  exact (inverse_left hp) ▸ across_move hi p q

/-- On a shared face, switching the actual chair next to a given tile
is equivalent to swapping black and white in that tile's proper chart. -/
theorem color_iff (hp : p.h ∈ rotations) (hq : q.h ∈ rotations) (a b : Bool) :
    colorBetween (chooseFrame p a) (chooseFrame q b) = true ↔
      lifts (relative p q) a b = true := by
  simp only [colorBetween,lifts,relative_across hp,List.all_eq_true,beq_iff_eq]
  constructor
  · rintro h ⟨i,j⟩ e
    obtain ⟨x,y,m,cx,cy,_⟩ := choose_contact a b e
    simpa only [cx,cy] using h (x,y) m
  · rintro h ⟨i,j⟩ e
    obtain ⟨x,y,m,cx,cy,_⟩ := choose_contact a b e
    rw [choose_twice hp,choose_twice hq] at m
    simpa only [undo_switch cx,undo_switch cy] using h (x,y) m

private theorem placed_arrow (hp : p.h ∈ rotations) (q : Pose) (i j : Nat) :
    arrow i = act (relative p q).h (arrow j) ↔ act p.h (arrow i) = act q.h (arrow j) := by
  have eq : act p.h (act (relative p q).h (arrow j)) = act q.h (arrow j) := by
    rw [← act_compose]
    exact congrArg (fun z : Pose => act z.h (arrow j)) (undo_pose hp q)
  exact ⟨fun h => (congrArg (act p.h) h).trans eq,
    fun h => act_inj hp (h.trans eq.symm)⟩

/-- Neither endpoint switch changes the placed arrow vectors. -/
theorem arrows_iff (hp : p.h ∈ rotations) (hq : q.h ∈ rotations) (a b : Bool) :
    arrowsBetween (chooseFrame p a) (chooseFrame q b) = true ↔
      arrowMatch (relative p q) = true := by
  simp only [arrowsBetween,arrowMatch,relative_across hp,List.all_eq_true,beq_iff_eq]
  constructor
  · rintro h ⟨i,j⟩ e
    obtain ⟨x,y,m,_,_,ax,ay⟩ := choose_contact a b e
    apply (placed_arrow hp q i j).mpr
    exact ax.symm.trans ((h (x,y) m).trans ay)
  · rintro h ⟨i,j⟩ e
    obtain ⟨x,y,m,_,_,ax,ay⟩ := choose_contact a b e
    simp only [choose_twice hp,choose_twice hq] at m ax ay
    exact ax.symm.trans (((placed_arrow hp q x y).mp (h (x,y) m)).trans ay)

/-- The actual directed face graph of the given tiling. -/
def edge (T : Pose → Prop) (a b : Subtype T) (r : Pose) : Prop :=
  a.val ≠ b.val ∧ adjacent a.val b.val = true ∧ relative a.val b.val = r

theorem connected (t : X₂ T) (a b : Subtype T) : Walk (edge T) a b := by
  let P (q : Pose) := ∃ hq : T q, Walk (edge T) a ⟨q,hq⟩
  have step : ∀ p, T p → ∀ q, T q → p ≠ q → adjacent p q = true → P p → P q := by
    rintro p hp q hq ne ha ⟨_,w⟩
    exact ⟨hq,Walk.step (p := relative p q) w ⟨ne,ha,rfl⟩⟩
  exact ((GridTiling.add_vectors t).propagate_faces (P := P) step a.property b.property
    ⟨a.property,.start⟩).choose_spec

/-- An arbitrary switch assignment to the actual tiles, with no assumption
that matching or connectivity forces a common value. -/
def realize (T : Pose → Prop) (u : Subtype T → Bool) (p : Pose) : Prop :=
  ∃ v : Subtype T, chooseFrame v.val (u v) = p

theorem realize_projects (t : X₂ T) (u : Subtype T → Bool) : π (realize T u) = T := by
  funext p
  apply propext
  constructor
  · rintro ⟨_,⟨v,rfl⟩,rfl⟩
    rw [choose_projects (t.frame v.val v.property)]
    exact v.property
  · intro hp
    exact ⟨_,⟨⟨p,hp⟩,rfl⟩,choose_projects (t.frame p hp) _⟩

private theorem choose_distinct (hp : p.h ∈ rotations) {a b : Bool}
    (h : chooseFrame p a = chooseFrame p b) : a = b := by
  have e := (exchange_spec hp).1
  have d := (mem_rotations_iff _).mp hp
  cases a <;> cases b
  · rfl
  · change p = exchange p at h
    rw [h] at d
    omega
  · change exchange p = p at h
    rw [h] at e
    omega
  · rfl

theorem realize_injective (t : X₂ T) {u v : Subtype T → Bool}
    (e : realize T u = realize T v) : u = v := by
  funext x
  have h : realize T v (chooseFrame x.val (u x)) := e ▸
    (show realize T u (chooseFrame x.val (u x)) from ⟨x,rfl⟩)
  obtain ⟨y,hy⟩ := h
  have eq := congrArg properPose hy
  rw [choose_projects (t.frame _ y.property),choose_projects (t.frame _ x.property)] at eq
  have yx : y = x := Subtype.ext eq
  subst y
  exact choose_distinct (t.frame _ x.property) hy.symm

private theorem unique_preimage (s : X₃ S) (hp : S p) (hq : S q)
    (e : properPose p = properPose q) : p = q := by
  apply Classical.byContradiction
  intro ne
  let x := cell (properPose p) ⟨-1,-1,-1⟩
  have h : x ∈ cells (properPose p) :=
    List.mem_map.mpr ⟨_,by decide +kernel,rfl⟩
  exact s.separate p hp q hq ne x ((proper_cells _).mem_iff.mp h)
    ((proper_cells _).mem_iff.mp (e ▸ h))

/-- Every signed lift is obtained from exactly one switch assignment. -/
theorem recover (s : X₃ S) (e : π S = T) :
    ∃ u : Subtype T → Bool, realize T u = S ∧
      ∀ v, realize T v = S → v = u := by
  subst T
  have frame (x : Subtype (π S)) : ∃ b : Bool, S (chooseFrame x.val b) := by
    obtain ⟨p,⟨q,hq,rfl⟩⟩ := x
    by_cases d : determinant q.h = 1
    · refine ⟨false,?_⟩
      change S (properPose q)
      rw [properPose,if_pos d]
      exact hq
    · refine ⟨true,?_⟩
      change S (exchange (properPose q))
      rw [properPose,if_neg d]
      change S (exchange (exchange q))
      rwa [exchange_twice (s.frame _ hq)]
  let u := fun x => Classical.choose (frame x)
  have rep (x : Subtype (π S)) : S (chooseFrame x.val (u x)) := Classical.choose_spec (frame x)
  have eq : realize (π S) u = S := by
    funext p
    apply propext
    constructor
    · rintro ⟨x,rfl⟩
      exact rep x
    · intro hp
      let x : Subtype (π S) := ⟨properPose p, p,hp,rfl⟩
      exact ⟨x,unique_preimage s (rep x) hp
        (choose_projects (proper_frame (s.frame _ hp)) (u x))⟩
  exact ⟨u,eq,fun _ ev => realize_injective s.project (ev.trans eq.symm)⟩

/-- Match the physical panels of the realized tiling exactly when the
proper-frame edge test succeeds on every directed face contact. -/
theorem realize_iff (t : X₂ T) (u : Subtype T → Bool) :
    X₃ (realize T u) ↔ Legal (edge T) u := by
  constructor
  · rintro h x y _ ⟨ne,_,rfl⟩
    have a := t.frame _ x.property
    have b := t.frame _ y.property
    apply (color_iff a b _ _).mp
    apply h.matchFaces _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
    intro eq
    have e := congrArg properPose eq
    rw [choose_projects a,choose_projects b] at e
    exact ne e
  · intro h
    constructor
    · rintro _ ⟨x,rfl⟩
      exact choose_frame (t.frame _ x.property) _
    · intro z hz
      obtain ⟨p,hp,m⟩ := t.cover z hz
      exact ⟨_,⟨⟨p,hp⟩,rfl⟩,(choose_cells (t.frame p hp) _).mem_iff.mpr m⟩
    · rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ ne z zx zy
      have d : x.val ≠ y.val := by
        intro e
        have f : x = y := Subtype.ext e
        exact ne (by rw [f])
      exact t.separate _ x.property _ y.property d z
        ((choose_cells (t.frame _ x.property) _).mem_iff.mp zx)
        ((choose_cells (t.frame _ y.property) _).mem_iff.mp zy)
    · rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ ne
      have a := t.frame _ x.property
      have b := t.frame _ y.property
      apply (color_iff a b _ _).mpr
      by_cases ha : adjacent x.val y.val = true
      · have d : x.val ≠ y.val := by
          intro e
          have f : x = y := Subtype.ext e
          exact ne (by rw [f])
        exact h x y _ ⟨d,ha,rfl⟩
      · rw [lifts,relative_across a]
        apply List.all_eq_true.mpr
        rintro ⟨i,j⟩ hm
        exact False.elim (ha (adjacent_of_across a hm))

theorem X₃.ordinary (s : X₃ S) : Ordinary (π S) := by
  obtain ⟨u,he,_⟩ := recover s rfl
  have h := (realize_iff s.project u).mp (he.symm ▸ s)
  apply (ordinary_iff s.project).mpr
  rintro ⟨p,q,hp,hq,ne,ha,hx⟩
  exact no_exception (edge (π S)) (a := ⟨p,hp⟩) (b := ⟨q,hq⟩) ⟨ne,ha,rfl⟩ hx u h

private theorem edge_ordinary (o : Ordinary T) :
    ∀ x y r, edge T x y r → r ∈ ordinary := by
  rintro x y r ⟨ne,ha,rfl⟩
  exact o x.property y.property ne ha

theorem X₃.add_arrows (s : X₃ S) : Xₐ S := by
  obtain ⟨u,he,_⟩ := recover s rfl
  refine ⟨s.frame,s.cover,s.separate,?_⟩
  intro p hp q hq ne
  apply Bool.and_eq_true_iff.mpr
  refine ⟨s.matchFaces _ hp _ hq ne,?_⟩
  rw [← he] at hp hq
  obtain ⟨x,rfl⟩ := hp
  obtain ⟨y,rfl⟩ := hq
  have a := s.project.frame _ x.property
  have b := s.project.frame _ y.property
  apply (arrows_iff a b _ _).mpr
  by_cases ha : adjacent x.val y.val = true
  · have d : x.val ≠ y.val := by
      intro e
      have f : x = y := Subtype.ext e
      exact ne (by rw [f])
    exact (ordinary_check.2.2 _ (s.ordinary x.property y.property d ha)).2.2.1
  · rw [arrowMatch,relative_across a]
    apply List.all_eq_true.mpr
    rintro ⟨i,j⟩ hm
    exact False.elim (ha (adjacent_of_across a hm))

theorem arrow_iff_color (S : Pose → Prop) : Xₐ S ↔ X₃ S :=
  ⟨Xₐ.forget,X₃.add_arrows⟩

theorem choices_iff (t : X₂ T) (o : Ordinary T) (u : Subtype T → Bool) :
    X₃ (realize T u) ↔ u = (fun _ => false) ∨ u = (fun _ => true) := by
  obtain ⟨p,hp,_⟩ := t.cover ones (by unfold Site; decide)
  let a : Subtype T := ⟨p,hp⟩
  exact (realize_iff t u).trans
    ((exactly_two (edge T) a (connected t a) (edge_ordinary o)).1 u)

private theorem realize_proper (T : Pose → Prop) : realize T (fun _ => false) = T := by
  funext p
  apply propext
  constructor
  · rintro ⟨x,rfl⟩
    exact x.property
  · intro hp
    exact ⟨⟨p,hp⟩,rfl⟩

private theorem realize_other (T : Pose → Prop) : realize T (fun _ => true) = otherHand T := by
  funext p
  apply propext
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨x.val,x.property,rfl⟩
  · rintro ⟨q,hq,rfl⟩
    exact ⟨⟨q,hq⟩,rfl⟩

/-- Exactly two distinct lifts, before quotienting by any motions.
They differ by exchanging the first two local axes on every chair. -/
theorem two_lifts (t : X₂ T) (o : Ordinary T) :
    T ≠ otherHand T ∧ ∀ S, (X₃ S ∧ π S = T) ↔ (S = T ∨ S = otherHand T) := by
  refine ⟨Ne.symm (GridTiling.distinct_hands t), fun S => ⟨?_,?_⟩⟩
  · rintro ⟨s,e⟩
    obtain ⟨u,h,_⟩ := recover s e
    rcases (choices_iff t o u).mp (h.symm ▸ s) with rfl | rfl
    · exact .inl (h.symm.trans (realize_proper T))
    · exact .inr (h.symm.trans (realize_other T))
  · rintro (rfl|rfl)
    · have h := (choices_iff t o (fun _ => false)).mpr (.inl rfl)
      rw [realize_proper] at h
      exact ⟨h,GridTiling.normalize_self t⟩
    · have h := (choices_iff t o (fun _ => true)).mpr (.inr rfl)
      rw [realize_other] at h
      exact ⟨h,GridTiling.normalize_other t⟩

theorem image_iff (T : Pose → Prop) :
    (∃ S, X₃ S ∧ π S = T) ↔ X₂ T ∧ Ordinary T := by
  constructor
  · rintro ⟨S,s,rfl⟩
    exact ⟨s.project,s.ordinary⟩
  · rintro ⟨t,o⟩
    exact ⟨T,((two_lifts t o).2 T).mpr (.inl rfl)⟩

theorem arrow_image_iff (T : Pose → Prop) :
    (∃ S, Xₐ S ∧ π S = T) ↔ X₂ T ∧ Ordinary T := by
  simp only [arrow_iff_color, image_iff]

theorem missing_iff (t : X₂ T) :
    (¬ ∃ S, X₃ S ∧ π S = T) ↔ HasException T := by
  rw [image_iff,ordinary_iff t]
  simp only [t,true_and,Classical.not_not]

end Chair.Census.Flicker

namespace Chair.Census.Flicker
open Chair.Dissection Chair.Panels Chair.Contacts Chair.Rotations

/-- Registered physical color data. Each entry gives the doubled center of
the incident occupied cell, the outward normal and the color of the panel. -/
def pigments (p : Pose) : List (Vec × Vec × Color) :=
  (panels.zipIdx 1).map fun ((v,n),i) => (cell p v,act p.h n,color i)

private def pattern (r : Vec) : List (Vec × Vec × Color) :=
  (panels.zipIdx 1).map fun ((v,n),i) => (act r v,act r n,color i)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem pigment_stabilizer : ∀ r ∈ allFrames,
    (pattern r).Perm (pattern identity) ↔ r = identity := by decide +kernel

private def pull (p : Pose) (z : Vec × Vec × Color) : Vec × Vec × Color :=
  (cell (inversePose p) z.1,act (inversePose p).h z.2.1,z.2.2)

private theorem pull_pigments (p q : Pose) (e : q.d = p.d) :
    (pigments q).map (pull p) = pattern (act (transposeFrame p.h) q.h) := by
  rw [pigments,List.map_map,pattern]
  apply List.map_inj_left.mpr
  rintro ⟨⟨v,n⟩,i⟩ _
  simp only [Function.comp_apply,pull,← compose_cell,composePose,inversePose,e,act_compose]
  simp [cell,twice,add,sub,zero,act_compose]
  generalize act (transposeFrame p.h) (act q.h v) = z
  cases z
  simp only [Vec.mk.injEq]
  omega

/-- A registered chair with its colors determines the entire signed pose.
Hence different choices in the lift theorem differ on physical decorations. -/
theorem pigment_faithful {p q : Pose} (hp : p.h ∈ allFrames) (hq : q.h ∈ allFrames)
    (occ : (cells p).Perm (cells q)) (colors : (pigments p).Perm (pigments q)) : p = q := by
  have center : q.d = p.d := by
    have sub : (cells (properPose p)).map (add (twice zero)) ⊆ cells (properPose q) := by
      intro x hx
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
      rw [show add (twice zero) y = y by simp [add,twice,zero]]
      exact (proper_cells q).mem_iff.mpr (occ.mem_iff.mp ((proper_cells p).mem_iff.mp hy))
    have e := center_of_containment (proper_frame hp) (proper_frame hq) sub
    rw [proper_center,proper_center] at e
    simpa [add,zero] using e
  have frames : ∀ r ∈ allFrames, transposeFrame r ∈ allFrames ∧
      act (transposeFrame r) r = identity ∧ act r (transposeFrame r) = identity := by
    decide +kernel
  obtain ⟨fin,eq₁,eq₂⟩ := frames p.h hp
  have h := colors.symm.map (pull p)
  rw [pull_pigments p q center,pull_pigments p p rfl,eq₁] at h
  have ax := (pigment_stabilizer _ (signed_product _ fin _ hq)).mp h
  have eq : q.h = p.h := by
    have e := congrArg (act p.h) (ax.trans eq₁.symm)
    rw [← act_compose,← act_compose,eq₂] at e
    exact e
  change Pose.mk p.h p.d = Pose.mk q.h q.d
  rw [eq,center]

/-- Equality of actual colored families forces equality of the signed
pose families. No numbering of individual panels is retained. -/
theorem faithful {S U : Pose → Prop} (s : X₃ S) (u : X₃ U)
    (same : ∀ xs ys, (∃ p, S p ∧ (cells p).Perm xs ∧ (pigments p).Perm ys) ↔
      (∃ p, U p ∧ (cells p).Perm xs ∧ (pigments p).Perm ys)) : S = U := by
  funext p
  apply propext
  constructor
  · intro hp
    obtain ⟨q,hq,eq,h⟩ := (same (cells p) (pigments p)).mp ⟨p,hp,.refl _,.refl _⟩
    rwa [← pigment_faithful (u.frame _ hq) (s.frame _ hp) eq h]
  · intro hp
    obtain ⟨q,hq,eq,h⟩ := (same (cells p) (pigments p)).mpr ⟨p,hp,.refl _,.refl _⟩
    rwa [← pigment_faithful (s.frame _ hq) (u.frame _ hp) eq h]

end Chair.Census.Flicker

namespace Chair.Census.Flicker
open Chair.Dissection Chair.Panels Chair.Contacts Chair.Rotations

/-- Equality of arbitrary labels on the actual coincident panel pairs. -/
def Equalities {α : Type u} (f : Nat → α) (T : Pose → Prop) : Prop :=
  ∀ p, T p → ∀ q, T q → p ≠ q → ∀ e ∈ across p q, f e.1 = f e.2

theorem exceptional_obstruction {α : Type u} (f : Nat → α) (hf : Compatible f)
    {T : Pose → Prop} (t : X₂ T) (exception : HasException T) :
    Equalities f T ∧ (¬ ∃ S, X₃ S ∧ π S = T) := by
  refine ⟨?_,(missing_iff t).mpr exception⟩
  intro p hp q hq ne e he
  obtain ⟨i,j⟩ := across_indices he
  have binary : marked e.1 = marked e.2 :=
    beq_iff_eq.mp (List.all_eq_true.mp (t.matchFaces _ hp _ hq ne) _ he)
  have eq := (classification f).mp hf
  rw [eq _ i, eq _ j, binary]

theorem ordinary_example : X₂ limitTiling ∧ Ordinary limitTiling ∧
    Xₐ limitTiling ∧ Xₐ (otherHand limitTiling) := by
  have ok : Ordinary limitTiling := fun _ _ hp hq ne => (limit_pair hp hq ne).2
  have lift := (two_lifts seed_tiling.1 ok).2
  exact ⟨seed_tiling.1,ok,((lift _).mpr (.inl rfl)).1.add_arrows,
    ((lift _).mpr (.inr rfl)).1.add_arrows⟩

end Chair.Census.Flicker
