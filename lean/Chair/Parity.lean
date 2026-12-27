import Chair.ShellTypes

/-!
# Parity classes of tile centers

Closure under the six axial steps propagates through a whole parity
class. A finite packing argument then shows that at most one class can
be fully occupied.
-/

namespace Chair.Census
open Chair.Dissection Chair.Panels Chair.Contacts Chair.Rotations

def SameParity (a b : Vec) : Prop :=
  a.x % 2 = b.x % 2 ∧ a.y % 2 = b.y % 2 ∧ a.z % 2 = b.z % 2

def HasCenter (T : Pose → Prop) (c : Vec) : Prop :=
  ∃ p, T p ∧ p.d = c

private theorem line {p : Int → Prop} (step : ∀ i, p i → p (i-2) ∧ p (i+2))
    {x y : Int} (hx : p x) (hp : x%2 = y%2) : p y := by
  have aux : ∀ n : Nat, ∀ z : Int, x%2 = z%2 → (x-z).natAbs ≤ n → p z := by
    intro n
    induction n with
    | zero =>
      intro z hz h
      rw [show z = x by omega]
      exact hx
    | succ n ih =>
      intro z hz h
      by_cases e : z = x
      · exact e.symm ▸ hx
      by_cases lt : z < x
      · have a := (step (z+2) (ih (z+2) (by omega) (by omega))).1
        rwa [show z+2-2 = z by omega] at a
      · have a := (step (z-2) (ih (z-2) (by omega) (by omega))).2
        rwa [show z-2+2 = z by omega] at a
  exact aux _ y hp (Nat.le_refl _)

theorem axial_closure {P : Vec → Prop}
    (step : ∀ a, P a → ∀ d ∈ axialSteps, P (add a d))
    {a b : Vec} (ha : P a) (hp : SameParity a b) : P b := by
  have hx : P ⟨b.x,a.y,a.z⟩ := by
    refine line (p := fun i => P ⟨i,a.y,a.z⟩) ?_ ha hp.1
    intro i hi
    constructor
    · simpa [add, Int.sub_eq_add_neg] using step _ hi ⟨-2,0,0⟩ (by decide)
    · simpa [add] using step _ hi ⟨2,0,0⟩ (by decide)
  have hy : P ⟨b.x,b.y,a.z⟩ := by
    refine line (p := fun i => P ⟨b.x,i,a.z⟩) ?_ hx hp.2.1
    intro i hi
    constructor
    · simpa [add, Int.sub_eq_add_neg] using step _ hi ⟨0,-2,0⟩ (by decide)
    · simpa [add] using step _ hi ⟨0,2,0⟩ (by decide)
  refine line (p := fun i => P ⟨b.x,b.y,i⟩) ?_ hy hp.2.2
  intro i hi
  constructor
  · simpa [add, Int.sub_eq_add_neg] using step _ hi ⟨0,0,-2⟩ (by decide)
  · simpa [add] using step _ hi ⟨0,0,2⟩ (by decide)

private def cube (l : List Int) : List Vec :=
  l.flatMap fun x => l.flatMap fun y => l.map fun z => ⟨x,y,z⟩

private theorem inCube {l : List Int} {u : Vec} :
    u ∈ cube l ↔ u.x ∈ l ∧ u.y ∈ l ∧ u.z ∈ l := by
  obtain ⟨x,y,z⟩ := u
  simp [cube,List.mem_flatMap]
  constructor
  · rintro ⟨_,hx,_,hy,_,hz,rfl,rfl,rfl⟩
    exact ⟨hx,hy,hz⟩
  · rintro ⟨hx,hy,hz⟩
    exact ⟨_,hx,_,hy,_,hz,rfl,rfl,rfl⟩

private def offsets (e : Vec) : List Vec :=
  cube [-2,0,2] ++ (cube [-2,0]).map (add e)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private theorem offsetFacts : ∀ e ∈ cube [0,1], e ≠ zero →
    (offsets e).length = 35 ∧ (offsets e).Nodup ∧
    ∀ c ∈ offsets e, c ∈ cube [-2,-1,0,1,2] ∧
      (SameParity zero c ∨ SameParity e c) := by
  unfold SameParity
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem oriented : ∀ r ∈ allFrames,
    (V.map (act r)).Nodup ∧ ∀ v ∈ V, act r v ∈ corners := by
  decide +kernel

private theorem cancel {u v w : Vec} (e : add u v = add u w) : v = w := by
  cases v
  cases w
  simp [add] at e
  simp [e]

private theorem distinct_cells {p : Pose} (hp : p.h ∈ allFrames) :
    (cells p).Nodup := by
  have hd := List.pairwise_map.mp (oriented _ hp).1
  exact List.pairwise_map.mpr (hd.imp fun ne e => ne (cancel e))

private theorem length_bound {xs ys : List Vec} (hx : xs.Nodup)
    (hs : xs ⊆ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    obtain ⟨hn,hd⟩ := List.nodup_cons.mp hx
    obtain ⟨u,v,rfl⟩ := List.mem_iff_append.mp (hs (by simp : x ∈ x :: xs))
    have h : xs ⊆ u ++ v := by
      intro a ha
      have ne : a ≠ x := by rintro rfl; exact hn ha
      simpa [ne] using hs (List.mem_cons_of_mem x ha)
    have hle := ih hd h
    simp only [List.length_cons,List.length_append] at hle ⊢
    omega

private def window (a : Vec) : List Vec :=
  (cube [-5,-3,-1,1,3,5]).map (add (twice a))

private theorem inWindow {a c : Vec} {p : Pose} (hp : p.h ∈ allFrames)
    (hd : p.d = add a c) (hc : c ∈ cube [-2,-1,0,1,2]) : cells p ⊆ window a := by
  intro x hx
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
  have hw : act p.h v ∈ cube [-1,1] := (oriented _ hp).2 _ hv
  refine List.mem_map.mpr ⟨add (twice c) (act p.h v), ?_, ?_⟩
  · have coordBound : ∀ i ∈ ([-2,-1,0,1,2] : List Int), ∀ j ∈ ([-1,1] : List Int),
        i+i+j ∈ ([-5,-3,-1,1,3,5] : List Int) := by decide
    obtain ⟨cx,cy,cz⟩ := inCube.mp hc
    obtain ⟨wx,wy,wz⟩ := inCube.mp hw
    exact inCube.mpr ⟨coordBound _ cx _ wx, coordBound _ cy _ wy, coordBound _ cz _ wz⟩
  · simp only [cell, hd, twice, add, Vec.mk.injEq]
    omega

variable {frames : List Vec} {rule : Pose → Pose → Bool} {T : Pose → Prop}

private theorem pack (h : GridTiling frames rule T) (hf : frames ⊆ allFrames)
    (a : Vec) (cs : List Vec) (hd : cs.Nodup)
    (hc : ∀ c ∈ cs, c ∈ cube [-2,-1,0,1,2] ∧ HasCenter T (add a c)) :
    ∃ xs : List Vec, xs.length = 7 * cs.length ∧ xs.Nodup ∧ xs ⊆ window a ∧
      ∀ x ∈ xs, ∃ p, T p ∧ x ∈ cells p ∧ ∃ c ∈ cs, p.d = add a c := by
  induction cs with
  | nil => exact ⟨[],by simp⟩
  | cons c cs ih =>
    obtain ⟨ne,nd⟩ := List.nodup_cons.mp hd
    obtain ⟨bound,p,hp,dp⟩ := hc c (by simp)
    obtain ⟨xs,len,dist,subwin,owner⟩ := ih nd (fun d hd => hc d (List.mem_cons_of_mem _ hd))
    have fr := hf (h.frame p hp)
    refine ⟨cells p ++ xs, ?_, List.nodup_append.mpr ⟨distinct_cells fr,dist,?_⟩, ?_, ?_⟩
    · rw [List.length_append,len,List.length_cons,show (cells p).length = 7 by rfl]
      omega
    · rintro x hx _ hy rfl
      obtain ⟨q,hq,hxq,d,hm,dq⟩ := owner _ hy
      have neq : p ≠ q := by
        rintro rfl
        exact ne ((cancel (dq.symm.trans dp)) ▸ hm)
      exact h.separate _ hp _ hq neq _ hx hxq
    · intro x hx
      exact (List.mem_append.mp hx).elim (fun e => inWindow fr dp bound e) (fun e => subwin e)
    · intro x hx
      rcases List.mem_append.mp hx with hx|hx
      · exact ⟨p,hp,hx,c,by simp,dp⟩
      obtain ⟨q,hq,hxq,d,hm,dq⟩ := owner _ hx
      exact ⟨q,hq,hxq,d,List.mem_cons_of_mem _ hm,dq⟩

/-- Two distinct full classes would give 27 + 8 centers in a box of
side four. Their 245 cells cannot fit into the surrounding 216 sites.
Only the frame and disjointness hypotheses are used. -/
theorem GridTiling.unique_full_parity (h : GridTiling frames rule T) (hf : frames ⊆ allFrames)
    {a b : Vec} (ha : ∀ x, SameParity a x → HasCenter T x)
    (hb : ∀ x, SameParity b x → HasCenter T x) : SameParity a b := by
  apply Classical.byContradiction
  intro diff
  let e : Vec := ⟨(b.x-a.x)%2, (b.y-a.y)%2, (b.z-a.z)%2⟩
  have he : e ∈ cube [0,1] := by
    simp [inCube,e]
    omega
  have ne : e ≠ zero := by
    intro eq
    simp only [e,zero,Vec.mk.injEq] at eq
    unfold SameParity at diff
    omega
  obtain ⟨len,nd,bounds⟩ := offsetFacts _ he ne
  have occupied : ∀ c ∈ offsets e, c ∈ cube [-2,-1,0,1,2] ∧ HasCenter T (add a c) := by
    intro c hc
    obtain ⟨bound,par⟩ := bounds c hc
    refine ⟨bound,?_⟩
    rcases par with par|par
    · apply ha
      simp only [SameParity,zero,add] at par ⊢
      omega
    · apply hb
      simp only [SameParity,e,add] at par ⊢
      omega
  obtain ⟨xs,size,dist,subwin,_⟩ := pack h hf a _ nd occupied
  have le := length_bound dist subwin
  have win : (window a).length = 216 := by rw [window,List.length_map]; rfl
  omega

/-- A nonempty family of occupied centers closed under all six axial
steps is exactly one parity class. -/
theorem GridTiling.axial_class (h : GridTiling frames rule T) (hf : frames ⊆ allFrames)
    {P : Vec → Prop} (present : ∀ x, P x → HasCenter T x)
    (step : ∀ x, P x → ∀ d ∈ axialSteps, P (add x d))
    {a : Vec} (ha : P a) (b : Vec) : P b ↔ SameParity a b := by
  refine ⟨fun hb => h.unique_full_parity hf ?_ ?_, axial_closure step ha⟩
  · exact fun x hx => present x (axial_closure step ha hx)
  · exact fun x hx => present x (axial_closure step hb hx)

end Chair.Census
