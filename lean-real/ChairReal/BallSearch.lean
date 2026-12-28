import ChairReal.BallNeighborhood

/-!
# A finite test for the local neighborhood rule

The soundness argument uses only integer poses. A pass may throw away
a directed filling pose if the two-tile seed has no compatible completion.
The same test is used on the lists of root owners. The final growth step
keeps all consequences common to the available stars at a patch member.

This module proves the implication from a successful finite check. It
does not assert that the computation has been certified.
-/

namespace Chair.BallTopology.Search
open Chair.BallSteps Chair.Census Chair.Dissection Chair.Rotations Chair.Contacts Chair.BallPacking

variable {T : Pose → Prop} {p q : Pose} {live patch : List Pose}

private theorem unit_right (h : p.h ∈ allFrames) : composePose p root = p := by
  have e : act p.h identity = p.h :=
    (show ∀ r ∈ allFrames, act r identity = r by decide +kernel) _ h
  change (⟨act p.h identity,add p.d (act p.h zero)⟩ : Pose) = _
  rw [e,act_zero]
  simp [add,zero]

private theorem undo (h : p.h ∈ allFrames) (q : Pose) :
    composePose (inversePose p) (composePose p q) = q := by
  have e : act (transposeFrame p.h) p.h = identity :=
    (show ∀ r ∈ allFrames, act (transposeFrame r) r = identity by decide +kernel) _ h
  rw [← pose_assoc]
  have a : composePose (inversePose p) p = root := by
    simp only [composePose,inversePose,e]
    simp [root,identity,add,sub,zero]
  rw [a]
  simp [root,composePose,add,act,Dissection.coord]

private theorem redo (h : p.h ∈ allFrames) (q : Pose) :
    composePose p (relative p q) = q := by
  have hi : (inversePose p).h ∈ allFrames :=
    (show ∀ r ∈ allFrames, transposeFrame r ∈ allFrames by decide +kernel) _ h
  apply_fun composePose (inversePose p) using
    Function.LeftInverse.injective (g := composePose (inversePose (inversePose p))) (undo hi)
  exact undo h _

private def centered (T : Pose → Prop) (p q : Pose) : Prop :=
  q.h ∈ allFrames ∧ T (composePose p q)

private theorem relative_mem (t : Neighborhood T) (hp : T p) (hq : T q) :
    centered T p (relative p q) := by
  have hi : (inversePose p).h ∈ allFrames :=
    (show ∀ r ∈ allFrames, transposeFrame r ∈ allFrames by decide +kernel) _ (t.signed _ hp)
  exact ⟨signed_product _ hi _ (t.signed _ hq),by rw [redo (t.signed _ hp)]; exact hq⟩

private theorem around (t : Neighborhood T) (hp : T p) : Neighborhood (centered T p) := by
  have fp := t.signed _ hp
  constructor
  · exact ⟨by decide +kernel,by rwa [unit_right fp]⟩
  · exact fun _ h => h.1
  · intro u hu v hv a ha b hb e
    have m := congrArg (cell p) e
    rw [← compose_cell,← compose_cell] at m
    have k := congrArg (composePose (inversePose p)) (t.apart _ hu.2 _ hv.2 _ ha _ hb m)
    rwa [undo fp,undo fp] at k
  · intro u hu d hd
    obtain ⟨q,hq,ne,a,ha,e⟩ := t.fill _ hu.2 d hd
    refine ⟨_,relative_mem t hp hq,?_,a,ha,?_⟩
    · intro eq
      exact ne ((redo fp q).symm.trans (congrArg (composePose p) eq))
    · rw [relative,compose_cell,e,← compose_cell,undo fp]

def Valid (live : List Pose) : Prop :=
  ∀ T, Neighborhood T → ∀ p, T p → hits root p → p ∈ live

private theorem negate {b : Bool} (h : b ≠ true) : (!b) = true := by cases b <;> simp_all

private theorem local_hit {q : Pose} (hq : q.h ∈ allFrames) {x : Vec}
    (h : localHit (cell (composePose (inversePose q) p) x)) :
    owns q (cell p x) := by
  simp only [localHit,Bool.and_eq_true,List.contains_iff_mem,sites,List.mem_map] at h
  obtain ⟨a,ha,e⟩ := h.2
  simp only [owns,List.any_eq_true,beq_iff_eq]
  exact ⟨a,ha,by rw [e,compose_cell,signed_redo hq]⟩

private theorem apart (t : Neighborhood T) (hp : T p) (hq : T q) (ne : p ≠ q) :
    clear p q := by
  apply Bool.or_eq_true_iff.mpr
  right
  apply List.all_eq_true.mpr
  intro x hx
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
  apply negate
  intro h
  have k := local_hit (t.signed q hq) h
  simp only [owns,List.any_eq_true,beq_iff_eq] at k
  obtain ⟨b,hb,e⟩ := k
  exact ne (t.apart _ hp _ hq _ ha _ hb e.symm)

private theorem root_cell (x : Vec) : cell root x = x := by
  simp [cell,root,twice,act,Dissection.coord,add]

private theorem hit_relative (t : Neighborhood T) (hp : T p) (h : hits p q) :
    hits root (relative p q) := by
  simp only [hits,owns,List.any_eq_true,beq_iff_eq] at h ⊢
  obtain ⟨d,hd,a,ha,e⟩ := h
  exact ⟨d,hd,a,ha,by rw [relative,compose_cell,e,signed_undo (t.signed _ hp),root_cell]⟩

private theorem coexist_ok (v : Valid live) (t : Neighborhood T) (hp : T p) (hq : T q) :
    coexist live p q := by
  have dir {a b : Pose} (ha : T a) (hb : T b) : directed live a b := by
    apply Bool.or_eq_true_iff.mpr
    by_cases h : hits a b
    · exact .inr (List.contains_iff_mem.mpr (v _ (around t ha) _
        (relative_mem t ha hb) (hit_relative t ha h)))
    · left
      apply negate
      intro u
      obtain ⟨d,hd,e⟩ := List.any_eq_true.mp u
      exact h (List.any_eq_true.mpr ⟨d,hd,local_hit (t.signed _ hb) e⟩)
  by_cases ne : p = q
  · simp [coexist,ne]
  · simp [coexist,apart t hp hq ne,dir hp hq,dir hq hp]

theorem initial_valid : Valid initial := by
  intro T t p hp h
  simp only [hits,owns,List.any_eq_true,beq_iff_eq,root_cell] at h
  obtain ⟨d,hd,a,ha,e⟩ := h
  have ne : root ≠ p := by
    rintro rfl
    rw [root_cell] at e
    have ea : a = d := by
      simp only [small,Vec.mk.injEq] at e
      apply (Cell.mk.injEq ..).mpr
      omega
    exact (demand_table.2.2 _ hd).1 (ea ▸ ha)
  apply List.mem_eraseDups.mpr
  refine List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨d,hd,List.mem_flatMap.mpr
    ⟨p.h,t.signed _ hp,List.mem_map.mpr ⟨a,ha,?_⟩⟩⟩,apart t t.origin hp ne⟩
  obtain ⟨r,⟨x,y,z⟩⟩ := p
  simp only [place,← e,cell,twice,sub,add,Pose.mk.injEq,Vec.mk.injEq]
  exact ⟨trivial,by omega⟩

def Occurs (T : Pose → Prop) (s : List Pose) : Prop := ∀ p ∈ s, T p

private theorem options_ok (v : Valid live) (t : Neighborhood T)
    (m : Occurs T patch) (hp : T p) {d : Cell} (hd : d ∈ demands) :
    ∃ q ∈ options live patch p d, T q := by
  obtain ⟨q,hq,_,a,ha,e⟩ := t.fill p hp d hd
  have hit : hits p q := by
    simp only [hits,owns,List.any_eq_true,beq_iff_eq]
    exact ⟨d,hd,a,ha,e⟩
  have mem := v _ (around t hp) _ (relative_mem t hp hq) (hit_relative t hp hit)
  refine ⟨q,List.mem_filter.mpr ⟨List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨mem,?_⟩,
    redo (t.signed _ hp) q⟩,List.all_eq_true.mpr fun r hr => coexist_ok v t hq (m r hr)⟩,hq⟩
  have hq' := (relative_mem t hp hq).1
  have h : cell (relative p q) (small a) = small d := by
    rw [relative,compose_cell,e,signed_undo (t.signed _ hp)]
  apply List.contains_iff_mem.mpr
  exact List.mem_map.mpr ⟨a,ha,by rw [← h,signed_undo hq']⟩

private theorem extend_ok (v : Valid live) (t : Neighborhood T)
    (m : Occurs T patch) (ds : List (Pose × Cell))
    (hd : ∀ a ∈ ds, T a.1 ∧ a.2 ∈ demands) :
    ∃ s ∈ extend live ds patch, Occurs T s := by
  induction ds generalizing patch with
  | nil => exact ⟨patch,by simp [extend],m⟩
  | cons a ds ih =>
    obtain ⟨p,d⟩ := a
    obtain ⟨h,k⟩ := List.forall_mem_cons.mp hd
    rw [extend]
    split
    · exact ih m k
    · obtain ⟨q,hq,oq⟩ := options_ok v t m h.1 h.2
      obtain ⟨s,hs,os⟩ := ih (patch := q :: patch) (List.forall_mem_cons.mpr ⟨oq,m⟩) k
      exact ⟨_,List.mem_flatMap.mpr ⟨_,hq,hs⟩,os⟩

theorem complete_ok (v : Valid live) (t : Neighborhood T) (m : Occurs T patch) :
    ∃ s ∈ complete live patch, Occurs T s := by
  apply extend_ok v t m
  intro a ha
  obtain ⟨p,hp,e⟩ := List.mem_flatMap.mp ha
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp e
  exact ⟨m p hp,hd⟩

private theorem possible_ok (v : Valid live) (t : Neighborhood T)
    (n : Nat) (ls : List (List Pose)) (h : ∀ l ∈ ls, ∃ p ∈ l, T p) :
    possible live n ls := by
  induction n generalizing ls with
  | zero => rfl
  | succ n ih =>
    cases ls with
    | nil => rfl
    | cons l ls =>
      obtain ⟨⟨q,hq,oq⟩,k⟩ := List.forall_mem_cons.mp h
      rw [possible,List.any_eq_true]
      refine ⟨q,hq,ih _ ?_⟩
      intro a ha
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ((List.mergeSort_perm _ _).mem_iff.mp ha)
      obtain ⟨r,hr,orr⟩ := k u hu
      exact ⟨r,List.mem_filter.mpr ⟨hr,coexist_ok v t oq orr⟩,orr⟩

private theorem support_ok (v : Valid live) (t : Neighborhood T)
    {ls : List (List Pose)} (h : ∀ l ∈ ls, ∃ p ∈ l, T p) :
    ∀ l ∈ support live ls, ∃ p ∈ l, T p := by
  intro l hl
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ((List.mergeSort_perm _ _).mem_iff.mp hl)
  obtain ⟨q,hq,oq⟩ := h u hu
  refine ⟨q,List.mem_filter.mpr ⟨hq,List.all_eq_true.mpr ?_⟩,oq⟩
  intro a ha
  obtain ⟨r,hr,orr⟩ := h a ha
  exact List.any_eq_true.mpr ⟨r,hr,coexist_ok v t oq orr⟩

private theorem canComplete_ok (v : Valid live) (t : Neighborhood T) (m : Occurs T patch) :
    canComplete live patch := by
  apply possible_ok v t
  have h : ∀ l ∈ shortest (patch.flatMap fun p => demands.map (options live patch p)),
      ∃ p ∈ l, T p := by
    intro l hl
    obtain ⟨p,hp,e⟩ := List.mem_flatMap.mp ((List.mergeSort_perm _ _).mem_iff.mp hl)
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp e
    exact options_ok v t m (m p hp) hd
  split
  · exact support_ok v t (support_ok v t h)
  · exact h

theorem narrow_valid (v : Valid live) : Valid (narrow live) := by
  intro T t p hp h
  exact List.mem_filter.mpr ⟨v _ t p hp h,canComplete_ok v t (by simp [Occurs,t.origin,hp])⟩

theorem stars_ok (v : Valid live) (t : Neighborhood T) :
    ∃ s ∈ stars live, Occurs T s := by
  obtain ⟨s,hs,m⟩ := complete_ok v t (patch := [root]) (by simp [Occurs,t.origin])
  exact ⟨s,List.mem_filter.mpr ⟨hs,canComplete_ok v t m⟩,m⟩

private theorem continuations_ok (v : Valid live) (t : Neighborhood T)
    (m : Occurs T patch) (hp : T p) :
    ∃ s ∈ continuations (stars live) live patch p, Occurs T s := by
  obtain ⟨s,hs,os⟩ := stars_ok v (around t hp)
  have occ : Occurs T (s.map (composePose p)) := by
    intro q hq
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hq
    exact (os _ ha).2
  exact ⟨_,List.mem_filter.mpr ⟨List.mem_map.mpr ⟨s,hs,rfl⟩,List.all_eq_true.mpr fun q hq =>
    List.all_eq_true.mpr fun u hu => coexist_ok v t (occ q hq) (m u hu)⟩,occ⟩

theorem grow_ok (v : Valid live) (t : Neighborhood T) (m : Occurs T patch) :
    Occurs T (grow (stars live) live patch) := by
  intro q hq
  rcases List.mem_append.mp (List.mem_eraseDups.mp hq) with h | h
  · exact m q h
  obtain ⟨p,hp,e⟩ := List.mem_flatMap.mp h
  obtain ⟨s,hs,os⟩ := continuations_ok v t m (m p hp)
  exact os q (List.contains_iff_mem.mp (List.all_eq_true.mp (List.mem_filter.mp e).2 s hs))

/-- Any number of passes is sound. This choice follows the independent
small-ball checker, which uses exact completions of the two-tile seed. -/
def survivors : List Pose := narrow (narrow (narrow initial))

theorem survivors_valid : Valid survivors :=
  narrow_valid (narrow_valid (narrow_valid initial_valid))

theorem sound (v : Valid live) (ok : test live) : NeighborhoodRule := by
  intro T t x hx
  obtain ⟨s,hs,os⟩ := stars_ok v t
  have h := List.all_eq_true.mp (List.all_eq_true.mp ok s hs) x hx
  simp only [List.any_eq_true,Bool.and_eq_true,List.contains_iff_mem] at h
  obtain ⟨r,hr,a,b⟩ := h
  exact ⟨r,hr,a,grow_ok v t (grow_ok v t os) _ b⟩

/-- The concrete remaining goal is the closed Boolean equality
`test survivors = true`. No geometric hypotheses remain. -/
theorem rule_of_test (ok : test survivors) : NeighborhoodRule :=
  sound survivors_valid ok

end Chair.BallTopology.Search

namespace Chair.BallTopology
open Chair.BallSteps Chair.Spatial.RealSpace

/-- The remaining premise for the universal part of Theorem B is a
single closed Boolean computation on the integer data. -/
theorem theoremB_of_test (ok : Search.test Search.survivors) {F : Family} (t : tiles paper F) :
    (∃ c : E3 ≃ᵢ E3, ∀ f ∈ F, Proper (f.trans c)) ∧
    ∃ es : List (E3 ≃ᵢ E3), es.Nodup ∧
      (∀ e, e ∈ es ↔ preserves paper F e) ∧ es.length ≤ 8 ∧ ∀ e ∈ es, Proper e :=
  bound_of_local_owners t (local_owners_of_neighborhood t (Search.rule_of_test ok))

end Chair.BallTopology
