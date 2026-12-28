import Chair.JunctionLimit

/-! # Theorem D, Appendix A

The axes are fixed. Binary chairs are represented in their unique proper
frames. An exceptional tiling has a unique description by a junction
from the list of six and an integer translation. The pair assertion
counts actual contacts of the infinite tiling.
-/
namespace Chair.Census.Junction
open Chair.Dissection Chair.Contacts Chair.Rotations

def translate (v : Vec) (T : Pose → Prop) := move ⟨identity,v⟩ T
def Exceptional (T : Pose → Prop) := ∃ p q, Edge T p q

variable {p q : Pose} {s u : List Pose} {T U : Pose → Prop} {v w : Vec}

theorem unshift (v : Vec) (p : Pose) : shift (sub zero v) (shift v p) = p := by
  cases p
  rename_i r d; cases d; simp [shift_eq,add,zero,sub]; omega

theorem translate_zero (T : Pose → Prop) : translate zero T = T := by
  have h (p : Pose) : shift zero p = p := by simp [shift_eq,zero,add]
  funext p
  apply propext
  constructor
  · rintro ⟨q,hq,e⟩
    exact (h q).symm.trans e ▸ hq
  · exact fun hp => ⟨p,hp,h p⟩

theorem translate_add (v w : Vec) (T : Pose → Prop) :
    translate v (translate w T) = translate (add v w) T := by
  have e (p : Pose) : shift v (shift w p) = shift (add v w) p := by
    simp [shift_eq,add,Int.add_assoc]
  funext p
  apply propext
  constructor
  · rintro ⟨_,⟨q,hq,rfl⟩,rfl⟩
    exact ⟨q,hq,(e q).symm⟩
  · rintro ⟨q,hq,rfl⟩
    exact ⟨_,⟨q,hq,rfl⟩,e q⟩

theorem translate_legal (t : Legal T) (v : Vec) : Legal (translate v T) :=
  t.move_binary_grid (id_rot v)

theorem adjacent_shift (v : Vec) (p q : Pose) :
    adjacent (shift v p) (shift v q) = true ↔ adjacent p q = true := by
  refine ⟨fun h => adjacent_unmove (id_rot v) h,fun h => ?_⟩
  apply adjacent_unmove (id_rot (sub zero v))
  change adjacent (shift _ (shift _ _)) (shift _ (shift _ _)) = true
  rwa [unshift,unshift]

theorem far_shift (v : Vec) (p : Pose) : far (shift v p) = add v (far p) := by
  simp [shift_eq,far,sub,add,Int.add_sub_assoc]

theorem shift_edge (t : Legal T) (e : Edge T p q) (v : Vec) :
    Edge (translate v T) (shift v p) (shift v q) := by
  obtain ⟨hp,hq,ne,ha,he⟩ := e
  refine ⟨⟨p,hp,rfl⟩,⟨q,hq,rfl⟩,?_,(adjacent_shift v p q).mpr ha,?_⟩
  · intro eq
    have r := congrArg (shift (sub zero v)) eq
    rw [unshift,unshift] at r
    exact ne r
  · rw [shift,shift,relative_move (id_rot v) (t.frame _ hp)]
    exact he

theorem shift_corner (t : Legal T) (e : At T w) (v : Vec) :
    At (translate v T) (add v w) := by
  obtain ⟨p,q,he,rfl⟩ := e
  exact ⟨_,_,shift_edge t he v,far_shift v p⟩

theorem anchor (hs : s ∈ six) (v : Vec) : At (translate v (tiling s)) v := by
  have h := centered_limit hs
  simpa [add,zero] using shift_corner h.1 h.2 v

theorem classify (T : Pose → Prop) :
    Legal T ∧ Exceptional T ↔ ∃ s ∈ six, ∃ v, T = translate v (tiling s) := by
  constructor
  · rintro ⟨t,p,q,e⟩
    let x := far p
    have hc : At (translate (sub zero x) T) zero := by
      have c := shift_corner t (show At T x from ⟨p,q,e,rfl⟩) (sub zero x)
      rwa [show add (sub zero x) x = zero by simp [sub,zero,add]; omega] at c
    obtain ⟨s,hs,eq⟩ := classify_centered ⟨translate_legal t _,hc⟩
    refine ⟨s,hs,x,?_⟩
    rw [← eq,translate_add,show add x (sub zero x) = zero by simp [add,sub,zero]; omega,translate_zero]
  · rintro ⟨s,hs,v,rfl⟩
    obtain ⟨p,q,e,_⟩ := anchor hs v
    exact ⟨translate_legal (centered_limit hs).1 v,p,q,e⟩

theorem unique_class (hs : s ∈ six) (hu : u ∈ six)
    (e : translate v (tiling s) = translate w (tiling u)) : s = u ∧ v = w := by
  have cv := anchor hs v
  rw [e] at cv
  have vw := unique_corner (translate_legal (centered_limit hu).1 w) cv (anchor hu w)
  subst w
  have b := congrArg (translate (sub zero v)) e
  rw [translate_add,translate_add,show add (sub zero v) v = zero by simp [add,sub,zero]; omega,
    translate_zero,translate_zero] at b
  exact ⟨star_unique (centered_limit hs).1 (pair_counts _ hs).1 (pair_counts _ hu).1
    (starts _) (by rw [b]; exact starts _),rfl⟩

theorem partition_translate (e : partition T = partition U) (v : Vec) :
    partition (translate v T) = partition (translate v U) := by
  have imp {A B : Pose → Prop} (eq : partition A = partition B)
      (xs : List Vec) (h : partition (translate v A) xs) : partition (translate v B) xs := by
    obtain ⟨_,⟨p,hp,rfl⟩,m⟩ := h
    have a : partition A (cells p) := ⟨p,hp,.refl _⟩
    rw [eq] at a
    obtain ⟨q,hq,f⟩ := a
    refine ⟨_,⟨q,hq,rfl⟩,List.Perm.trans ?_ m⟩
    simpa only [cells,List.map_map,Function.comp_def,← compose_cell] using
      f.map (cell ⟨identity,v⟩)
  exact funext fun xs => propext ⟨imp e xs,imp e.symm xs⟩


theorem all_pairs (hs : s ∈ six) (v : Vec) (p q : Pose) :
    Edge (translate v (tiling s)) p q ↔
      ∃ b c, (b,c) ∈ directed s ∧ shift v b = p ∧ shift v c = q := by
  have ct := centered_limit hs
  have iff := exact_edges ct (pair_counts _ hs).1 (starts s)
  constructor
  · intro e
    obtain ⟨⟨b,hb,rfl⟩,⟨c,hc,rfl⟩,ne,ha,he⟩ := e
    refine ⟨b,c,(iff b c).mp ⟨hb,hc,?_,adjacent_unmove (id_rot v) ha,?_⟩,rfl,rfl⟩
    · rintro rfl; exact ne rfl
    · rwa [relative_move (id_rot v) (ct.1.frame b hb)] at he
  · rintro ⟨b,c,m,rfl,rfl⟩
    exact shift_edge ct.1 ((iff b c).mpr m) v

/-- Exact representatives and all exceptional contacts. The two types
are the two different poses in exceptional. The doubled list gives two
of each. The endpoints partition the eight members of the junction. -/
theorem theoremD :
    six.Nodup ∧ six.length = 6 ∧
    (∀ T, Legal T ∧ Exceptional T ↔ ∃ s ∈ six, ∃ v, T = translate v (tiling s)) ∧
    (∀ s ∈ six, ∀ u ∈ six, ∀ v w,
      translate v (tiling s) = translate w (tiling u) → s = u ∧ v = w) ∧
    ∀ s ∈ six,
      partition (tiling s) = partition limitTiling ∧
      (pairs s).length = 4 ∧ ((pairs s).flatMap endpoints).Perm s ∧
      ((pairs s).map (fun e => relative e.1 e.2)).Perm (exceptional ++ exceptional) ∧
      (directed s).Perm ((pairs s) ++ (pairs s).map Prod.swap) ∧
      ∀ v, (∀ x, At (translate v (tiling s)) x ↔ x = v) ∧
        ∀ p q, Edge (translate v (tiling s)) p q ↔
          ∃ b c, (b,c) ∈ directed s ∧ shift v b = p ∧ shift v c = q := by
  refine ⟨seeds.2.2,seeds.2.1,classify,fun _ hs _ hu _ _ => unique_class hs hu,?_⟩
  intro s hs
  obtain ⟨st,len,ends,types,dirs⟩ := pair_counts s hs
  refine ⟨?_,len,ends,types,dirs,fun v => ⟨?_,all_pairs hs v⟩⟩
  · rw [← seed_eq]
    exact same_partition st seeds.1
  · intro x
    exact ⟨fun e => unique_corner (translate_legal (centered_limit hs).1 v) e (anchor hs v),
      fun eq => eq.symm ▸ anchor hs v⟩

end Chair.Census.Junction
