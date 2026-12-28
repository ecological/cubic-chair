import ChairReal.NetworkPacking
import Chair.Extension

/-! # Reciprocal exchanges on arbitrary registered binary tilings -/

namespace Chair.Network
open Chair.Dissection Chair.Rotations Chair.Census Chair.Panels Chair.Contacts

variable {q : ℕ} {T : Pose → Prop}

structure Matched (p : Pose) (a : Transfer) (s : Pose) (b : Transfer) : Prop where
  site : cell s b.v = add (cell p a.v) (twice (act p.h a.n))
  normal : add (act p.h a.n) (act s.h b.n) = zero
  step : add (act p.h a.delta) (act s.h b.delta) = zero

private theorem vec (a b : Vec) : a = b ↔ a.x = b.x ∧ a.y = b.y ∧ a.z = b.z := by
  cases a; cases b; simp only [Vec.mk.injEq]

theorem Matched.reverse {p s : Pose} {a b : Transfer} (m : Matched p a s b) :
    Matched s b p a := by
  obtain ⟨site,n,t⟩ := m
  constructor <;> simp only [vec,twice,add,zero] at * <;> omega

private theorem panel (v n : Vec) :
    (∃ i, ((v,n),i) ∈ panels.zipIdx 1) ↔ v ∈ V ∧ n ∈ normals ∧ add v (twice n) ∉ V := by
  have e : (panels.zipIdx 1).map Prod.fst = panels := by decide +kernel
  have idx : (∃ i, ((v,n),i) ∈ panels.zipIdx 1) ↔ (v,n) ∈ panels := by
    rw [← e]
    constructor
    · rintro ⟨i,hi⟩
      exact List.mem_map.mpr ⟨_,hi,rfl⟩
    · intro h
      obtain ⟨⟨a,i⟩,hi,rfl⟩ := List.mem_map.mp h
      exact ⟨i,hi⟩
  rw [idx]
  simp only [panels,List.mem_flatMap,List.mem_filterMap]
  constructor
  · rintro ⟨a,ha,b,hb,e⟩
    split at e
    · contradiction
    · cases e
      exact ⟨ha,hb,by assumption⟩
  · rintro ⟨hv,hn,h⟩
    exact ⟨v,hv,n,hn,if_neg h⟩

private theorem adjacent_cell (p : Pose) (v n : Vec) :
    cell p (add v (twice n)) = add (cell p v) (twice (act p.h n)) := by
  simp only [cell,twice,act_add]
  simp only [add,add_assoc]

private theorem mate_normal {p s n : Vec} (hp : p ∈ rotations) (hs : s ∈ rotations)
    (hn : n ∈ normals) : ∃ m ∈ normals, add (act p n) (act s m) = zero := by
  have test : ∀ r ∈ rotations, ∀ a ∈ normals, act r a ∈ normals := by
    rw [catalogue_correct.1]
    decide +kernel
  refine ⟨_,(transpose_spec _ hs).2.2.2 _ (test _ hp _ hn),?_⟩
  rw [act_sub,act_zero,← act_compose,(transpose_spec _ hs).2.2.1]
  change add (act p n) (sub zero (act p n)) = zero
  simp [add,sub,zero]

private theorem across_panel (t : GridTiling rotations binaryBetween T) {p : Pose} (hp : T p)
    {v n : Vec} {i : ℕ} (h : ((v,n),i) ∈ panels.zipIdx 1) :
    ∃ s w m j, T s ∧ p ≠ s ∧ ((w,m),j) ∈ panels.zipIdx 1 ∧
      cell s w = add (cell p v) (twice (act p.h n)) ∧ add (act p.h n) (act s.h m) = zero := by
  obtain ⟨hv,hn,out⟩ := (panel _ _).mp ⟨i,h⟩
  have odd : Site (add (cell p v) (twice (act p.h n))) := by
    have test : ∀ r ∈ rotations, ∀ a ∈ V, Site (act r a) := by
      rw [catalogue_correct.1]
      unfold Site
      decide +kernel
    have hh := test _ (t.frame _ hp) _ hv
    simp only [Site,add,twice,cell] at *
    omega
  obtain ⟨s,hs,c⟩ := t.cover _ odd
  obtain ⟨w,hw,step⟩ := List.mem_map.mp c
  have ne : p ≠ s := by
    rintro rfl
    rw [← adjacent_cell] at step
    exact out (cell_inj (t.frame _ hp) step ▸ hw)
  obtain ⟨m,hm,normal⟩ := mate_normal (t.frame _ hp) (t.frame _ hs) hn
  have free : add w (twice m) ∉ V := by
    intro h'
    apply t.separate _ hp _ hs ne _ (List.mem_map.mpr ⟨v,hv,rfl⟩)
    refine List.mem_map.mpr ⟨_,h',?_⟩
    rw [adjacent_cell,step]
    simp only [vec,add,twice,zero] at normal ⊢
    omega
  obtain ⟨j,hj⟩ := (panel _ _).mpr ⟨hw,hm,free⟩
  exact ⟨s,w,m,j,hs,ne,hj,step,normal⟩

theorem matched_transfer (t : GridTiling rotations binaryBetween T) {p : Pose} (hp : T p)
    {a : Transfer} (ha : a ∈ transfers) : ∃ s b, T s ∧ b ∈ transfers ∧ Matched p a s b := by
  obtain ⟨⟨⟨v,n⟩,i⟩,hi,hx⟩ := List.mem_flatMap.mp ha
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hx
  obtain ⟨s,w,m,j,hs,ne,hj,step,normal⟩ := across_panel t hp hi
  have pair := (mem_across_iff p s i j).mpr ⟨v,n,w,m,hi,hj,normal,step⟩
  have ok := List.all_eq_true.mp (t.add_vectors.matchFaces _ hp _ hs ne) _ pair
  simp only [Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨depths,tangent⟩ := ok
  refine ⟨s,⟨w,m,add (beta j) (scale (2*l+1) m)⟩,hs,?_,step,normal,?_⟩
  · exact List.mem_flatMap.mpr ⟨_,hj,List.mem_map.mpr ⟨l,depths ▸ hl,rfl⟩⟩
  · dsimp only
    rw [act_add,act_add,act_scale,act_scale]
    simp only [vec,add,scale,zero] at tangent normal ⊢
    obtain ⟨x,y,z⟩ := normal
    constructor
    · linarith only [tangent.1,congrArg (fun a => (2*(l:ℤ)+1)*a) x]
    constructor
    · linarith only [tangent.2.1,congrArg (fun a => (2*(l:ℤ)+1)*a) y]
    · linarith only [tangent.2.2,congrArg (fun a => (2*(l:ℤ)+1)*a) z]

private theorem transfer_pos {a : Transfer} (ha : a ∈ transfers) (o : Bool) (q : ℕ) :
    dbl (atPort q (Transfer.code o a)) =
      add (scale (6*(q:ℤ)^2) (add a.v a.n)) (if o then a.delta else sub zero a.delta) := by
  have h := ((transfer_data.2 o).2 _ ha).2
  rw [← h]
  simp only [atPort,Transfer.code,dbl,twice,add,scale,halfPitch,Vec.mk.injEq]
  constructor
  · ring
  constructor <;> ring

private theorem hit (q : ℕ) (d : Vec) {p s : Pose} {a b : Transfer} (ha : a ∈ transfers)
    (hb : b ∈ transfers) (h : Matched p a s b) :
    physical q d p (atPort q (Transfer.code true a)) =
      physical q d s (atPort q (Transfer.code false b)) := by
  have mid : add (cell p a.v) (act p.h a.n) = add (cell s b.v) (act s.h b.n) := by
    rw [h.site]
    have n := h.normal
    simp only [vec,zero,twice,add] at n ⊢
    omega
  have delta : act p.h a.delta = act s.h (sub zero b.delta) := by
    rw [act_sub,act_zero]
    have n := h.step
    simp only [vec,zero,add,sub] at n ⊢
    omega
  rw [physical,physical,transfer_pos ha,transfer_pos hb]
  simp only [Bool.false_eq_true,if_true,if_false,act_add,act_scale,delta]
  have m := congrArg (scale (6*(q:ℤ)^2)) mid
  simp only [vec,cell,twice,add,scale,nodeCenter] at m ⊢
  constructor
  · linarith only [m.1]
  constructor
  · linarith only [m.2.1]
  · linarith only [m.2.2]

private theorem phys_injective (q : ℕ) (d : Vec) {p : Pose} (hp : p.h ∈ rotations) :
    Function.Injective (physical q d p) := by
  intro x y e
  apply dbl_inj
  apply act_inj hp
  simpa only [physical,add,vec,add_right_inj] using e

private theorem socket_unique (large : 11 ≤ q) {a b : Transfer}
    (ha : a ∈ transfers) (hb : b ∈ transfers)
    (he : atPort q (Transfer.code false a) = atPort q (Transfer.code false b)) : a = b := by
  have un : ∀ u ∈ transfers, ∀ v ∈ transfers,
      Transfer.code false u = Transfer.code false v → u = v := by decide +kernel
  have card : (edits q false).card = (transfers.map (Transfer.code false)).toFinset.card := by
    rw [edits_count large,List.toFinset_card_of_nodup (transfer_data.2 false).1,List.length_map,
      transfer_data.1]
  apply un _ ha _ hb
  have inj : Set.InjOn (atPort q) ↑(transfers.map (Transfer.code false)).toFinset :=
    Finset.card_image_iff.mp card
  apply inj _ _ he
  · exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,ha,rfl⟩)
  · exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,hb,rfl⟩)

private theorem edited {d x : Vec} {p : Pose} {out : Bool} :
    Owns q d p (edits q out) x ↔
      ∃ a ∈ transfers, physical q d p (atPort q (Transfer.code out a)) = dbl x := by
  constructor
  · rintro ⟨v,hv,e⟩
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hc)
    exact ⟨a,ha,e⟩
  · rintro ⟨a,ha,e⟩
    exact ⟨_,Finset.mem_image.mpr ⟨_,List.mem_toFinset.mpr
      (List.mem_map.mpr ⟨_,ha,rfl⟩),rfl⟩,e⟩

private theorem chair_iff [NeZero q] {d x : Vec} {p : Pose} (hp : p.h ∈ rotations) :
    Owns q d p (chair q) x ↔
      (Owns q d p (bare q) x ∧ ¬ Owns q d p (edits q false) x) ∨
        Owns q d p (edits q true) x := by
  constructor
  · rintro ⟨v,hv,e⟩
    rcases Finset.mem_union.mp hv with h | h
    · obtain ⟨b,g⟩ := Finset.mem_sdiff.mp h
      refine Or.inl ⟨⟨v,b,e⟩,?_⟩
      rintro ⟨w,hw,eq⟩
      exact g (phys_injective q d hp (eq.trans e.symm) ▸ hw)
    · exact Or.inr ⟨_,h,e⟩
  · rintro (⟨⟨v,hv,e⟩,n⟩ | ⟨v,hv,e⟩)
    · exact ⟨_,Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hv,fun h => n ⟨v,h,e⟩⟩),e⟩
    · exact ⟨_,Finset.mem_union_right _ hv,e⟩

private theorem member_of_transfer {a : Transfer} (ha : a ∈ transfers) : a.v ∈ V := by
  have h : ∀ b ∈ transfers, b.v ∈ V := by decide +kernel
  exact h _ ha

private theorem matched_unique {p s t : Pose} {a b c : Transfer}
    (ht : GridTiling rotations binaryBetween T) (hs : T s) (hs' : T t)
    (hb : b ∈ transfers) (hc : c ∈ transfers) (f : Matched p a s b) (g : Matched p a t c) :
    s = t := by
  by_contra ne
  exact ht.separate _ hs _ hs' ne _
    (List.mem_map.mpr ⟨_,member_of_transfer hb,f.site⟩)
    (List.mem_map.mpr ⟨_,member_of_transfer hc,g.site⟩)

/-- The physical unit cubes of the edited copies have unique owners. The q
logical tilings can be chosen independently. The proof uses the full rule
recovered from each binary tiling to identify every peg with a unique removal. -/
theorem chair_partition [NeZero q] (hq : 1 < q) (cop : q.Coprime 210)
    {d : Fin q → Vec} (h : Offsets.Projects d)
    {T : Fin q → Pose → Prop} (t : ∀ i, GridTiling rotations binaryBetween (T i)) (x : Vec) :
    ∃! a : Fin q × Pose, T a.1 a.2 ∧ Owns q (d a.1) a.2 (chair q) x := by
  have large := Offsets.projection_lower_bound hq h
  have odd : (q : ℤ) = 2*radius q+1 := by
    obtain ⟨a,ha⟩ := Offsets.admissible_odd (q := q) (by simpa using cop)
    unfold radius
    omega
  have mask := (mask_partition_iff (NeZero.pos q) d).mpr h
  obtain ⟨⟨i,p⟩,⟨hp,old⟩,only⟩ := bare_partition odd mask t x
  have prev (j : Fin q) (s : Pose) (hs : T j s) (ho : Owns q (d j) s (bare q) x) :
      j = i ∧ s = p := Prod.mk.inj (only (j,s) ⟨hs,ho⟩)
  -- Every incoming peg is paired to a socket of the original owner.
  have incoming (j : Fin q) (s : Pose) (hs : T j s) (peg : Owns q (d j) s (edits q true) x) :
      j = i ∧ ∃ a ∈ transfers, ∃ b ∈ transfers, Matched p a s b ∧
        physical q (d i) p (atPort q (Transfer.code false a)) = dbl x := by
    obtain ⟨b,hb,e⟩ := edited.mp peg
    obtain ⟨u,a,hu,ha,m⟩ := matched_transfer (t j) hs hb
    have eq := (hit q (d j) hb ha m).symm.trans e
    have cut : Owns q (d j) u (edits q false) x := edited.mpr ⟨a,ha,eq⟩
    obtain ⟨y,hy,ey⟩ := cut
    obtain ⟨rfl,rfl⟩ := prev j u hu ⟨y,sockets_inside large odd hy,ey⟩
    exact ⟨rfl,a,ha,b,hb,m.reverse,eq⟩
  by_cases cut : Owns q (d i) p (edits q false) x
  · obtain ⟨a,ha,e⟩ := edited.mp cut
    obtain ⟨s,b,hs,hb,m⟩ := matched_transfer (t i) hp ha
    have peg : Owns q (d i) s (edits q true) x :=
      edited.mpr ⟨b,hb,(hit q (d i) hb ha m.reverse).trans e⟩
    refine ⟨(i,s),⟨hs,(chair_iff ((t i).frame _ hs)).mpr (Or.inr peg)⟩,?_⟩
    rintro ⟨j,u⟩ ⟨hu,owns⟩
    rcases (chair_iff ((t j).frame _ hu)).mp owns with ⟨ho,no⟩ | add
    · obtain ⟨rfl,rfl⟩ := prev _ _ hu ho
      exact (no cut).elim
    · obtain ⟨rfl,c,hc,f,hf,pair,eq⟩ := incoming j u hu add
      have same := socket_unique large hc ha (phys_injective q _ ((t _).frame _ hp) (eq.trans e.symm))
      subst c
      exact Prod.ext rfl (matched_unique (t _) hu hs hf hb pair m)
  · refine ⟨(i,p),⟨hp,(chair_iff ((t i).frame _ hp)).mpr (Or.inl ⟨old,cut⟩)⟩,?_⟩
    rintro ⟨j,u⟩ ⟨hu,owns⟩
    rcases (chair_iff ((t j).frame _ hu)).mp owns with ⟨ho,_⟩ | add
    · exact only _ ⟨hu,ho⟩
    · obtain ⟨_,a,ha,_,_,_,e⟩ := incoming j u hu add
      exact (cut (edited.mpr ⟨a,ha,e⟩)).elim

/-- Swapping ownership at matched ports leaves the occupied set of a
single network unchanged, even without any other networks present. -/
theorem chair_occupancy [NeZero q] (hq : 1 < q) (cop : q.Coprime 210)
    (t : GridTiling rotations binaryBetween T) {b u : Vec} (hb : b ∈ blocks)
    (hu : Inside q u) (d k : Vec) :
    (∃ p, T p ∧ Owns q d p (chair q) (ambient q k b u)) ↔ Occupied q (sub k d) b u := by
  have large := Offsets.projection_lower_bound hq (Offsets.direction_projects cop)
  have odd : (q : ℤ) = 2*radius q+1 := by
    obtain ⟨a,ha⟩ := Offsets.admissible_odd (q := q) (by simpa using cop)
    unfold radius
    omega
  rw [← bare_occupancy odd t hb hu]
  constructor
  · rintro ⟨s,hs,owns⟩
    rcases (chair_iff (t.frame _ hs)).mp owns with ⟨old,_⟩ | peg
    · exact ⟨s,hs,old⟩
    obtain ⟨a,ha,e⟩ := edited.mp peg
    obtain ⟨p,c,hp,hc,m⟩ := matched_transfer t hs ha
    have cut : Owns q d p (edits q false) (ambient q k b u) :=
      edited.mpr ⟨c,hc,(hit q d ha hc m).symm.trans e⟩
    obtain ⟨y,hy,eq⟩ := cut
    exact ⟨p,hp,y,sockets_inside large odd hy,eq⟩
  · rintro ⟨p,hp,old⟩
    by_cases cut : Owns q d p (edits q false) (ambient q k b u)
    · obtain ⟨a,ha,e⟩ := edited.mp cut
      obtain ⟨s,c,hs,hc,m⟩ := matched_transfer t hp ha
      exact ⟨s,hs,(chair_iff (t.frame _ hs)).mpr
        (Or.inr (edited.mpr ⟨c,hc,(hit q d hc ha m.reverse).trans e⟩))⟩
    · exact ⟨p,hp,(chair_iff (t.frame _ hp)).mpr (.inl ⟨old,cut⟩)⟩

end Chair.Network
