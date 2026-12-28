import Chair.JunctionDescent
import Chair.SeedSymmetry

/-! # The infinite tilings of the nine outward junctions

All nine expansions have the same cell partitions at each level. This
transfers coverage from the original seed. The extended contact list is
invariant under inflation and suffices for the binary face test.
-/
namespace Chair.Census.Junction
open Chair.Dissection Chair.Contacts Chair.Rotations

def patch (s : List Pose) : Nat → List Pose
  | 0 => s
  | n+1 => (patch s n).flatMap fun p => K.map (inflate p)

def tiling (s : List Pose) (p : Pose) : Prop := ∃ n, p ∈ patch s n
def partition (T : Pose → Prop) (xs : List Vec) : Prop := ∃ p, T p ∧ (cells p).Perm xs

variable {s u : List Pose} {p q : Pose} {T : Pose → Prop}

theorem patch_frame (hs : s ∈ stars) (i : Nat) (hp : p ∈ patch s i) : p.h ∈ rotations := by
  induction i generalizing p with
  | zero => exact (star_info hs hp).1
  | succ i ih =>
    rw [patch] at hp
    obtain ⟨b,hb,hp⟩ := List.mem_flatMap.mp hp
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hp
    exact frame_inflate (ih hb) hk

theorem patch_step (hs : s ∈ stars) (i : Nat) : patch s i ⊆ patch s (i+1) := by
  induction i with
  | zero =>
    intro p hp
    exact List.mem_flatMap.mpr ⟨p,hp,List.mem_map.mpr ⟨first,first_mem,(star_info hs hp).2.2.2⟩⟩
  | succ i ih =>
    intro p hp
    rw [patch] at hp ⊢
    obtain ⟨q,hq,e⟩ := List.mem_flatMap.mp hp
    exact List.mem_flatMap.mpr ⟨q,ih hq,e⟩

theorem patch_mono (hs : s ∈ stars) {i j : Nat} (h : i ≤ j) : patch s i ⊆ patch s j := by
  induction h with
  | refl => exact List.Subset.refl _
  | step _ ih => exact ih.trans (patch_step hs _)

private theorem all_rot {r : Vec} (h : r ∈ rotations) : r ∈ allFrames :=
  (mem_allFrames_iff r).mpr (.inl ((mem_rotations_iff r).mp h))

theorem match_patch (hs : s ∈ stars) (hu : u ∈ stars) (i : Nat) (hp : p ∈ patch s i) :
    ∃ q ∈ patch u i, bare q = bare p := by
  induction i generalizing p with
  | zero =>
    have hd : p.d ∈ u.map Pose.d := by
      rw [(star_data _ hu).1, ← (star_data _ hs).1]
      exact List.mem_map.mpr ⟨p,hp,rfl⟩
    obtain ⟨q,hq,e⟩ := List.mem_map.mp hd
    refine ⟨q,hq,?_⟩
    rw [bare,bare,(star_data _ hu).2.2.1 _ hq |>.2.1,(star_data _ hs).2.2.1 _ hp |>.2.1,e]
  | succ i ih =>
    rw [patch] at hp ⊢
    obtain ⟨b,hb,hp⟩ := List.mem_flatMap.mp hp
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hp
    obtain ⟨c,hc,eq⟩ := ih hb
    have h := children_bare (all_rot (patch_frame hu _ hc)) (all_rot (patch_frame hs _ hb)) eq
    obtain ⟨l,hl,he⟩ := List.mem_map.mp
      (h.mem_iff.mpr (List.mem_map.mpr ⟨k,hk,rfl⟩) : bare (inflate b k) ∈ _)
    exact ⟨_,List.mem_flatMap.mpr ⟨c,hc,List.mem_map.mpr ⟨l,hl,rfl⟩⟩,he⟩

theorem match_tiling (hs : s ∈ stars) (hu : u ∈ stars) (hp : tiling s p) :
    ∃ q, tiling u q ∧ (cells q).Perm (cells p) := by
  obtain ⟨i,hi⟩ := hp
  obtain ⟨q,hq,e⟩ := match_patch hs hu i hi
  exact ⟨q,⟨i,hq⟩,bare_cells (all_rot (patch_frame hu _ hq)) (all_rot (patch_frame hs _ hi)) e⟩

theorem same_partition (hs : s ∈ stars) (hu : u ∈ stars) :
    partition (tiling s) = partition (tiling u) := by
  have imp {a b : List Pose} (ha : a ∈ stars) (hb : b ∈ stars)
      (x : List Vec) (h : partition (tiling a) x) : partition (tiling b) x := by
    obtain ⟨r,hr,e⟩ := h
    obtain ⟨w,hw,f⟩ := match_tiling ha hb hr
    exact ⟨w,hw,f.trans e⟩
  exact funext fun x => propext ⟨imp hs hu x,imp hu hs x⟩

theorem seed_eq : tiling seed = limitTiling := by
  have e (i : Nat) : patch seed i = level i := by
    induction i with
    | zero => rfl
    | succ i ih => rw [patch,level,ih]
  funext p
  simp only [tiling,limitTiling,e]

def ExtendedPair (p q : Pose) : Prop :=
  (∀ x ∈ cells p, x ∉ cells q) ∧
  (adjacent p q = true → relative p q ∈ ordinary ++ exceptional)

private theorem seam (r : Pose) (hr : r ∈ ordinary ++ exceptional)
    (k : Pose) (hk : k ∈ K) (l : Pose) (hl : l ∈ K) (ha : adjacent k (inflate r l) = true) :
    relative k (inflate r l) ∈ ordinary ++ exceptional :=
  contact_closure.2.2.2.mem_iff.mp
    ((mem_contactStep _ _).mpr (.inr ⟨r,hr,k,hk,l,hl,ha,rfl⟩))

private theorem extend_pair {p q k l : Pose} (hp : p.h ∈ rotations)
    (hq : q.h ∈ rotations) (hk : k ∈ K) (hl : l ∈ K)
    (parents : p ≠ q → ExtendedPair p q) (hne : inflate p k ≠ inflate q l) :
    ExtendedPair (inflate p k) (inflate q l) := by
  have hf : (expand zero p).h ∈ rotations := hp
  have fk := (mem_rotations_iff k.h).mpr (proper_frames k hk).2
  by_cases e : p = q
  · subst q
    have ne : k ≠ l := fun e => hne (congrArg (inflate p) e)
    refine ⟨inflate_siblings hp hk hl ne,fun h => ?_⟩
    rw [inflate,inflate,relative_move hf fk]
    exact List.mem_append_left _ (sibling_closed k hk l hl ne (adjacent_unmove hf h))
  · obtain ⟨hd,hr⟩ := parents e
    obtain ⟨sep,proj⟩ := inflate_pair hp hq hd hk hl
    refine ⟨sep,fun h => ?_⟩
    have ho := hr (proj h)
    rw [← inflate_relative hp q l] at h ⊢
    change relative (composePose (expand zero p) k) _ ∈ ordinary ++ exceptional
    rw [relative_move hf fk]
    exact seam _ ho k hk l hl (adjacent_unmove hf h)

/-- Every level consists of mutually disjoint poses with only extended
face contacts. This is an induction over all levels. -/
theorem patch_legal (hs : s ∈ stars) (i : Nat) :
    ∀ p ∈ patch s i, ∀ q ∈ patch s i, p ≠ q → ExtendedPair p q := by
  induction i with
  | zero =>
    intro p hp q hq ne
    obtain ⟨hd,hr⟩ := (star_data s hs).2.2.2 p hp q hq ne
    refine ⟨?_,fun e => hr (near_of_adjacent e)⟩
    simpa [disjoint] using hd
  | succ i ih =>
    intro p hp q hq ne
    rw [patch] at hp hq
    obtain ⟨a,ha,hp⟩ := List.mem_flatMap.mp hp
    obtain ⟨b,hb,hq⟩ := List.mem_flatMap.mp hq
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hp
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hq
    exact extend_pair (patch_frame hs i ha) (patch_frame hs i hb) hk hl (ih a ha b hb) ne

theorem tiling_pair (hs : s ∈ stars) {p q : Pose} (hp : tiling s p) (hq : tiling s q) (ne : p ≠ q) :
    ExtendedPair p q := by
  obtain ⟨i,hi⟩ := hp
  obtain ⟨j,hj⟩ := hq
  exact patch_legal hs (max i j) p (patch_mono hs (Nat.le_max_left i j) hi)
    q (patch_mono hs (Nat.le_max_right i j) hj) ne

theorem legal_limit (hs : s ∈ stars) : Legal (tiling s) := by
  have f : ∀ p, tiling s p → p.h ∈ rotations := by
    rintro p ⟨n,h⟩
    exact patch_frame hs n h
  refine ⟨f,?_,fun _ hp _ hq ne => (tiling_pair hs hp hq ne).1,?_⟩
  · intro x hx
    obtain ⟨p,hp,m⟩ := limit_cover x hx
    rw [← seed_eq] at hp
    obtain ⟨q,hq,e⟩ := match_tiling seeds.1 hs hp
    exact ⟨q,hq,e.mem_iff.mpr m⟩
  intro p hp q hq ne
  have hf := f _ hp
  by_cases a : adjacent p q = true
  · have hi : (inversePose p).h ∈ rotations := (transpose_spec _ hf).1
    rw [← binary_move_eq hi,inverse_left hf]
    rcases List.mem_append.mp ((tiling_pair hs hp hq ne).2 a) with ho|he
    · exact ordinary_binary _ ho
    · exact fullBetween_implies_binaryBetween (by rw [fullBetween_root]; exact (exception_check _ he).2.1)
  · apply List.all_eq_true.mpr
    rintro ⟨i,j⟩ hm
    exact False.elim (a (adjacent_of_across hf hm))

theorem starts (s : List Pose) : Contains (tiling s) s := fun _ hp => ⟨0,hp⟩

theorem every_patch (h : Centered T) (hs : s ∈ stars) (m : Contains T s) (n : Nat) :
    Contains T (patch s n) := by
  induction n generalizing T with
  | zero => exact m
  | succ n ih =>
    have inc := ih (parent h) (parent_contains h hs m)
    intro p hp
    rw [patch] at hp
    obtain ⟨q,hq,e⟩ := List.mem_flatMap.mp hp
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp e
    exact (inc _ hq).2 k hk

theorem determined (h : Centered T) (hs : s ∈ stars) (m : Contains T s) :
    T = tiling s := by
  have inc (p : Pose) (hp : tiling s p) : T p := by
    obtain ⟨n,hp⟩ := hp
    exact every_patch h hs m n _ hp
  funext p
  apply propext
  refine ⟨?_,inc _⟩
  intro hp
  have hit : cell p first.d ∈ cells p := List.mem_map.mpr ⟨_,by decide,rfl⟩
  obtain ⟨q,hq,e⟩ := (legal_limit hs).cover _ (site_of_mem (h.1.frame _ hp) hit)
  have eq : p = q := Classical.byContradiction fun ne =>
    h.1.separate _ hp _ (inc q hq) ne _ hit e
  exact eq.symm ▸ hq

theorem six_iff (hs : s ∈ stars) :
    s ∈ six ↔ ∃ p q, (p,q) ∈ directed s := by
  rw [six,List.mem_filter]
  cases hd : directed s with
  | nil => simp
  | cons e es =>
    obtain ⟨p,q⟩ := e
    exact ⟨fun _ => ⟨p,q,List.mem_cons_self⟩,fun _ => ⟨hs,rfl⟩⟩

theorem centered_limit (hs : s ∈ six) : Centered (tiling s) := by
  have st := (pair_counts _ hs).1
  obtain ⟨p,q,h⟩ := (six_iff st).mp hs
  obtain ⟨hp,hq,e⟩ := directed_iff.mp h
  exact ⟨legal_limit st,p,q,⟨starts _ _ hp,starts _ _ hq,e⟩,(star_info st hp).2.1⟩

theorem classify_centered (h : Centered T) : ∃ s ∈ six, T = tiling s := by
  obtain ⟨s,hs,m⟩ := contains_star h
  obtain ⟨p,q,e,_⟩ := h.2
  exact ⟨s,(six_iff hs).mpr ⟨p,q,(exact_edges h hs m p q).mp e⟩,determined h hs m⟩

end Chair.Census.Junction
