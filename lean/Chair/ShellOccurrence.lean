import Chair.ShellCounts

/-! # Exactly seventeen shell types in registered tilings -/

namespace Chair.Census.Shells
open Chair.Dissection Chair.Contacts Chair.Rotations Chair.Frequencies Chair.Frequencies.Shell
open Chair.Census.Junction

variable {T : Pose → Prop} {p : Pose} {s : List Pose}

def admissible (ss : List (List Pose)) :=
  (retained ss).filter fun s => s.all alphabet.contains

private theorem restrict {us vs : List (List Pose)} (h : Represents us vs) :
    Represents (admissible us) (admissible vs) := by
  intro s hs
  obtain ⟨ms,hs⟩ := List.mem_filter.mp hs
  obtain ⟨t,mt,e⟩ := h.reversal s ms
  refine ⟨t,List.mem_filter.mpr ⟨mt,List.all_eq_true.mpr ?_⟩,e⟩
  exact fun r m => List.all_eq_true.mp hs r (e.mem_iff.mpr m)

private theorem distinct {ss : List (List Pose)} (nd : ss.Pairwise (fun p q => ¬ p.Perm q)) :
    (admissible ss).Pairwise (fun p q => ¬ p.Perm q) := by
  unfold admissible retained
  exact (nd.filter _).filter _

theorem eighty_one : (admissible binaryShells).length = 81 ∧
    Represents (admissible binaryShells) inputs ∧ Represents inputs (admissible binaryShells) := by
  have a := restrict binary_exhaustive
  have b := restrict Examples.binary_valid
  exact ⟨(Nat.le_antisymm (a.length_le (distinct binaryShells_unique))
    (b.length_le (distinct Examples.binary_distinct))).trans sizes.1,a,b⟩

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
private theorem produced : ∀ n ∈ symbols, ∃ s ∈ inputs, ∃ i : Fin 8,
    (nextRow (row s))[i.val]?.join = n := by decide +kernel

theorem eighteen (u : List Pose) :
    (∃ s ∈ inputs, ∃ k ∈ K, (output s k).Perm u) ↔
    ∃ n ∈ symbols, (pattern n).Perm u := by
  constructor
  · rintro ⟨s,hs,k,hk,e⟩
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hk
    exact ⟨_,complete _,(transitions _ hs ⟨i,hi⟩).symm.trans e⟩
  · rintro ⟨n,hn,e⟩
    obtain ⟨s,hs,i,rfl⟩ := produced _ hn
    exact ⟨s,hs,K.get ⟨i.val,i.isLt⟩,List.get_mem _ _,(transitions s hs i).trans e⟩

theorem exceptional_names (t : Legal T) (hp : T p) :
    (shell T p = X ↔ ∃ q, Edge T p q ∧ relative p q = ax) ∧
    (shell T p = Y ↔ ∃ q, Edge T p q ∧ relative p q = ay) := by
  have edge (r : Pose) (hr : r ∈ exceptional) :
      r ∈ pattern (some (shell T p)) ↔ ∃ q, Edge T p q ∧ relative p q = r := by
    rw [has_shell t hp]
    constructor
    · rintro ⟨q,hq,ne,ha,rfl⟩
      exact ⟨q,⟨hp,hq,ne,ha,hr⟩,rfl⟩
    · rintro ⟨q,⟨_,hq,ne,ha,_⟩,eq⟩
      exact ⟨q,hq,ne,ha,eq⟩
  obtain ⟨_,_,x,y,_⟩ := named _ (complete (some (shell T p)))
  rw [← edge ax (by decide),← edge ay (by decide),x,y]
  simp

def ExactlyFour (T : Pose → Prop) (n : Shell) :=
  ∃ ps : List Pose, ps.Nodup ∧ ps.length = 4 ∧ ∀ p, p ∈ ps ↔ T p ∧ shell T p = n

theorem four_each (t : Legal T) (h : Exceptional T) : ExactlyFour T X ∧ ExactlyFour T Y := by
  obtain ⟨s,hs,v,rfl⟩ := (classify T).mp ⟨t,h⟩
  let U := translate v (tiling s)
  have four (r : Pose) (hr : r ∈ exceptional) (n : Shell)
      (char : ∀ p, U p → (shell U p = n ↔ ∃ q, Edge U p q ∧ relative p q = r))
      (d : (incident s r).Nodup) (size : (incident s r).length = 4) : ExactlyFour U n := by
    refine ⟨(incident s r).map (shift v),List.pairwise_map.mpr ?_,by rw [List.length_map,size],?_⟩
    · apply List.Pairwise.imp _ d
      intro p q ne eq
      exact ne (by simpa only [unshift] using congrArg (shift (sub zero v)) eq)
    · intro p
      rw [incident_iff hs v p hr]
      constructor
      · intro e
        have hp : U p := e.choose_spec.1.1
        exact ⟨hp,(char _ hp).mpr e⟩
      · exact fun h => (char _ h.1).mp h.2
  obtain ⟨lx,ly,nx,ny,_⟩ := incidence _ hs
  exact ⟨four ax (by decide) X (fun _ hp => (exceptional_names t hp).1) nx lx,
    four ay (by decide) Y (fun _ hp => (exceptional_names t hp).2) ny ly⟩

theorem occurs (n : Shell) : ∃ T, Legal T ∧ ∃ p, T p ∧ shell T p = n := by
  obtain ⟨s,hs⟩ := List.length_pos_iff_exists_mem.mp (show 0 < six.length by rw [seeds.2.1]; decide)
  have t := (centered_limit hs).1
  have ex : Exceptional (tiling s) := by
    obtain ⟨p,q,e,_⟩ := (centered_limit hs).2
    exact ⟨p,q,e⟩
  refine ⟨_,t,?_⟩
  have special {k} (e : ExactlyFour (tiling s) k) : ∃ p, tiling s p ∧ shell (tiling s) p = k := by
    obtain ⟨ps,_,len,h⟩ := e
    obtain ⟨p,hp⟩ := List.length_pos_iff_exists_mem.mp (show 0 < ps.length by omega)
    exact ⟨p,(h _).mp hp⟩
  by_cases x : n = X
  · subst n
    exact special (four_each t ex).1
  by_cases y : n = Y
  · subst n
    exact special (four_each t ex).2
  obtain ⟨l,U,len,b⟩ := tower t 3
  obtain ⟨p,hp,_⟩ := b.legal.2.cover ones (by unfold Site; decide)
  obtain ⟨q,hq,e⟩ := b.ordinary hp (by omega) n x y
  exact ⟨q,b.live hp hq,e⟩

theorem seventeen (n : Option Shell) :
    (∃ T, Legal T ∧ ∃ p, T p ∧ Has T p (pattern n)) ↔ ∃ k ∈ names, n = some k := by
  constructor
  · rintro ⟨T,t,p,hp,h⟩
    exact ⟨_,names_complete _,unique h (has_shell t hp)⟩
  · rintro ⟨k,_,rfl⟩
    obtain ⟨T,t,p,hp,h⟩ := occurs k
    exact ⟨T,t,p,hp,(shell_iff t hp k).mp h⟩

/-- The same output classification holds for the exhaustive search itself.
Reordering a parent's neighbors only permutes the children in each output. -/
theorem search_outputs (u : List Pose) :
    (∃ s ∈ admissible binaryShells, ∃ k ∈ K, (output s k).Perm u) ↔
    ∃ n ∈ symbols, (pattern n).Perm u := by
  have imp {us vs : List (List Pose)} (h : Represents us vs)
      (m : ∃ s ∈ us, ∃ k ∈ K, (output s k).Perm u) :
      ∃ s ∈ vs, ∃ k ∈ K, (output s k).Perm u := by
    obtain ⟨s,hs,k,hk,e⟩ := m
    obtain ⟨v,hv,perm⟩ := h _ hs
    exact ⟨v,hv,k,hk,((perm.symm.cons root).flatMap_right (seam k)).trans e⟩
  rw [← eighteen]
  exact ⟨imp eighty_one.2.1,imp eighty_one.2.2⟩

theorem patterns_distinct {m n : Option Shell} (e : (pattern m).Perm (pattern n)) : m = n :=
  (named _ (complete m)).2.2.2.2 n (complete n)
    (List.all_eq_true.mpr fun _ h => List.contains_iff_mem.mpr (e.mem_iff.mp h))

/-- X and Y occur together, exactly in the six exceptional classes. -/
theorem special_iff (t : Legal T) :
    (∃ p, T p ∧ (shell T p = X ∨ shell T p = Y)) ↔
    ∃ s ∈ six, ∃ v, T = translate v (tiling s) := by
  rw [← classify]
  constructor
  · rintro ⟨p,hp,x|y⟩
    · obtain ⟨q,h,_⟩ := (exceptional_names t hp).1.mp x
      exact ⟨t,p,q,h⟩
    · obtain ⟨q,h,_⟩ := (exceptional_names t hp).2.mp y
      exact ⟨t,p,q,h⟩
  · rintro ⟨_,h⟩
    obtain ⟨ps,_,len,c⟩ := (four_each t h).1
    obtain ⟨p,m⟩ := List.length_pos_iff_exists_mem.mp (show 0 < ps.length by omega)
    exact ⟨p,((c _).mp m).1,.inl ((c _).mp m).2⟩

end Chair.Census.Shells
