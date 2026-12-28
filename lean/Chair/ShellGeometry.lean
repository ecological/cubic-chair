import Chair.ShellTable

/-! # Every geometric child shell is the corresponding finite-table output -/
namespace Chair.Census.Shells
open Chair.Dissection Chair.Contacts Chair.Rotations Chair.Frequencies Chair.Frequencies.Shell
open Chair.Census.Junction

def Has (T : Pose → Prop) (p : Pose) (s : List Pose) : Prop :=
  ∀ r, r ∈ s ↔ ∃ q, T q ∧ p ≠ q ∧ adjacent p q = true ∧ relative p q = r

variable {p q k : Pose} {s u : List Pose} {T : Pose → Prop} {a : Vec}

theorem Has.perm (h : Has T p s) (e : s.Perm u) : Has T p u :=
  fun r => e.mem_iff.symm.trans (h r)

private theorem carry {g : Pose} (f : g.h ∈ rotations) :
    adjacent (composePose g p) (composePose g q) = true ↔ adjacent p q = true := by
  refine ⟨adjacent_unmove f,fun h => ?_⟩
  apply adjacent_unmove (g := inversePose g) (transpose_spec _ f).1
  rwa [pose_cancel f,pose_cancel f]

private theorem cancels {g : Pose} (f : g.h ∈ rotations) :
    composePose g p = composePose g q ↔ p = q := by
  refine ⟨fun h => ?_,congrArg _⟩
  simpa only [pose_cancel f] using congrArg (composePose (inversePose g)) h

theorem input (t : Legal T) (hp : T p) : ∃ s ∈ inputs, Has T p s := by
  obtain ⟨v,hr⟩ := t.around_root hp
  obtain ⟨w,hw,c⟩ := v.retained_shell hr
  obtain ⟨s,hs,e⟩ := binary_exhaustive.reversal w hw
  have f := t.frame _ hp
  have g : (inversePose p).h ∈ rotations := (transpose_spec _ f).1
  have a (q : Pose) : adjacent root (relative p q) = true ↔ adjacent p q = true := by
    rw [← inverse_left f]
    exact carry g
  have h : Has T p s := by
    intro r
    rw [← e.mem_iff,c]
    constructor
    · rintro ⟨⟨q,hq,rfl⟩,dis,adj⟩
      refine ⟨q,hq,?_,(a q).mp ?_,rfl⟩
      · rintro rfl
        rw [inverse_left f] at dis
        exact dis ⟨-1,-1,-1⟩ (by decide) (by decide)
      · simpa only [relative,adjacent,List.any_eq_true,List.contains_iff_mem,
          show cells root = V by decide] using adj
    · rintro ⟨q,hq,ne,adj,rfl⟩
      have hq' : around T p (relative p q) := ⟨q,hq,rfl⟩
      have neq : root ≠ relative p q := by
        rw [← inverse_left f]
        exact fun eq => ne ((cancels g).mp eq)
      have sep := v.separate _ hr _ hq' neq
      rw [show cells root = V by decide] at sep
      have face := (a q).mpr adj
      simp only [adjacent,List.any_eq_true,List.contains_iff_mem,show cells root = V by decide] at face
      exact ⟨hq',sep,face⟩
  refine ⟨s,List.mem_filter.mpr ⟨hs,List.all_eq_true.mpr ?_⟩,h⟩
  intro r m
  obtain ⟨q,hq,ne,adj,rfl⟩ := (h _).mp m
  exact List.contains_iff_mem.mpr (t.contact_in_extension hp hq ne adj)

theorem output_iff (s : List Pose) (k x : Pose) :
    x ∈ output s k ↔ ∃ r ∈ root :: s, ∃ l ∈ K,
      k ≠ inflate r l ∧ adjacent k (inflate r l) = true ∧ relative k (inflate r l) = x := by
  simp only [output,seam,List.mem_flatMap,List.mem_map,List.mem_filter,
    Bool.and_eq_true,bne_iff_ne]
  constructor
  · rintro ⟨r,hr,_,⟨⟨l,hl,rfl⟩,⟨ne,_⟩,ha⟩,e⟩
    exact ⟨r,hr,l,hl,ne,ha,e⟩
  · rintro ⟨r,hr,l,hl,ne,ha,e⟩
    exact ⟨r,hr,_,⟨⟨l,hl,rfl⟩,⟨ne,near_of_adjacent ha⟩,ha⟩,e⟩

abbrev Co (T : Pose → Prop) (a : Vec) := ∀ c, GroupAt T c → SameParity a c.d
def child (a : Vec) (p k : Pose) := composePose (expand a p) k

theorem parent_of (t : Legal T) (co : Co T a) (hp : T p) :
    ∃ b, Parent T a b ∧ ∃ k ∈ K, child a b k = p := by
  obtain ⟨c,hc,⟨k,hk,e⟩,_⟩ := t.unique_group hp
  obtain ⟨b,rfl⟩ := expand_of_parity (co c hc)
  exact ⟨b,hc,k,hk,e⟩

private theorem child_shift (a : Vec) (p k : Pose) : child a p k = shift a (inflate p k) := by
  rw [shift,inflate,← pose_assoc]
  have e : composePose ⟨identity,a⟩ (expand zero p) = expand a p := by
    simp [composePose,expand,act,coord,identity,zero,add]
  rw [e]
  rfl

private theorem child_rel (a : Vec) (fp : p.h ∈ rotations) (q l : Pose) :
    composePose (expand a p) (inflate (relative p q) l) = child a q l := by
  change child a p _ = _
  rw [child_shift,child_shift]
  exact congrArg (shift a) (inflate_relative fp q l)

theorem descend (t : Legal T) (co : Co T a) (hp : Parent T a p)
    (h : Has (Parent T a) p s) (hk : k ∈ K) :
    Has T (child a p k) (output s k) := by
  have v := t.parent_grid co
  have fp := v.frame _ hp
  have f : (expand a p).h ∈ rotations := fp
  intro x
  rw [output_iff]
  constructor
  · rintro ⟨r,hr,l,hl,ne,ha,rfl⟩
    have m : ∃ q, Parent T a q ∧ relative p q = r := by
      rcases List.mem_cons.mp hr with rfl|hr
      · exact ⟨p,hp,inverse_left fp⟩
      · obtain ⟨q,hq,_,_,e⟩ := (h _).mp hr
        exact ⟨q,hq,e⟩
    obtain ⟨q,hq,rfl⟩ := m
    refine ⟨child a q l,hq.2 _ hl,?_⟩
    rw [← child_rel a fp q l,child,ne_eq,not_congr (cancels f),carry f,relative_move f (child_frame hk)]
    exact ⟨ne,ha,rfl⟩
  · rintro ⟨y,hy,ne,ha,rfl⟩
    obtain ⟨q,hq,l,hl,rfl⟩ := parent_of t co hy
    have mem : relative p q ∈ root :: s := by
      by_cases e : p = q
      · subst q
        exact List.mem_cons.mpr (.inl (inverse_left fp))
      · have step := ha
        rw [child_shift,child_shift,adjacent_shift] at step
        exact List.mem_cons_of_mem _ ((h _).mpr ⟨q,hq,e,
          (inflate_pair fp (v.frame _ hq) (v.separate _ hp _ hq e) hk hl).2 step,rfl⟩)
    refine ⟨_,mem,l,hl,?_⟩
    rw [← child_rel a fp q l,child] at ne ha ⊢
    exact ⟨fun e => ne ((cancels f).mpr e),(carry f).mp ha,
      (relative_move f (child_frame hk) _).symm⟩

end Chair.Census.Shells
