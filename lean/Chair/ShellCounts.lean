import Chair.ShellNames

/-! # Counts on actual level-n supertiles

The scale shifts are recorded from the original grid upward. At every
depth the expanded lists have no duplicates and partition the original
tiling. Their shells are read in that ambient tiling, including at seams.
-/

namespace Chair.Census.Shells
open Chair.Dissection Chair.Contacts Chair.Rotations Chair.Frequencies Chair.Frequencies.Shell
open Chair.Census.Junction

inductive Tower : (Pose → Prop) → List Vec → (Pose → Prop) → Prop
  | nil {T} (t : Legal T) : Tower T [] T
  | step {T U a l} (t : Legal T) (co : Co T a)
      (rest : Tower (Parent T a) l U) : Tower T (a :: l) U

def members : List Vec → Pose → List Pose
  | [],p => [p]
  | a :: l,p => (members l p).flatMap fun q => K.map (child a q)

variable {T U : Pose → Prop} {a : Vec} {l : List Vec} {p q r : Pose}

theorem tower (t : Legal T) (n : Nat) : ∃ l U, l.length = n ∧ Tower T l U := by
  induction n generalizing T with
  | zero => exact ⟨[],T,rfl,.nil t⟩
  | succ n ih =>
    obtain ⟨a,co⟩ := t.common_parity
    obtain ⟨l,U,h,b⟩ := ih (t.parent_grid co)
    exact ⟨a::l,U,by simp [h],.step t co b⟩

theorem Tower.legal (b : Tower T l U) : Legal T ∧ Legal U := by
  induction b with
  | nil t => exact ⟨t,t⟩
  | step t _ _ ih => exact ⟨t,ih.2⟩

theorem mem_step (a : Vec) (l : List Vec) (p r : Pose) :
    r ∈ members (a::l) p ↔ ∃ q ∈ members l p, ∃ k ∈ K, child a q k = r := by
  simp only [members,List.mem_flatMap,List.mem_map]

theorem Tower.live (b : Tower T l U) (hp : U p) (hr : r ∈ members l p) : T r := by
  induction b generalizing r with
  | nil t => simpa only [List.mem_singleton.mp hr] using hp
  | step t co _ ih =>
    obtain ⟨q,hq,k,hk,rfl⟩ := (mem_step ..).mp hr
    exact (ih hp hq).2 k hk

theorem Tower.covers (b : Tower T l U) (hr : T r) : ∃ p, U p ∧ r ∈ members l p := by
  induction b generalizing r with
  | nil t => exact ⟨_,hr,List.mem_cons_self⟩
  | step t co _ ih =>
    obtain ⟨q,hq,k,hk,rfl⟩ := parent_of t co hr
    obtain ⟨p,hp,m⟩ := ih hq
    exact ⟨p,hp,(mem_step ..).mpr ⟨q,m,k,hk,rfl⟩⟩

private theorem parent_eq (t : Legal T) (hp : Parent T a p) (hq : Parent T a q)
    (x : r ∈ K.map (child a p)) (y : r ∈ K.map (child a q)) : p = q := by
  obtain ⟨k,hk,e⟩ := List.mem_map.mp x
  obtain ⟨j,hj,f⟩ := List.mem_map.mp y
  have v : T r := e ▸ hp.2 k hk
  obtain ⟨c,_,_,only⟩ := t.unique_group v
  exact expand_inj ((only _ hp ⟨k,hk,e⟩).trans (only _ hq ⟨j,hj,f⟩).symm)

theorem Tower.unique (b : Tower T l U) (hp : U p) (hq : U q)
    (x : r ∈ members l p) (y : r ∈ members l q) : p = q := by
  induction b generalizing r with
  | nil t => exact (List.mem_singleton.mp x).symm.trans (List.mem_singleton.mp y)
  | step t co tail ih =>
    obtain ⟨c,hc,m⟩ := List.mem_flatMap.mp x
    obtain ⟨d,hd,n⟩ := List.mem_flatMap.mp y
    have eq := parent_eq t (tail.live hp hc) (tail.live hq hd) m n
    exact ih hp hq hc (eq.symm ▸ hd)

private theorem flat_unique (t : Legal T) (ps : List Pose) (nd : ps.Nodup)
    (h : ∀ p ∈ ps, Parent T a p) : (ps.flatMap fun q => K.map (child a q)).Nodup := by
  induction ps with
  | nil => exact List.nodup_nil
  | cons p ps ih =>
    have hp := h p List.mem_cons_self
    obtain ⟨out,d⟩ := List.nodup_cons.mp nd
    rw [List.flatMap_cons,List.Nodup,List.pairwise_append]
    refine ⟨List.pairwise_map.mpr ?_,ih d (fun q m => h q (List.mem_cons_of_mem _ m)),?_⟩
    · apply List.Pairwise.imp _ (show K.Nodup by decide)
      intro k j ne e
      have f := t.frame _ hp.1
      apply ne
      simpa only [child,pose_cancel f] using congrArg (composePose (inversePose (expand a p))) e
    · intro x hx y hy e
      subst y
      obtain ⟨q,hq,m⟩ := List.mem_flatMap.mp hy
      have eq := parent_eq t hp (h q (List.mem_cons_of_mem _ hq)) hx m
      exact out (eq.symm ▸ hq)

theorem Tower.nodup (b : Tower T l U) (hp : U p) : (members l p).Nodup := by
  induction b with
  | nil t => simp [members]
  | step t co tail ih => exact flat_unique t _ (ih hp) (fun _ => tail.live hp)

private theorem advance (n : Nat) (s : Shell) :
    (descendants n s).flatMap children = descendants (n+1) s := by
  induction n generalizing s with
  | zero => simp [descendants]
  | succ n ih =>
    rw [descendants,descendants,List.flatMap_assoc]
    simp only [ih]

theorem Tower.shells (b : Tower T l U) (hp : U p) :
    (members l p).map (shell T) = descendants l.length (shell U p) := by
  induction b with
  | nil t => rfl
  | @step T U a l t co tail ih =>
    rw [members,List.map_flatMap,List.length_cons,← advance,← ih hp,List.flatMap_map]
    apply congrArg List.flatten
    apply List.map_congr_left
    intro q hq
    exact child_names t co (tail.live hp hq)

theorem Tower.length (b : Tower T l U) (hp : U p) :
    (members l p).length = 8^l.length := by
  rw [← List.length_map (f := shell T),b.shells hp,total_descendants]

noncomputable def count (T : Pose → Prop) (ps : List Pose) (s : Shell) : Int :=
  (ps.map (shell T)).count s

theorem Tower.counts (b : Tower T l U) (hp : U p) (n : 2 ≤ l.length) (s : Shell) :
    count T (members l p) s = formula (8^(l.length-2)) (shell U p) s := by
  rw [count,b.shells hp]
  exact exact_counts _ n _ _

theorem Tower.error (b : Tower T l U) (hp : U p) (n : 2 ≤ l.length) (s : Shell) :
    let d := count T (members l p) s - weight s * 8^(l.length-2)
    (-6) ≤ d ∧ d ≤ 6 := by
  rw [count,b.shells hp]
  exact count_error _ n _ _

theorem Tower.ordinary (b : Tower T l U) (hp : U p) (n : 3 ≤ l.length) (s : Shell)
    (x : s ≠ X) (y : s ≠ Y) : ∃ q ∈ members l p, shell T q = s := by
  apply List.mem_map.mp
  rw [b.shells hp,← List.count_pos_iff]
  have pos := ordinary_positive _ n (shell U p) s x y
  unfold N at pos
  omega

end Chair.Census.Shells
