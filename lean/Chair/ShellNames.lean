import Chair.ShellGeometry

/-! # Exact shell names, junction exclusion, and the eight exceptional endpoints -/

namespace Chair.Census.Shells
open Chair.Dissection Chair.Contacts Chair.Rotations Chair.Frequencies Chair.Frequencies.Shell
open Chair.Census.Junction

variable {p q k r : Pose} {s u : List Pose} {T : Pose → Prop} {a : Vec} {n m : Option Shell}

theorem complete (n : Option Shell) : n ∈ symbols := by
  cases n with
  | none => exact List.mem_cons_self
  | some n => exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨n,names_complete n,rfl⟩)

theorem unique (h : Has T p (pattern n)) (g : Has T p (pattern m)) : n = m := by
  apply (named _ (complete n)).2.2.2.2 m (complete m)
  exact List.all_eq_true.mpr fun r hr => List.contains_iff_mem.mpr ((g r).mpr ((h r).mp hr))

def incident (s : List Pose) (r : Pose) : List Pose :=
  ((directed s).filter fun e => relative e.1 e.2 == r).map Prod.fst

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem incidence : ∀ s ∈ six,
    (incident s ax).length = 4 ∧ (incident s ay).length = 4 ∧
    (incident s ax).Nodup ∧ (incident s ay).Nodup ∧
    ∀ p ∈ incident s ax, p ∉ incident s ay := by decide +kernel

private theorem shifted_inj (v : Vec) {p q : Pose} (h : shift v p = shift v q) : p = q := by
  simpa only [unshift] using congrArg (shift (sub zero v)) h

theorem incident_iff (hs : s ∈ six) (v : Vec) (p : Pose) (hr : r ∈ exceptional) :
    p ∈ (incident s r).map (shift v) ↔
      ∃ q, Edge (translate v (tiling s)) p q ∧ relative p q = r := by
  have fr (b c : Pose) (e : (b,c) ∈ directed s) :
      relative (shift v b) (shift v c) = relative b c := by
    have hb := (directed_iff.mp e).1
    exact relative_move (id_rot v) ((centered_limit hs).1.frame b (starts s b hb)) c
  constructor
  · intro h
    obtain ⟨_,m,rfl⟩ := List.mem_map.mp h
    obtain ⟨⟨b,c⟩,d,rfl⟩ := List.mem_map.mp m
    obtain ⟨e,y⟩ := List.mem_filter.mp d
    exact ⟨_,(all_pairs hs v _ _).mpr ⟨b,c,e,rfl,rfl⟩,(fr b c e).trans (beq_iff_eq.mp y)⟩
  · rintro ⟨q,edge,rfl⟩
    obtain ⟨b,c,e,rfl,rfl⟩ := (all_pairs hs v p q).mp edge
    exact List.mem_map.mpr ⟨b,List.mem_map.mpr ⟨(b,c),List.mem_filter.mpr
      ⟨e,beq_iff_eq.mpr (fr b c e).symm⟩,rfl⟩,rfl⟩

theorem no_H (t : Legal T) (hp : T p) (h : Has T p (pattern none)) : False := by
  have both {r : Pose} (hr : r ∈ exceptional) (x : r ∈ pattern none) :
      ∃ q, Edge T p q ∧ relative p q = r := by
    obtain ⟨q,hq,ne,adj,rfl⟩ := (h _).mp x
    exact ⟨q,⟨hp,hq,ne,adj,hr⟩,rfl⟩
  have x := both (r := ax) (by decide) (by decide)
  have y := both (r := ay) (by decide) (by decide)
  obtain ⟨s,hs,v,rfl⟩ := (classify T).mp ⟨t,p,x.choose,x.choose_spec.1⟩
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ((incident_iff hs v p (r := ax) (by decide)).mpr x)
  obtain ⟨w,hw,e⟩ := List.mem_map.mp ((incident_iff hs v _ (r := ay) (by decide)).mpr y)
  exact (incidence _ hs).2.2.2.2 u hu ((shifted_inj _ e) ▸ hw)

theorem shell_exists (t : Legal T) (hp : T p) : ∃ n, Has T p (pattern (some n)) := by
  obtain ⟨a,co⟩ := t.common_parity
  obtain ⟨b,hb,k,hk,rfl⟩ := parent_of t co hp
  obtain ⟨s,hs,h⟩ := input (t.parent_grid co) hb
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hk
  have j : i < 8 := hi
  have m := (descend t co hb h hk).perm (transitions _ hs ⟨i,j⟩)
  generalize (nextRow (row s))[i]?.join = n at m
  cases n with
  | some k => exact ⟨k,m⟩
  | none => exact (no_H t hp m).elim

open Classical in
noncomputable def shell (T : Pose → Prop) (p : Pose) : Shell :=
  if h : ∃ n, Has T p (pattern (some n)) then h.choose else Z

theorem has_shell (t : Legal T) (hp : T p) : Has T p (pattern (some (shell T p))) := by
  rw [shell,dif_pos (shell_exists t hp)]
  exact (shell_exists t hp).choose_spec

theorem shell_iff (t : Legal T) (hp : T p) (n : Shell) :
    shell T p = n ↔ Has T p (pattern (some n)) :=
  ⟨fun e => e ▸ has_shell t hp,fun h => Option.some.inj (unique (has_shell t hp) h)⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem named_transitions : ∀ n ∈ names, ∀ i : Fin 8,
    (output (pattern (some n)) K[i.val]).Perm (pattern (children n)[i.val]?) := by
  decide +kernel

theorem child_names (t : Legal T) (co : Co T a) (hp : Parent T a p) :
    (K.map (child a p)).map (shell T) = children (shell (Parent T a) p) := by
  have h := has_shell (t.parent_grid co) hp
  have len (n : Shell) : (children n).length = 8 := by cases n <;> rfl
  apply List.ext_getElem (by simp only [List.length_map,len]; rfl)
  intro i hi hj
  simp only [List.length_map] at hi
  rw [List.getElem_map,List.getElem_map]
  have hk := List.getElem_mem hi
  have m := (descend t co hp h hk).perm (named_transitions _ (names_complete _) ⟨i,hi⟩)
  dsimp only at m
  rw [List.getElem?_eq_getElem hj] at m
  exact (shell_iff t (hp.2 _ hk) _).mpr m

end Chair.Census.Shells
