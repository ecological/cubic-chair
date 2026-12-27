import Chair.Outer
import Chair.GroupGeometry

/-!
# The unique grouping in Proposition 1

Work with arbitrary predicates on the entire grid. Every tile occurs
in exactly one copy of the eight-child substitution. Its central tile
is recognizable by the absence of axial neighbors. For a noncentral
tile the missing cell singles out its central tile.
-/

namespace Chair.Census
open Chair.Dissection Chair.Panels Chair.Contacts Chair.Rotations

variable {T : Pose → Prop} {p c b : Pose}

theorem child_self (hf : c.h ∈ rotations) : Child c c :=
  ⟨root,by decide +kernel,compose_root hf⟩

theorem pose_assoc (a b c : Pose) :
    composePose (composePose a b) c = composePose a (composePose b c) := by
  simp only [composePose,act_add,act_compose]
  simp only [add,Int.add_assoc]

theorem pose_cancel {g : Pose} (hg : g.h ∈ rotations) (r : Pose) :
    composePose (inversePose g) (composePose g r) = r := by
  rw [← pose_assoc, inverse_left hg]
  cases r
  simp [composePose,root,act,coord,add]

/-- Characterization of all copies of the prescribed group, including
ones that could be proposed as part of a different decomposition. -/
theorem GridTiling.group_iff (t : GridTiling rotations binaryBetween T) (hc : T c) :
    GroupAt T c ↔ ¬ OuterAt T c.d := by
  have hf := t.frame c hc
  obtain ⟨_,hs,hm⟩ := t.shell_at hc
  have iffK := hs.core_iff_group (t.around_root hc).2 hm
  constructor
  · intro g ho
    have sig := iffK.mpr fun k hk => ⟨_,g.2 k hk,pose_cancel hf k⟩
    obtain ⟨x,hx,he⟩ := axial_in_shell t hc hm ho
    rcases hs.2.2 with ⟨hout,_,_⟩ | ⟨_,hdiag,_⟩
    · simp [sig] at hout
    · exact (axial_facts.2 x hx).2 (hdiag.mem_iff.mp he)
  · intro h
    have g := iffK.mp (core_of_no_axis t hc hs hm h)
    exact ⟨hc,fun k hk => around_original hf (g k hk)⟩

/-- Transform an actual hole into the core frame, then apply the exact
seven-partner list of Lemma 1. -/
theorem GridTiling.child_of_filled (t : GridTiling rotations binaryBetween T)
    (hc : T c) (hn : ¬ OuterAt T c.d) (hp : T p) (hx : cell p ones ∈ cells c) :
    Child c p := by
  have hf := t.frame c hc
  let r := composePose (inversePose c) p
  have hr : around T c r := ⟨p,hp,rfl⟩
  have h : cell r ones ∈ V := by
    obtain ⟨v,hv,he⟩ := List.mem_map.mp hx
    have eq : v = cell r ones := by
      apply cell_inj hf
      rw [← compose_cell, show composePose c r = p from undo_pose hf p, he]
    exact eq ▸ hv
  obtain ⟨t',hroot⟩ := t.around_root hc
  obtain ⟨s,hs,hm⟩ := t.shell_at hc
  have hm' := (hm r).mpr ⟨hr,t'.filled_neighbor hroot hr h⟩
  have he := hs.core_partners (core_of_no_axis t hc hs hm hn)
  have hk := he.mem_iff.mp (List.mem_filter.mpr ⟨hm',List.contains_iff_mem.mpr h⟩)
  exact ⟨r,List.mem_of_mem_erase hk,undo_pose hf p⟩

/-- For every actual tile, a group exists and its central pose is unique.
This statement imposes no periodicity or finiteness assumptions on T. -/
theorem GridTiling.unique_group (t : GridTiling rotations binaryBetween T) (hp : T p) :
    ∃ c, GroupAt T c ∧ Child c p ∧ ∀ b, GroupAt T b → Child b p → b = c := by
  by_cases ho : OuterAt T p.d
  · obtain ⟨c,hc,hn,hx,_⟩ := t.outer_hole hp ho
    refine ⟨c,(t.group_iff hc).mpr hn,t.child_of_filled hc hn hp hx,?_⟩
    intro b g h
    have hne : p ≠ b := by
      rintro rfl
      exact (t.group_iff g.1).mp g ho
    have hb := (g.child_outer (t.frame b g.1) h hne).2
    exact Classical.byContradiction (fun ne => t.separate b g.1 c hc ne _ hb hx)
  · refine ⟨p,(t.group_iff hp).mpr ho,child_self (t.frame p hp),?_⟩
    intro b g h
    exact Classical.byContradiction fun ne =>
      ho (g.child_outer (t.frame b g.1) h (Ne.symm ne)).1

/-- A grouping names a family of actual groups covering every tile. -/
def Grouping (T centers : Pose → Prop) : Prop :=
  (∀ c, centers c → GroupAt T c) ∧ ∀ p, T p → ∃ c, centers c ∧ Child c p

theorem GridTiling.grouping (t : GridTiling rotations binaryBetween T) :
    Grouping T (GroupAt T) := by
  refine ⟨fun _ h => h,fun p hp => ?_⟩
  obtain ⟨c,hc,h,_⟩ := t.unique_group hp
  exact ⟨c,hc,h⟩

/-- Even allowing a proposed cover to overlap, it must select exactly
the canonical centers. The previous theorem rules out overlap. -/
theorem GridTiling.grouping_unique (t : GridTiling rotations binaryBetween T)
    {S : Pose → Prop} (g : Grouping T S) : S = GroupAt T := by
  funext c
  apply propext
  refine ⟨g.1 c,fun hc => ?_⟩
  obtain ⟨b,hb,h⟩ := g.2 c hc.1
  obtain ⟨a,_,_,hu⟩ := t.unique_group hc.1
  have e := (hu b (g.1 b hb) h).trans (hu c hc (child_self (t.frame c hc.1))).symm
  exact e ▸ hb

end Chair.Census
